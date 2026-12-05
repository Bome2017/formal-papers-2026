module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10179.Counterexample
public import Papers.arxiv_2609_10179.PlaneSubdivision

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Stationary-Point Bounds, Min--Max--Min Classification, and Candidate Selection

Formalizes the headline theorems and algorithmic consequences of `arXiv:2609.10179`:
- **Limiting evolute tangent (`k₀ = 0`)**: exact correspondence with `x = 0` and convergence of the
  tangent-line residual and horizontal intercept as `s → 0⁺`.
- **Stationary-point and evolute-tangency bounds (`thm:main`, `thm:main-prime`)**: upper bound
  `≤ 3` on `[0, s_{2π}]`, extension to arbitrary proper no-inflection segments with
  `|θ(L) - θ(0)| ≤ 2π`, sharpness `= 3` via `Counterexample`, and the bound `≤ 2` on the evolute.
- **Endpoint derivative signs & `min-max-min` theorem**: `D'(0) = -q_x`,
  `D'(s_{2π}) = x(s_{2π}) - q_x`, strip signs, preclusion of interior local minima under
  `D'(0) ≥ 0` and `D'(L) ≤ 0`, and `min--max--min` classification of three local extrema.
- **Endpoint global optimality & Algorithm 1 (`alg:candidate-selection`)**: equivalence between
  `d'` and `D'` signs, half-plane characterization, global minimum at `{0, L}`, `candidateSelection`
  algorithm, unconditional exactness on the inactive branch without midpoint fallback, and general
  soundness.

## Main declarations

- **Limiting tangent (`k₀ = 0`)**: `onEvoluteTangent_zero_iff`,
  `tendsto_evoluteTangent_residual_zero`, `tendsto_evoluteTangent_intercept_zero`.
- **Main bounds (`thm:main`, `thm:main-prime`)**: `evoluteTangentParams_ncard_le_three`,
  `evoluteTangentParams_evolute_ncard_le_two`, `stationarySet_ncard_le_three_normalized`,
  `stationarySet_ncard_le_three`, `evoluteTangents_ncard_le_three`,
  `counterexample_stationarySet_ncard_eq_three`,
  `counterexample_stationarySet_sTwoPi_ncard_eq_three`.
- **Endpoint signs & `min-max-min`**: `sqDistDeriv_zero_normalized`,
  `sqDistDeriv_sTwoPi_normalized`, `sqDistDeriv_endpoints_of_stationarySet_ncard_eq_three`,
  `not_exists_interior_isLocalMinOn_of_endpoint_deriv`, `three_localExtrema_order_min_max_min`.
- **Global optimality, activation, and `alg:candidate-selection`**:
  `sqDist_endpoint_min_le_of_endpoint_deriv`, `endpoint_test_activated_of_interior_isLocalMinOn`,
  `distToPoint`, `hasDerivAt_distToPoint`, `deriv_distToPoint_signs_iff`,
  `endpoint_deriv_nonneg_nonpos_iff_halfPlanes`, `candidateSelection`,
  `candidateSelection_inactive_exact`, `candidateSelection_le_endpoints`,
  `candidateSelection_mem_Icc`, `candidateSelection_global_min_of_branch_capture`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179):
- Section 2 (`L122-L128`) and Section 3.1 (`L427-L438`): limiting tangent at `s = 0` for `k₀ = 0`.
- Section 3 (`\label{thm:main}`, L173–L198).
- Section 3.2 (`\label{eq:endpoint-distance-signs}`, L440–L521).
- Section 4 (`L574-L581`, half-plane intersection characterization).
- Appendix C (`\label{alg:candidate-selection}`, L933–L972).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2609_10179

/-! ### 1. Limiting Evolute Tangent (`k₀ = 0`) and Main Bounds (`thm:main`, `thm:main-prime`) -/

/-- When `k₀ = 0` and `p₀ = 0`, `θ₀ = 0`, the evolute tangent line at `s = 0` is the vertical line
`q 0 = 0`. -/
theorem onEvoluteTangent_zero_iff (k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    onEvoluteTangent 0 0 0 k 0 q ↔ q 0 = 0 := by
  have hκ : ¬ curvature 0 k 0 ≠ 0 := by simp [curvature_def]
  rw [onEvoluteTangent_def, ite_eq_right_iff.mpr fun h ↦ absurd h hκ,
    point_zero, angle_zero, unitNorm_zero]
  simp only [zero_add]
  refine ⟨?_, fun hq0 ↦ ⟨q 1, ?_⟩⟩
  · rintro ⟨t, rfl⟩; simp
  · conv_lhs => rw [← vec2_eta q]
    rw [hq0, vec2_smul, mul_zero, mul_one]

/-- As `s → 0⁺`, the normal residual `⟪q - e(s), T(θ(s))⟫` defining the evolute tangent line at
`e(s)` converges to `q 0` (the residual of the limiting line `x = 0`) for any `k ≠ 0`. -/
theorem tendsto_evoluteTangent_residual_zero {k : ℝ} (hk : k ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun s ↦ ⟪q - evolute 0 0 0 k s, unitTan (angle 0 0 k s)⟫_ℝ) (𝓝[>] 0) (𝓝 (q 0)) := by
  have h_eq :
      (fun s ↦ ⟪q - evolute 0 0 0 k s, unitTan (angle 0 0 k s)⟫_ℝ) =ᶠ[𝓝[>] 0]
        fun s ↦ ⟪q - point 0 0 0 k s, unitTan (angle 0 0 k s)⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hκ : curvature 0 k s ≠ 0 := by
      rw [curvature_def, add_zero]
      exact mul_ne_zero hk hs.ne'
    rw [evolute_def, show q - (point 0 0 0 k s + (curvature 0 k s)⁻¹ • unitNorm (angle 0 0 k s)) =
      (q - point 0 0 0 k s) - (curvature 0 k s)⁻¹ • unitNorm (angle 0 0 k s) by abel,
      inner_sub_left, real_inner_smul_left, inner_unitNorm_unitTan, mul_zero, sub_zero]
  refine Tendsto.congr' h_eq.symm ?_
  have hcont : Continuous fun s ↦ ⟪q - point 0 0 0 k s, unitTan (angle 0 0 k s)⟫_ℝ :=
    (continuous_const.sub (continuous_point 0 0 0 k)).inner
      (continuous_unitTan.comp (continuous_angle 0 0 k))
  have hlim : ⟪q - point 0 0 0 k 0, unitTan (angle 0 0 k 0)⟫_ℝ = q 0 := by
    rw [point_zero, sub_zero, angle_zero, unitTan_zero]
    conv_lhs => rw [← vec2_eta q]
    rw [inner_vec2]
    ring
  exact hlim ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_sin_div_self_right :
    Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (slope Real.sin 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).tendsto_slope
  refine Tendsto.congr' ?_ (h.mono_left (nhdsWithin_mono _ fun _ (hu : 0 < _) ↦ ne_of_gt hu))
  filter_upwards [self_mem_nhdsWithin] with u _
  simp [slope_def_field, Real.sin_zero, sub_zero]

/-- For `k₀ = 0`, `k > 0`, and any horizontal level `y₀ : ℝ`, for sufficiently small `s > 0`
the point at height `y₀` on the evolute tangent line at `e(s)` has abscissa
`x_e(s) - (y₀ - y_e(s)) * tan θ(s)`, and this abscissa tends to `0` as `s → 0⁺`. -/
theorem tendsto_evoluteTangent_intercept_zero {k : ℝ} (hk : 0 < k) (y₀ : ℝ) :
    (∀ᶠ s in 𝓝[>] 0, onEvoluteTangent 0 0 0 k s
        (vec2 (evolute 0 0 0 k s 0 - (y₀ - evolute 0 0 0 k s 1) * Real.tan (angle 0 0 k s))
          y₀)) ∧
      Tendsto (fun s ↦
        evolute 0 0 0 k s 0 - (y₀ - evolute 0 0 0 k s 1) * Real.tan (angle 0 0 k s))
        (𝓝[>] 0) (𝓝 0) := by
  have hc_ang : Continuous (angle 0 0 k) := continuous_angle 0 0 k
  have hcos_pos : ∀ᶠ s in 𝓝[>] 0, 0 < Real.cos (angle 0 0 k s) := by
    have hcont : ContinuousAt (fun s ↦ Real.cos (angle 0 0 k s)) 0 :=
      (Real.continuous_cos.comp hc_ang).continuousAt
    have hval : 0 < Real.cos (angle 0 0 k 0) := by rw [angle_zero, Real.cos_zero]; exact one_pos
    exact (hcont.tendsto.eventually (Ioi_mem_nhds hval)).filter_mono nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hcos_pos] with s (hs : 0 < s) hcos
    have hκ : curvature 0 k s ≠ 0 := by
      rw [curvature_def, add_zero]; exact (mul_pos hk hs).ne'
    rw [onEvoluteTangent_def, ite_eq_left_iff.mpr fun h ↦ absurd hκ h]
    refine ⟨(y₀ - evolute 0 0 0 k s 1) / Real.cos (angle 0 0 k s), ?_⟩
    rw [← vec2_eta (evolute 0 0 0 k s + _), PiLp.add_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, unitNorm_def,
      vec2_zero, vec2_one, vec2_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.tan_eq_sin_div_cos]; ring
    · rw [div_mul_cancel₀ _ hcos.ne']; ring
  · have h_eq :
        (fun s ↦ evolute 0 0 0 k s 0 - (y₀ - evolute 0 0 0 k s 1) * Real.tan (angle 0 0 k s)) =ᶠ[
          𝓝[>] 0]
          fun s ↦ evolute 0 0 0 k s 0 -
            (y₀ - ∫ τ in (0 : ℝ)..s, Real.sin (angle 0 0 k τ)) * Real.tan (angle 0 0 k s) +
            (s / 2) * (Real.sin (k * s ^ 2 / 2) / (k * s ^ 2 / 2)) := by
      filter_upwards [self_mem_nhdsWithin, hcos_pos] with s (hs : 0 < s) hcos
      have hcos' : Real.cos (k * s ^ 2 * (1 / 2)) ≠ 0 := by
        have := hcos.ne'
        rw [angle_def] at this
        convert this using 2
        ring
      have hcos'' : Real.cos (k * s ^ 2 / 2) ≠ 0 := by
        convert hcos' using 2
        ring
      rw [evolute_apply_one, PiLp.zero_apply, zero_add, angle_def, curvature_def, zero_mul,
        add_zero, add_zero, Real.tan_eq_sin_div_cos]
      field_simp [hk.ne', hs.ne', hcos', hcos'']
      ring
    refine Tendsto.congr' h_eq.symm ?_
    have hxe : Tendsto (fun s ↦ evolute 0 0 0 k s 0) (𝓝[>] 0) (𝓝 0) :=
      evolute_zero_tendsto_zero hk
    have htan : Tendsto (fun s ↦ Real.tan (angle 0 0 k s)) (𝓝[>] 0) (𝓝 0) := by
      have htan0 : Tendsto Real.tan (𝓝 0) (𝓝 0) := by
        have h :=
          (Real.hasDerivAt_tan (by rw [Real.cos_zero]; exact one_ne_zero)).continuousAt.tendsto
        rw [Real.tan_zero] at h
        exact h
      exact htan0.comp (by simpa [angle_zero] using (hc_ang.tendsto 0).mono_left nhdsWithin_le_nhds)
    have hint_sin : Tendsto (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (angle 0 0 k τ))
        (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun t ↦ ∫ τ in (0 : ℝ)..t, Real.sin (angle 0 0 k τ) :=
        continuous_iff_continuousAt.mpr fun t ↦ by
          have hsin := Real.continuous_sin.comp hc_ang
          exact (intervalIntegral.integral_hasDerivAt_right (hsin.intervalIntegrable 0 t)
            hsin.aestronglyMeasurable.stronglyMeasurableAtFilter hsin.continuousAt).continuousAt
      simpa [intervalIntegral.integral_same] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_mid : Tendsto
        (fun s ↦ (y₀ - ∫ τ in (0 : ℝ)..s, Real.sin (angle 0 0 k τ)) * Real.tan (angle 0 0 k s))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.sub hint_sin).mul htan)
    have h2_arg : Tendsto (fun s : ℝ ↦ k * s ^ 2 / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous fun s : ℝ ↦ k * s ^ 2 / 2 :=
          (continuous_const.mul (continuous_pow 2)).div_const 2
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [mem_Ioi]; positivity
    have h_tail : Tendsto (fun s ↦ (s / 2) * (Real.sin (k * s ^ 2 / 2) / (k * s ^ 2 / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const 2).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul (tendsto_sin_div_self_right.comp h2_arg)
    simpa using (hxe.sub h_mid).add h_tail

/-- Normalized evolute tangency bound (`thm:main-prime`): at most three parameters `s ∈ [0, s_{2π}]`
have an evolute tangent line passing through `q` when `0 ≤ k₀` and `0 < k`. -/
theorem evoluteTangentParams_ncard_le_three {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (q : EuclideanSpace ℝ (Fin 2)) : (evoluteTangentParams k₀ k q).ncard ≤ 3 := by
  have h1 := evoluteTangentParams_ncard_le_totalTangentBound hk₀ hk q
  have h2 := totalTangentBound_le_three hk₀ hk q
  omega

/-- Every point `e(s)` on the evolute (`s ∈ [0, s_{2π}]`, `κ(s) ≠ 0`) lies on at most two evolute
tangents (`N(e(s)) ≤ 2`). -/
theorem evoluteTangentParams_evolute_ncard_le_two {k₀ k s : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (hs : s ∈ Set.Icc 0 (sTwoPi k₀ k)) (hκ : curvature k₀ k s ≠ 0) :
    (evoluteTangentParams k₀ k (evolute 0 0 k₀ k s)).ncard ≤ 2 := by
  have h1 := evoluteTangentParams_ncard_le_totalTangentBound hk₀ hk (evolute 0 0 k₀ k s)
  have h2 := totalTangentBound_evolute_le_two hk₀ hk hs hκ
  omega

/-- Normalized stationary-point bound (`thm:main`): for `0 ≤ k₀` and `0 < k`, `sqDist 0 0 k₀ k q`
has at most three stationary points on `[0, s_{2π}]`. -/
theorem stationarySet_ncard_le_three_normalized {k₀ k : ℝ} (hk₀ : 0 ≤ k₀) (hk : 0 < k)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (stationarySet 0 0 k₀ k q (sTwoPi k₀ k)).ncard ≤ 3 := by
  rw [← evoluteTangentParams_eq_stationarySet]
  exact evoluteTangentParams_ncard_le_three hk₀ hk q

/-- General stationary-point bound (`thm:main`): for any proper no-inflection clothoid segment on
`[0, L]` (`k ≠ 0`, `0 < L`, `∀ s ∈ (0, L), κ(s) ≠ 0`) with tangent-angle variation
`|θ(L) - θ(0)| ≤ 2π`, `sqDist p₀ θ₀ k₀ k q` has at most three stationary points on `[0, L]`. -/
theorem stationarySet_ncard_le_three (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ)
    (hk : k ≠ 0) (hL : 0 < L) (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi) :
    (stationarySet p₀ θ₀ k₀ k q L).ncard ≤ 3 := by
  obtain ⟨k', k₀', q', φ, hk', hk₀', _, _, hang_eq, _, _, hncard, _, _, _⟩ :=
    exists_normalized_reduction p₀ q θ₀ k₀ k L hk hL hno
  rw [← hncard]
  exact (stationarySet_ncard_le_sTwoPi q' hk₀' hk' hL.le (hang_eq.symm ▸ hang)).trans
    (stationarySet_ncard_le_three_normalized hk₀' hk' q')

/-- General evolute-tangency bound (`thm:main-prime`): for any clothoid segment on `[0, L]` with
`0 ≤ k₀`, `0 < k`, `0 < L`, and `θ(L) - θ(0) = 2π`, at most three parameters `s ∈ [0, L]` have an
evolute tangent line passing through `q` (with the tangent at `s = 0` understood as the limiting
line when `k₀ = 0`). -/
theorem evoluteTangents_ncard_le_three (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ)
    (hk₀ : 0 ≤ k₀) (hk : 0 < k) (hL : 0 < L) (hang : angle θ₀ k₀ k L - θ₀ = 2 * Real.pi) :
    {s ∈ Set.Icc 0 L | onEvoluteTangent p₀ θ₀ k₀ k s q}.ncard ≤ 3 := by
  have heq : {s ∈ Set.Icc 0 L | onEvoluteTangent p₀ θ₀ k₀ k s q} =
      stationarySet p₀ θ₀ k₀ k q L := by
    ext s
    simp [stationarySet_def, onEvoluteTangent_iff_sqDistDeriv_eq_zero]
  rw [heq]
  refine stationarySet_ncard_le_three p₀ q θ₀ k₀ k L hk.ne' hL (fun s hs ↦ ?_) ?_
  · rw [curvature_def]; linarith [mul_pos hk hs.1]
  · rw [hang, abs_of_pos (mul_pos two_pos Real.pi_pos)]

/-- Exactness of the three-stationary-point bound on `[0, counterexampleLength]` (`Δθ = 9π/5 < 2π`).
-/
theorem counterexample_stationarySet_ncard_eq_three :
    (stationarySet 0 0 0 counterexampleK counterexampleQuery counterexampleLength).ncard = 3 := by
  refine le_antisymm ?_ counterexample_three_le_stationarySet_ncard
  exact stationarySet_ncard_le_three 0 counterexampleQuery 0 0 counterexampleK counterexampleLength
    counterexampleK_ne_zero counterexampleLength_pos no_interior_inflection_counterexample
    (by
      rw [angle_counterexampleLength, sub_zero,
        abs_of_pos (div_pos (mul_pos (by norm_num : (0 : ℝ) < 9) Real.pi_pos) (by norm_num))]
      linarith [Real.pi_pos])

/-- Sharpness of `thm:main`: on `[0, s_{2π}]`, the counterexample achieves equality
`(stationarySet ... (sTwoPi 0 counterexampleK)).ncard = 3`. -/
theorem counterexample_stationarySet_sTwoPi_ncard_eq_three :
    (stationarySet 0 0 0 counterexampleK counterexampleQuery
      (sTwoPi 0 counterexampleK)).ncard = 3 :=
  le_antisymm
    (stationarySet_ncard_le_three_normalized le_rfl counterexampleK_pos counterexampleQuery)
    counterexample_three_le_stationarySet_sTwoPi_ncard

/-! ### 2. Endpoint Derivative Signs and Three-Tangency Strip (`eq:endpoint-distance-signs`) -/

/-- Under the standard normalization, `D'(0) = -q 0` (`eq:endpoint-distance-signs`). -/
theorem sqDistDeriv_zero_normalized (k₀ k : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    sqDistDeriv 0 0 k₀ k q 0 = -q 0 := by
  rw [sqDistDeriv_def, point_zero, zero_sub, angle_zero, unitTan_zero]
  conv_lhs => rw [← vec2_eta q]
  rw [vec2_neg, inner_vec2]
  ring

/-- Under the standard normalization (`k > 0`), `D'(s_{2π}) = x(s_{2π}) - q 0`
(`eq:endpoint-distance-signs`). -/
theorem sqDistDeriv_sTwoPi_normalized {k₀ k : ℝ} (hk : 0 < k) (q : EuclideanSpace ℝ (Fin 2)) :
    sqDistDeriv 0 0 k₀ k q (sTwoPi k₀ k) = point 0 0 k₀ k (sTwoPi k₀ k) 0 - q 0 := by
  rw [sqDistDeriv_def, angle_sTwoPi hk, unitTan_def, Real.cos_two_pi, Real.sin_two_pi]
  conv_lhs => rw [← vec2_eta (point 0 0 k₀ k (sTwoPi k₀ k)), ← vec2_eta q]
  rw [vec2_sub, inner_vec2]
  ring

/-- On `[0, s_{2π}]` (`k₀ ≥ 0`, `k > 0`), three stationary points force the strip signs
`D'(0) ≤ 0` and `0 ≤ D'(s_{2π})`. -/
theorem sqDistDeriv_endpoints_of_stationarySet_ncard_eq_three {k₀ k : ℝ} (hk₀ : 0 ≤ k₀)
    (hk : 0 < k) {q : EuclideanSpace ℝ (Fin 2)}
    (h3 : (stationarySet 0 0 k₀ k q (sTwoPi k₀ k)).ncard = 3) :
    sqDistDeriv 0 0 k₀ k q 0 ≤ 0 ∧ 0 ≤ sqDistDeriv 0 0 k₀ k q (sTwoPi k₀ k) := by
  rw [← evoluteTangentParams_eq_stationarySet] at h3
  have hle : (3 : ℤ) ≤ totalTangentBound k₀ k q := by
    have := evoluteTangentParams_ncard_le_totalTangentBound hk₀ hk q
    omega
  have hbound : totalTangentBound k₀ k q = 3 :=
    le_antisymm (totalTangentBound_le_three hk₀ hk q) hle
  obtain ⟨hlo, hhi⟩ := mem_strip_of_totalTangentBound_eq_three hk₀ hk hbound
  rw [point_zero, PiLp.zero_apply] at hlo
  rw [sqDistDeriv_zero_normalized, sqDistDeriv_sTwoPi_normalized hk]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Min--Max--Min Classification (`min-max-min`) -/

private lemma deriv_sign_const_on_Ioo {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContinuousOn f (Set.Ioo a b)) (hno : ∀ t ∈ Set.Ioo a b, f t ≠ 0)
    (hc : c ∈ Set.Ioo a b) :
    (0 < f c → ∀ t ∈ Set.Ioo a b, 0 < f t) ∧ (f c < 0 → ∀ t ∈ Set.Ioo a b, f t < 0) := by
  constructor
  · intro hfc t ht
    by_contra! hle
    have hlt : f t < 0 := lt_of_le_of_ne hle (hno t ht)
    rcases lt_trichotomy t c with htc | rfl | hct
    · have hsub : Set.Icc t c ⊆ Set.Ioo a b := fun x hx ↦
        ⟨ht.1.trans_le hx.1, hx.2.trans_lt hc.2⟩
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc htc.le (hf.mono hsub) ⟨hlt.le, hfc.le⟩
      exact hno z (hsub hz) hfz
    · linarith
    · have hsub : Set.Icc c t ⊆ Set.Ioo a b := fun x hx ↦
        ⟨hc.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hct.le (hf.mono hsub) ⟨hlt.le, hfc.le⟩
      exact hno z (hsub hz) hfz
  · intro hfc t ht
    by_contra! hge
    have hgt : 0 < f t := lt_of_le_of_ne hge (hno t ht).symm
    rcases lt_trichotomy t c with htc | rfl | hct
    · have hsub : Set.Icc t c ⊆ Set.Ioo a b := fun x hx ↦
        ⟨ht.1.trans_le hx.1, hx.2.trans_lt hc.2⟩
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' htc.le (hf.mono hsub) ⟨hfc.le, hgt.le⟩
      exact hno z (hsub hz) hfz
    · linarith
    · have hsub : Set.Icc c t ⊆ Set.Ioo a b := fun x hx ↦
        ⟨hc.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hct.le (hf.mono hsub) ⟨hfc.le, hgt.le⟩
      exact hno z (hsub hz) hfz

private lemma sqDistDeriv_pos_near_localMin {p₀ q : EuclideanSpace ℝ (Fin 2)}
    {θ₀ k₀ k m s_right : ℝ} (hs_lt : m < s_right)
    (hm2 : 0 < sqDistSecondDeriv p₀ θ₀ k₀ k q m) (hm1 : sqDistDeriv p₀ θ₀ k₀ k q m = 0) :
    ∃ t ∈ Set.Ioo m s_right, 0 < sqDistDeriv p₀ θ₀ k₀ k q t := by
  have hpos : ∀ᶠ t in 𝓝 m, t ≠ m → 0 < slope (sqDistDeriv p₀ θ₀ k₀ k q) m t :=
    eventually_nhdsWithin_iff.mp
      ((hasDerivAt_sqDistDeriv p₀ θ₀ k₀ k q m).tendsto_slope.eventually (Ioi_mem_nhds hm2))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hpos
  let t := m + min (δ / 2) ((s_right - m) / 2)
  have ht_gt : m < t := by
    dsimp only [t]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hs_lt))]
  have ht_lt : t < s_right := by
    dsimp only [t]; linarith [min_le_right (δ / 2) ((s_right - m) / 2)]
  have hdist : dist t m < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
    dsimp only [t]; linarith [min_le_left (δ / 2) ((s_right - m) / 2)]
  have hsl := hδ_prop hdist ht_gt.ne'
  rw [slope_def_field, hm1, sub_zero, div_pos_iff] at hsl
  rcases hsl with ⟨hgt, _⟩ | ⟨_, hbad⟩
  · exact ⟨t, ⟨ht_gt, ht_lt⟩, hgt⟩
  · exfalso; linarith

private lemma not_exists_interior_isLocalMinOn_normalized {k₀ k L : ℝ}
    (hk₀ : 0 ≤ k₀) (hk : 0 < k) (hL : 0 < L) (hang : angle 0 k₀ k L ≤ 2 * Real.pi)
    {q : EuclideanSpace ℝ (Fin 2)} (h0 : 0 ≤ sqDistDeriv 0 0 k₀ k q 0)
    (hL_deriv : sqDistDeriv 0 0 k₀ k q L ≤ 0) :
    ∀ m ∈ Set.Ioo 0 L, ¬ IsLocalMinOn (sqDist 0 0 k₀ k q) (Set.Icc 0 L) m := by
  intro m hm hmin
  have hL_le : L ≤ sTwoPi k₀ k := le_sTwoPi_of_angle_le hk₀ hk hL.le hang
  have hm1 : sqDistDeriv 0 0 k₀ k q m = 0 := sqDistDeriv_eq_zero_of_isLocalMinOn hm hmin
  have hm2 : 0 < sqDistSecondDeriv 0 0 k₀ k q m :=
    sqDistSecondDeriv_pos_of_isLocalMinOn hk.ne' hm hmin
  have hcontD' := continuous_sqDistDeriv 0 0 k₀ k q
  -- Find a stationary point `ℓ ∈ [0, m)`
  have hleft_stat : ∃ l ∈ Set.Ico 0 m, sqDistDeriv 0 0 k₀ k q l = 0 := by
    rcases eq_or_lt_of_le h0 with h0_eq | h0_pos
    · exact ⟨0, ⟨le_rfl, hm.1⟩, h0_eq.symm⟩
    · have hneg : ∀ᶠ t in 𝓝 m, t ≠ m → 0 < slope (sqDistDeriv 0 0 k₀ k q) m t :=
        eventually_nhdsWithin_iff.mp
          ((hasDerivAt_sqDistDeriv 0 0 k₀ k q m).tendsto_slope.eventually (Ioi_mem_nhds hm2))
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hneg
      let t₁ := m - min (δ / 2) (m / 2)
      have ht₁_pos : 0 < t₁ := by
        dsimp only [t₁]; linarith [hm.1, min_le_right (δ / 2) (m / 2)]
      have ht₁_lt : t₁ < m := by
        dsimp only [t₁]; linarith [lt_min (half_pos hδ) (half_pos hm.1)]
      have hsl := hδ_prop (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
        dsimp only [t₁]; linarith [min_le_left (δ / 2) (m / 2)]) ht₁_lt.ne
      rw [slope_def_field, hm1, sub_zero, div_pos_iff] at hsl
      have ht₁_neg : sqDistDeriv 0 0 k₀ k q t₁ < 0 := by
        rcases hsl with ⟨_, hbad⟩ | ⟨hneg', _⟩
        · exfalso; linarith
        · exact hneg'
      obtain ⟨l, hl_icc, hl_eq⟩ := intermediate_value_Icc' ht₁_pos.le hcontD'.continuousOn
        ⟨ht₁_neg.le, h0_pos.le⟩
      exact ⟨l, ⟨hl_icc.1, hl_icc.2.trans_lt ht₁_lt⟩, hl_eq⟩
  -- Find a stationary point `r ∈ (m, L]`
  have hright_stat : ∃ r ∈ Set.Ioc m L, sqDistDeriv 0 0 k₀ k q r = 0 := by
    rcases eq_or_lt_of_le hL_deriv with hL_eq | hL_neg
    · exact ⟨L, ⟨hm.2, le_rfl⟩, hL_eq⟩
    · obtain ⟨t₂, ht₂_oo, ht₂_pos⟩ := sqDistDeriv_pos_near_localMin hm.2 hm2 hm1
      obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc' ht₂_oo.2.le hcontD'.continuousOn
        ⟨hL_neg.le, ht₂_pos.le⟩
      exact ⟨r, ⟨ht₂_oo.1.trans_le hr_icc.1, hr_icc.2⟩, hr_eq⟩
  obtain ⟨l, hl, hl_eq⟩ := hleft_stat
  obtain ⟨r, hr, hr_eq⟩ := hright_stat
  let S := stationarySet 0 0 k₀ k q (sTwoPi k₀ k)
  have hlS : l ∈ S :=
    mem_stationarySet_iff.mpr ⟨⟨hl.1, ((hl.2.trans hm.2).trans_le hL_le).le⟩, hl_eq⟩
  have hmS : m ∈ S := mem_stationarySet_iff.mpr ⟨⟨hm.1.le, hm.2.le.trans hL_le⟩, hm1⟩
  have hrS : r ∈ S := mem_stationarySet_iff.mpr ⟨⟨(hm.1.trans hr.1).le, hr.2.trans hL_le⟩, hr_eq⟩
  have hsub3 : ({l, m, r} : Set ℝ) ⊆ S := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({l, m, r} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hl.2.ne, (hl.2.trans hr.1).ne]),
      Set.ncard_insert_of_notMem (by simp [hr.1.ne]), Set.ncard_singleton]
  have hfinS : S.Finite := finite_stationarySet 0 q 0 k₀ k (sTwoPi k₀ k) hk.ne'
  have hcardS_eq : S.ncard = 3 :=
    le_antisymm (stationarySet_ncard_le_three_normalized hk₀ hk q)
      (hcard3 ▸ Set.ncard_le_ncard hsub3 hfinS)
  have hS_eq : S = {l, m, r} :=
    (Set.eq_of_subset_of_ncard_le hsub3 (by rw [hcard3, hcardS_eq]) hfinS).symm
  obtain ⟨hD'0_le, hD'2pi_ge⟩ :=
    sqDistDeriv_endpoints_of_stationarySet_ncard_eq_three hk₀ hk hcardS_eq
  have hD'0_eq : sqDistDeriv 0 0 k₀ k q 0 = 0 := le_antisymm hD'0_le h0
  have h0S : (0 : ℝ) ∈ S :=
    mem_stationarySet_iff.mpr ⟨⟨le_rfl, (sTwoPi_pos hk₀ hk).le⟩, hD'0_eq⟩
  have hl0 : l = 0 := by
    rw [hS_eq] at h0S
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0S
    rcases h0S with h0l | h0m | h0r
    · exact h0l.symm
    · linarith [hm.1]
    · linarith [hm.1, hr.1]
  have hq0 : q 0 = 0 := by
    have := sqDistDeriv_zero_normalized k₀ k q
    linarith
  -- Distinguish `r = s_{2π}` vs `r < s_{2π}`
  have hr_le : r ≤ sTwoPi k₀ k := hr.2.trans hL_le
  rcases eq_or_lt_of_le hr_le with rfl | hr_lt
  · have hx_eq := sqDistDeriv_sTwoPi_normalized (k₀ := k₀) hk q
    have hx_pos := point_sTwoPi_zero_pos hk₀ hk
    rw [hr_eq, hq0, sub_zero] at hx_eq
    linarith
  · -- For `r < sTwoPi`, show `D' > 0` on `(m, r)` and on `(r, sTwoPi]`, forcing `D''(r) = 0`
    have hno_mr : ∀ t ∈ Set.Ioo m r, sqDistDeriv 0 0 k₀ k q t ≠ 0 := by
      intro t ht ht0
      have htS : t ∈ S := mem_stationarySet_iff.mpr
        ⟨⟨(hm.1.trans ht.1).le, (ht.2.le.trans hr_lt.le)⟩, ht0⟩
      rw [hS_eq] at htS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htS
      rcases htS with htl | htm | htr <;> linarith [hl.2, ht.1, ht.2]
    obtain ⟨t_mr, ht_mr, ht_mr_pos⟩ := sqDistDeriv_pos_near_localMin hr.1 hm2 hm1
    have hpos_mr : ∀ t ∈ Set.Ioo m r, 0 < sqDistDeriv 0 0 k₀ k q t :=
      (deriv_sign_const_on_Ioo hcontD'.continuousOn hno_mr ht_mr).1 ht_mr_pos
    have h2pi_not_mem : sTwoPi k₀ k ∉ S := by
      rw [hS_eq]
      intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h1 | h2 | h3
      · linarith [hl.2, hm.2, hr_lt]
      · linarith [hm.2, hr_lt]
      · linarith [hr_lt]
    have hD'2pi_pos : 0 < sqDistDeriv 0 0 k₀ k q (sTwoPi k₀ k) :=
      lt_of_le_of_ne hD'2pi_ge fun h0' ↦ h2pi_not_mem
        (mem_stationarySet_iff.mpr ⟨⟨(sTwoPi_pos hk₀ hk).le, le_rfl⟩, h0'.symm⟩)
    have hno_r_end : ∀ t ∈ Set.Ioo r (sTwoPi k₀ k + 1), t ≤ sTwoPi k₀ k →
        sqDistDeriv 0 0 k₀ k q t ≠ 0 := by
      intro t ht ht_le ht0
      have htS : t ∈ S := mem_stationarySet_iff.mpr
        ⟨⟨(hm.1.trans (hr.1.trans ht.1)).le, ht_le⟩, ht0⟩
      rw [hS_eq] at htS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htS
      rcases htS with htl | htm | htr <;> linarith [hl.2, hr.1, ht.1]
    have hpos_r_end : ∀ t ∈ Set.Ioo r (sTwoPi k₀ k), 0 < sqDistDeriv 0 0 k₀ k q t := by
      intro t ht
      by_contra! hle
      have hlt : sqDistDeriv 0 0 k₀ k q t < 0 :=
        lt_of_le_of_ne hle (hno_r_end t ⟨ht.1, by linarith [ht.2]⟩ ht.2.le)
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc ht.2.le hcontD'.continuousOn
        ⟨hlt.le, hD'2pi_pos.le⟩
      exact hno_r_end z ⟨ht.1.trans_le hz.1, by linarith [hz.2]⟩ hz.2 hz0
    have hD''r : sqDistSecondDeriv 0 0 k₀ k q r = 0 := by
      have hd := hasDerivAt_sqDistDeriv 0 0 k₀ k q r
      have hle_zero : sqDistSecondDeriv 0 0 k₀ k q r ≤ 0 := by
        refine le_of_tendsto (hd.tendsto_slope.mono_left
          (nhdsWithin_mono r (s := Set.Iio r) fun _ h ↦ ne_of_lt h)) ?_
        filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht
        rw [slope_def_field, hr_eq, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hpos_mr t ht).le (sub_neg.mpr ht.2).le
      have hge_zero : 0 ≤ sqDistSecondDeriv 0 0 k₀ k q r := by
        refine ge_of_tendsto (hd.tendsto_slope.mono_left
          (nhdsWithin_mono r (s := Set.Ioi r) fun _ h ↦ ne_of_gt h)) ?_
        filter_upwards [Ioo_mem_nhdsGT hr_lt] with t ht
        rw [slope_def_field, hr_eq, sub_zero]
        exact div_nonneg (hpos_r_end t ht).le (sub_pos.mpr ht.1).le
      exact le_antisymm hle_zero hge_zero
    have hr_pos : 0 < r := hm.1.trans hr.1
    have hκr : curvature k₀ k r ≠ 0 := by
      rw [curvature_def]; exact (add_pos_of_pos_of_nonneg (mul_pos hk hr_pos) hk₀).ne'
    have hq_eq : q = evolute 0 0 k₀ k r := (sqDistThirdDeriv_eq_of_eq_zero hr_eq hD''r hκr).2
    let α := angle 0 k₀ k r
    have hα_pos : 0 < α := by
      dsimp only [α]; rw [angle_def]; nlinarith [sq_pos_of_pos hr_pos]
    have hα_lt : α < 2 * Real.pi := by
      rw [← angle_sTwoPi (k₀ := k₀) hk]
      dsimp only [α]; rw [angle_def, angle_def]
      nlinarith [mul_pos hk (sub_pos.mpr hr_lt),
        add_pos_of_pos_of_nonneg hr_pos (hr_pos.trans hr_lt).le]
    have hq0_pos : 0 < q 0 := by
      rw [hq_eq, ← sAlpha_angle hk₀ hk hr_pos.le]
      exact evolute_apply_zero_pos_of_pos hk₀ hk hα_pos hα_lt.le
    linarith

/-- First assertion of the Min--Max--Min theorem (`min-max-min`): for any proper no-inflection
clothoid segment on `[0, L]` (`k ≠ 0`, `0 < L`, `∀ s ∈ (0, L), κ(s) ≠ 0`,
`|θ(L) - θ(0)| ≤ 2π`), the endpoint conditions `D'(0) ≥ 0` and `D'(L) ≤ 0` preclude an interior
local minimum of `sqDist` on `[0, L]`. -/
theorem not_exists_interior_isLocalMinOn_of_endpoint_deriv
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ) (hk : k ≠ 0) (hL : 0 < L)
    (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi)
    (h0 : 0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0) (hL_deriv : sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0) :
    ∀ m ∈ Set.Ioo 0 L, ¬ IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) m := by
  obtain ⟨k', k₀', q', φ, hk', hk₀', hφ, _, hang_eq, _, _, _, hend, _, hweak⟩ :=
    exists_normalized_reduction p₀ q θ₀ k₀ k L hk hL hno
  obtain ⟨h0', hL'⟩ := hend ⟨h0, hL_deriv⟩
  intro m hm hmin
  have hm' : φ m ∈ Set.Ioo 0 L := by
    rcases hφ with rfl | rfl
    · exact hm
    · exact ⟨sub_pos.mpr hm.2, sub_lt_self L hm.1⟩
  exact not_exists_interior_isLocalMinOn_normalized hk₀' hk' hL (hang_eq.symm ▸ hang)
    h0' hL' (φ m) hm' ((hweak m).1.mp hmin)

private lemma stationary_isLocalMinOn_props {p₀ q : EuclideanSpace ℝ (Fin 2)}
    {θ₀ k₀ k L s : ℝ} (hk : k ≠ 0)
    (hs : s ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hmin : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s) :
    Optimization.IsStrictLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ∧
      (0 < s → ∃ δ > 0, ∀ t ∈ Set.Ioo (max 0 (s - δ)) s, sqDistDeriv p₀ θ₀ k₀ k q t < 0) ∧
      (s < L → ∃ δ > 0, ∀ t ∈ Set.Ioo s (min L (s + δ)), 0 < sqDistDeriv p₀ θ₀ k₀ k q t) := by
  obtain ⟨hsI, hsD⟩ := mem_stationarySet_iff.mp hs
  obtain ⟨δ, hδ, hδ_no⟩ := exists_Ioo_isolated_stationary p₀ q θ₀ k₀ k hk s hsD
  have hcD := continuous_sqDist p₀ θ₀ k₀ k q
  have hcD' := continuous_sqDistDeriv p₀ θ₀ k₀ k q
  obtain ⟨ε, hε, hε_min⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin)
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have hleft_neg : 0 < s → ∀ t ∈ Set.Ioo (max 0 (s - r)) s, sqDistDeriv p₀ θ₀ k₀ k q t < 0 := by
    intro hs_pos t ht
    let c := (max 0 (s - r) + s) / 2
    have hc_mem : c ∈ Set.Ioo (max 0 (s - r)) s :=
      ⟨by dsimp only [c]; linarith [ht.1, ht.2], by dsimp only [c]; linarith [ht.1, ht.2]⟩
    have hc_no : ∀ u ∈ Set.Ioo (max 0 (s - r)) s, sqDistDeriv p₀ θ₀ k₀ k q u ≠ 0 := fun u hu ↦
      hδ_no u
        ⟨(show s - δ ≤ s - r by dsimp only [r]; linarith [min_le_left δ ε]).trans_lt
          (lt_of_le_of_lt (le_max_right _ _) hu.1),
          hu.2.trans (lt_add_of_pos_right s hδ)⟩ hu.2.ne
    by_contra! hge
    have hgt : 0 < sqDistDeriv p₀ θ₀ k₀ k q t := lt_of_le_of_ne hge (hc_no t ht).symm
    have hpos_all := (deriv_sign_const_on_Ioo hcD'.continuousOn hc_no ht).1 hgt
    have hsm : StrictMonoOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc c s) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc c s) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hpos_all x ⟨hc_mem.1.trans hx.1, hx.2⟩)
    have hlt := hsm ⟨le_rfl, hc_mem.2.le⟩ ⟨hc_mem.2.le, le_rfl⟩ hc_mem.2
    have hc_Icc : c ∈ Set.Icc 0 L :=
      ⟨(le_max_left 0 (s - r)).trans hc_mem.1.le, hc_mem.2.le.trans hsI.2⟩
    have hc_dist : dist c s < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
      dsimp only [c, r]
      linarith [le_max_right 0 (s - r), hc_mem.1, min_le_right δ ε]
    linarith [hε_min hc_dist hc_Icc]
  have hright_pos : s < L → ∀ t ∈ Set.Ioo s (min L (s + r)), 0 < sqDistDeriv p₀ θ₀ k₀ k q t := by
    intro hs_lt t ht
    let c := (s + min L (s + r)) / 2
    have hc_mem : c ∈ Set.Ioo s (min L (s + r)) :=
      ⟨by dsimp only [c]; linarith [ht.1, ht.2], by dsimp only [c]; linarith [ht.1, ht.2]⟩
    have hc_no : ∀ u ∈ Set.Ioo s (min L (s + r)), sqDistDeriv p₀ θ₀ k₀ k q u ≠ 0 := fun u hu ↦
      hδ_no u ⟨(sub_lt_self s hδ).trans hu.1,
        hu.2.trans_le ((min_le_right _ _).trans
          (show s + r ≤ s + δ by dsimp only [r]; linarith [min_le_left δ ε]))⟩ hu.1.ne'
    by_contra! hle
    have hlt : sqDistDeriv p₀ θ₀ k₀ k q t < 0 := lt_of_le_of_ne hle (hc_no t ht)
    have hneg_all := (deriv_sign_const_on_Ioo hcD'.continuousOn hc_no ht).2 hlt
    have hsa : StrictAntiOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc s c) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s c) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hneg_all x ⟨hx.1, hx.2.trans hc_mem.2⟩)
    have hlt_D := hsa ⟨le_rfl, hc_mem.1.le⟩ ⟨hc_mem.1.le, le_rfl⟩ hc_mem.1
    have hc_Icc : c ∈ Set.Icc 0 L :=
      ⟨hsI.1.trans hc_mem.1.le, hc_mem.2.le.trans (min_le_left _ _)⟩
    have hc_dist : dist c s < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
      dsimp only [c, r]
      linarith [min_le_right L (s + r), hc_mem.2, min_le_right δ ε]
    linarith [hε_min hc_dist hc_Icc]
  refine ⟨(Optimization.isStrictLocalMinOn_iff _ _ _).mpr ⟨hsI, Metric.eventually_nhds_iff.mpr
      ⟨r, hr, fun t ht htI hts ↦ ?_⟩⟩,
    fun hs_pos ↦ ⟨r, hr, hleft_neg hs_pos⟩, fun hs_lt ↦ ⟨r, hr, hright_pos hs_lt⟩⟩
  rw [Real.dist_eq, abs_lt] at ht
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hsa : StrictAntiOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc t s) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t s) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hleft_neg (htI.1.trans_lt hlt) x
            ⟨max_lt (htI.1.trans_lt hx.1) (by linarith [ht.1, hx.1]), hx.2⟩)
    exact hsa ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hsm : StrictMonoOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc s t) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s t) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hright_pos (hgt.trans_le htI.2) x
            ⟨hx.1, lt_min (hx.2.trans_le htI.2) (by linarith [ht.2, hx.2])⟩)
    exact hsm ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

private lemma stationary_isLocalMaxOn_props {p₀ q : EuclideanSpace ℝ (Fin 2)}
    {θ₀ k₀ k L s : ℝ} (hk : k ≠ 0)
    (hs : s ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hmax : IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s) :
    IsStrictLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s ∧
      (0 < s → ∃ δ > 0, ∀ t ∈ Set.Ioo (max 0 (s - δ)) s, 0 < sqDistDeriv p₀ θ₀ k₀ k q t) ∧
      (s < L → ∃ δ > 0, ∀ t ∈ Set.Ioo s (min L (s + δ)), sqDistDeriv p₀ θ₀ k₀ k q t < 0) := by
  obtain ⟨hsI, hsD⟩ := mem_stationarySet_iff.mp hs
  obtain ⟨δ, hδ, hδ_no⟩ := exists_Ioo_isolated_stationary p₀ q θ₀ k₀ k hk s hsD
  have hcD := continuous_sqDist p₀ θ₀ k₀ k q
  have hcD' := continuous_sqDistDeriv p₀ θ₀ k₀ k q
  obtain ⟨ε, hε, hε_max⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have hleft_pos : 0 < s → ∀ t ∈ Set.Ioo (max 0 (s - r)) s, 0 < sqDistDeriv p₀ θ₀ k₀ k q t := by
    intro hs_pos t ht
    let c := (max 0 (s - r) + s) / 2
    have hc_mem : c ∈ Set.Ioo (max 0 (s - r)) s :=
      ⟨by dsimp only [c]; linarith [ht.1, ht.2], by dsimp only [c]; linarith [ht.1, ht.2]⟩
    have hc_no : ∀ u ∈ Set.Ioo (max 0 (s - r)) s, sqDistDeriv p₀ θ₀ k₀ k q u ≠ 0 := fun u hu ↦
      hδ_no u
        ⟨(show s - δ ≤ s - r by dsimp only [r]; linarith [min_le_left δ ε]).trans_lt
          (lt_of_le_of_lt (le_max_right _ _) hu.1),
          hu.2.trans (lt_add_of_pos_right s hδ)⟩ hu.2.ne
    by_contra! hle
    have hlt : sqDistDeriv p₀ θ₀ k₀ k q t < 0 := lt_of_le_of_ne hle (hc_no t ht)
    have hneg_all := (deriv_sign_const_on_Ioo hcD'.continuousOn hc_no ht).2 hlt
    have hsa : StrictAntiOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc c s) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc c s) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hneg_all x ⟨hc_mem.1.trans hx.1, hx.2⟩)
    have hlt_D := hsa ⟨le_rfl, hc_mem.2.le⟩ ⟨hc_mem.2.le, le_rfl⟩ hc_mem.2
    have hc_Icc : c ∈ Set.Icc 0 L :=
      ⟨(le_max_left 0 (s - r)).trans hc_mem.1.le, hc_mem.2.le.trans hsI.2⟩
    have hc_dist : dist c s < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
      dsimp only [c, r]
      linarith [le_max_right 0 (s - r), hc_mem.1, min_le_right δ ε]
    linarith [hε_max hc_dist hc_Icc]
  have hright_neg : s < L → ∀ t ∈ Set.Ioo s (min L (s + r)), sqDistDeriv p₀ θ₀ k₀ k q t < 0 := by
    intro hs_lt t ht
    let c := (s + min L (s + r)) / 2
    have hc_mem : c ∈ Set.Ioo s (min L (s + r)) :=
      ⟨by dsimp only [c]; linarith [ht.1, ht.2], by dsimp only [c]; linarith [ht.1, ht.2]⟩
    have hc_no : ∀ u ∈ Set.Ioo s (min L (s + r)), sqDistDeriv p₀ θ₀ k₀ k q u ≠ 0 := fun u hu ↦
      hδ_no u ⟨(sub_lt_self s hδ).trans hu.1,
        hu.2.trans_le ((min_le_right _ _).trans
          (show s + r ≤ s + δ by dsimp only [r]; linarith [min_le_left δ ε]))⟩ hu.1.ne'
    by_contra! hge
    have hgt : 0 < sqDistDeriv p₀ θ₀ k₀ k q t := lt_of_le_of_ne hge (hc_no t ht).symm
    have hpos_all := (deriv_sign_const_on_Ioo hcD'.continuousOn hc_no ht).1 hgt
    have hsm : StrictMonoOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc s c) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s c) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hpos_all x ⟨hx.1, hx.2.trans hc_mem.2⟩)
    have hlt_D := hsm ⟨le_rfl, hc_mem.1.le⟩ ⟨hc_mem.1.le, le_rfl⟩ hc_mem.1
    have hc_Icc : c ∈ Set.Icc 0 L :=
      ⟨hsI.1.trans hc_mem.1.le, hc_mem.2.le.trans (min_le_left _ _)⟩
    have hc_dist : dist c s < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
      dsimp only [c, r]
      linarith [min_le_right L (s + r), hc_mem.2, min_le_right δ ε]
    linarith [hε_max hc_dist hc_Icc]
  refine ⟨(isStrictLocalMaxOn_iff _ _ _).mpr ⟨hsI, Metric.eventually_nhds_iff.mpr
      ⟨r, hr, fun t ht htI hts ↦ ?_⟩⟩,
    fun hs_pos ↦ ⟨r, hr, hleft_pos hs_pos⟩, fun hs_lt ↦ ⟨r, hr, hright_neg hs_lt⟩⟩
  rw [Real.dist_eq, abs_lt] at ht
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hsm : StrictMonoOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc t s) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t s) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hleft_pos (htI.1.trans_lt hlt) x
            ⟨max_lt (htI.1.trans_lt hx.1) (by linarith [ht.1, hx.1]), hx.2⟩)
    exact hsm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · have hsa : StrictAntiOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc s t) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc s t) hcD.continuousOn
        (fun x _ ↦ (hasDerivAt_sqDist p₀ θ₀ k₀ k q x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact hright_neg (hgt.trans_le htI.2) x
            ⟨hx.1, lt_min (hx.2.trans_le htI.2) (by linarith [ht.2, hx.2])⟩)
    exact hsa ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

private lemma exists_stationary_between_localMin {p₀ q : EuclideanSpace ℝ (Fin 2)}
    {θ₀ k₀ k L a b : ℝ} (hk : k ≠ 0) (hab : a < b)
    (ha : a ∈ stationarySet p₀ θ₀ k₀ k q L) (hb : b ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hmina : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) a)
    (hminb : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) b) :
    ∃ c ∈ Set.Ioo a b, c ∈ stationarySet p₀ θ₀ k₀ k q L := by
  have haS := (stationary_isLocalMinOn_props hk ha hmina).1
  rw [Optimization.isStrictLocalMinOn_iff] at haS
  have hbS := (stationary_isLocalMinOn_props hk hb hminb).1
  rw [Optimization.isStrictLocalMinOn_iff] at hbS
  have hcD := continuous_sqDist p₀ θ₀ k₀ k q
  obtain ⟨c, hcI, hc_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le)
    hcD.continuousOn
  have ha_mem := (mem_stationarySet_iff.mp ha).1
  have hb_mem := (mem_stationarySet_iff.mp hb).1
  have hc_ne_a : c ≠ a := by
    intro hca; subst hca
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp haS.2
    let t := c + min (δ / 2) ((b - c) / 2)
    have htc : c < t := by
      dsimp only [t]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]
    have htb : t < b := by dsimp only [t]; linarith [min_le_right (δ / 2) ((b - c) / 2)]
    have htI : t ∈ Set.Icc 0 L := ⟨ha_mem.1.trans htc.le, htb.le.trans hb_mem.2⟩
    have hlt := hδ_prop (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htc)]
      dsimp only [t]; linarith [min_le_left (δ / 2) ((b - c) / 2)]) htI htc.ne'
    have hle : sqDist p₀ θ₀ k₀ k q t ≤ sqDist p₀ θ₀ k₀ k q c := hc_max ⟨htc.le, htb.le⟩
    linarith
  have hc_ne_b : c ≠ b := by
    intro hcb; subst hcb
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hbS.2
    let t := c - min (δ / 2) ((c - a) / 2)
    have hta : a < t := by dsimp only [t]; linarith [min_le_right (δ / 2) ((c - a) / 2)]
    have htc : t < c := by
      dsimp only [t]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]
    have htI : t ∈ Set.Icc 0 L := ⟨ha_mem.1.trans hta.le, htc.le.trans hb_mem.2⟩
    have hlt := hδ_prop (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htc)]
      dsimp only [t]; linarith [min_le_left (δ / 2) ((c - a) / 2)]) htI htc.ne
    have hle : sqDist p₀ θ₀ k₀ k q t ≤ sqDist p₀ θ₀ k₀ k q c := hc_max ⟨hta.le, htc.le⟩
    linarith
  have hc_oo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hcI.1 hc_ne_a.symm, lt_of_le_of_ne hcI.2 hc_ne_b⟩
  have hc_int : c ∈ Set.Ioo 0 L := ⟨ha_mem.1.trans_lt hc_oo.1, hc_oo.2.trans_le hb_mem.2⟩
  have hc_lmax : IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) c := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioo.mem_nhds hc_oo] with t ht _
    exact hc_max (Set.Ioo_subset_Icc_self ht)
  exact ⟨c, hc_oo, mem_stationarySet_iff.mpr
    ⟨Set.Ioo_subset_Icc_self hc_int, sqDistDeriv_eq_zero_of_isLocalMaxOn hc_int hc_lmax⟩⟩

private lemma exists_stationary_between_localMax {p₀ q : EuclideanSpace ℝ (Fin 2)}
    {θ₀ k₀ k L a b : ℝ} (hk : k ≠ 0) (hab : a < b)
    (ha : a ∈ stationarySet p₀ θ₀ k₀ k q L) (hb : b ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hmaxa : IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) a)
    (hmaxb : IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) b) :
    ∃ c ∈ Set.Ioo a b, c ∈ stationarySet p₀ θ₀ k₀ k q L := by
  have haS := (stationary_isLocalMaxOn_props hk ha hmaxa).1
  rw [isStrictLocalMaxOn_iff] at haS
  have hbS := (stationary_isLocalMaxOn_props hk hb hmaxb).1
  rw [isStrictLocalMaxOn_iff] at hbS
  have hcD := continuous_sqDist p₀ θ₀ k₀ k q
  obtain ⟨c, hcI, hc_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    hcD.continuousOn
  have ha_mem := (mem_stationarySet_iff.mp ha).1
  have hb_mem := (mem_stationarySet_iff.mp hb).1
  have hc_ne_a : c ≠ a := by
    intro hca; subst hca
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp haS.2
    let t := c + min (δ / 2) ((b - c) / 2)
    have htc : c < t := by
      dsimp only [t]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]
    have htb : t < b := by dsimp only [t]; linarith [min_le_right (δ / 2) ((b - c) / 2)]
    have htI : t ∈ Set.Icc 0 L := ⟨ha_mem.1.trans htc.le, htb.le.trans hb_mem.2⟩
    have hlt := hδ_prop (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htc)]
      dsimp only [t]; linarith [min_le_left (δ / 2) ((b - c) / 2)]) htI htc.ne'
    have hle : sqDist p₀ θ₀ k₀ k q c ≤ sqDist p₀ θ₀ k₀ k q t := hc_min ⟨htc.le, htb.le⟩
    linarith
  have hc_ne_b : c ≠ b := by
    intro hcb; subst hcb
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hbS.2
    let t := c - min (δ / 2) ((c - a) / 2)
    have hta : a < t := by dsimp only [t]; linarith [min_le_right (δ / 2) ((c - a) / 2)]
    have htc : t < c := by
      dsimp only [t]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))]
    have htI : t ∈ Set.Icc 0 L := ⟨ha_mem.1.trans hta.le, htc.le.trans hb_mem.2⟩
    have hlt := hδ_prop (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htc)]
      dsimp only [t]; linarith [min_le_left (δ / 2) ((c - a) / 2)]) htI htc.ne
    have hle : sqDist p₀ θ₀ k₀ k q c ≤ sqDist p₀ θ₀ k₀ k q t := hc_min ⟨hta.le, htc.le⟩
    linarith
  have hc_oo : c ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hcI.1 hc_ne_a.symm, lt_of_le_of_ne hcI.2 hc_ne_b⟩
  have hc_int : c ∈ Set.Ioo 0 L := ⟨ha_mem.1.trans_lt hc_oo.1, hc_oo.2.trans_le hb_mem.2⟩
  have hc_lmin : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) c := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioo.mem_nhds hc_oo] with t ht _
    exact hc_min (Set.Ioo_subset_Icc_self ht)
  exact ⟨c, hc_oo, mem_stationarySet_iff.mpr
    ⟨Set.Ioo_subset_Icc_self hc_int, sqDistDeriv_eq_zero_of_isLocalMinOn hc_int hc_lmin⟩⟩

private lemma not_four_stationary {p₀ q : EuclideanSpace ℝ (Fin 2)} {θ₀ k₀ k L s₁ s₂ s₃ c : ℝ}
    (hk : k ≠ 0) (hL : 0 < L) (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi)
    (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃)
    (hs₁ : s₁ ∈ stationarySet p₀ θ₀ k₀ k q L) (hs₂ : s₂ ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hs₃ : s₃ ∈ stationarySet p₀ θ₀ k₀ k q L) (hc : c ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hc_ne₁ : c ≠ s₁) (hc_ne₂ : c ≠ s₂) (hc_ne₃ : c ≠ s₃) : False := by
  have hsub : ({c, s₁, s₂, s₃} : Set ℝ) ⊆ stationarySet p₀ θ₀ k₀ k q L := by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({c, s₁, s₂, s₃} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hc_ne₁, hc_ne₂, hc_ne₃]),
      Set.ncard_insert_of_notMem (by simp [hs₁₂.ne, (hs₁₂.trans hs₂₃).ne]),
      Set.ncard_insert_of_notMem (by simp [hs₂₃.ne]), Set.ncard_singleton]
  have hle := stationarySet_ncard_le_three p₀ q θ₀ k₀ k L hk hL hno hang
  have h4 := hcard ▸ Set.ncard_le_ncard hsub (finite_stationarySet p₀ q θ₀ k₀ k L hk)
  omega

/-- Second assertion of the Min--Max--Min theorem (`min-max-min`): on any proper no-inflection
clothoid segment on `[0, L]` with `|θ(L) - θ(0)| ≤ 2π`, if three distinct stationary points
`s₁ < s₂ < s₃` in `[0, L]` are all local extrema of `sqDist` on `[0, L]`, then they are
strictly ordered as `min--max--min`. -/
theorem three_localExtrema_order_min_max_min
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L s₁ s₂ s₃ : ℝ)
    (hk : k ≠ 0) (hL : 0 < L) (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi)
    (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃)
    (hs₁ : s₁ ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hs₂ : s₂ ∈ stationarySet p₀ θ₀ k₀ k q L)
    (hs₃ : s₃ ∈ stationarySet p₀ θ₀ k₀ k q L)
    (he₁ : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₁ ∨
      IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₁)
    (he₂ : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂ ∨
      IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂)
    (he₃ : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₃ ∨
      IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₃) :
    Optimization.IsStrictLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₁ ∧
      IsStrictLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂ ∧
      Optimization.IsStrictLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₃ := by
  have hs₁I := (mem_stationarySet_iff.mp hs₁).1
  have hs₂I := (mem_stationarySet_iff.mp hs₂).1
  have hs₃I := (mem_stationarySet_iff.mp hs₃).1
  have hm₁₂ : ¬ (IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₁ ∧
      IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂) := by
    rintro ⟨h1, h2⟩
    obtain ⟨c, hc_oo, hcS⟩ := exists_stationary_between_localMin hk hs₁₂ hs₁ hs₂ h1 h2
    exact not_four_stationary hk hL hno hang hs₁₂ hs₂₃ hs₁ hs₂ hs₃ hcS
      hc_oo.1.ne' hc_oo.2.ne (hc_oo.2.trans hs₂₃).ne
  have hm₂₃ : ¬ (IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂ ∧
      IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₃) := by
    rintro ⟨h2, h3⟩
    obtain ⟨c, hc_oo, hcS⟩ := exists_stationary_between_localMin hk hs₂₃ hs₂ hs₃ h2 h3
    exact not_four_stationary hk hL hno hang hs₁₂ hs₂₃ hs₁ hs₂ hs₃ hcS
      (hs₁₂.trans hc_oo.1).ne' hc_oo.1.ne' hc_oo.2.ne
  have hM₁₂ : ¬ (IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₁ ∧
      IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂) := by
    rintro ⟨h1, h2⟩
    obtain ⟨c, hc_oo, hcS⟩ := exists_stationary_between_localMax hk hs₁₂ hs₁ hs₂ h1 h2
    exact not_four_stationary hk hL hno hang hs₁₂ hs₂₃ hs₁ hs₂ hs₃ hcS
      hc_oo.1.ne' hc_oo.2.ne (hc_oo.2.trans hs₂₃).ne
  have hM₂₃ : ¬ (IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂ ∧
      IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₃) := by
    rintro ⟨h2, h3⟩
    obtain ⟨c, hc_oo, hcS⟩ := exists_stationary_between_localMax hk hs₂₃ hs₂ hs₃ h2 h3
    exact not_four_stationary hk hL hno hang hs₁₂ hs₂₃ hs₁ hs₂ hs₃ hcS
      (hs₁₂.trans hc_oo.1).ne' hc_oo.1.ne' hc_oo.2.ne
  -- Rule out the `max--min--max` case
  have hnot_max_min_max : ¬ (IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₁ ∧
      IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₂ ∧
      IsLocalMaxOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₃) := by
    rintro ⟨hM1, hm2, hM3⟩
    have hcD' := continuous_sqDistDeriv p₀ θ₀ k₀ k q
    have h0_nn : 0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0 := by
      rcases eq_or_lt_of_le hs₁I.1 with hs1_0 | hs1_pos
      · have h := (mem_stationarySet_iff.mp hs₁).2; rw [← hs1_0] at h; exact h.ge
      · obtain ⟨δ, _, hδ_pos⟩ := (stationary_isLocalMaxOn_props hk hs₁ hM1).2.1 hs1_pos
        let t := (max 0 (s₁ - δ) + s₁) / 2
        have ht_mem : t ∈ Set.Ioo (max 0 (s₁ - δ)) s₁ :=
          ⟨by dsimp only [t]; linarith [max_lt_iff.mpr ⟨hs1_pos, sub_lt_self s₁ (by assumption)⟩],
            by dsimp only [t]; linarith [max_lt_iff.mpr ⟨hs1_pos, sub_lt_self s₁ (by assumption)⟩]⟩
        have ht_pos := hδ_pos t ht_mem
        have ht_ge0 : 0 ≤ t := (le_max_left _ _).trans ht_mem.1.le
        by_contra! h0_neg
        obtain ⟨c, hc, hc0⟩ :=
          intermediate_value_Icc ht_ge0 hcD'.continuousOn ⟨h0_neg.le, ht_pos.le⟩
        have hcS : c ∈ stationarySet p₀ θ₀ k₀ k q L :=
          mem_stationarySet_iff.mpr ⟨⟨hc.1, hc.2.trans (ht_mem.2.le.trans hs₁I.2)⟩, hc0⟩
        have hc_lt1 : c < s₁ := hc.2.trans_lt ht_mem.2
        exact not_four_stationary hk hL hno hang hs₁₂ hs₂₃ hs₁ hs₂ hs₃ hcS
          hc_lt1.ne (hc_lt1.trans hs₁₂).ne (hc_lt1.trans (hs₁₂.trans hs₂₃)).ne
    have hL_np : sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0 := by
      rcases eq_or_lt_of_le hs₃I.2 with hs3_L | hs3_lt
      · rw [← hs3_L]; exact (mem_stationarySet_iff.mp hs₃).2.le
      · obtain ⟨δ, hδ, hδ_neg⟩ := (stationary_isLocalMaxOn_props hk hs₃ hM3).2.2 hs3_lt
        let t := (s₃ + min L (s₃ + δ)) / 2
        have ht_mem : t ∈ Set.Ioo s₃ (min L (s₃ + δ)) :=
          ⟨by dsimp only [t]; linarith [lt_min_iff.mpr ⟨hs3_lt, lt_add_of_pos_right s₃ hδ⟩],
            by dsimp only [t]; linarith [lt_min_iff.mpr ⟨hs3_lt, lt_add_of_pos_right s₃ hδ⟩]⟩
        have ht_neg := hδ_neg t ht_mem
        have ht_leL : t ≤ L := ht_mem.2.le.trans (min_le_left _ _)
        by_contra! hL_pos
        obtain ⟨c, hc, hc0⟩ :=
          intermediate_value_Icc ht_leL hcD'.continuousOn ⟨ht_neg.le, hL_pos.le⟩
        have hcS : c ∈ stationarySet p₀ θ₀ k₀ k q L :=
          mem_stationarySet_iff.mpr ⟨⟨(hs₃I.1.trans ht_mem.1.le).trans hc.1, hc.2⟩, hc0⟩
        have hc_gt3 : s₃ < c := ht_mem.1.trans_le hc.1
        exact not_four_stationary hk hL hno hang hs₁₂ hs₂₃ hs₁ hs₂ hs₃ hcS
          ((hs₁₂.trans hs₂₃).trans hc_gt3).ne' (hs₂₃.trans hc_gt3).ne' hc_gt3.ne'
    exact not_exists_interior_isLocalMinOn_of_endpoint_deriv p₀ q θ₀ k₀ k L hk hL hno hang
      h0_nn hL_np s₂ ⟨hs₁I.1.trans_lt hs₁₂, hs₂₃.trans_le hs₃I.2⟩ hm2
  rcases he₁ with hm1 | hM1 <;> rcases he₂ with hm2 | hM2 <;> rcases he₃ with hm3 | hM3
  · exact absurd ⟨hm1, hm2⟩ hm₁₂
  · exact absurd ⟨hm1, hm2⟩ hm₁₂
  · exact ⟨(stationary_isLocalMinOn_props hk hs₁ hm1).1,
      (stationary_isLocalMaxOn_props hk hs₂ hM2).1,
      (stationary_isLocalMinOn_props hk hs₃ hm3).1⟩
  · exact absurd ⟨hM2, hM3⟩ hM₂₃
  · exact absurd ⟨hm2, hm3⟩ hm₂₃
  · exact absurd ⟨hM1, hm2, hM3⟩ hnot_max_min_max
  · exact absurd ⟨hM1, hM2⟩ hM₁₂
  · exact absurd ⟨hM1, hM2⟩ hM₁₂

/-! ### 4. Global Minimum at Endpoints, Activation Tests, Half-Planes, and Algorithm 1 -/

/-- When `D'(0) ≥ 0` and `D'(L) ≤ 0` on a proper no-inflection clothoid segment with
`|θ(L) - θ(0)| ≤ 2π`, the global minimum of `sqDist` on `[0, L]` is attained at `0` or `L`. -/
theorem sqDist_endpoint_min_le_of_endpoint_deriv
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ) (hk : k ≠ 0) (hL : 0 < L)
    (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi)
    (h0 : 0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0) (hL_deriv : sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0) :
    ∀ s ∈ Set.Icc 0 L,
      min (sqDist p₀ θ₀ k₀ k q 0) (sqDist p₀ θ₀ k₀ k q L) ≤ sqDist p₀ θ₀ k₀ k q s := by
  obtain ⟨s₀, hs₀I, hs₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hL.le)
    (continuous_sqDist p₀ θ₀ k₀ k q).continuousOn
  have hs₀_end : s₀ = 0 ∨ s₀ = L := by
    by_contra! hne
    have hs₀_oo : s₀ ∈ Set.Ioo 0 L :=
      ⟨lt_of_le_of_ne hs₀I.1 hne.1.symm, lt_of_le_of_ne hs₀I.2 hne.2⟩
    have hlmin : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) s₀ := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun _ ht ↦ hs₀_min ht
    exact not_exists_interior_isLocalMinOn_of_endpoint_deriv p₀ q θ₀ k₀ k L hk hL hno hang
      h0 hL_deriv s₀ hs₀_oo hlmin
  intro s hs
  rcases hs₀_end with rfl | rfl
  · exact (min_le_left _ _).trans (hs₀_min hs)
  · exact (min_le_right _ _).trans (hs₀_min hs)

/-- Any interior local minimum of `sqDist` on `[0, L]` activates at least one endpoint derivative
test (`D'(0) < 0` or `0 < D'(L)`). -/
theorem endpoint_test_activated_of_interior_isLocalMinOn
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L m : ℝ) (hk : k ≠ 0) (hL : 0 < L)
    (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi)
    (hm : m ∈ Set.Ioo 0 L)
    (hmin : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) m) :
    sqDistDeriv p₀ θ₀ k₀ k q 0 < 0 ∨ 0 < sqDistDeriv p₀ θ₀ k₀ k q L := by
  by_contra! h
  exact not_exists_interior_isLocalMinOn_of_endpoint_deriv p₀ q θ₀ k₀ k L hk hL hno hang
    h.1 h.2 m hm hmin

/-- Euclidean distance `d(s) = ‖p(s) - q‖` along the clothoid. -/
noncomputable def distToPoint (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ‖point p₀ θ₀ k₀ k s - q‖

/-- Definitional unfolding of `distToPoint`. -/
theorem distToPoint_def (p₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    distToPoint p₀ θ₀ k₀ k q s = ‖point p₀ θ₀ k₀ k s - q‖ := by rfl

/-- Wherever `point p₀ θ₀ k₀ k s ≠ q`, `distToPoint` has derivative `sqDistDeriv / distToPoint`
(`D' = d · d'`). -/
theorem hasDerivAt_distToPoint (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k s : ℝ)
    (hne : point p₀ θ₀ k₀ k s ≠ q) :
    HasDerivAt (distToPoint p₀ θ₀ k₀ k q)
      (sqDistDeriv p₀ θ₀ k₀ k q s / distToPoint p₀ θ₀ k₀ k q s) s := by
  have hd_pos : 0 < distToPoint p₀ θ₀ k₀ k q s := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h2_pos : 0 < 2 * sqDist p₀ θ₀ k₀ k q s := by
    rw [sqDist_def, ← distToPoint_def]
    positivity
  have hsqrt := ((hasDerivAt_sqDist p₀ θ₀ k₀ k q s).const_mul 2).sqrt h2_pos.ne'
  convert hsqrt using 1
  · funext t
    rw [distToPoint_def, sqDist_def,
      show 2 * ((1 / 2 : ℝ) * ‖point p₀ θ₀ k₀ k t - q‖ ^ 2) = ‖point p₀ θ₀ k₀ k t - q‖ ^ 2 by
        ring, Real.sqrt_sq (norm_nonneg _)]
  · rw [distToPoint_def, sqDist_def,
      show 2 * ((1 / 2 : ℝ) * ‖point p₀ θ₀ k₀ k s - q‖ ^ 2) = ‖point p₀ θ₀ k₀ k s - q‖ ^ 2 by
        ring, Real.sqrt_sq (norm_nonneg _)]
    field_simp [hd_pos.ne']

/-- Equivalence between endpoint `d'` and `D'` sign tests when `p(0) ≠ q` and `p(L) ≠ q`. -/
theorem deriv_distToPoint_signs_iff (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ)
    (h0 : point p₀ θ₀ k₀ k 0 ≠ q) (hL : point p₀ θ₀ k₀ k L ≠ q) :
    (deriv (distToPoint p₀ θ₀ k₀ k q) 0 < 0 ↔ sqDistDeriv p₀ θ₀ k₀ k q 0 < 0) ∧
      (0 < deriv (distToPoint p₀ θ₀ k₀ k q) L ↔ 0 < sqDistDeriv p₀ θ₀ k₀ k q L) ∧
      ((0 ≤ deriv (distToPoint p₀ θ₀ k₀ k q) 0 ∧ deriv (distToPoint p₀ θ₀ k₀ k q) L ≤ 0) ↔
        (0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0 ∧ sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0)) := by
  have hd0 : 0 < distToPoint p₀ θ₀ k₀ k q 0 := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  have hdL : 0 < distToPoint p₀ θ₀ k₀ k q L := norm_pos_iff.mpr (sub_ne_zero.mpr hL)
  have hder0 : deriv (distToPoint p₀ θ₀ k₀ k q) 0 =
      sqDistDeriv p₀ θ₀ k₀ k q 0 / distToPoint p₀ θ₀ k₀ k q 0 :=
    (hasDerivAt_distToPoint p₀ q θ₀ k₀ k 0 h0).deriv
  have hderL : deriv (distToPoint p₀ θ₀ k₀ k q) L =
      sqDistDeriv p₀ θ₀ k₀ k q L / distToPoint p₀ θ₀ k₀ k q L :=
    (hasDerivAt_distToPoint p₀ q θ₀ k₀ k L hL).deriv
  rw [hder0, hderL]
  exact ⟨div_neg_iff.trans ⟨fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by linarith) (fun ⟨a, _⟩ ↦ a),
      fun h ↦ Or.inr ⟨h, hd0⟩⟩,
    div_pos_iff.trans ⟨fun h ↦ h.elim (fun ⟨a, _⟩ ↦ a) (fun ⟨_, _⟩ ↦ by linarith),
      fun h ↦ Or.inl ⟨h, hdL⟩⟩,
    and_congr (div_nonneg_iff.trans
        ⟨fun h ↦ h.elim (fun ⟨a, _⟩ ↦ a) (fun ⟨_, _⟩ ↦ by linarith),
          fun h ↦ Or.inl ⟨h, hd0.le⟩⟩)
      (div_nonpos_iff.trans
        ⟨fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by linarith) (fun ⟨a, _⟩ ↦ a),
          fun h ↦ Or.inr ⟨h, hdL.le⟩⟩)⟩

/-- Half-plane characterization (`L574-L581`): `D'(0) ≥ 0 ∧ D'(L) ≤ 0` iff `q` lies in the
closed half-plane behind `p(0)` (`⟪q - p(0), T(θ₀)⟫ ≤ 0`) and in the closed half-plane beyond
`p(L)` (`0 ≤ ⟪q - p(L), T(θ(L))⟫`). -/
theorem endpoint_deriv_nonneg_nonpos_iff_halfPlanes
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ) :
    (0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0 ∧ sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0) ↔
      ⟪q - point p₀ θ₀ k₀ k 0, unitTan θ₀⟫_ℝ ≤ 0 ∧
        0 ≤ ⟪q - point p₀ θ₀ k₀ k L, unitTan (angle θ₀ k₀ k L)⟫_ℝ := by
  simp only [sqDistDeriv_def, angle_zero]
  have h0 : ⟪point p₀ θ₀ k₀ k 0 - q, unitTan θ₀⟫_ℝ = -⟪q - point p₀ θ₀ k₀ k 0, unitTan θ₀⟫_ℝ := by
    rw [← neg_sub q, inner_neg_left]
  have hL : ⟪point p₀ θ₀ k₀ k L - q, unitTan (angle θ₀ k₀ k L)⟫_ℝ =
      -⟪q - point p₀ θ₀ k₀ k L, unitTan (angle θ₀ k₀ k L)⟫_ℝ := by
    rw [← neg_sub q, inner_neg_left]
  rw [h0, hL]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

private noncomputable def argminList (f : ℝ → ℝ) (x : ℝ) : List ℝ → ℝ
  | [] => x
  | y :: ys =>
    let best := argminList f x ys
    by classical exact if f y < f best then y else best

private lemma argminList_mem (f : ℝ → ℝ) (x : ℝ) : ∀ xs : List ℝ, argminList f x xs ∈ x :: xs
  | [] => by simp [argminList]
  | y :: ys => by
    classical
    dsimp only [argminList]
    split_ifs
    · exact List.mem_cons_of_mem _ (List.mem_cons_self)
    · rcases List.mem_cons.mp (argminList_mem f x ys) with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

private lemma argminList_le (f : ℝ → ℝ) (x : ℝ) :
    ∀ (xs : List ℝ) (z : ℝ), z ∈ x :: xs → f (argminList f x xs) ≤ f z
  | [], z, hz => by
    rw [List.mem_singleton] at hz; subst hz; rfl
  | y :: ys, z, hz => by
    classical
    dsimp only [argminList]
    have hrest := argminList_le f x ys
    split_ifs with hlt
    · rcases List.mem_cons.mp hz with rfl | hzy
      · exact hlt.le.trans (hrest z List.mem_cons_self)
      · rcases List.mem_cons.mp hzy with rfl | hz'
        · exact le_rfl
        · exact hlt.le.trans (hrest z (List.mem_cons_of_mem _ hz'))
    · push Not at hlt
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hrest z List.mem_cons_self
      · rcases List.mem_cons.mp hzy with rfl | hz'
        · exact hlt
        · exact hrest z (List.mem_cons_of_mem _ hz')

/-- Reduced candidate-selection procedure (`alg:candidate-selection`), returning `some sStar` or
`none` (`NumericalFailure`) when a fallback from an activated endpoint search fails. -/
noncomputable def candidateSelection (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ)
    (solver : ℝ → ℝ × Bool) : Option ℝ := by
  classical
  exact
    if sqDist p₀ θ₀ k₀ k q 0 = 0 then some 0
    else if sqDist p₀ θ₀ k₀ k q L = 0 then some L
    else
      let f₀ : Bool := decide (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0)
      let f₁ : Bool := decide (0 < sqDistDeriv p₀ θ₀ k₀ k q L)
      let res₀ := if f₀ then solver 0 else (0, true)
      let res₁ := if f₁ then solver L else (L, true)
      let fb : Bool := (f₀ && !res₀.2) || (f₁ && !res₁.2)
      if fb then
        let resM := solver (L / 2)
        if resM.2 then
          some (argminList (sqDist p₀ θ₀ k₀ k q) 0 [L, res₀.1, res₁.1, resM.1])
        else none
      else some (argminList (sqDist p₀ θ₀ k₀ k q) 0 [L, res₀.1, res₁.1])

/-- Immediate return when `D(0) = 0` (`alg:candidate-selection`, line 1). -/
theorem candidateSelection_eq_zero_of_sqDist_zero (p₀ q : EuclideanSpace ℝ (Fin 2))
    (θ₀ k₀ k L : ℝ) (solver : ℝ → ℝ × Bool) (h0 : sqDist p₀ θ₀ k₀ k q 0 = 0) :
    candidateSelection p₀ q θ₀ k₀ k L solver = some 0 := by
  classical dsimp only [candidateSelection]; simp only [h0, ↓reduceIte]

/-- Immediate return when `D(0) ≠ 0` and `D(L) = 0` (`alg:candidate-selection`, line 2). -/
theorem candidateSelection_eq_length_of_sqDist_zero (p₀ q : EuclideanSpace ℝ (Fin 2))
    (θ₀ k₀ k L : ℝ) (solver : ℝ → ℝ × Bool) (h0 : sqDist p₀ θ₀ k₀ k q 0 ≠ 0)
    (hL : sqDist p₀ θ₀ k₀ k q L = 0) :
    candidateSelection p₀ q θ₀ k₀ k L solver = some L := by
  classical dsimp only [candidateSelection]; simp only [h0, hL, ↓reduceIte]

/-- Soundness of the reduced candidate-selection algorithm when neither endpoint test activates
(`D'(0) ≥ 0` and `D'(L) ≤ 0`): regardless of `solver` and without calling the midpoint fallback,
`candidateSelection` succeeds, returns an endpoint in `{0, L}`, and attains the exact global
minimum of `sqDist` on `[0, L]`. -/
theorem candidateSelection_inactive_exact (p₀ q : EuclideanSpace ℝ (Fin 2))
    (θ₀ k₀ k L : ℝ) (solver : ℝ → ℝ × Bool) (hk : k ≠ 0) (hL : 0 < L)
    (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi)
    (h0 : 0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0) (hL_deriv : sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0) :
    ∃ sStar ∈ ({0, L} : Set ℝ),
      candidateSelection p₀ q θ₀ k₀ k L solver = some sStar ∧
        ∀ s ∈ Set.Icc 0 L, sqDist p₀ θ₀ k₀ k q sStar ≤ sqDist p₀ θ₀ k₀ k q s := by
  classical
  have hmin := sqDist_endpoint_min_le_of_endpoint_deriv p₀ q θ₀ k₀ k L hk hL hno hang h0 hL_deriv
  by_cases hD0 : sqDist p₀ θ₀ k₀ k q 0 = 0
  · refine ⟨0, by simp, candidateSelection_eq_zero_of_sqDist_zero _ _ _ _ _ _ solver hD0,
      fun s _ ↦ by rw [hD0]; exact sqDist_nonneg p₀ θ₀ k₀ k q s⟩
  · by_cases hDL : sqDist p₀ θ₀ k₀ k q L = 0
    · refine ⟨L, by simp, candidateSelection_eq_length_of_sqDist_zero _ _ _ _ _ _ solver hD0 hDL,
        fun s _ ↦ by rw [hDL]; exact sqDist_nonneg p₀ θ₀ k₀ k q s⟩
    · have hf0 : decide (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0) = false :=
        decide_eq_false (not_lt.mpr h0)
      have hf1 : decide (0 < sqDistDeriv p₀ θ₀ k₀ k q L) = false :=
        decide_eq_false (not_lt.mpr hL_deriv)
      let cand := argminList (sqDist p₀ θ₀ k₀ k q) 0 [L, 0, L]
      have hsel : candidateSelection p₀ q θ₀ k₀ k L solver = some cand := by
        dsimp only [candidateSelection, cand]
        simp [hD0, hDL, hf0, hf1]
      have hmem : cand ∈ ({0, L} : Set ℝ) := by
        have hm := argminList_mem (sqDist p₀ θ₀ k₀ k q) 0 [L, 0, L]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        dsimp only [cand]
        rcases hm with h | h | h | h <;> simp [h]
      have hle : ∀ s ∈ Set.Icc 0 L, sqDist p₀ θ₀ k₀ k q cand ≤ sqDist p₀ θ₀ k₀ k q s := by
        intro s hs
        have hle0 := argminList_le (sqDist p₀ θ₀ k₀ k q) 0 [L, 0, L] 0 (by simp)
        have hleL := argminList_le (sqDist p₀ θ₀ k₀ k q) 0 [L, 0, L] L (by simp)
        exact (le_min hle0 hleL).trans (hmin s hs)
      exact ⟨cand, hmem, hsel, hle⟩

private lemma candidateSelection_some_cases (p₀ q : EuclideanSpace ℝ (Fin 2))
    (θ₀ k₀ k L : ℝ) (solver : ℝ → ℝ × Bool) {sStar : ℝ}
    (hs : candidateSelection p₀ q θ₀ k₀ k L solver = some sStar) :
    (sqDist p₀ θ₀ k₀ k q 0 = 0 ∧ sStar = 0) ∨
      (sqDist p₀ θ₀ k₀ k q 0 ≠ 0 ∧ sqDist p₀ θ₀ k₀ k q L = 0 ∧ sStar = L) ∨
      (let f₀ : Bool := decide (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0)
       let f₁ : Bool := decide (0 < sqDistDeriv p₀ θ₀ k₀ k q L)
       let res₀ := if f₀ then solver 0 else (0, true)
       let res₁ := if f₁ then solver L else (L, true)
       sqDist p₀ θ₀ k₀ k q 0 ≠ 0 ∧ sqDist p₀ θ₀ k₀ k q L ≠ 0 ∧
         ((((f₀ && !res₀.2) || (f₁ && !res₁.2)) = true ∧ (solver (L / 2)).2 = true ∧
             sStar = argminList (sqDist p₀ θ₀ k₀ k q) 0
               [L, res₀.1, res₁.1, (solver (L / 2)).1]) ∨
          (((f₀ && !res₀.2) || (f₁ && !res₁.2)) = false ∧
             sStar = argminList (sqDist p₀ θ₀ k₀ k q) 0 [L, res₀.1, res₁.1]))) := by
  classical
  dsimp only [candidateSelection] at hs
  by_cases h0 : sqDist p₀ θ₀ k₀ k q 0 = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hs
    exact Or.inl ⟨h0, hs.symm⟩
  · by_cases hL' : sqDist p₀ θ₀ k₀ k q L = 0
    · simp only [h0, hL', ↓reduceIte, Option.some.injEq] at hs
      exact Or.inr (Or.inl ⟨h0, hL', hs.symm⟩)
    · simp only [h0, hL', ↓reduceIte] at hs
      set f₀ : Bool := decide (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0)
      set f₁ : Bool := decide (0 < sqDistDeriv p₀ θ₀ k₀ k q L)
      set res₀ := if f₀ then solver 0 else (0, true)
      set res₁ := if f₁ then solver L else (L, true)
      set fb : Bool := (f₀ && !res₀.2) || (f₁ && !res₁.2)
      change (if fb then
        let resM := solver (L / 2)
        if resM.2 then some (argminList (sqDist p₀ θ₀ k₀ k q) 0 [L, res₀.1, res₁.1, resM.1])
        else none
        else some (argminList (sqDist p₀ θ₀ k₀ k q) 0 [L, res₀.1, res₁.1])) = some sStar at hs
      refine Or.inr (Or.inr ⟨h0, hL', ?_⟩)
      by_cases hfb : fb = true
      · simp only [hfb, ↓reduceIte] at hs
        by_cases hm : (solver (L / 2)).2 = true
        · simp only [hm, ↓reduceIte, Option.some.injEq] at hs
          exact Or.inl ⟨hfb, hm, hs.symm⟩
        · simp [hm] at hs
      · have hfb_false : fb = false := Bool.eq_false_iff.mpr hfb
        simp only [hfb_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
        exact Or.inr ⟨hfb_false, hs.symm⟩

/-- Whenever `candidateSelection` returns `some sStar`, `D(sStar) ≤ min (D 0) (D L)`. -/
theorem candidateSelection_le_endpoints (p₀ q : EuclideanSpace ℝ (Fin 2))
    (θ₀ k₀ k L : ℝ) (solver : ℝ → ℝ × Bool) {sStar : ℝ}
    (hs : candidateSelection p₀ q θ₀ k₀ k L solver = some sStar) :
    sqDist p₀ θ₀ k₀ k q sStar ≤ min (sqDist p₀ θ₀ k₀ k q 0) (sqDist p₀ θ₀ k₀ k q L) := by
  rcases candidateSelection_some_cases p₀ q θ₀ k₀ k L solver hs with
    ⟨h0, rfl⟩ | ⟨_, hL', rfl⟩ | ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · rw [h0]; exact le_min le_rfl (sqDist_nonneg p₀ θ₀ k₀ k q L)
  · rw [hL']; exact le_min (sqDist_nonneg p₀ θ₀ k₀ k q 0) le_rfl
  · exact le_min (argminList_le _ _ _ 0 (by simp)) (argminList_le _ _ _ L (by simp))
  · exact le_min (argminList_le _ _ _ 0 (by simp)) (argminList_le _ _ _ L (by simp))

/-- If every `solver` call returns a parameter in `[0, L]` and `0 ≤ L`, then any returned
candidate `sStar` belongs to `[0, L]`. -/
theorem candidateSelection_mem_Icc (p₀ q : EuclideanSpace ℝ (Fin 2))
    (θ₀ k₀ k L : ℝ) (solver : ℝ → ℝ × Bool) (hL : 0 ≤ L)
    (hsolver : ∀ t : ℝ, (solver t).1 ∈ Set.Icc 0 L)
    {sStar : ℝ} (hs : candidateSelection p₀ q θ₀ k₀ k L solver = some sStar) :
    sStar ∈ Set.Icc 0 L := by
  let r₀ := if decide (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0) then solver 0 else (0, true)
  let r₁ := if decide (0 < sqDistDeriv p₀ θ₀ k₀ k q L) then solver L else (L, true)
  have hr0_mem : r₀.1 ∈ Set.Icc 0 L := by
    dsimp only [r₀]; split_ifs
    · exact hsolver 0
    · exact ⟨le_rfl, hL⟩
  have hr1_mem : r₁.1 ∈ Set.Icc 0 L := by
    dsimp only [r₁]; split_ifs
    · exact hsolver L
    · exact ⟨hL, le_rfl⟩
  rcases candidateSelection_some_cases p₀ q θ₀ k₀ k L solver hs with
    ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
  · exact ⟨le_rfl, hL⟩
  · exact ⟨hL, le_rfl⟩
  · have hmem := argminList_mem (sqDist p₀ θ₀ k₀ k q) 0
      [L, r₀.1, r₁.1, (solver (L / 2)).1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h
    · rw [h]; exact ⟨le_rfl, hL⟩
    · rw [h]; exact ⟨hL, le_rfl⟩
    · rw [h]; exact hr0_mem
    · rw [h]; exact hr1_mem
    · rw [h]; exact hsolver (L / 2)
  · have hmem := argminList_mem (sqDist p₀ θ₀ k₀ k q) 0 [L, r₀.1, r₁.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · rw [h]; exact ⟨le_rfl, hL⟩
    · rw [h]; exact ⟨hL, le_rfl⟩
    · rw [h]; exact hr0_mem
    · rw [h]; exact hr1_mem

/-- General correctness of `candidateSelection`: whenever
`candidateSelection p₀ q θ₀ k₀ k L solver = some sStar` and for any interior global minimum
`m ∈ (0, L)` the active solver branch (or at least one of the two endpoint branches when both
activate and succeed, or the midpoint fallback when invoked) captures the global minimum value
`sqDist ... m`, `sStar` is a global minimizer on `[0, L]`. -/
theorem candidateSelection_global_min_of_branch_capture
    (p₀ q : EuclideanSpace ℝ (Fin 2)) (θ₀ k₀ k L : ℝ) (solver : ℝ → ℝ × Bool)
    (hk : k ≠ 0) (hL : 0 < L)
    (hno : ∀ s ∈ Set.Ioo 0 L, curvature k₀ k s ≠ 0)
    (hang : |angle θ₀ k₀ k L - θ₀| ≤ 2 * Real.pi)
    {sStar : ℝ} (hs : candidateSelection p₀ q θ₀ k₀ k L solver = some sStar)
    (hcapture : ∀ m ∈ Set.Ioo 0 L,
      (∀ s ∈ Set.Icc 0 L, sqDist p₀ θ₀ k₀ k q m ≤ sqDist p₀ θ₀ k₀ k q s) →
      (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0 → sqDistDeriv p₀ θ₀ k₀ k q L ≤ 0 → (solver 0).2 = true →
          sqDist p₀ θ₀ k₀ k q (solver 0).1 = sqDist p₀ θ₀ k₀ k q m) ∧
        (0 ≤ sqDistDeriv p₀ θ₀ k₀ k q 0 → 0 < sqDistDeriv p₀ θ₀ k₀ k q L → (solver L).2 = true →
          sqDist p₀ θ₀ k₀ k q (solver L).1 = sqDist p₀ θ₀ k₀ k q m) ∧
        (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0 → 0 < sqDistDeriv p₀ θ₀ k₀ k q L →
          (solver 0).2 = true → (solver L).2 = true →
          sqDist p₀ θ₀ k₀ k q (solver 0).1 = sqDist p₀ θ₀ k₀ k q m ∨
            sqDist p₀ θ₀ k₀ k q (solver L).1 = sqDist p₀ θ₀ k₀ k q m) ∧
        ((solver (L / 2)).2 = true →
          sqDist p₀ θ₀ k₀ k q (solver (L / 2)).1 = sqDist p₀ θ₀ k₀ k q m)) :
    ∀ s ∈ Set.Icc 0 L, sqDist p₀ θ₀ k₀ k q sStar ≤ sqDist p₀ θ₀ k₀ k q s := by
  classical
  obtain ⟨m, hmI, hm_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hL.le)
    (continuous_sqDist p₀ θ₀ k₀ k q).continuousOn
  have hle_end := candidateSelection_le_endpoints p₀ q θ₀ k₀ k L solver hs
  intro s hsI
  refine le_trans ?_ (hm_min hsI)
  by_cases hm0 : m = 0
  · subst hm0; exact hle_end.trans (min_le_left _ _)
  · by_cases hmL : m = L
    · subst hmL; exact hle_end.trans (min_le_right _ _)
    · have hm_oo : m ∈ Set.Ioo 0 L :=
        ⟨lt_of_le_of_ne hmI.1 (Ne.symm hm0), lt_of_le_of_ne hmI.2 hmL⟩
      have hm_lmin : IsLocalMinOn (sqDist p₀ θ₀ k₀ k q) (Set.Icc 0 L) m := by
        rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
        exact Eventually.of_forall fun _ ht ↦ hm_min ht
      have hact := endpoint_test_activated_of_interior_isLocalMinOn p₀ q θ₀ k₀ k L m
        hk hL hno hang hm_oo hm_lmin
      obtain ⟨hcap0, hcapL, hcapBoth, hcapM⟩ := hcapture m hm_oo fun x hx ↦ hm_min hx
      let r₀ := if decide (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0) then solver 0 else (0, true)
      let r₁ := if decide (0 < sqDistDeriv p₀ θ₀ k₀ k q L) then solver L else (L, true)
      rcases candidateSelection_some_cases p₀ q θ₀ k₀ k L solver hs with
        ⟨h0, rfl⟩ | ⟨_, hL', rfl⟩ | ⟨_, _, ⟨_, hm_ok, rfl⟩ | ⟨hfb_false, rfl⟩⟩
      · rw [h0]; exact sqDist_nonneg p₀ θ₀ k₀ k q m
      · rw [hL']; exact sqDist_nonneg p₀ θ₀ k₀ k q m
      · calc sqDist p₀ θ₀ k₀ k q (argminList (sqDist p₀ θ₀ k₀ k q) 0
              [L, r₀.1, r₁.1, (solver (L / 2)).1])
            ≤ sqDist p₀ θ₀ k₀ k q (solver (L / 2)).1 := argminList_le _ _ _ _ (by simp)
          _ = sqDist p₀ θ₀ k₀ k q m := hcapM hm_ok
      · have hs0 : sqDistDeriv p₀ θ₀ k₀ k q 0 < 0 → (solver 0).2 = true := fun hd0 ↦ by
          have hf0 : decide (sqDistDeriv p₀ θ₀ k₀ k q 0 < 0) = true := decide_eq_true hd0
          simpa [hf0] using (Bool.or_eq_false_iff.mp hfb_false).1
        have hs1 : 0 < sqDistDeriv p₀ θ₀ k₀ k q L → (solver L).2 = true := fun hdL ↦ by
          have hf1 : decide (0 < sqDistDeriv p₀ θ₀ k₀ k q L) = true := decide_eq_true hdL
          simpa [hf1] using (Bool.or_eq_false_iff.mp hfb_false).2
        by_cases hd0 : sqDistDeriv p₀ θ₀ k₀ k q 0 < 0
        · have hres0 : r₀.1 = (solver 0).1 := by simp [r₀, decide_eq_true hd0]
          by_cases hdL : 0 < sqDistDeriv p₀ θ₀ k₀ k q L
          · have hres1 : r₁.1 = (solver L).1 := by simp [r₁, decide_eq_true hdL]
            rcases hcapBoth hd0 hdL (hs0 hd0) (hs1 hdL) with h0m | hLm
            · exact (argminList_le _ _ _ r₀.1 (by simp [r₀])).trans (by rw [hres0, h0m])
            · exact (argminList_le _ _ _ r₁.1 (by simp [r₁])).trans (by rw [hres1, hLm])
          · exact (argminList_le _ _ _ r₀.1 (by simp [r₀])).trans
              (by rw [hres0, hcap0 hd0 (not_lt.mp hdL) (hs0 hd0)])
        · have hdL : 0 < sqDistDeriv p₀ θ₀ k₀ k q L := hact.resolve_left hd0
          have hres1 : r₁.1 = (solver L).1 := by simp [r₁, decide_eq_true hdL]
          exact (argminList_le _ _ _ r₁.1 (by simp [r₁])).trans
            (by rw [hres1, hcapL (not_lt.mp hd0) hdL (hs1 hdL)])

/-- Joint non-vacuity check on a genuine curved clothoid segment (`k = 1`, `k₀ = 0`,
`L = divParam 0 1 1`, `Δθ = π/2`): `D'(0) ≥ 0` and `D'(L) ≤ 0` hold jointly for
`q = (-1, y(L) + 1)`, and `candidateSelection` returns an exact endpoint global minimum without
calling `solver` or the midpoint fallback. -/
theorem inactive_branch_joint_witness :
    let L := divParam 0 1 1
    let q := vec2 (-1) (point 0 0 0 1 L 1 + 1)
    (1 : ℝ) ≠ 0 ∧ 0 < L ∧ (∀ s ∈ Set.Ioo 0 L, curvature 0 1 s ≠ 0) ∧
      |angle 0 0 1 L - 0| ≤ 2 * Real.pi ∧
      0 ≤ sqDistDeriv 0 0 0 1 q 0 ∧ sqDistDeriv 0 0 0 1 q L ≤ 0 ∧
      ∀ solver : ℝ → ℝ × Bool, ∃ sStar ∈ ({0, L} : Set ℝ),
        candidateSelection 0 q 0 0 1 L solver = some sStar ∧
          ∀ s ∈ Set.Icc 0 L, sqDist 0 0 0 1 q sStar ≤ sqDist 0 0 0 1 q s := by
  intro L q
  have hL_pos : 0 < L := by
    dsimp only [L]; rw [divParam_def, divAngle_one]
    exact sAlpha_pos le_rfl one_pos (half_pos Real.pi_pos)
  have hno : ∀ s ∈ Set.Ioo 0 L, curvature 0 1 s ≠ 0 := fun s hs ↦ by
    rw [curvature_def]; linarith [hs.1]
  have hang_eq : angle 0 0 1 L = Real.pi / 2 := by
    dsimp only [L]; rw [divParam_def, divAngle_one]
    exact angle_sAlpha one_pos (by positivity)
  have hang : |angle 0 0 1 L - 0| ≤ 2 * Real.pi := by
    rw [hang_eq, sub_zero, abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos]
  have h0 : 0 ≤ sqDistDeriv 0 0 0 1 q 0 := by
    rw [sqDistDeriv_zero_normalized]; simp [q]
  have hL_deriv : sqDistDeriv 0 0 0 1 q L ≤ 0 := by
    have hq_eta : q = vec2 (-1) (point 0 0 0 1 L 1 + 1) := rfl
    rw [sqDistDeriv_def, hang_eq, unitTan_def, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ← vec2_eta (point 0 0 0 1 L), hq_eta, vec2_sub, inner_vec2]
    linarith
  exact ⟨one_ne_zero, hL_pos, hno, hang, h0, hL_deriv, fun solver ↦
    candidateSelection_inactive_exact 0 q 0 0 1 L solver one_ne_zero hL_pos hno hang h0 hL_deriv⟩

end Papers.arxiv_2609_10179
