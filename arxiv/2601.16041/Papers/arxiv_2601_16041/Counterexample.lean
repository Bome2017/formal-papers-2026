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

public import Papers.arxiv_2601_16041.Defs
public import Papers.arxiv_2601_16041.ExactRiskL
public import Papers.arxiv_2601_16041.ExactRiskS
public import Papers.arxiv_2601_16041.LargeNoise
public import Papers.arxiv_2601_16041.OwensT
public import Papers.arxiv_2601_16041.PolytopeExamples
public import Papers.arxiv_2601_16041.SmallNoise
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.SpecialFunctions.OwensT
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.OwensT

/-!
# Main Counterexample Theorem, Sharp Boundary Analysis at `c = 1`, and Multiple Observations

Completes the formalization of `Theorem \ref{thm:counter-example}` (Section 1.2 & Section 3.1) and
the multiple-observations reduction remark (Section 1.1) from Omar Al-Ghattas,
*Risk reversal for least squares estimators under nested convex constraints* (`arXiv:2601.16041v2`).

## Main declarations

- `Papers.arxiv_2601_16041.largeNoiseGap`: the diverging-noise risk difference limit
  `g(c) = 1 / (4 c²) - (1 + c²) / (2 π c²) * arctan (1 / c)` and its sign trichotomy.
- `Papers.arxiv_2601_16041.counterexample_small_noise_diff`,
  `Papers.arxiv_2601_16041.counterexample_small_noise_lt`: vanishing-noise asymptotic comparison
  (`thm:counter-example` (i), `eq:vanishing-noise-diff`).
- `Papers.arxiv_2601_16041.counterexample_large_noise_diff`,
  `Papers.arxiv_2601_16041.counterexample_large_noise_gt_of_lt_one`,
  `Papers.arxiv_2601_16041.counterexample_large_noise_lt_of_gt_one`,
  `Papers.arxiv_2601_16041.counterexample_at_one_limit_eq`,
  `Papers.arxiv_2601_16041.counterexample_at_one_isLittleO`: diverging-noise comparison
  (`thm:counter-example` (ii), `eq:diverging-noise-diff`).
- `Papers.arxiv_2601_16041.tendsto_mul_lseRisk_sub_at_one`,
  `Papers.arxiv_2601_16041.counterexample_large_noise_lt_at_one`,
  `Papers.arxiv_2601_16041.not_eventually_eq_risk_at_one`: higher-order `O(1 / σ)` refinement at
  `c = 1` showing `R_σ(v₁; Θ_S(1)) < R_σ(v₁; Θ_L(1))` for all sufficiently large `σ`.
- `Papers.arxiv_2601_16041.not_strictAntiOn_auxH`: non-monotonicity of
  `h(c) = (1 + c²) arctan (1 / c)` on `(0, ∞)`.
- `Papers.arxiv_2601_16041.lseRisk_sampleMean_eq`: reduction of `n ≥ 1` i.i.d. observations to a
  single observation with effective noise `σ / √n`.

## Source correspondence

- `risk-reversal-combined.tex` Section 1.1 Remark (Multiple
  observations, lines 950–956): `lseRisk_sampleMean_eq`.
- `risk-reversal-combined.tex` Theorem `\label{thm:counter-example}`
  (lines 1240–1277, proof lines 2478–2532): `counterexample_small_noise_diff`,
  `counterexample_small_noise_lt`, `counterexample_large_noise_diff`,
  `counterexample_large_noise_gt_of_lt_one`, `counterexample_large_noise_lt_of_gt_one`,
  `counterexample_at_one_limit_eq`, `counterexample_at_one_isLittleO`, `counterexample_main`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology RealInnerProductSpace ENNReal

namespace Papers.arxiv_2601_16041

/-! ### 1. Diverging-noise gap function `g(c)` and its sign trichotomy -/

/-- The diverging-noise leading risk difference
`g(c) = 1 / (4 c²) - (1 + c²) / (2 π c²) * arctan (1 / c)`. -/
def largeNoiseGap (c : ℝ) : ℝ :=
  1 / (4 * c ^ 2) - (1 + c ^ 2) / (2 * Real.pi * c ^ 2) * Real.arctan c⁻¹

/-- Definitional unfolding of `largeNoiseGap`. -/
theorem largeNoiseGap_def (c : ℝ) :
    largeNoiseGap c =
      1 / (4 * c ^ 2) - (1 + c ^ 2) / (2 * Real.pi * c ^ 2) * Real.arctan c⁻¹ := by
  rw [largeNoiseGap]

/-- For `c > 0`, `largeNoiseGap c` equals `R_∞(v₁; Θ_S) - R_∞(v₁; Θ_L)`. -/
theorem largeNoiseGap_eq_sub_limitingRisk {c : ℝ} (hc : 0 < c) :
    largeNoiseGap c = limitingRisk v1 (thetaS c) - limitingRisk v1 (thetaL c) := by
  rw [largeNoiseGap_def, limitingRisk_thetaS_v1, limitingRisk_thetaL_v1 hc, alphaC_def]
  have hcne : c ≠ 0 := hc.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hcne, hpi]
  ring

private lemma aux_convex_fun_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan t - t / (1 + t ^ 2))
      (2 * u ^ 2 / (1 + u ^ 2) ^ 2) u := by
  have h1 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2))
      ((1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2) u := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
    exact (hasDerivAt_id u).div hd hden
  convert h1.sub h2 using 1
  field_simp [hden]
  ring

private lemma arctan_gt_div_one_add_sq {u : ℝ} (hu : 0 < u) :
    u / (1 + u ^ 2) < Real.arctan u := by
  let ψ : ℝ → ℝ := fun t ↦ Real.arctan t - t / (1 + t ^ 2)
  have hmono : StrictMonoOn ψ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x _
      exact (aux_convex_fun_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(aux_convex_fun_deriv x).deriv]
      positivity
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hlt := hmono (Set.self_mem_Ici) hu.le hu
  rw [h0] at hlt
  linarith [hlt]

private lemma half_pi_sq_sub_one_add_sq_arctan_sign :
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, (Real.pi / 2) * u ^ 2 - (1 + u ^ 2) * Real.arctan u < 0) ∧
    (∀ u > (1 : ℝ), 0 < (Real.pi / 2) * u ^ 2 - (1 + u ^ 2) * Real.arctan u) := by
  let f : ℝ → ℝ := fun u ↦ (Real.pi / 2) * u ^ 2 - (1 + u ^ 2) * Real.arctan u
  let f' : ℝ → ℝ := fun u ↦ Real.pi * u - 2 * u * Real.arctan u - 1
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (f' u) u := by
    intro u
    have hden : 1 + u ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t ^ 2) (Real.pi * u) u := by
      have := (hasDerivAt_pow 2 u).const_mul (Real.pi / 2)
      convert this using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * Real.arctan t)
        ((2 * u) * Real.arctan u + (1 + u ^ 2) * (1 / (1 + u ^ 2))) u := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
      exact ha.mul (Real.hasDerivAt_arctan u)
    convert h1.sub h2 using 1
    simp only [f']
    field_simp [hden]
    ring
  have hf'_deriv : ∀ u : ℝ,
      HasDerivAt f' (Real.pi - 2 * Real.arctan u - 2 * u / (1 + u ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi u := by
      simpa using (hasDerivAt_id u).const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.arctan t)
        (2 * Real.arctan u + 2 * u * (1 / (1 + u ^ 2))) u := by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact ha.mul (Real.hasDerivAt_arctan u)
    convert (h1.sub h2).sub (hasDerivAt_const u (1 : ℝ)) using 1
    ring
  have hf'_strictMono : StrictMonoOn f' (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro x _
      exact (hf'_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf'_deriv x).deriv]
      have hinv : Real.pi / 2 - Real.arctan x = Real.arctan x⁻¹ := by
        linarith [Real.arctan_inv_of_pos hx]
      have hlt := arctan_gt_div_one_add_sq (inv_pos.mpr hx)
      have heq : x⁻¹ / (1 + x⁻¹ ^ 2) = x / (1 + x ^ 2) := by
        have hxne : x ≠ 0 := hx.ne'
        have h1 : 1 + x ^ 2 ≠ 0 := by positivity
        have h2 : 1 + x⁻¹ ^ 2 ≠ 0 := by positivity
        field_simp [hxne, h1, h2]
        ring
      rw [heq] at hlt
      have h2x : 2 * x / (1 + x ^ 2) = 2 * (x / (1 + x ^ 2)) := by ring
      linarith
  have hf_strictConvex : StrictConvexOn ℝ (Set.Ici 0) f := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) ?_ ?_
    · intro x _
      exact (hf_deriv x).continuousAt.continuousWithinAt
    · intro x hx y hy hxy
      rw [(hf_deriv x).deriv, (hf_deriv y).deriv]
      exact hf'_strictMono (interior_subset hx) (interior_subset hy) hxy
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 0 := by
    simp only [f, one_pow, mul_one, Real.arctan_one]
    ring
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hcomb : (1 - u) • (0 : ℝ) + u • (1 : ℝ) = u := by simp
    have hlt := hf_strictConvex.2 Set.self_mem_Ici (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (0 : ℝ) ≠ 1) (sub_pos.mpr hu.2) hu.1 (by ring)
    rw [hcomb, hf0, hf1] at hlt
    simpa [f] using hlt
  · have hinv0 : (0 : ℝ) < u⁻¹ := inv_pos.mpr (by linarith)
    have hinv1 : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    have hcomb : (1 - u⁻¹) • (0 : ℝ) + u⁻¹ • u = (1 : ℝ) := by
      simp [inv_mul_cancel₀ (by linarith : u ≠ 0)]
    have hu_mem : u ∈ Set.Ici (0 : ℝ) := show (0 : ℝ) ≤ u by linarith
    have hlt := hf_strictConvex.2 Set.self_mem_Ici hu_mem
      (by linarith : (0 : ℝ) ≠ u) (sub_pos.mpr hinv1) hinv0 (by ring)
    rw [hcomb, hf0, hf1] at hlt
    simp only [smul_eq_mul, mul_zero, zero_add] at hlt
    exact (mul_pos_iff_of_pos_left hinv0).mp hlt

/-- For `0 < c < 1`, the diverging-noise gap `g(c)` is strictly positive. -/
theorem largeNoiseGap_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < largeNoiseGap c := by
  rw [largeNoiseGap_def]
  have hu : 1 < c⁻¹ := one_lt_inv₀ hc0 |>.mpr hc1
  have hpos := half_pi_sq_sub_one_add_sq_arctan_sign.2 c⁻¹ hu
  have hcne : c ≠ 0 := hc0.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfactor :
      1 / (4 * c ^ 2) - (1 + c ^ 2) / (2 * Real.pi * c ^ 2) * Real.arctan c⁻¹ =
        ((Real.pi / 2) * c⁻¹ ^ 2 - (1 + c⁻¹ ^ 2) * Real.arctan c⁻¹) / (2 * Real.pi) := by
    field_simp [hcne, hpi.ne']
    ring
  rw [hfactor]
  exact div_pos hpos (by positivity)

/-- At `c = 1`, the diverging-noise gap vanishes: `g(1) = 0`. -/
theorem largeNoiseGap_one : largeNoiseGap 1 = 0 := by
  rw [largeNoiseGap_def]
  simp only [one_pow, mul_one, inv_one, Real.arctan_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- For `c > 1`, the diverging-noise gap `g(c)` is strictly negative. -/
theorem largeNoiseGap_neg {c : ℝ} (hc1 : 1 < c) : largeNoiseGap c < 0 := by
  rw [largeNoiseGap_def]
  have hc0 : 0 < c := by linarith
  have hu : c⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hc0, inv_lt_one_of_one_lt₀ hc1⟩
  have hneg := half_pi_sq_sub_one_add_sq_arctan_sign.1 c⁻¹ hu
  have hcne : c ≠ 0 := hc0.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfactor :
      1 / (4 * c ^ 2) - (1 + c ^ 2) / (2 * Real.pi * c ^ 2) * Real.arctan c⁻¹ =
        ((Real.pi / 2) * c⁻¹ ^ 2 - (1 + c⁻¹ ^ 2) * Real.arctan c⁻¹) / (2 * Real.pi) := by
    field_simp [hcne, hpi.ne']
    ring
  rw [hfactor]
  exact div_neg_of_neg_of_pos hneg (by positivity)

/-- Non-monotonicity of the auxiliary function `h(c) = (1 + c²) * arctan (1 / c)` on `(0, ∞)`:
in fact `h(1 / 2) < π / 2 = h(1) < h(2)`. -/
theorem not_strictAntiOn_auxH :
    ¬ StrictAntiOn (fun c : ℝ ↦ (1 + c ^ 2) * Real.arctan c⁻¹) (Set.Ioi 0) := by
  intro hanti
  have hlt := hanti (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (1 : ℝ) < 2)
  dsimp only at hlt
  have hneg := largeNoiseGap_neg (by norm_num : (1 : ℝ) < 2)
  rw [largeNoiseGap_def] at hneg
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (1 + (1 : ℝ) ^ 2) * Real.arctan (1 : ℝ)⁻¹ = Real.pi / 2 := by
    simp [Real.arctan_one]; ring
  rw [h1] at hlt
  have hgt : Real.pi / 2 < (1 + (2 : ℝ) ^ 2) * Real.arctan (2 : ℝ)⁻¹ := by
    have hmul := mul_lt_mul_of_pos_left hneg (by positivity : (0 : ℝ) < 8 * Real.pi)
    have hlhs : 8 * Real.pi *
        (1 / (4 * (2 : ℝ) ^ 2) - (1 + (2 : ℝ) ^ 2) / (2 * Real.pi * (2 : ℝ) ^ 2) *
          Real.arctan (2 : ℝ)⁻¹) =
        Real.pi / 2 - (1 + (2 : ℝ) ^ 2) * Real.arctan (2 : ℝ)⁻¹ := by
      field_simp [hpi.ne']
      ring
    linarith
  linarith

/-! ### 2. `Theorem thm:counter-example` parts (i) and (ii) -/

/-- `Theorem thm:counter-example` (i), equation `eq:vanishing-noise-diff`: as `σ → 0⁺`,
`R_σ(v₁; Θ_S) - R_σ(v₁; Θ_L) = -(σ² / π) arctan (1 / c) + o(σ²)`. -/
theorem counterexample_small_noise_diff {c : ℝ} (hc : 0 < c) :
    (fun σ : ℝ ↦ (lseRisk σ v1 (thetaS c) - lseRisk σ v1 (thetaL c)) -
      (-(σ ^ 2 / Real.pi) * Real.arctan c⁻¹)) =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 2) := by
  have hS := vanishingNoise_thetaS_risk hc
  have hL := vanishingNoise_thetaL_risk hc
  have hsub := hS.sub hL
  convert hsub using 1
  ext σ
  ring

/-- `Theorem thm:counter-example` (i): there exists `σ₀ > 0` such that
`R_σ(v₁; Θ_S) < R_σ(v₁; Θ_L)` for all `σ ∈ (0, σ₀)`. -/
theorem counterexample_small_noise_lt {c : ℝ} (hc : 0 < c) :
    ∃ σ₀ > (0 : ℝ), ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      lseRisk σ v1 (thetaS c) < lseRisk σ v1 (thetaL c) :=
  eventually_lseRisk_thetaS_lt_thetaL hc

/-- `Theorem thm:counter-example` (ii), equation `eq:diverging-noise-diff`: as `σ → ∞`,
`R_σ(v₁; Θ_S) - R_σ(v₁; Θ_L) → g(c) = 1 / (4 c²) - (1 + c²) / (2 π c²) * arctan (1 / c)`. -/
theorem counterexample_large_noise_diff {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ lseRisk σ v1 (thetaS c) - lseRisk σ v1 (thetaL c))
      atTop (𝓝 (largeNoiseGap c)) := by
  rw [largeNoiseGap_eq_sub_limitingRisk hc]
  exact (tendsto_lseRisk_atTop (nonempty_thetaS c) (isCompact_thetaS c) (convex_thetaS c) v1).sub
    (tendsto_lseRisk_atTop (nonempty_thetaL c) (isCompact_thetaL c) (convex_thetaL c) v1)

/-- Little-o formulation of `eq:diverging-noise-diff`:
`R_σ(v₁; Θ_S) - R_σ(v₁; Θ_L) - g(c) = o(1)` as `σ → ∞`. -/
theorem counterexample_large_noise_diff_isLittleO {c : ℝ} (hc : 0 < c) :
    (fun σ : ℝ ↦ (lseRisk σ v1 (thetaS c) - lseRisk σ v1 (thetaL c)) - largeNoiseGap c)
      =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_one_iff]
  simpa using (counterexample_large_noise_diff hc).sub_const (largeNoiseGap c)

/-- `Theorem thm:counter-example` (ii), `0 < c < 1`: for all sufficiently large `σ`,
`R_σ(v₁; Θ_S) > R_σ(v₁; Θ_L)` (strict risk reversal). -/
theorem counterexample_large_noise_gt_of_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaL c) < lseRisk σ v1 (thetaS c) :=
  eventually_lseRisk_thetaL_lt_thetaS_of_lt_one hc0 hc1

/-- `Theorem thm:counter-example` (ii), `c > 1`: for all sufficiently large `σ`,
`R_σ(v₁; Θ_S) < R_σ(v₁; Θ_L)`. -/
theorem counterexample_large_noise_lt_of_gt_one {c : ℝ} (hc1 : 1 < c) :
    ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaS c) < lseRisk σ v1 (thetaL c) := by
  have hc0 : 0 < c := by linarith
  have hlim := counterexample_large_noise_diff hc0
  have hneg : largeNoiseGap c < 0 := largeNoiseGap_neg hc1
  have hev : ∀ᶠ σ in atTop, lseRisk σ v1 (thetaS c) - lseRisk σ v1 (thetaL c) < 0 :=
    hlim.eventually (Iio_mem_nhds hneg)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨σ₁, hσ₁⟩
  exact ⟨σ₁, fun σ hσ ↦ sub_neg.mp (hσ₁ σ hσ.le)⟩

/-- At `c = 1`, the limiting diverging-noise risks agree:
`R_∞(v₁; Θ_S(1)) = R_∞(v₁; Θ_L(1)) = 1`. -/
theorem counterexample_at_one_limit_eq :
    limitingRisk v1 (thetaS 1) = limitingRisk v1 (thetaL 1) := by
  have h := largeNoiseGap_eq_sub_limitingRisk (by norm_num : (0 : ℝ) < 1)
  rw [largeNoiseGap_one] at h
  linarith

/-- `Theorem thm:counter-example` (ii) at `c = 1`: the leading constant vanishes, so
`R_σ(v₁; Θ_S(1)) - R_σ(v₁; Θ_L(1)) = o(1)` as `σ → ∞`. -/
theorem counterexample_at_one_isLittleO :
    (fun σ : ℝ ↦ lseRisk σ v1 (thetaS 1) - lseRisk σ v1 (thetaL 1)) =o[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa [largeNoiseGap_one] using
    counterexample_large_noise_diff_isLittleO (by norm_num : (0 : ℝ) < 1)

/-! ### 3. Sharp `O(1 / σ)` asymptotic at `c = 1` and refutation of finite-`σ` equality -/

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    ext x
    exact TauCeti.Probability.gaussianPDFReal_zero_one x
  rw [h]
  fun_prop

/-- Auxiliary truncated second-moment function `M(u) = Φ(u) - 1/2 - u φ(u)`. -/
private def truncMom (u : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) u - 1 / 2 - u * gaussianPDFReal 0 1 u

private lemma truncMom_eq_integral (u : ℝ) :
    truncMom u = ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 z := by
  rw [integral_sq_mul_gaussianPDFReal, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  simp [truncMom]

private lemma tendsto_truncMom_div_cube :
    Tendsto (fun u : ℝ ↦ truncMom u / u ^ 3) (𝓝[>] 0) (𝓝 (gaussianPDFReal 0 1 0 / 3)) := by
  have hlo : ∀ᶠ u in 𝓝[>] (0 : ℝ), gaussianPDFReal 0 1 u / 3 ≤ truncMom u / u ^ 3 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mem_Ioi] at hu
    rw [truncMom_eq_integral]
    have hint_lo : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 u) volume 0 u :=
      ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 u
    have hint_hi : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) volume 0 u :=
      ((continuous_pow 2).mul continuous_gaussianPDFReal_zero_one).intervalIntegrable 0 u
    have hle : ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 u ≤
        ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 z := by
      refine intervalIntegral.integral_mono_on hu.le hint_lo hint_hi fun z hz ↦ ?_
      have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 hz.1 hu.le hz.2
      exact mul_le_mul_of_nonneg_left hanti (sq_nonneg z)
    have hval : ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 u =
        u ^ 3 / 3 * gaussianPDFReal 0 1 u := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
    rw [hval] at hle
    have hu3 : 0 < u ^ 3 := pow_pos hu 3
    rw [le_div_iff₀ hu3]
    linarith
  have hhi : ∀ᶠ u in 𝓝[>] (0 : ℝ), truncMom u / u ^ 3 ≤ gaussianPDFReal 0 1 0 / 3 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mem_Ioi] at hu
    rw [truncMom_eq_integral]
    have hint_lo : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 z) volume 0 u :=
      ((continuous_pow 2).mul continuous_gaussianPDFReal_zero_one).intervalIntegrable 0 u
    have hint_hi : IntervalIntegrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 1 0) volume 0 u :=
      ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 u
    have hle : ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 z ≤
        ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 0 := by
      refine intervalIntegral.integral_mono_on hu.le hint_lo hint_hi fun z hz ↦ ?_
      have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
        (le_refl (0 : ℝ)) hz.1 hz.1
      exact mul_le_mul_of_nonneg_left hanti (sq_nonneg z)
    have hval : ∫ z in (0 : ℝ)..u, z ^ 2 * gaussianPDFReal 0 1 0 =
        u ^ 3 / 3 * gaussianPDFReal 0 1 0 := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
    rw [hval] at hle
    have hu3 : 0 < u ^ 3 := pow_pos hu 3
    rw [div_le_iff₀ hu3]
    linarith
  have hlim_lo : Tendsto (fun u : ℝ ↦ gaussianPDFReal 0 1 u / 3) (𝓝[>] 0)
      (𝓝 (gaussianPDFReal 0 1 0 / 3)) :=
    ((continuous_gaussianPDFReal_zero_one.continuousAt.div_const 3).mono_left nhdsWithin_le_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

private lemma tendsto_mul_sq_truncMom_scaled {k : ℝ} (hk : 0 < k) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 3 * truncMom (k * s)) (𝓝[>] 0)
      (𝓝 (k ^ 3 / 3 * gaussianPDFReal 0 1 0)) := by
  have hks : Tendsto (fun s : ℝ ↦ k * s) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul k
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hk hs
  have hcomp := (tendsto_truncMom_div_cube.comp hks).const_mul (k ^ 3)
  have heq : (fun s : ℝ ↦ k ^ 3 * (truncMom (k * s) / (k * s) ^ 3)) =ᶠ[𝓝[>] 0]
      (fun s : ℝ ↦ s⁻¹ ^ 3 * truncMom (k * s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    have hkne : k ≠ 0 := hk.ne'
    field_simp [hsne, hkne]
  have hlim := hcomp.congr' heq
  convert hlim using 2
  ring

private lemma tendsto_div_sub_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) :
    Tendsto (fun s : ℝ ↦ (f s - f 0) / s) (𝓝[>] 0) (𝓝 f') := by
  have h := hf.tendsto_slope_zero_right
  simpa [slope_def_field, div_eq_inv_mul] using h

private lemma tendsto_inv_mul_regionRiskL_thetaL_one :
    Tendsto (fun s : ℝ ↦ s⁻¹ * regionRiskL 1 s⁻¹ (thetaL 1)) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ s > (0 : ℝ),
      0 ≤ s⁻¹ * regionRiskL 1 s⁻¹ (thetaL 1) ∧
      s⁻¹ * regionRiskL 1 s⁻¹ (thetaL 1) ≤ 2 * gaussianPDFReal 0 1 0 ^ 2 * s := by
    intro s hs
    have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
    have hmeas_aff : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) := by
      fun_prop
    have hmeas_pre : MeasurableSet
        ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1) :=
      (isClosed_thetaL 1).measurableSet.preimage hmeas_aff
    have hnonneg : 0 ≤ regionRiskL 1 s⁻¹ (thetaL 1) := by
      rw [regionRiskL_def]
      exact setIntegral_nonneg hmeas_pre fun _ _ ↦ sq_nonneg _
    refine ⟨mul_nonneg hs_inv.le hnonneg, ?_⟩
    -- Bound regionRiskL 1 s⁻¹ (thetaL 1) ≤ 2 * (stdGaussian {σ • z ∈ Θ_L}).toReal
    -- and {σ • z ∈ Θ_L} ⊆ fin2OfProd '' ([0, s] × [0, s]), which has measure ≤ (φ(0) * s)²
    have hle_two : ∀ z ∈ (fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1,
        ‖Optimization.metricProj (thetaL 1) (v1 + s⁻¹ • z) - v1‖ ^ 2 ≤ 2 := by
      intro z hz
      rw [mem_preimage] at hz
      rw [convexProj_thetaL_of_mem_thetaL 1 hz, v1_def, sub_zero, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      rw [v1_def, zero_add, mem_thetaL_iff (by norm_num : (0 : ℝ) < 1)] at hz
      rcases hz with ⟨h0, h1, h1le, hle⟩
      simp only [zero_add, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hint_pre : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          ‖Optimization.metricProj (thetaL 1) (v1 + s⁻¹ • z) - v1‖ ^ 2)
        ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
      refine Integrable.mono' (integrable_const (2 : ℝ)) ?_ ?_
      · have hproj := Optimization.continuous_metricProj (thetaL 1)
        exact (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      · filter_upwards [ae_restrict_mem hmeas_pre] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle_two z hz
    have hrisk_le : regionRiskL 1 s⁻¹ (thetaL 1) ≤
        2 * (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1) := by
      rw [regionRiskL_def]
      calc ∫ z in (fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1,
            ‖Optimization.metricProj (thetaL 1) (v1 + s⁻¹ • z) - v1‖ ^ 2
            ∂(stdGaussian (EuclideanSpace ℝ (Fin 2)))
          ≤ ∫ _z in (fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1, (2 : ℝ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
            setIntegral_mono_on hint_pre (integrableOn_const (by simp)) hmeas_pre hle_two
        _ = 2 * (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
              ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    -- Bound the Gaussian measure of the preimage by the square [0, s] × [0, s]
    have hsub_sq : fin2OfProd ⁻¹' ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1)
        ⊆ Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s := by
      rintro ⟨z1, z2⟩ hz
      simp only [mem_preimage, v1_def, zero_add, mem_thetaL_iff (by norm_num : (0 : ℝ) < 1),
        PiLp.smul_apply, smul_eq_mul, fin2OfProd_apply_zero, fin2OfProd_apply_one, one_mul] at hz
      rcases hz with ⟨h0, h1, h1le, hle⟩
      have hz1_0 : 0 ≤ z1 := nonneg_of_mul_nonneg_right h0 hs_inv
      have hz2_0 : 0 ≤ z2 := nonneg_of_mul_nonneg_right h1 hs_inv
      have hz2_s : z2 ≤ s := by
        have := mul_le_mul_of_nonneg_left h1le hs.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_one] at this
      have hz1_s : z1 ≤ s := by
        have h0le : s⁻¹ * z1 ≤ 1 := by linarith
        have := mul_le_mul_of_nonneg_left h0le hs.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_one] at this
      exact ⟨⟨hz1_0, hz1_s⟩, ⟨hz2_0, hz2_s⟩⟩
    have hmeas_le : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1) ≤
        (gaussianPDFReal 0 1 0 * s) ^ 2 := by
      have h1d : (gaussianReal 0 1).real (Set.Icc (0 : ℝ) s) ≤ gaussianPDFReal 0 1 0 * s := by
        rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hs.le
          Ioo_subset_Icc_self Subset.rfl]
        simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
        have hdiff : cdf (gaussianReal 0 1) s - cdf (gaussianReal 0 1) 0 =
            ∫ t in (0 : ℝ)..s, gaussianPDFReal 0 1 t := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
            (continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 s)]
        rw [hdiff]
        calc ∫ t in (0 : ℝ)..s, gaussianPDFReal 0 1 t
            ≤ ∫ _t in (0 : ℝ)..s, gaussianPDFReal 0 1 0 := by
              refine intervalIntegral.integral_mono_on hs.le
                (continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 s)
                (continuous_const.intervalIntegrable 0 s) fun t ht ↦ ?_
              exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 (le_refl 0) ht.1 ht.1
          _ = gaussianPDFReal 0 1 0 * s := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      have hmap : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1) =
          ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
            (fin2OfProd ⁻¹' ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1)) := by
        rw [← map_fin2OfProd_gaussianReal, Measure.real,
          Measure.map_apply continuous_fin2OfProd.measurable hmeas_pre, Measure.real]
      rw [hmap]
      have hmono : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          (fin2OfProd ⁻¹' ((fun z : EuclideanSpace ℝ (Fin 2) ↦ v1 + s⁻¹ • z) ⁻¹' thetaL 1)) ≤
          ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
            (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) :=
        measureReal_mono hsub_sq
      have hprod : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) =
          ((gaussianReal 0 1).real (Set.Icc (0 : ℝ) s)) ^ 2 := by
        rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, sq]
        rfl
      rw [hprod] at hmono
      exact hmono.trans (pow_le_pow_left₀ measureReal_nonneg h1d 2)
    have hle_risk : regionRiskL 1 s⁻¹ (thetaL 1) ≤ 2 * (gaussianPDFReal 0 1 0 * s) ^ 2 :=
      hrisk_le.trans (mul_le_mul_of_nonneg_left hmeas_le (by norm_num))
    have hstep := mul_le_mul_of_nonneg_left hle_risk hs_inv.le
    calc s⁻¹ * regionRiskL 1 s⁻¹ (thetaL 1)
        ≤ s⁻¹ * (2 * (gaussianPDFReal 0 1 0 * s) ^ 2) := hstep
      _ = 2 * gaussianPDFReal 0 1 0 ^ 2 * s := by field_simp [hs.ne']
  have hlo : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ s⁻¹ * regionRiskL 1 s⁻¹ (thetaL 1) := by
    filter_upwards [self_mem_nhdsWithin] with s hs using (hbound s hs).1
  have hhi : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s⁻¹ * regionRiskL 1 s⁻¹ (thetaL 1) ≤ 2 * gaussianPDFReal 0 1 0 ^ 2 * s := by
    filter_upwards [self_mem_nhdsWithin] with s hs using (hbound s hs).2
  have hlim_hi : Tendsto (fun s : ℝ ↦ 2 * gaussianPDFReal 0 1 0 ^ 2 * s) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul (2 * gaussianPDFReal 0 1 0 ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- Sharp `O(1 / σ)` asymptotic of the risk difference at the critical parameter `c = 1`:
`σ * (R_σ(v₁; Θ_S(1)) - R_σ(v₁; Θ_L(1))) → (2 - 2 √2) / (3 √(2 π))` as `σ → ∞`. -/
theorem tendsto_mul_lseRisk_sub_at_one :
    Tendsto (fun σ : ℝ ↦ σ * (lseRisk σ v1 (thetaS 1) - lseRisk σ v1 (thetaL 1)))
      atTop (𝓝 ((2 - 2 * Real.sqrt 2) / (3 * Real.sqrt (2 * Real.pi)))) := by
  set φ0 : ℝ := gaussianPDFReal 0 1 0
  have hφ0 : φ0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp [φ0]
  have hα1 : alphaC 1 = 2 := by rw [alphaC_def]; norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  -- Work in the variable s = σ⁻¹ → 0⁺
  suffices h : Tendsto (fun s : ℝ ↦ s⁻¹ * (lseRisk s⁻¹ v1 (thetaS 1) - lseRisk s⁻¹ v1 (thetaL 1)))
      (𝓝[>] 0) (𝓝 ((2 - 2 * Real.sqrt 2) / 3 * φ0)) by
    have hcomp : Tendsto (fun σ : ℝ ↦ (σ⁻¹)⁻¹ * (lseRisk (σ⁻¹)⁻¹ v1 (thetaS 1) -
        lseRisk (σ⁻¹)⁻¹ v1 (thetaL 1)))
        atTop (𝓝 ((2 - 2 * Real.sqrt 2) / 3 * φ0)) :=
      h.comp tendsto_inv_atTop_nhdsGT_zero
    have heq : (fun σ : ℝ ↦ (σ⁻¹)⁻¹ * (lseRisk (σ⁻¹)⁻¹ v1 (thetaS 1) -
        lseRisk (σ⁻¹)⁻¹ v1 (thetaL 1))) =
        (fun σ : ℝ ↦ σ * (lseRisk σ v1 (thetaS 1) - lseRisk σ v1 (thetaL 1))) := by
      ext σ; simp
    rw [heq] at hcomp
    convert hcomp using 2
    rw [hφ0]
    ring
  -- Part A: (lseRisk s⁻¹ v1 (thetaS 1) - 1) / s → -(4 √2 / 3) * φ0
  have hS_lim : Tendsto (fun s : ℝ ↦ s⁻¹ * (lseRisk s⁻¹ v1 (thetaS 1) - 1))
      (𝓝[>] 0) (𝓝 (-(4 * Real.sqrt 2 / 3) * φ0)) := by
    have h1 := tendsto_mul_sq_truncMom_scaled hsqrt2_pos
    have h2 : Tendsto (fun s : ℝ ↦ (2 * cdf (gaussianReal 0 1) (-(Real.sqrt 2 * s)) - 1) / s)
        (𝓝[>] 0) (𝓝 (-2 * Real.sqrt 2 * φ0)) := by
      have hd : HasDerivAt (fun s : ℝ ↦ 2 * cdf (gaussianReal 0 1) (-(Real.sqrt 2 * s)))
          (2 * (φ0 * (-Real.sqrt 2))) 0 := by
        have hinner : HasDerivAt (fun s : ℝ ↦ -(Real.sqrt 2 * s)) (-Real.sqrt 2) 0 := by
          have := ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.sqrt 2)).neg
          exact (this.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv (by ring)
        have hcdf : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (-(Real.sqrt 2 * s)))
            (φ0 * (-Real.sqrt 2)) 0 :=
          HasDerivAt.comp_of_eq (0 : ℝ)
            (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0)
            hinner (by ring)
        exact hcdf.const_mul (2 : ℝ)
      have h0 : 2 * cdf (gaussianReal 0 1) (-(Real.sqrt 2 * 0)) = 1 := by
        simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      have hl := tendsto_div_sub_of_hasDerivAt hd
      rw [h0] at hl
      convert hl using 2
      ring
    have hsum := h1.add h2
    have hcongr : Tendsto (fun s : ℝ ↦ s⁻¹ * (lseRisk s⁻¹ v1 (thetaS 1) - 1))
        (𝓝[>] 0) (𝓝 (Real.sqrt 2 ^ 3 / 3 * gaussianPDFReal 0 1 0 + -2 * Real.sqrt 2 * φ0)) := by
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs
      rw [lseRisk_thetaS_exact hs_inv, hα1]
      simp only [truncMom, div_inv_eq_mul]
      field_simp [hs.ne']
      ring
    convert hcongr using 2
    rw [hsqrt2_cube]
    ring
  -- Part B: (lseRisk s⁻¹ v1 (thetaL 1) - 1) / s → -(2 + 2 √2) / 3 * φ0
  -- Decompose via the 7 regions from lseRisk_thetaL_eq_sum_regionRiskL
  have hL_lim : Tendsto (fun s : ℝ ↦ s⁻¹ * (lseRisk s⁻¹ v1 (thetaL 1) - 1))
      (𝓝[>] 0) (𝓝 ((-(2 + 2 * Real.sqrt 2) / 3) * φ0)) := by
    -- Piece 0: thetaL 1 → 0
    have h0 := tendsto_inv_mul_regionRiskL_thetaL_one
    -- Piece 5 (A13): (1/2) * s⁻³ * M(s) → (1/6) * φ0
    have hA13 : Tendsto (fun s : ℝ ↦ s⁻¹ * regionRiskL 1 s⁻¹ regionA13)
        (𝓝[>] 0) (𝓝 (1 / 6 * φ0)) := by
      have hbase := (tendsto_mul_sq_truncMom_scaled one_pos).const_mul (1 / 2 : ℝ)
      have hcongr : Tendsto (fun s : ℝ ↦ s⁻¹ * regionRiskL 1 s⁻¹ regionA13)
          (𝓝[>] 0) (𝓝 (1 / 2 * (1 ^ 3 / 3 * gaussianPDFReal 0 1 0))) := by
        refine hbase.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [regionRiskL_regionA13 one_pos (inv_pos.mpr hs)]
        simp only [truncMom, inv_inv, one_mul]
        field_simp [hs.ne']
        ring
      convert hcongr using 2
      ring
    -- Piece 4 (A12): (1/2) * s⁻³ * M(√2 s) → (√2 / 3) * φ0
    have hA12 : Tendsto (fun s : ℝ ↦ s⁻¹ * regionRiskL 1 s⁻¹ (regionA12 1))
        (𝓝[>] 0) (𝓝 (Real.sqrt 2 / 3 * φ0)) := by
      have hbase := (tendsto_mul_sq_truncMom_scaled hsqrt2_pos).const_mul (1 / 2 : ℝ)
      have hcongr : Tendsto (fun s : ℝ ↦ s⁻¹ * regionRiskL 1 s⁻¹ (regionA12 1))
          (𝓝[>] 0) (𝓝 (1 / 2 * (Real.sqrt 2 ^ 3 / 3 * gaussianPDFReal 0 1 0))) := by
        refine hbase.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [regionRiskL_regionA12 one_pos (inv_pos.mpr hs), hα1]
        simp only [truncMom, div_inv_eq_mul]
        field_simp [hs.ne']
        ring
      convert hcongr using 2
      rw [hsqrt2_cube]
      ring
    -- Piece 3 (A3): s⁻¹ * (regionRiskL A3 - 1/4) → -(1/2) * φ0
    have hA3 : Tendsto (fun s : ℝ ↦ s⁻¹ * (regionRiskL 1 s⁻¹ regionA3 - 1 / 4))
        (𝓝[>] 0) (𝓝 (-(1 / 2) * φ0)) := by
      have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * cdf (gaussianReal 0 1) (-s))
          ((1 / 2) * (φ0 * (-1))) 0 := by
        have hc : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (-s)) (φ0 * (-1)) 0 :=
          HasDerivAt.comp_of_eq (0 : ℝ)
            (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0)
            (hasDerivAt_neg (0 : ℝ)) (by simp)
        exact hc.const_mul (1 / 2 : ℝ)
      have hv0 : (1 / 2 : ℝ) * cdf (gaussianReal 0 1) (-(0 : ℝ)) = 1 / 4 := by
        simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
      have hl := tendsto_div_sub_of_hasDerivAt hd
      rw [hv0] at hl
      have hcongr : Tendsto (fun s : ℝ ↦ s⁻¹ * (regionRiskL 1 s⁻¹ regionA3 - 1 / 4))
          (𝓝[>] 0) (𝓝 ((1 / 2) * (φ0 * (-1)))) := by
        refine hl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [regionRiskL_regionA3 one_pos (inv_pos.mpr hs), inv_inv]
        ring
      convert hcongr using 2
      ring
    -- Piece 6 (A23): s⁻¹ * regionRiskL A23 → (1/2 + 1/6) * φ0 = (2/3) * φ0
    have hA23 : Tendsto (fun s : ℝ ↦ s⁻¹ * regionRiskL 1 s⁻¹ (regionA23 1))
        (𝓝[>] 0) (𝓝 ((1 / 2 + 1 / 6) * φ0)) := by
      have hcdf_neg : Tendsto (fun s : ℝ ↦ cdf (gaussianReal 0 1) (-s)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
        have hc : ContinuousAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (-s)) 0 :=
          (HasDerivAt.comp_of_eq (0 : ℝ)
            (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0)
            (hasDerivAt_neg (0 : ℝ)) (by simp)).continuousAt
        have hval : cdf (gaussianReal 0 1) (-(0 : ℝ)) = 1 / 2 := by
          simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hcdf_slope : Tendsto (fun s : ℝ ↦ (cdf (gaussianReal 0 1) s - 1 / 2) / s)
          (𝓝[>] 0) (𝓝 φ0) := by
        have hd := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0
        have hl := tendsto_div_sub_of_hasDerivAt hd
        simpa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, φ0] using hl
      have hmom := tendsto_mul_sq_truncMom_scaled one_pos
      have hprod := hcdf_neg.mul (hcdf_slope.add hmom)
      have hcongr : Tendsto (fun s : ℝ ↦ s⁻¹ * regionRiskL 1 s⁻¹ (regionA23 1))
          (𝓝[>] 0) (𝓝 (1 / 2 * (φ0 + 1 ^ 3 / 3 * gaussianPDFReal 0 1 0))) := by
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [regionRiskL_regionA23 one_pos (inv_pos.mpr hs)]
        simp only [truncMom, one_mul, inv_inv, div_one]
        field_simp [hs.ne']
        ring
      convert hcongr using 2
      ring
    -- Piece 2 (A2): s⁻¹ * (regionRiskL A2 - 3/4) → -(1 + √2) * φ0
    have hA2 : Tendsto (fun s : ℝ ↦ s⁻¹ * (regionRiskL 1 s⁻¹ (regionA2 1) - 3 / 4))
        (𝓝[>] 0) (𝓝 (-(1 + Real.sqrt 2) * φ0)) := by
      let gA2 : ℝ → ℝ := fun s ↦
        2 * (cdf (gaussianReal 0 1) (-s) * cdf (gaussianReal 0 1) (-(Real.sqrt 2 * s)) +
          Real.owensT s (Real.sqrt 2) +
          Real.owensT (Real.sqrt 2 * s) (Real.sqrt 2)⁻¹ -
          Real.owensT s 1)
      have hgA2_0 : gA2 0 = 3 / 4 := by
        simp only [gA2, neg_zero, mul_zero,
          TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
          Real.owensT_zero_left, Real.arctan_one]
        have hsum_atan : Real.arctan (Real.sqrt 2) + Real.arctan (1 / Real.sqrt 2) =
            Real.pi / 2 := by
          rw [one_div, Real.arctan_inv_of_pos hsqrt2_pos]
          ring
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        linarith
      have hgA2_deriv : HasDerivAt gA2 (-(1 + Real.sqrt 2) * φ0) 0 := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (-s)) (-φ0) 0 := by
          have hc := HasDerivAt.comp_of_eq (0 : ℝ)
            (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0)
            (hasDerivAt_neg (0 : ℝ)) (by simp)
          exact hc.congr_deriv (by simp [φ0])
        have hd2 : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (-(Real.sqrt 2 * s)))
            (-Real.sqrt 2 * φ0) 0 := by
          have hi : HasDerivAt (fun s : ℝ ↦ -(Real.sqrt 2 * s)) (-Real.sqrt 2) 0 := by
            have := ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.sqrt 2)).neg
            exact (this.congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv (by ring)
          have hc := HasDerivAt.comp_of_eq (0 : ℝ)
            (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0) hi (by ring)
          exact hc.congr_deriv (by change φ0 * -Real.sqrt 2 = -Real.sqrt 2 * φ0; ring)
        have hd_prod := hd1.mul hd2
        have hd_T1 : HasDerivAt (fun s : ℝ ↦ Real.owensT s (Real.sqrt 2)) 0 0 := by
          simpa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] using
            Real.hasDerivAt_owensT_left 0 (Real.sqrt 2)
        have hd_T2 :
            HasDerivAt (fun s : ℝ ↦ Real.owensT (Real.sqrt 2 * s) (Real.sqrt 2)⁻¹) 0 0 := by
          have hi : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * s) (Real.sqrt 2) 0 :=
            ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.sqrt 2)).congr_deriv (mul_one _)
          have hc := HasDerivAt.comp_of_eq (0 : ℝ)
            (Real.hasDerivAt_owensT_left 0 (Real.sqrt 2)⁻¹) hi (by ring)
          exact hc.congr_deriv (by simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero])
        have hd_T3 : HasDerivAt (fun s : ℝ ↦ Real.owensT s 1) 0 0 := by
          simpa [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] using
            Real.hasDerivAt_owensT_left 0 1
        have htot := (((hd_prod.add hd_T1).add hd_T2).sub hd_T3).const_mul (2 : ℝ)
        convert htot using 1
        simp only [neg_zero, mul_zero,
          TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        ring
      have hl := tendsto_div_sub_of_hasDerivAt hgA2_deriv
      rw [hgA2_0] at hl
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [regionRiskL_regionA2 one_pos (inv_pos.mpr hs), hα1]
      simp only [gA2, one_mul, inv_inv, div_inv_eq_mul, one_pow]
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h11]
      ring
    -- Combine all 7 pieces:
    have hcomb := ((((h0.add hA13).add hA12).add hA3).add hA23).add hA2
    have hcongr : Tendsto (fun s : ℝ ↦ s⁻¹ * (lseRisk s⁻¹ v1 (thetaL 1) - 1)) (𝓝[>] 0)
        (𝓝 (0 + 1 / 6 * φ0 + Real.sqrt 2 / 3 * φ0 + -(1 / 2) * φ0 +
          (1 / 2 + 1 / 6) * φ0 + -(1 + Real.sqrt 2) * φ0)) := by
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [lseRisk_thetaL_eq_sum_regionRiskL one_pos (inv_pos.mpr hs), Fin.sum_univ_seven,
        regionPieceL_zero, regionPieceL_one, regionPieceL_two, regionPieceL_three,
        regionPieceL_four, regionPieceL_five, regionPieceL_six, regionRiskL_regionA1 one_pos]
      ring
    convert hcongr using 2
    ring
  -- Subtract Part B from Part A
  have hdiff := hS_lim.sub hL_lim
  have hcongr : Tendsto (fun s : ℝ ↦ s⁻¹ * (lseRisk s⁻¹ v1 (thetaS 1) - lseRisk s⁻¹ v1 (thetaL 1)))
      (𝓝[>] 0) (𝓝 (-(4 * Real.sqrt 2 / 3) * φ0 - -(2 + 2 * Real.sqrt 2) / 3 * φ0)) := by
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    ring
  convert hcongr using 2
  ring

/-- Higher-order refinement of `Theorem thm:counter-example` (ii) at `c = 1`: for all sufficiently
large `σ`, `R_σ(v₁; Θ_S(1)) < R_σ(v₁; Θ_L(1))` strictly. -/
theorem counterexample_large_noise_lt_at_one :
    ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaS 1) < lseRisk σ v1 (thetaL 1) := by
  have hlim := tendsto_mul_lseRisk_sub_at_one
  have hneg : (2 - 2 * Real.sqrt 2) / (3 * Real.sqrt (2 * Real.pi)) < 0 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hnum : 2 - 2 * Real.sqrt 2 < 0 := by linarith
    have hden : 0 < 3 * Real.sqrt (2 * Real.pi) := by positivity
    exact div_neg_of_neg_of_pos hnum hden
  have hev : ∀ᶠ σ in atTop, σ * (lseRisk σ v1 (thetaS 1) - lseRisk σ v1 (thetaL 1)) < 0 :=
    hlim.eventually (Iio_mem_nhds hneg)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M, hM⟩
  refine ⟨max M 0, fun σ hσ ↦ ?_⟩
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_right M 0) hσ
  have hσ_ge : M ≤ σ := (le_max_left M 0).trans hσ.le
  have hmul := hM σ hσ_ge
  have hsub : lseRisk σ v1 (thetaS 1) - lseRisk σ v1 (thetaL 1) < 0 :=
    ((mul_neg_iff.mp hmul).resolve_right fun h ↦ not_lt.mpr hσ_pos.le h.1).2
  linarith

/-- Strict separation at `c = 1`: there is no `σ₁` above which
`R_σ(v₁; Θ_S(1)) = R_σ(v₁; Θ_L(1))` identically. -/
theorem not_eventually_eq_risk_at_one :
    ¬ ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaS 1) = lseRisk σ v1 (thetaL 1) := by
  rintro ⟨σ₁, hEq⟩
  rcases counterexample_large_noise_lt_at_one with ⟨σ₂, hLt⟩
  let σ : ℝ := max σ₁ σ₂ + 1
  have h1 : σ > σ₁ := by linarith [le_max_left σ₁ σ₂]
  have h2 : σ > σ₂ := by linarith [le_max_right σ₁ σ₂]
  exact ne_of_lt (hLt σ h2) (hEq σ h1)

/-- Combined statement of `Theorem thm:counter-example` (vanishing-noise comparison,
diverging-noise asymptotic expansion, and sharp large-noise ordering across `0 < c < 1`,
`c = 1`, and `c > 1`). -/
theorem counterexample_main {c : ℝ} (hc : 0 < c) :
    ((fun σ : ℝ ↦ (lseRisk σ v1 (thetaS c) - lseRisk σ v1 (thetaL c)) -
        (-(σ ^ 2 / Real.pi) * Real.arctan c⁻¹)) =o[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 2)) ∧
    (∃ σ₀ > (0 : ℝ), ∀ σ ∈ Set.Ioo (0 : ℝ) σ₀,
      lseRisk σ v1 (thetaS c) < lseRisk σ v1 (thetaL c)) ∧
    Tendsto (fun σ : ℝ ↦ lseRisk σ v1 (thetaS c) - lseRisk σ v1 (thetaL c))
      atTop (𝓝 (largeNoiseGap c)) ∧
    (c < 1 → ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaL c) < lseRisk σ v1 (thetaS c)) ∧
    (c = 1 → limitingRisk v1 (thetaS c) = limitingRisk v1 (thetaL c) ∧
      ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaS c) < lseRisk σ v1 (thetaL c)) ∧
    (1 < c → ∃ σ₁ : ℝ, ∀ σ > σ₁, lseRisk σ v1 (thetaS c) < lseRisk σ v1 (thetaL c)) := by
  refine ⟨counterexample_small_noise_diff hc, counterexample_small_noise_lt hc,
    counterexample_large_noise_diff hc, fun hc1 ↦ counterexample_large_noise_gt_of_lt_one hc hc1,
    ?_, fun hc1 ↦ counterexample_large_noise_lt_of_gt_one hc1⟩
  rintro rfl
  exact ⟨counterexample_at_one_limit_eq, counterexample_large_noise_lt_at_one⟩

/-! ### 4. Multiple observations reduction (Section 1.1 Remark) -/

/-- Multiple-observations reduction (`risk-reversal-combined.tex:950–956`): if `n ≥ 1` independent
observations `Y_i = θ + σ Z_i` (`Z_i ~ N(0, I_d)` i.i.d.) are averaged to form the sample mean `Ȳ`,
then the squared-error risk of projecting `Ȳ` onto `Θ` equals the single-observation risk with
effective noise level `σ / √n`. -/
theorem lseRisk_sampleMean_eq {d n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun Z P)
    (hlaw : ∀ i : Fin n, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    ∫ ω, ‖Optimization.metricProj Θ
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (θ + σ • Z i ω)) - θ‖ ^ 2 ∂P =
      lseRisk (σ / Real.sqrt n) θ Θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  -- Step 1: Identify the law of `W := (√n)⁻¹ • ∑ i, Z i` as `stdGaussian` via `charFun`
  let W : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, Z i ω
  have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i : Fin n, Z i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hlaw i).aemeasurable
  have hmeas_W : AEMeasurable W P := hmeas_sum.const_smul (Real.sqrt n)⁻¹
  have hlaw_W : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
    refine ⟨hmeas_W, Measure.ext_of_charFun ?_⟩
    ext t
    rw [charFun_map_smul_comp hmeas_sum (Real.sqrt n)⁻¹ t]
    have hsum_cf := congrFun
      (hind.charFun_map_sum_eq_prod fun i ↦ (hlaw i).aemeasurable) ((Real.sqrt n)⁻¹ • t)
    have hfun_eq : (fun ω ↦ ∑ i : Fin n, Z i ω) = ∑ i : Fin n, Z i := by
      ext ω; simp [Finset.sum_apply]
    rw [hfun_eq, hsum_cf, Finset.prod_apply]
    simp_rw [(hlaw _).map_eq, ProbabilityTheory.charFun_stdGaussian]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), ← Complex.ofReal_pow,
      mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    push_cast
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    field_simp [hnc]
  -- Step 2: Express the sample mean as `θ + (σ / √n) • W`
  have hmean : ∀ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, (θ + σ • Z i ω) =
      θ + (σ / Real.sqrt n) • W ω := by
    intro ω
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul,
      ← Finset.smul_sum, smul_smul]
    simp only [W, smul_smul]
    congr 2
    calc (n : ℝ)⁻¹ * σ = (Real.sqrt n * Real.sqrt n)⁻¹ * σ := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = σ / Real.sqrt n * (Real.sqrt n)⁻¹ := by
          field_simp [hsqrt_pos.ne']
  simp_rw [hmean]
  exact lseRisk_eq_integral_of_hasLaw hlaw_W (σ / Real.sqrt n) θ Θ

end Papers.arxiv_2601_16041
