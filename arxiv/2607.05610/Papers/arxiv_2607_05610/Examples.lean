/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.AppendixExamples
public import Papers.arxiv_2607_05610.Stationary
public import Papers.arxiv_2607_05610.ThreeDimGrowth
public import Papers.arxiv_2607_05610.MainResults
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Concrete Benchmark Parameters and Joint Non-Vacuity Witnesses

Re-exports the Appendix A admissible initial-profile constructions from `AppendixExamples` and
provides concrete parameter witnesses verifying joint satisfiability across the stationary,
subcritical dichotomy, and exponential-invasion regimes.

## Main declarations

* `Papers.arxiv_2607_05610.figureOneParams_dichotomy_nonvacuous`: joint satisfiability of the
  subcritical dichotomy hypotheses on `(figureOneParams, K := {1/4}, s₀ := 1, u₀)`.
* `Papers.arxiv_2607_05610.figureOneParams`,
  `Papers.arxiv_2607_05610.figureOneParams_hasSurvivalRegime`,
  `Papers.arxiv_2607_05610.figureOneParams_stationary_solutions_nonvacuous`,
  `Papers.arxiv_2607_05610.figureOneParams_invasion_nonvacuous`: concrete model parameters
  jointly instantiating stationary radial and three-dimensional classical solutions as well as all
  invasion and exponential-expansion hypotheses.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Theorem `\label{main2}` (Theorem 1.5)
  and Figure `\label{PLOTSANDU}` (Figure 1 illustrative parameter set).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff ENNReal

namespace Papers.arxiv_2607_05610

/-! ### Concrete benchmark parameters and joint non-vacuity witnesses -/

/-- Concrete positive biological parameter set
`(\mu, \varepsilon, \Gamma, u_B, \lambda, \widetilde u, \underline u, \overline u) =
(1, 1/10, 1, 1, 2, 3/4, 1, 2)`. -/
def figureOneParams : AngiogenesisParams where
  μ := 1; ε := 1 / 10; Γ := 1; uB := 1; lam := 2; uTilde := 3 / 4; uUnder := 1; uOver := 2
  μ_pos := by norm_num
  ε_pos := by norm_num
  Γ_pos := by norm_num
  uB_pos := by norm_num
  lam_pos := by norm_num
  uTilde_pos := by norm_num
  uUnder_pos := by norm_num
  uOver_pos := by norm_num

/-- The concrete parameter set `figureOneParams` satisfies the strict survival ordering
`\Gamma u_B / \lambda = 1 / 2 < 3 / 4 = \widetilde u < 1 = \underline u < 2 = \overline u`. -/
theorem figureOneParams_hasSurvivalRegime : figureOneParams.HasSurvivalRegime := by
  rw [AngiogenesisParams.hasSurvivalRegime_iff, AngiogenesisParams.equilDensity_def]
  unfold figureOneParams
  norm_num

/-- Joint non-vacuity witness for stationary radial and three-dimensional classical solutions on
`figureOneParams` with `\kappa = 1` and `R_0 = stationaryRadius figureOneParams > 1 / 10`. -/
theorem figureOneParams_stationary_solutions_nonvacuous :
    let P := figureOneParams
    let R₀ := stationaryRadius P
    P.HasSurvivalRegime ∧
      P.ε < R₀ ∧
      P.HasInitialBounds R₀ (stationaryDensity P R₀) ∧
      IsClassicalRadialSolution P 1 (stationaryDensity P R₀)
        (fun r _ ↦ stationaryDensity P R₀ r) (fun _ ↦ R₀) ∧
      IsClassical3DSolution P 1 (stationaryDensity P R₀)
        (fun x _ ↦ stationaryDensity P R₀ ‖x‖) (fun _ ↦ R₀) := by
  have hsurv := figureOneParams_hasSurvivalRegime
  have hR₀ := eps_lt_stationaryRadius hsurv
  exact ⟨hsurv, hR₀, hasInitialBounds_stationaryDensity hsurv hR₀,
    isClassicalRadialSolution_stationary hsurv zero_lt_one,
    isClassical3DSolution_stationary hsurv zero_lt_one⟩

/-- Joint non-vacuity witness on
`(figureOneParams, s₀ := 1, dippedInitialDensity figureOneParams 1)` simultaneously verifying all
hypotheses and threshold conclusions of the `\kappa`-independent invasion barrier and exponential
tumor expansion theorems for both radial and three-dimensional classical solutions. -/
theorem figureOneParams_invasion_nonvacuous :
    let P := figureOneParams
    let s₀ : ℝ := 1
    let u₀ := dippedInitialDensity P s₀
    P.HasSurvivalRegime ∧
      P.ε < s₀ ∧
      ContDiff ℝ ∞ u₀ ∧
      P.HasInitialBounds s₀ u₀ ∧
      (∃ r ∈ Ioo P.ε (P.ε + dippedLayerWidth P s₀), u₀ r < P.uUnder) ∧
      (∀ r ∈ Icc P.ε s₀, P.equilDensity < u₀ r) ∧
      (0 < ∫ r in P.ε..s₀, (2 * u₀ r - P.uOver - P.uTilde) * r ^ 2) ∧
      (∀ r ∈ Icc P.ε s₀,
        u₀ r ≤
          P.uUnder +
            ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s₀ - P.ε)))) *
              (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) ∧
      (∃ κStar > 0, ∀ {κ : ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
        s 0 = s₀ → κStar ≤ κ → IsClassicalRadialSolution P κ u₀ u s →
          Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ ∧ Tendsto s atTop atTop) ∧
      (∃ κStar > 0, ∀ {κ : ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ},
        s 0 = s₀ → κStar ≤ κ → IsClassical3DSolution P κ u₀ U s →
          Filter.limsup (fun t ↦ (s t : EReal)) atTop = ⊤ ∧ Tendsto s atTop atTop) := by
  have hsurv := figureOneParams_hasSurvivalRegime
  have hs₀ : figureOneParams.ε < (1 : ℝ) := by unfold figureOneParams; norm_num
  obtain ⟨hcd, _, hdip, _, _, _, hbounds, hgt, hmom, hexp⟩ := example_A_2_smooth_witness hsurv hs₀
  exact ⟨hsurv, hs₀, hcd, hbounds, hdip, hgt, hmom, hexp,
    theorem_1_5_dippedInitialDensity hsurv hs₀,
    theorem_1_5_3D hsurv hs₀ (fun r hr ↦ hgt r (Ioo_subset_Icc_self hr)) hmom hexp⟩

/-- Joint non-vacuity witness on
`(figureOneParams, K := {1 / 4}, s₀ := 1, linearInitialDensity figureOneParams 1)`
simultaneously verifying all hypotheses of the subcritical growth-or-contraction dichotomy. -/
theorem figureOneParams_dichotomy_nonvacuous :
    let P := figureOneParams
    let s₀ : ℝ := 1
    let K : Set ℝ := {(1 / 4 : ℝ)}
    let C_K := compactSurvivalBound P K s₀
    let u₀ := linearInitialDensity P s₀
    P.HasSurvivalRegime ∧
      0 < C_K ∧ C_K ≤ s₀ - P.ε ∧
      IsCompact K ∧ K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))) ∧ (1 / 4 : ℝ) ∈ K ∧
      ContDiff ℝ ∞ u₀ ∧ u₀ P.ε = P.uUnder ∧ u₀ s₀ = P.uOver ∧
      (∀ r ∈ Icc P.ε s₀, u₀ r ≤ P.uOver) ∧
      (∀ r ∈ Icc P.ε (s₀ - C_K), P.uUnder ≤ u₀ r) ∧
      eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
        (volume.restrict (Icc (s₀ - C_K) s₀)) <
          ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)) ∧
      (∀ {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}, s 0 = s₀ →
        IsClassicalRadialSolution P (1 / 4) u₀ u s →
          Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
            (∃ C > 0, (∀ t > 0, s t ≤ C) ∧ BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C)) ∧
      (∀ {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}, s 0 = s₀ →
        IsClassical3DSolution P (1 / 4) u₀ U s →
          Xor ((⨅ t ∈ Ioi (0 : ℝ), ((deriv s t : ℝ) : EReal)) = ⊥)
            (∃ C > 0, (∀ t > 0, s t ≤ C) ∧
              BddAbove (s '' Ioi 0) ∧ sSup (s '' Ioi 0) ≤ C)) := by
  set P := figureOneParams
  set s₀ : ℝ := 1
  set K : Set ℝ := {(1 / 4 : ℝ)}
  set C_K := compactSurvivalBound P K s₀
  set u₀ := linearInitialDensity P s₀
  have hsurv := figureOneParams_hasSurvivalRegime
  have hs₀ : P.ε < s₀ := by dsimp only [P, s₀, figureOneParams]; norm_num
  have hK_compact : IsCompact K := isCompact_singleton
  have hK_sub : K ⊆ Ioo 0 (P.lam / (P.μ * (P.uOver - P.uTilde))) := by
    intro κ hκ
    rw [mem_singleton_iff] at hκ; subst hκ
    dsimp only [P, figureOneParams]; norm_num
  have hK_pos : K ⊆ Ioi 0 := fun κ hκ ↦ (hK_sub hκ).1
  have hCK_pos : 0 < C_K := compactSurvivalBound_pos hsurv hs₀ hK_compact hK_pos
  have hCK_half : C_K ≤ (s₀ - P.ε) / 2 := compactSurvivalBound_le_half_sub hsurv K hs₀
  have hCK_le : C_K ≤ s₀ - P.ε := hCK_half.trans (by linarith)
  obtain ⟨hcd, hbc, hbounds, _, _, _⟩ := example_A_1 hsurv hs₀
  have hinner : ∀ r ∈ Icc P.ε (s₀ - C_K), P.uUnder ≤ u₀ r := fun r hr ↦ by
    dsimp only [u₀]; rw [linearInitialDensity_apply]
    have hgap : 0 < s₀ - P.ε := sub_pos.mpr hs₀
    exact le_add_of_nonneg_right (mul_nonneg
      (div_nonneg hsurv.uOver_sub_uUnder_pos.le hgap.le) (sub_nonneg.mpr hr.1))
  have hslope : 0 < (P.uOver - P.uUnder) / (s₀ - P.ε) :=
    div_pos hsurv.uOver_sub_uUnder_pos (sub_pos.mpr hs₀)
  have hd_u₀ : ∀ r : ℝ, HasDerivAt u₀ ((P.uOver - P.uUnder) / (s₀ - P.ε)) r := fun r ↦ by
    have hfun : u₀ = fun x ↦ P.uUnder + ((P.uOver - P.uUnder) / (s₀ - P.ε)) * (x - P.ε) := by
      funext x; exact linearInitialDensity_apply P s₀ x
    rw [hfun]
    refine ((((hasDerivAt_id' r).sub_const P.ε).const_mul _).const_add _).congr_deriv ?_
    ring
  have heLp_le : eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) ≤
      ENNReal.ofReal ((P.uOver - P.uUnder) / (s₀ - P.ε)) := by
    have hcont : ContinuousOn (derivWithin u₀ (Icc (s₀ - C_K) s₀)) (Icc (s₀ - C_K) s₀) :=
      continuousOn_const.congr fun r hr ↦
        (hd_u₀ r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (sub_lt_self s₀ hCK_pos) r hr)
    rw [eLpNorm_exponent_top (hcont.aestronglyMeasurable measurableSet_Icc)]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs,
      (hd_u₀ r).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (sub_lt_self s₀ hCK_pos) r hr),
      abs_of_pos hslope]
  have hrhs_gt : (P.uOver - P.uUnder) / (s₀ - P.ε) <
      (P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K) := by
    have hP : (P.uOver - P.uUnder) / (s₀ - P.ε) = 10 / 9 ∧
        (P.lam * P.uOver - P.Γ * P.uB) / P.lam = 3 / 2 ∧
        (s₀ - P.ε) / 2 = 9 / 20 := by
      dsimp only [P, s₀, figureOneParams]; norm_num
    rw [hP.1, show (P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K) =
        ((P.lam * P.uOver - P.Γ * P.uB) / P.lam) / C_K by ring,
      hP.2.1, lt_div_iff₀ hCK_pos]
    nlinarith [hCK_half, hP.2.2]
  have hrhs_pos : 0 < (P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K) :=
    hslope.trans hrhs_gt
  have heLp_lt : eLpNorm (derivWithin u₀ (Icc (s₀ - C_K) s₀)) ∞
      (volume.restrict (Icc (s₀ - C_K) s₀)) <
      ENNReal.ofReal ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * C_K)) :=
    heLp_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr hrhs_gt)
  refine ⟨hsurv, hCK_pos, hCK_le, hK_compact, hK_sub, mem_singleton _, hcd, hbc.1, hbc.2,
    fun r hr ↦ (hbounds r hr).2, hinner, heLp_lt, ?_, ?_⟩
  · intro u s hs_z hsol
    have hupper_s0 : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤ P.uOver := by
      rw [hs_z]; exact fun r hr ↦ (hbounds r hr).2
    have hinner_s0 : ∀ r ∈ Icc P.ε (s 0 - compactSurvivalBound P K (s 0)), P.uUnder ≤ u₀ r := by
      rw [hs_z]; exact hinner
    have heLp_s0 : eLpNorm
        (derivWithin u₀ (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) ∞
        (volume.restrict (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) <
        ENNReal.ofReal
          ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * compactSurvivalBound P K (s 0))) := by
      rw [hs_z]; exact heLp_lt
    exact theorem_1_3 hsurv hupper_s0 hK_compact hK_sub (mem_singleton _) hinner_s0 heLp_s0 hsol
  · intro U s hs_z hsol
    have hupper_s0 : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤ P.uOver := by
      rw [hs_z]; exact fun r hr ↦ (hbounds r hr).2
    have hinner_s0 : ∀ r ∈ Icc P.ε (s 0 - compactSurvivalBound P K (s 0)), P.uUnder ≤ u₀ r := by
      rw [hs_z]; exact hinner
    have heLp_s0 : eLpNorm
        (derivWithin u₀ (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) ∞
        (volume.restrict (Icc (s 0 - compactSurvivalBound P K (s 0)) (s 0))) <
        ENNReal.ofReal
          ((P.lam * P.uOver - P.Γ * P.uB) / (P.lam * compactSurvivalBound P K (s 0))) := by
      rw [hs_z]; exact heLp_lt
    exact theorem_1_3_3D hsurv hupper_s0 hK_compact hK_sub (mem_singleton _)
      hinner_s0 heLp_s0 hsol

end Papers.arxiv_2607_05610
