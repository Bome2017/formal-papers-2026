module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chu, Hongwei Liu, Yakui Huang,
   "Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
   Inequalities", arXiv:2610.14839 (v1), https://arxiv.org/abs/2610.14839. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14839.AEGVRRateSetup

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Expected Convergence Rates for AEG-VR (Theorem 4.3 and Distance-Rate Corollaries)

Formalization of Theorem 4.3 and its accompanying distance-rate remark from
Chu–Liu–Huang, *"Parameter-Free Adaptive Extragradient Methods for Generalized-Smooth Variational
Inequalities"* (`arXiv:2610.14839v1`; see `AEGVRRateSetup.lean` for `aegvrRho`, `aegvrLyapunovInf`,
`aegvrAp`, and the one-step tail conditional descent estimates):

1. **Expected linear convergence (`0 < p ≤ 2`)**: under uniform tail bounds on the stability
   index and stepsize lower bound (plus uniform prediction-distance bound `B > 0` when `p < 2`),
   explicit expected linear decay `𝔼[inf_{u^* ∈ U^*} Φ_k(u^*)] ≤ c * ρ^k` (`th43_i_linear` and
   `th43_i_linear_eq_two`).
2. **Expected sublinear convergence (`p > 2`)**: explicit expected polynomial decay
   `𝔼[inf_{u^* ∈ U^*} Φ_k(u^*)] ≤ c_p / (k + 1) ^ (2 / (p - 2))` via conditional Jensen's
   inequality and Polyak's power-law recurrence (`th43_ii_sublinear`).
3. **Expected squared-distance corollaries**: pathwise and expected domination of
   `β * dist^2(t^k, U^*)` and `((1 - β) / P₁) * dist^2(s^k, U^*)` by `inf_{u^* ∈ U^*} Φ_k(u^*)`
   (`rem_th43_pathwise_dist_le`, `rem_th43_expected_dist_le`).

## Main declarations

- `Papers.arxiv_2610_14839.th43_i_linear`, `Papers.arxiv_2610_14839.th43_i_linear_eq_two`.
- `Papers.arxiv_2610_14839.th43_ii_sublinear`.
- `Papers.arxiv_2610_14839.rem_th43_pathwise_dist_le`,
  `Papers.arxiv_2610_14839.rem_th43_expected_dist_le`.

## Source correspondence

Anchored to `AEG-20261004-article.tex` (`arXiv:2610.14839v1`),
Section 4.2:
- Theorem 4.3(i) (`\label{th43}`, `\eqref{eq:vr-linear-rate}`): `th43_i_linear`,
  `th43_i_linear_eq_two`.
- Theorem 4.3(ii) (`\label{th43}`, `\eqref{eq:vr-sublinear-rate}`): `th43_ii_sublinear`.
- Remark after Theorem 4.3: `rem_th43_pathwise_dist_le`, `rem_th43_expected_dist_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_14839

section Theorem43

variable {m N : ℕ}

private lemma aegvrLyapunovInf_le_linear_rhs {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hFc : ∀ i, ContinuousOn (F_comp i) U)
    (hsol : (viSolSet U (finiteSumOperator F_comp)).Nonempty)
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ)
    {β P₁ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 < P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    let t := aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
    let s := aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
    let tH := aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ
    let U_star := viSolSet U (finiteSumOperator F_comp)
    aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ k ω ≤
      2 * β * ‖t k ω - tH k ω‖ ^ 2 +
        (2 * (1 - β) / P₁) * ‖s k ω - tH k ω‖ ^ 2 +
        2 * (β + (1 - β) / P₁) * Metric.infDist (tH k ω) U_star ^ 2 := by
  intro t s tH U_star
  obtain ⟨u_star, hu_star, hnear⟩ :=
    exists_nearest_viSol hU (continuousOn_finiteSumOperator hFc) hsol (tH k ω)
  have hnear' : ‖tH k ω - u_star‖ = Metric.infDist (tH k ω) U_star := hnear
  have hinf_le := aegvrLyapunovInf_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀
    hβ0 hβ1 hP₁0.le w ξ ζ hu_star k ω
  have ht_sq : ‖t k ω - u_star‖ ^ 2 ≤
      2 * ‖t k ω - tH k ω‖ ^ 2 + 2 * Metric.infDist (tH k ω) U_star ^ 2 := by
    have htri : ‖t k ω - u_star‖ ≤ ‖t k ω - tH k ω‖ + ‖tH k ω - u_star‖ := by
      have hs : t k ω - u_star = (t k ω - tH k ω) + (tH k ω - u_star) := by abel
      rw [hs]
      exact norm_add_le _ _
    have h1 : ‖t k ω - u_star‖ ^ 2 ≤ (‖t k ω - tH k ω‖ + ‖tH k ω - u_star‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖t k ω - tH k ω‖ + ‖tH k ω - u_star‖) ^ 2 ≤
        2 * ‖t k ω - tH k ω‖ ^ 2 + 2 * ‖tH k ω - u_star‖ ^ 2 := by
      nlinarith [sq_nonneg (‖t k ω - tH k ω‖ - ‖tH k ω - u_star‖)]
    rw [hnear'] at h1 h2
    exact h1.trans h2
  have hs_sq : ‖s k ω - u_star‖ ^ 2 ≤
      2 * ‖s k ω - tH k ω‖ ^ 2 + 2 * Metric.infDist (tH k ω) U_star ^ 2 := by
    have htri : ‖s k ω - u_star‖ ≤ ‖s k ω - tH k ω‖ + ‖tH k ω - u_star‖ := by
      have hs : s k ω - u_star = (s k ω - tH k ω) + (tH k ω - u_star) := by abel
      rw [hs]
      exact norm_add_le _ _
    have h1 : ‖s k ω - u_star‖ ^ 2 ≤ (‖s k ω - tH k ω‖ + ‖tH k ω - u_star‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖s k ω - tH k ω‖ + ‖tH k ω - u_star‖) ^ 2 ≤
        2 * ‖s k ω - tH k ω‖ ^ 2 + 2 * ‖tH k ω - u_star‖ ^ 2 := by
      nlinarith [sq_nonneg (‖s k ω - tH k ω‖ - ‖tH k ω - u_star‖)]
    rw [hnear'] at h1 h2
    exact h1.trans h2
  have h1mβ : 0 ≤ (1 - β) / P₁ := div_nonneg (sub_nonneg.mpr hβ1) hP₁0.le
  have hphi_le : aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω ≤
      2 * β * ‖t k ω - tH k ω‖ ^ 2 +
        (2 * (1 - β) / P₁) * ‖s k ω - tH k ω‖ ^ 2 +
        2 * (β + (1 - β) / P₁) * Metric.infDist (tH k ω) U_star ^ 2 := by
    change β * ‖t k ω - u_star‖ ^ 2 + ((1 - β) / P₁) * ‖s k ω - u_star‖ ^ 2 ≤ _
    calc β * ‖t k ω - u_star‖ ^ 2 + ((1 - β) / P₁) * ‖s k ω - u_star‖ ^ 2
        ≤ β * (2 * ‖t k ω - tH k ω‖ ^ 2 + 2 * Metric.infDist (tH k ω) U_star ^ 2) +
            ((1 - β) / P₁) *
              (2 * ‖s k ω - tH k ω‖ ^ 2 + 2 * Metric.infDist (tH k ω) U_star ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left ht_sq hβ0) (mul_le_mul_of_nonneg_left hs_sq h1mβ)
      _ = 2 * β * ‖t k ω - tH k ω‖ ^ 2 +
            (2 * (1 - β) / P₁) * ‖s k ω - tH k ω‖ ^ 2 +
            2 * (β + (1 - β) / P₁) * Metric.infDist (tH k ω) U_star ^ 2 := by ring
  exact hinf_le.trans hphi_le

/-- **Expected linear convergence rate of AEG-VR**: when `0 < p ≤ 2` and uniform tail bounds on
`aegvrStabilityIndex` and `aegvrLambdaUnder` (plus a uniform prediction-distance bound `B > 0`
when `p < 2`) hold almost surely, `ρ = aegvrRho μ lam_min B p β P₁ ∈ (0, 1)` and there exists
`c > 0` such that `𝔼[inf_{u^* ∈ U^*} Φ_k(u^*)] ≤ c * ρ^k` for all `k ≥ 0`. -/
theorem th43_i_linear {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hμ : 0 < μ)
    (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    (k_r : ℕ) {lam_min : ℝ} (hlam_min : 0 < lam_min)
    (hK_le : ∀ᵐ ω ∂P, aegvrStabilityIndex U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β w ξ ζ ω ≤ k_r)
    (hlam_ge : ∀ᵐ ω ∂P, lam_min ≤ aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex
      F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω)
    (B : ℝ) (hB_pos : 0 < B)
    (hB : p < 2 → ∀ᵐ ω ∂P, ∀ k,
      Metric.infDist
        (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ≤ B) :
    aegvrRho μ lam_min B p β P₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ c > 0, ∀ k : ℕ,
        (∫ ω, aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
            F_comp t₀ lam₀ β P₁ w ξ ζ k ω ∂P) ≤
          c * aegvrRho μ lam_min B p β P₁ ^ k := by
  have hFc : ∀ i, ContinuousOn (F_comp i) U := fun i ↦ (hF i).1
  have hw0 : 0 ≤ w := (w_pos_of_cond hlam₀ hβ0 hβ1 hw_cond).le
  have hβ_le1 : β ≤ 1 := by linarith
  have h1m2β : 0 < 1 - 2 * β := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  set ρ : ℝ := aegvrRho μ lam_min B p β P₁
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    aegvrRho_mem_Ioo hμ hlam_min hB_pos hβ0 hβ1 hP₁0
  have hρ_pos : 0 < ρ := hρ_mem.1
  have hρ_lt : ρ < 1 := hρ_mem.2
  refine ⟨hρ_mem, ?_⟩
  let φ : ℕ → Ω → ℝ :=
    aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ
  let V : ℕ → ℝ := fun k ↦ ∫ ω, φ k ω ∂P
  have hφ_int : ∀ k, Integrable (φ k) P := fun k ↦
    aegvrLyapunovInf_integrable U hU.nonempty hU.isClosed hU.convex F_comp hFc hsol.sol_nonempty
      ht₀ lam₀ hβ0.le hβ_le1 hP₁0.le w ξ ζ hξ hζ k
  have h1mρ : 1 - ρ = min (1 / 2 : ℝ)
      (min ((1 - 2 * β) * P₁ / (4 * (1 - β)))
        (μ * lam_min / ((β + (1 - β) / P₁) * B ^ (2 - p)))) := by
    dsimp only [ρ]
    rw [aegvrRho_def]
    ring
  have hc1 : (1 - ρ) * (2 * β) ≤ β := by
    have hle : 1 - ρ ≤ 1 / 2 := h1mρ ▸ min_le_left _ _
    nlinarith
  have hc2 : (1 - ρ) * (2 * (1 - β) / P₁) ≤ (1 - 2 * β) / 2 := by
    have hle : 1 - ρ ≤ (1 - 2 * β) * P₁ / (4 * (1 - β)) :=
      h1mρ ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 ≤ 2 * (1 - β) / P₁ := by positivity
    calc (1 - ρ) * (2 * (1 - β) / P₁)
        ≤ ((1 - 2 * β) * P₁ / (4 * (1 - β))) * (2 * (1 - β) / P₁) :=
          mul_le_mul_of_nonneg_right hle hpos
      _ = (1 - 2 * β) / 2 := by
          field_simp [h1mβ.ne', hP₁0.ne']
          ring
  have hBpow_pos : 0 < B ^ (2 - p) := Real.rpow_pos_of_pos hB_pos (2 - p)
  have hcoeff_pos : 0 < β + (1 - β) / P₁ := by positivity
  have hc3 : (1 - ρ) * (2 * (β + (1 - β) / P₁) * B ^ (2 - p)) ≤ 2 * μ * lam_min := by
    have hle : 1 - ρ ≤ μ * lam_min / ((β + (1 - β) / P₁) * B ^ (2 - p)) :=
      h1mρ ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hden_pos : 0 < (β + (1 - β) / P₁) * B ^ (2 - p) := mul_pos hcoeff_pos hBpow_pos
    have hmul : (1 - ρ) * ((β + (1 - β) / P₁) * B ^ (2 - p)) ≤ μ * lam_min :=
      (le_div_iff₀ hden_pos).mp hle
    linarith
  have hV_step : ∀ k ≥ k_r, V (k + 1) ≤ ρ * V k := by
    intro k hk
    obtain ⟨hlam_ae, hstab_ae⟩ := aegvr_tail_uniform_events_at hU hL₀ hL₁ hα0 hα1 hF hp0 hμ
      hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
      hK_le hlam_ge hk
    have hcond := aegvr_one_step_tail_lyapunovInf_cond hU hFc hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0
      ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern hlam_min hlam_ae hstab_ae
    have hdist_pow_ae : ∀ᵐ ω ∂P,
        Metric.infDist
            (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
            (viSolSet U (finiteSumOperator F_comp)) ^ 2 ≤
          B ^ (2 - p) * Metric.infDist
            (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
            (viSolSet U (finiteSumOperator F_comp)) ^ p := by
      rcases eq_or_lt_of_le hp2 with rfl | hp_lt
      · refine ae_of_all P fun ω ↦ ?_
        simp
      · filter_upwards [hB hp_lt] with ω hBω
        set dt := Metric.infDist
          (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
          (viSolSet U (finiteSumOperator F_comp))
        rcases eq_or_lt_of_le (Metric.infDist_nonneg (x :=
            aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
            (s := viSolSet U (finiteSumOperator F_comp))) with hdt0 | hdt_pos
        · have hdt0' : dt = 0 := hdt0.symm
          rw [hdt0', zero_pow two_ne_zero, Real.zero_rpow hp0.ne', mul_zero]
        · have hrpow : dt ^ (2 - p) ≤ B ^ (2 - p) :=
            Real.rpow_le_rpow hdt_pos.le (hBω k) (sub_nonneg.mpr hp2)
          calc dt ^ 2 = dt ^ (2 : ℝ) := (Real.rpow_two dt).symm
            _ = dt ^ ((2 - p) + p) := by congr 1; ring
            _ = dt ^ (2 - p) * dt ^ p := Real.rpow_add hdt_pos (2 - p) p
            _ ≤ B ^ (2 - p) * dt ^ p :=
                mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hdt_pos.le p)
    have hcond_contr : P[φ (k + 1) | aegvrFiltration ξ ζ hξ hζ k] ≤ᵐ[P] fun ω ↦ ρ * φ k ω := by
      filter_upwards [hcond, hdist_pow_ae] with ω hdesc hdp
      have hlin := aegvrLyapunovInf_le_linear_rhs U hU hFc hsol.sol_nonempty t₀ lam₀ hβ0.le
        hβ_le1 hP₁0 w ξ ζ k ω
      set dt := Metric.infDist
        (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp))
      set dsh := ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖
      set dth := ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖
      have h1mρ_le : (1 - ρ) * φ k ω ≤
          β * dth ^ 2 + ((1 - 2 * β) / 2) * dsh ^ 2 + 2 * μ * lam_min * dt ^ p := by
        have hlin' : φ k ω ≤ 2 * β * dth ^ 2 + (2 * (1 - β) / P₁) * dsh ^ 2 +
            2 * (β + (1 - β) / P₁) * B ^ (2 - p) * dt ^ p := by
          have hmul := mul_le_mul_of_nonneg_left hdp (by positivity : 0 ≤ 2 * (β + (1 - β) / P₁))
          linarith
        calc (1 - ρ) * φ k ω
            ≤ (1 - ρ) * (2 * β * dth ^ 2 + (2 * (1 - β) / P₁) * dsh ^ 2 +
                2 * (β + (1 - β) / P₁) * B ^ (2 - p) * dt ^ p) :=
              mul_le_mul_of_nonneg_left hlin' (sub_nonneg.mpr hρ_lt.le)
          _ = ((1 - ρ) * (2 * β)) * dth ^ 2 +
                ((1 - ρ) * (2 * (1 - β) / P₁)) * dsh ^ 2 +
                ((1 - ρ) * (2 * (β + (1 - β) / P₁) * B ^ (2 - p))) * dt ^ p := by ring
          _ ≤ β * dth ^ 2 + ((1 - 2 * β) / 2) * dsh ^ 2 + (2 * μ * lam_min) * dt ^ p :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
                (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)))
                (mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg Metric.infDist_nonneg p))
          _ = β * dth ^ 2 + ((1 - 2 * β) / 2) * dsh ^ 2 + 2 * μ * lam_min * dt ^ p := by ring
      change P[φ (k + 1) | aegvrFiltration ξ ζ hξ hζ k] ω ≤
        φ k ω - 2 * μ * lam_min * dt ^ p - ((1 - 2 * β) / 2) * dsh ^ 2 - β * dth ^ 2 at hdesc
      linarith
    calc V (k + 1)
        = ∫ ω, P[φ (k + 1) | aegvrFiltration ξ ζ hξ hζ k] ω ∂P :=
          (integral_condExp ((aegvrFiltration ξ ζ hξ hζ).le k)).symm
      _ ≤ ∫ ω, ρ * φ k ω ∂P :=
          integral_mono_ae integrable_condExp ((hφ_int k).const_mul ρ) hcond_contr
      _ = ρ * V k := integral_const_mul ρ (φ k)
  have hV_tail : ∀ n : ℕ, V (k_r + n) ≤ ρ ^ n * V k_r := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : k_r ≤ k_r + n := Nat.le_add_right k_r n
      calc V (k_r + (n + 1))
          = V ((k_r + n) + 1) := by ring_nf
        _ ≤ ρ * V (k_r + n) := hV_step (k_r + n) hk
        _ ≤ ρ * (ρ ^ n * V k_r) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (n + 1) * V k_r := by rw [pow_succ']; ring
  set S_fin : Finset ℕ := Finset.range (k_r + 1)
  have hS_ne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k_r)⟩
  set c : ℝ := max 1 (S_fin.sup' hS_ne (fun j ↦ V j / ρ ^ j))
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, hc_pos, fun k ↦ ?_⟩
  rcases le_or_gt k k_r with hk_le | hk_gt
  · have hk_mem : k ∈ S_fin := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hdiv_le : V k / ρ ^ k ≤ c :=
      (Finset.le_sup' (fun j ↦ V j / ρ ^ j) hk_mem).trans (le_max_right _ _)
    exact (div_le_iff₀ (pow_pos hρ_pos k)).mp hdiv_le
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk_gt.le
    have hk_mem : k_r ∈ S_fin := Finset.mem_range.mpr (Nat.lt_succ_self k_r)
    have hdiv_le : V k_r / ρ ^ k_r ≤ c :=
      (Finset.le_sup' (fun j ↦ V j / ρ ^ j) hk_mem).trans (le_max_right _ _)
    have hVk_le : V k_r ≤ c * ρ ^ k_r := (div_le_iff₀ (pow_pos hρ_pos k_r)).mp hdiv_le
    calc V (k_r + n)
        ≤ ρ ^ n * V k_r := hV_tail n
      _ ≤ ρ ^ n * (c * ρ ^ k_r) := mul_le_mul_of_nonneg_left hVk_le (pow_nonneg hρ_pos.le n)
      _ = c * (ρ ^ k_r * ρ ^ n) := by ring
      _ = c * ρ ^ (k_r + n) := by rw [← pow_add]

/-- **Expected linear convergence rate of AEG-VR at `p = 2`**: when `p = 2`, expected linear
convergence holds with contraction factor `aegvrRho μ lam_min 1 2 β P₁ ∈ (0, 1)` without any
uniform prediction-distance bound `B`. -/
theorem th43_i_linear_eq_two {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {μ : ℝ} (hμ : 0 < μ)
    (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) 2 μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    (k_r : ℕ) {lam_min : ℝ} (hlam_min : 0 < lam_min)
    (hK_le : ∀ᵐ ω ∂P, aegvrStabilityIndex U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β w ξ ζ ω ≤ k_r)
    (hlam_ge : ∀ᵐ ω ∂P, lam_min ≤ aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex
      F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω) :
    aegvrRho μ lam_min 1 2 β P₁ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ c > 0, ∀ k : ℕ,
        (∫ ω, aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
            F_comp t₀ lam₀ β P₁ w ξ ζ k ω ∂P) ≤
          c * aegvrRho μ lam_min 1 2 β P₁ ^ k :=
  th43_i_linear hU hL₀ hL₁ hα0 hα1 hF zero_lt_two le_rfl hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1
    hw_cond ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern k_r hlam_min hK_le hlam_ge 1 zero_lt_one
    (fun h ↦ (lt_irrefl (2 : ℝ) h).elim)

/-- **Expected sublinear convergence rate of AEG-VR**: when `p > 2` and uniform tail bounds on
`aegvrStabilityIndex` and `aegvrLambdaUnder` hold almost surely, there exists `c_p > 0` such that
`𝔼[inf_{u^* ∈ U^*} Φ_k(u^*)] ≤ c_p / (k + 1) ^ (2 / (p - 2))` for all `k ≥ 0`. -/
theorem th43_ii_sublinear {m N : ℕ} [NeZero N] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsVIDomain U)
    {F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {L₀ L₁ : Fin N → ℝ} {α : ℝ} (hL₀ : ∀ i, 0 ≤ L₀ i) (hL₁ : ∀ i, 0 ≤ L₁ i)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hF : IsFiniteSumAlphaSmooth U F_comp L₀ L₁ α)
    {p μ : ℝ} (hp : 2 < p) (hμ : 0 < μ)
    (hsol : IsQuasiSharpVI U (finiteSumOperator F_comp) p μ)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U)
    {lam₀ β P₁ w : ℝ} (hlam₀ : 0 < lam₀) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hP₁0 : 0 < P₁) (hP₁1 : P₁ < 1)
    (hw_cond : ((1 + β) / (1 - β - β ^ 2)) * Real.sqrt (aegvrLambdaBar lam₀) < w)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j))
    (hξ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ξ k) inferInstance) (aegvrFiltration ξ ζ hξ hζ k) P)
    (hξ_unif : ∀ k (i : Fin N), P {ω | ξ k ω = i} = (N : ℝ≥0∞)⁻¹)
    (hζ_indep : ∀ k,
      Indep (MeasurableSpace.comap (ζ k) inferInstance) (aegvrSigmaG ξ ζ hξ hζ k) P)
    (hζ_bern : ∀ k, P {ω | ζ k ω = true} = ENNReal.ofReal P₁)
    (k_r : ℕ) (hk_r : 1 ≤ k_r) {lam_min : ℝ} (hlam_min : 0 < lam_min)
    (hK_le : ∀ᵐ ω ∂P, aegvrStabilityIndex U hU.nonempty hU.isClosed hU.convex
      F_comp t₀ lam₀ β w ξ ζ ω ≤ k_r)
    (hlam_ge : ∀ᵐ ω ∂P, lam_min ≤ aegvrLambdaUnder U hU.nonempty hU.isClosed hU.convex
      F_comp L₀ L₁ α t₀ lam₀ β w ξ ζ ω) :
    ∃ c_p > 0, ∀ k : ℕ,
      (∫ ω, aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex
          F_comp t₀ lam₀ β P₁ w ξ ζ k ω ∂P) ≤
        c_p / ((k : ℝ) + 1) ^ (2 / (p - 2)) := by
  have hFc : ∀ i, ContinuousOn (F_comp i) U := fun i ↦ (hF i).1
  have hw0 : 0 ≤ w := (w_pos_of_cond hlam₀ hβ0 hβ1 hw_cond).le
  have hp0 : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp
  have hβ_le1 : β ≤ 1 := by linarith
  have h1m2β : 0 < 1 - 2 * β := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  let φ : ℕ → Ω → ℝ :=
    aegvrLyapunovInf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ
  let V : ℕ → ℝ := fun k ↦ ∫ ω, φ k ω ∂P
  have hφ_int : ∀ k, Integrable (φ k) P := fun k ↦
    aegvrLyapunovInf_integrable U hU.nonempty hU.isClosed hU.convex F_comp hFc hsol.sol_nonempty
      ht₀ lam₀ hβ0.le hβ_le1 hP₁0.le w ξ ζ hξ hζ k
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦
    (aegvrLyapunovInf_measurable U hU.nonempty hU.isClosed hU.convex F_comp hFc hsol.sol_nonempty
      ht₀ lam₀ hβ0.le hβ_le1 hP₁0.le w ξ ζ hξ hζ k).mono ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl
  have hV_nonneg : ∀ k, 0 ≤ V k := fun k ↦ integral_nonneg fun ω ↦
    aegvrLyapunovInf_nonneg U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ hβ0.le hβ_le1
      hP₁0.le w ξ ζ k ω
  set R₀ : ℝ := Real.sqrt (aegvrR0Sq lam₀ β P₁ w)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (aegvrR0Sq_pos hlam₀ hβ0 hβ1 hP₁0 hw0)
  have hcoeff_pos : 0 < β + (1 - β) / P₁ := by positivity
  set a_p : ℝ := aegvrAp μ lam_min lam₀ β P₁ w p
  have hap_pos : 0 < a_p := aegvrAp_pos hμ hlam_min hlam₀ hβ0 hβ1 hP₁0 hw0 p
  have h2_cancel : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1) = 1 := by
    rw [← Real.rpow_add two_pos]
    have hexp : (1 - p) + (p - 1) = (0 : ℝ) := by ring
    rw [hexp, Real.rpow_zero]
  have hR_cancel : R₀ ^ (2 - p) * R₀ ^ (p - 2) = 1 := by
    rw [← Real.rpow_add hR₀_pos]
    have hexp : (2 - p) + (p - 2) = (0 : ℝ) := by ring
    rw [hexp, Real.rpow_zero]
  have ha1 : a_p * ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * β) ≤ β := by
    have hle : a_p ≤ (2 : ℝ) ^ (1 - p) * R₀ ^ (2 - p) * 1 :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    calc a_p * ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * β)
        ≤ ((2 : ℝ) ^ (1 - p) * R₀ ^ (2 - p) * 1) *
            ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * β) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ((2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1)) * (R₀ ^ (2 - p) * R₀ ^ (p - 2)) * β := by ring
      _ = β := by rw [h2_cancel, hR_cancel, one_mul, one_mul]
  have ha2 : a_p * ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * ((1 - β) / P₁)) ≤ (1 - 2 * β) / 2 := by
    have hle : a_p ≤ (2 : ℝ) ^ (1 - p) * R₀ ^ (2 - p) * ((1 - 2 * β) * P₁ / (2 * (1 - β))) :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    calc a_p * ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * ((1 - β) / P₁))
        ≤ ((2 : ℝ) ^ (1 - p) * R₀ ^ (2 - p) * ((1 - 2 * β) * P₁ / (2 * (1 - β)))) *
            ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * ((1 - β) / P₁)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ((2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p - 1)) * (R₀ ^ (2 - p) * R₀ ^ (p - 2)) *
            (((1 - 2 * β) * P₁ / (2 * (1 - β))) * ((1 - β) / P₁)) := by ring
      _ = (1 - 2 * β) / 2 := by
          rw [h2_cancel, hR_cancel, one_mul, one_mul]
          field_simp [h1mβ.ne', hP₁0.ne']
  have ha3 : a_p * ((2 : ℝ) ^ (p - 1) * (β + (1 - β) / P₁) ^ (p / 2)) ≤ 2 * μ * lam_min := by
    have hle : a_p ≤ (2 : ℝ) ^ (2 - p) * μ * lam_min / (β + (1 - β) / P₁) ^ (p / 2) :=
      min_le_right _ _
    have hden_pos : 0 < (β + (1 - β) / P₁) ^ (p / 2) := Real.rpow_pos_of_pos hcoeff_pos _
    have hmul : a_p * (β + (1 - β) / P₁) ^ (p / 2) ≤ (2 : ℝ) ^ (2 - p) * μ * lam_min :=
      (le_div_iff₀ hden_pos).mp hle
    have h2_two : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 1) = 2 := by
      rw [← Real.rpow_add two_pos]
      have hexp : (2 - p) + (p - 1) = (1 : ℝ) := by ring
      rw [hexp, Real.rpow_one]
    calc a_p * ((2 : ℝ) ^ (p - 1) * (β + (1 - β) / P₁) ^ (p / 2))
        = (2 : ℝ) ^ (p - 1) * (a_p * (β + (1 - β) / P₁) ^ (p / 2)) := by ring
      _ ≤ (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (2 - p) * μ * lam_min) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg zero_le_two _)
      _ = ((2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 1)) * μ * lam_min := by ring
      _ = 2 * μ * lam_min := by rw [h2_two]
  have hφ_pow_int : ∀ k, Integrable (fun ω ↦ φ k ω ^ (p / 2)) P := by
    intro k
    obtain ⟨u₀, hu₀⟩ := hsol.sol_nonempty
    obtain ⟨Ct, hCt⟩ :=
      (exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k).1
    obtain ⟨Cs, hCs⟩ :=
      (exists_bound_aegvr_all U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k).2.1
    set C_phi : ℝ := β * (Ct + ‖u₀‖) ^ 2 + ((1 - β) / P₁) * (Cs + ‖u₀‖) ^ 2
    have hC0 : 0 ≤ C_phi := by positivity
    refine Integrable.of_bound ((hφ_meas k).pow_const (p / 2)).aestronglyMeasurable
      (C_phi ^ (p / 2)) (ae_of_all P fun ω ↦ ?_)
    have h0 := aegvrLyapunovInf_nonneg U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ hβ0.le
      hβ_le1 hP₁0.le w ξ ζ k ω
    have hle := aegvrLyapunovInf_le U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ hβ0.le
      hβ_le1 hP₁0.le w ξ ζ hu₀ k ω
    have ht_norm : ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - u₀‖ ≤
        Ct + ‖u₀‖ :=
      (norm_sub_le _ _).trans (add_le_add (hCt ω) le_rfl)
    have hs_norm : ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω - u₀‖ ≤
        Cs + ‖u₀‖ :=
      (norm_sub_le _ _).trans (add_le_add (hCs ω) le_rfl)
    have hphi_le : aegvrPhi U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β P₁ w ξ ζ u₀ k ω ≤
        C_phi := by
      rw [aegvrPhi_def]
      dsimp only [C_phi]
      gcongr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_rpow h0 (hle.trans hphi_le) (by positivity)
  have hrec : ∀ k ≥ k_r, V (k + 1) ≤ V k - a_p * V k ^ (1 + (p - 2) / 2) := by
    intro k hk
    have hk1 : 1 ≤ k := hk_r.trans hk
    obtain ⟨hlam_ae, hstab_ae⟩ := aegvr_tail_uniform_events_at hU hL₀ hL₁ hα0 hα1 hF hp0 hμ
      hsol ht₀ hlam₀ hβ0 hβ1 hP₁0 hP₁1 hw_cond ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern
      hK_le hlam_ge hk
    have hcond := aegvr_one_step_tail_lyapunovInf_cond hU hFc hμ hsol ht₀ hlam₀ hβ0 hβ1 hP₁0
      ξ ζ hξ hζ hξ_indep hξ_unif hζ_indep hζ_bern hlam_min hlam_ae hstab_ae
    have hcond_sub : P[φ (k + 1) | aegvrFiltration ξ ζ hξ hζ k] ≤ᵐ[P]
        fun ω ↦ φ k ω - a_p * φ k ω ^ (p / 2) := by
      filter_upwards [hcond] with ω hdesc
      have hrp := aegvrLyapunovInf_rpow_half_le U hU hFc hsol.sol_nonempty ht₀ hlam₀ hβ0 hβ1
        hP₁0 hw0 hp ξ ζ hk1 ω
      set dt := Metric.infDist
        (aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp))
      set dsh := ‖aegvrS U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖
      set dth := ‖aegvrT U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω -
        aegvrTHalf U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ β w ξ ζ k ω‖
      have hap_le : a_p * φ k ω ^ (p / 2) ≤
          β * dth ^ 2 + ((1 - 2 * β) / 2) * dsh ^ 2 + 2 * μ * lam_min * dt ^ p := by
        calc a_p * φ k ω ^ (p / 2)
            ≤ a_p * ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) *
                  (β * dth ^ 2 + ((1 - β) / P₁) * dsh ^ 2) +
                (2 : ℝ) ^ (p - 1) * (β + (1 - β) / P₁) ^ (p / 2) * dt ^ p) :=
              mul_le_mul_of_nonneg_left hrp hap_pos.le
          _ = (a_p * ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * β)) * dth ^ 2 +
                (a_p * ((2 : ℝ) ^ (p - 1) * R₀ ^ (p - 2) * ((1 - β) / P₁))) * dsh ^ 2 +
                (a_p * ((2 : ℝ) ^ (p - 1) * (β + (1 - β) / P₁) ^ (p / 2))) * dt ^ p := by ring
          _ ≤ β * dth ^ 2 + ((1 - 2 * β) / 2) * dsh ^ 2 + (2 * μ * lam_min) * dt ^ p :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha1 (sq_nonneg _))
                (mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)))
                (mul_le_mul_of_nonneg_right ha3 (Real.rpow_nonneg Metric.infDist_nonneg p))
          _ = β * dth ^ 2 + ((1 - 2 * β) / 2) * dsh ^ 2 + 2 * μ * lam_min * dt ^ p := by ring
      change P[φ (k + 1) | aegvrFiltration ξ ζ hξ hζ k] ω ≤
        φ k ω - 2 * μ * lam_min * dt ^ p - ((1 - 2 * β) / 2) * dsh ^ 2 - β * dth ^ 2 at hdesc
      linarith
    have hV_int_sub : V (k + 1) ≤ V k - a_p * ∫ ω, φ k ω ^ (p / 2) ∂P := by
      have hint_rhs : Integrable (fun ω ↦ φ k ω - a_p * φ k ω ^ (p / 2)) P :=
        (hφ_int k).sub ((hφ_pow_int k).const_mul a_p)
      have hm := integral_mono_ae integrable_condExp hint_rhs hcond_sub
      rw [integral_condExp ((aegvrFiltration ξ ζ hξ hζ).le k),
        integral_sub (hφ_int k) ((hφ_pow_int k).const_mul a_p),
        integral_const_mul a_p (fun ω ↦ φ k ω ^ (p / 2))] at hm
      exact hm
    have hjensen : V k ^ (p / 2) ≤ ∫ ω, φ k ω ^ (p / 2) ∂P := by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (p / 2)) :=
        convexOn_rpow (by linarith : 1 ≤ p / 2)
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (p / 2)) (Set.Ici (0 : ℝ)) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
      have hmem_Ici : ∀ᵐ ω ∂P, φ k ω ∈ Set.Ici (0 : ℝ) := ae_of_all P fun ω ↦
        aegvrLyapunovInf_nonneg U hU.nonempty hU.isClosed hU.convex F_comp t₀ lam₀ hβ0.le hβ_le1
          hP₁0.le w ξ ζ k ω
      exact hconv.map_integral_le hcont isClosed_Ici hmem_Ici (hφ_int k) (hφ_pow_int k)
    have hexp_eq : 1 + (p - 2) / 2 = p / 2 := by ring
    rw [hexp_eq]
    have ha_jensen : a_p * V k ^ (p / 2) ≤ a_p * ∫ ω, φ k ω ^ (p / 2) ∂P :=
      mul_le_mul_of_nonneg_left hjensen hap_pos.le
    linarith
  set q : ℝ := (p - 2) / 2
  have hq_pos : 0 < q := by positivity
  set b_p : ℝ := a_p * q
  have hbp_pos : 0 < b_p := mul_pos hap_pos hq_pos
  have h1q : 1 / q = 2 / (p - 2) := by
    dsimp only [q]
    field_simp [hp2_pos.ne']
  set S_fin : Finset ℕ := Finset.range (k_r + 1)
  have hS_ne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k_r)⟩
  set c_p : ℝ := max (((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2)))
    (S_fin.sup' hS_ne (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (2 / (p - 2)) * V j))
  have hcp_tail_pos : 0 < ((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2)) :=
    Real.rpow_pos_of_pos (div_pos (by positivity) hbp_pos) _
  have hcp_pos : 0 < c_p := lt_of_lt_of_le hcp_tail_pos (le_max_left _ _)
  refine ⟨c_p, hcp_pos, fun k ↦ ?_⟩
  change V k ≤ c_p / ((k : ℝ) + 1) ^ (2 / (p - 2))
  have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ (2 / (p - 2)) :=
    Real.rpow_pos_of_pos (by positivity) _
  rcases le_or_gt k k_r with hk_le | hk_gt
  · have hk_mem : k ∈ S_fin := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hprod_le : ((k : ℝ) + 1) ^ (2 / (p - 2)) * V k ≤ c_p :=
      (Finset.le_sup' (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (2 / (p - 2)) * V j) hk_mem).trans
        (le_max_right _ _)
    rw [le_div_iff₀ hk1_pos, mul_comm]
    exact hprod_le
  · have hpolyak := lem25_polyak_const_from (v := V) hap_pos hq_pos (fun j _ ↦ hV_nonneg j)
      hrec hk_gt.le
    change V k ≤ V k_r / (1 + b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ)) ^ (1 / q) at hpolyak
    rcases eq_or_lt_of_le (hV_nonneg k_r) with hVk0 | hVk_pos
    · have hVk0' : V k_r = 0 := hVk0.symm
      rw [hVk0', zero_div] at hpolyak
      exact hpolyak.trans (div_nonneg hcp_pos.le hk1_pos.le)
    · have hm_ge1 : 1 ≤ k - k_r := Nat.sub_pos_of_lt hk_gt
      have hm_pos : (0 : ℝ) < ((k - k_r : ℕ) : ℝ) := Nat.cast_pos.mpr hm_ge1
      have hVkq_pos : 0 < V k_r ^ q := Real.rpow_pos_of_pos hVk_pos q
      have hden_ge : b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ) ≤
          1 + b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ) := by
        linarith
      have hden_pos : 0 < b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ) :=
        mul_pos (mul_pos hbp_pos hVkq_pos) hm_pos
      have hden_rpow : (b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ)) ^ (1 / q) ≤
          (1 + b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ)) ^ (1 / q) :=
        Real.rpow_le_rpow hden_pos.le hden_ge (by positivity)
      have hden_split : (b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ)) ^ (1 / q) =
          (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) * V k_r := by
        have hreord : b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ) =
            (b_p * ((k - k_r : ℕ) : ℝ)) * V k_r ^ q := by ring
        rw [hreord, Real.mul_rpow (mul_pos hbp_pos hm_pos).le hVkq_pos.le,
          ← Real.rpow_mul hVk_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one, h1q]
      have hbm_pos : 0 < (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) :=
        Real.rpow_pos_of_pos (mul_pos hbp_pos hm_pos) _
      have hVk_inv : V k ≤ 1 / (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) := by
        calc V k
            ≤ V k_r / (1 + b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ)) ^ (1 / q) := hpolyak
          _ ≤ V k_r / (b_p * V k_r ^ q * ((k - k_r : ℕ) : ℝ)) ^ (1 / q) :=
              div_le_div_of_nonneg_left hVk_pos.le (Real.rpow_pos_of_pos hden_pos _) hden_rpow
          _ = V k_r / ((b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) * V k_r) := by rw [hden_split]
          _ = 1 / (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) := by
              field_simp [hVk_pos.ne', hbm_pos.ne']
      have hk_nat : k + 1 ≤ (k_r + 2) * (k - k_r) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk_gt
        have hsub : k_r + 1 + r - k_r = r + 1 := by omega
        rw [hsub]
        nlinarith
      have hk_real : ((k : ℝ) + 1) ≤ (k_r + 2 : ℝ) * ((k - k_r : ℕ) : ℝ) := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (((k_r + 2) * (k - k_r) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hk_nat
        push_cast at hcast ⊢
        exact hcast
      have hkr2_pos : (0 : ℝ) < (k_r : ℝ) + 2 := by positivity
      have hm_lower : ((k : ℝ) + 1) / ((k_r : ℝ) + 2) ≤ ((k - k_r : ℕ) : ℝ) :=
        (div_le_iff₀ hkr2_pos).mpr (by linarith)
      have hbm_lower : (b_p / ((k_r : ℝ) + 2)) * ((k : ℝ) + 1) ≤ b_p * ((k - k_r : ℕ) : ℝ) := by
        calc (b_p / ((k_r : ℝ) + 2)) * ((k : ℝ) + 1)
            = b_p * (((k : ℝ) + 1) / ((k_r : ℝ) + 2)) := by ring
          _ ≤ b_p * ((k - k_r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hm_lower hbp_pos.le
      have hbm_rpow : ((b_p / ((k_r : ℝ) + 2)) * ((k : ℝ) + 1)) ^ (2 / (p - 2)) ≤
          (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) :=
        Real.rpow_le_rpow (by positivity) hbm_lower (by positivity)
      have hsplit_lower : ((b_p / ((k_r : ℝ) + 2)) * ((k : ℝ) + 1)) ^ (2 / (p - 2)) =
          ((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2))) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have hinv_eq : b_p / ((k_r : ℝ) + 2) = (((k_r + 2 : ℝ) / b_p))⁻¹ := by
          field_simp [hbp_pos.ne', hkr2_pos.ne']
        rw [hinv_eq, Real.inv_rpow (by positivity)]
        ring
      have htail_bound : 1 / (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) ≤
          (((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2))) / ((k : ℝ) + 1) ^ (2 / (p - 2)) := by
        have hlow_pos :
            0 < ((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2))) :=
          div_pos hk1_pos hcp_tail_pos
        have hle' : ((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2))) ≤
            (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2)) :=
          hsplit_lower ▸ hbm_rpow
        calc 1 / (b_p * ((k - k_r : ℕ) : ℝ)) ^ (2 / (p - 2))
            ≤ 1 / (((k : ℝ) + 1) ^ (2 / (p - 2)) / (((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2)))) :=
              one_div_le_one_div_of_le hlow_pos hle'
          _ = (((k_r + 2 : ℝ) / b_p) ^ (2 / (p - 2))) / ((k : ℝ) + 1) ^ (2 / (p - 2)) := by
              rw [one_div_div]
      exact hVk_inv.trans (htail_bound.trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hk1_pos.le))

/-- **Pathwise squared-distance domination**: for every `k ≥ 0` and `ω`,
`β * dist(t^k(ω), U^*)^2 ≤ inf_{u^* ∈ U^*} Φ_k(u^*)(ω)` and
`((1 - β) / P₁) * dist(s^k(ω), U^*)^2 ≤ inf_{u^* ∈ U^*} Φ_k(u^*)(ω)`. -/
theorem rem_th43_pathwise_dist_le {Ω : Type*}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hsol : (viSolSet U (finiteSumOperator F_comp)).Nonempty)
    (t₀ : EuclideanSpace ℝ (Fin m)) (lam₀ : ℝ)
    {β P₁ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) :
    β * Metric.infDist
        (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ^ 2 ≤
      aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k ω ∧
    ((1 - β) / P₁) * Metric.infDist
        (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ^ 2 ≤
      aegvrLyapunovInf U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β P₁ w ξ ζ k ω := by
  obtain ⟨u₀, hu₀⟩ := hsol
  have h1mβ : 0 ≤ (1 - β) / P₁ := div_nonneg (sub_nonneg.mpr hβ1) hP₁0
  have hne : ((fun u_star ↦ aegvrPhi U hU_ne hU_closed hU_conv
      F_comp t₀ lam₀ β P₁ w ξ ζ u_star k ω) ''
      viSolSet U (finiteSumOperator F_comp)).Nonempty := ⟨_, u₀, hu₀, rfl⟩
  refine ⟨le_csInf hne ?_, le_csInf hne ?_⟩
  · rintro _ ⟨u_star, hu_star, rfl⟩
    have hinf : Metric.infDist
        (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ≤
        ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hu_star
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hinf 2
    have hmul := mul_le_mul_of_nonneg_left hsq hβ0
    have hs_nn : 0 ≤ ((1 - β) / P₁) *
        ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ ^ 2 := by
      positivity
    change _ ≤ β * ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ ^ 2 +
      ((1 - β) / P₁) *
        ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ ^ 2
    linarith
  · rintro _ ⟨u_star, hu_star, rfl⟩
    have hinf : Metric.infDist
        (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ≤
        ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hu_star
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hinf 2
    have hmul := mul_le_mul_of_nonneg_left hsq h1mβ
    have ht_nn : 0 ≤ β *
        ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ ^ 2 := by
      positivity
    change _ ≤ β * ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ ^ 2 +
      ((1 - β) / P₁) *
        ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u_star‖ ^ 2
    linarith

/-- **Expected squared-distance domination**: for every `k ≥ 0`,
`β * 𝔼[dist(t^k, U^*)^2] ≤ 𝔼[inf_{u^* ∈ U^*} Φ_k(u^*)]` and
`((1 - β) / P₁) * 𝔼[dist(s^k, U^*)^2] ≤ 𝔼[inf_{u^* ∈ U^*} Φ_k(u^*)]`. -/
theorem rem_th43_expected_dist_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU_ne : U.Nonempty)
    (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (F_comp : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ i, ContinuousOn (F_comp i) U)
    (hsol : (viSolSet U (finiteSumOperator F_comp)).Nonempty)
    {t₀ : EuclideanSpace ℝ (Fin m)} (ht₀ : t₀ ∈ U) (lam₀ : ℝ)
    {β P₁ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hP₁0 : 0 ≤ P₁) (w : ℝ)
    (ξ : ℕ → Ω → Fin N) (ζ : ℕ → Ω → Bool)
    (hξ : ∀ j, Measurable (ξ j)) (hζ : ∀ j, Measurable (ζ j)) (k : ℕ) :
    β * (∫ ω, Metric.infDist
        (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ^ 2 ∂P) ≤
      (∫ ω, aegvrLyapunovInf U hU_ne hU_closed hU_conv
        F_comp t₀ lam₀ β P₁ w ξ ζ k ω ∂P) ∧
    ((1 - β) / P₁) * (∫ ω, Metric.infDist
        (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ^ 2 ∂P) ≤
      (∫ ω, aegvrLyapunovInf U hU_ne hU_closed hU_conv
        F_comp t₀ lam₀ β P₁ w ξ ζ k ω ∂P) := by
  obtain ⟨u₀, hu₀⟩ := hsol
  obtain ⟨Ct, hCt⟩ :=
    (exists_bound_aegvr_all U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k).1
  obtain ⟨Cs, hCs⟩ :=
    (exists_bound_aegvr_all U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k).2.1
  have ht_meas : Measurable (fun ω ↦ Metric.infDist
      (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
      (viSolSet U (finiteSumOperator F_comp)) ^ 2) :=
    ((Metric.continuous_infDist_pt _).measurable.comp
      ((aegvrT_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k).mono
        ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl)).pow_const 2
  have hs_meas : Measurable (fun ω ↦ Metric.infDist
      (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
      (viSolSet U (finiteSumOperator F_comp)) ^ 2) :=
    ((Metric.continuous_infDist_pt _).measurable.comp
      ((aegvrS_measurable U hU_ne hU_closed hU_conv F_comp hF ht₀ lam₀ β w ξ ζ hξ hζ k).mono
        ((aegvrFiltration ξ ζ hξ hζ).le k) le_rfl)).pow_const 2
  have ht_int : Integrable (fun ω ↦ Metric.infDist
      (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
      (viSolSet U (finiteSumOperator F_comp)) ^ 2) P := by
    refine Integrable.of_bound ht_meas.aestronglyMeasurable
      ((Ct + ‖u₀‖) ^ 2) (ae_of_all P fun ω ↦ ?_)
    have hinf : Metric.infDist
        (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ≤
        ‖aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u₀‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hu₀
    have hle : Metric.infDist
        (aegvrT U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ≤ Ct + ‖u₀‖ :=
      hinf.trans ((norm_sub_le _ _).trans (add_le_add (hCt ω) le_rfl))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  have hs_int : Integrable (fun ω ↦ Metric.infDist
      (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
      (viSolSet U (finiteSumOperator F_comp)) ^ 2) P := by
    refine Integrable.of_bound hs_meas.aestronglyMeasurable
      ((Cs + ‖u₀‖) ^ 2) (ae_of_all P fun ω ↦ ?_)
    have hinf : Metric.infDist
        (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ≤
        ‖aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω - u₀‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hu₀
    have hle : Metric.infDist
        (aegvrS U hU_ne hU_closed hU_conv F_comp t₀ lam₀ β w ξ ζ k ω)
        (viSolSet U (finiteSumOperator F_comp)) ≤ Cs + ‖u₀‖ :=
      hinf.trans ((norm_sub_le _ _).trans (add_le_add (hCs ω) le_rfl))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  have hinf_int := aegvrLyapunovInf_integrable U hU_ne hU_closed hU_conv F_comp hF ⟨u₀, hu₀⟩
    ht₀ lam₀ hβ0 hβ1 hP₁0 w ξ ζ hξ hζ k (P := P)
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (ht_int.const_mul β) hinf_int fun ω ↦
      (rem_th43_pathwise_dist_le U hU_ne hU_closed hU_conv F_comp ⟨u₀, hu₀⟩ t₀ lam₀ hβ0 hβ1 hP₁0 w
        ξ ζ k ω).1
  · rw [← integral_const_mul]
    exact integral_mono (hs_int.const_mul ((1 - β) / P₁)) hinf_int fun ω ↦
      (rem_th43_pathwise_dist_le U hU_ne hU_closed hU_conv F_comp ⟨u₀, hu₀⟩ t₀ lam₀ hβ0 hβ1 hP₁0 w
        ξ ζ k ω).2

end Theorem43

end Papers.arxiv_2610_14839
