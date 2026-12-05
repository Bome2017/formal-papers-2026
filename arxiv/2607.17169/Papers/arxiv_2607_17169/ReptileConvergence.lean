module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Li, Shuangzhi Li, Uchechukwu Awada,
   Jiankang Zhang, "Joint Channel Estimation and Dynamics-Aware Grouping for Time-Varying
   RIS-Assisted OTA Federated Learning", arXiv:2607.17169 (v1),
   https://arxiv.org/abs/2607.17169v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17169.OtaErrorBound
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Convergence of the Reptile Shared-Backbone Algorithm Under OTA Distortion (Theorem 1)

Formalization of Section IV.A Theorem 1, its asymptotic neighborhood discussion, and the
Appendix B proof from `arXiv:2607.17169v1` ("Joint Channel Estimation and Dynamics-Aware
Grouping for Time-Varying RIS-Assisted OTA Federated Learning"), under standard Lean axioms.

## Main declarations

- Descent and disturbance coefficients: `reptileCoeff₁`, `reptileCoeff₂`, `reptileCoeff₃`,
  `reptileCoeff₄`, together with nonnegativity, positivity (`reptileCoeff₁_pos`, etc.), and
  the existential stepsize regime `exists_reptile_positive_coeffs`.
- One-step conditional descent (`eq:cond1`, `eq:app_one_step`, Appendix B `app:theorem1`):
  `theorem1_oneStep_condExp_descent` and the end-to-end Lemma 1 + Theorem 1 coupling
  `theorem1_ota_oneStep_condExp_descent`.
- Multi-round telescoping stationarity bound (`app:theorem1` display `(851)`):
  `theorem1_stationarity_sum_bound`.
- Asymptotic initial-gap decay and worst-user reliability monotonicity:
  `theorem1_asymptotic_vanish_initial_gap`, `theorem1_vanish_when_disturbances_vanish`, and
  `theorem1_ota_neighborhood_antitone_in_eta`.
- Joint non-vacuous stochastic witness: `exists_theorem1_joint_witness`.

## Source correspondence

- Section IV.A (`eq:ota_e`, `eq:descent_lemma_phi`, `eq:cond1`) and Appendix B (`app:theorem1`,
  `eq:Lsmooth_bound`, `eq:app_delta_bound`, `eq:app_one_step`):
  `reptileCoeff₁`, `reptileCoeff₂`, `reptileCoeff₃`, `reptileCoeff₄`,
  `theorem1_oneStep_condExp_descent`, `theorem1_ota_oneStep_condExp_descent`,
  `theorem1_stationarity_sum_bound`, `theorem1_asymptotic_vanish_initial_gap`, and
  `theorem1_ota_neighborhood_antitone_in_eta`.
-/

namespace Papers.arxiv_2607_17169

open Filter MeasureTheory
open scoped Topology

@[expose] public section

/-! ### Theorem 1 Descent and Disturbance Coefficients -/

/-- Descent coefficient `c₁ = β_R (1 - κ / 2) - L β_R^2 G₁` in Theorem 1 (Appendix B). -/
noncomputable def reptileCoeff₁ (βR κ L G₁ : ℝ) : ℝ :=
  βR * (1 - κ / 2) - L * βR ^ 2 * G₁

private lemma reptileCoeff₁_def (βR κ L G₁ : ℝ) :
    reptileCoeff₁ βR κ L G₁ = βR * (1 - κ / 2) - L * βR ^ 2 * G₁ := rfl

/-- Heterogeneity bias multiplier `c₂ = 1 / (2 κ)` in Theorem 1 (Appendix B). -/
noncomputable def reptileCoeff₂ (κ : ℝ) : ℝ :=
  1 / (2 * κ)

private lemma reptileCoeff₂_def (κ : ℝ) :
    reptileCoeff₂ κ = 1 / (2 * κ) := rfl

/-- Local stochasticity multiplier `c₃ = L` in Theorem 1 (Appendix B). -/
def reptileCoeff₃ (L : ℝ) : ℝ := L

private lemma reptileCoeff₃_def (L : ℝ) :
    reptileCoeff₃ L = L := rfl

/-- OTA proxy-distortion multiplier `c₄ = L CBar` in Theorem 1 (Appendix B). -/
noncomputable def reptileCoeff₄ (L CBar : ℝ) : ℝ :=
  L * CBar

private lemma reptileCoeff₄_def (L CBar : ℝ) :
    reptileCoeff₄ L CBar = L * CBar := rfl

/-- Strict positivity of `c₁` when `κ ∈ (0, 2)`, `L > 0`, `G₁ > 0`, and
`0 < β_R < (1 - κ / 2) / (L G₁)`. -/
theorem reptileCoeff₁_pos {βR κ L G₁ : ℝ} (hL : 0 < L) (hG₁ : 0 < G₁)
    (_hκ₂ : κ < 2) (hβ₀ : 0 < βR) (hβ_hi : βR < (1 - κ / 2) / (L * G₁)) :
    0 < reptileCoeff₁ βR κ L G₁ := by
  rw [reptileCoeff₁_def]
  have hLG : 0 < L * G₁ := mul_pos hL hG₁
  have hmul : βR * (L * G₁) < 1 - κ / 2 := (lt_div_iff₀ hLG).mp hβ_hi
  have hfac : βR * (1 - κ / 2) - L * βR ^ 2 * G₁ =
      βR * ((1 - κ / 2) - βR * (L * G₁)) := by ring
  rw [hfac]
  exact mul_pos hβ₀ (sub_pos.mpr hmul)

/-- Nonnegativity of `c₁` when `L ≥ 0`, `G₁ ≥ 0`, `0 ≤ β_R`, and `L * G₁ * β_R ≤ 1 - κ / 2`. -/
theorem reptileCoeff₁_nonneg {βR κ L G₁ : ℝ} (hβ₀ : 0 ≤ βR)
    (hbound : L * G₁ * βR ≤ 1 - κ / 2) :
    0 ≤ reptileCoeff₁ βR κ L G₁ := by
  rw [reptileCoeff₁_def]
  have hfac : βR * (1 - κ / 2) - L * βR ^ 2 * G₁ =
      βR * ((1 - κ / 2) - L * G₁ * βR) := by ring
  rw [hfac]
  exact mul_nonneg hβ₀ (sub_nonneg.mpr hbound)

/-- Strict positivity of `c₂ = 1 / (2 κ)` when `κ > 0`. -/
theorem reptileCoeff₂_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < reptileCoeff₂ κ := by
  rw [reptileCoeff₂_def]
  exact div_pos zero_lt_one (mul_pos two_pos hκ)

/-- Strict positivity of `c₃ = L` when `L > 0`. -/
theorem reptileCoeff₃_pos {L : ℝ} (hL : 0 < L) :
    0 < reptileCoeff₃ L := hL

/-- Strict positivity of `c₄ = L CBar` when `L > 0` and `CBar > 0`. -/
theorem reptileCoeff₄_pos {L CBar : ℝ} (hL : 0 < L) (hC : 0 < CBar) :
    0 < reptileCoeff₄ L CBar :=
  mul_pos hL hC

/-- Existence of positive `(c₁, c₂, c₃, c₄)` in the Theorem 1 stepsize regime
`κ ∈ (0, 2)` and `0 < β_R < (1 - κ / 2) / (L G₁)`. -/
theorem exists_reptile_positive_coeffs {βR κ L G₁ CBar : ℝ}
    (hL : 0 < L) (hG₁ : 0 < G₁) (hC : 0 < CBar)
    (hκ₀ : 0 < κ) (hκ₂ : κ < 2) (hβ₀ : 0 < βR) (hβ_hi : βR < (1 - κ / 2) / (L * G₁)) :
    ∃ c₁ c₂ c₃ c₄ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      c₁ = reptileCoeff₁ βR κ L G₁ ∧
      c₂ = reptileCoeff₂ κ ∧
      c₃ = reptileCoeff₃ L ∧
      c₄ = reptileCoeff₄ L CBar :=
  ⟨reptileCoeff₁ βR κ L G₁, reptileCoeff₂ κ, reptileCoeff₃ L, reptileCoeff₄ L CBar,
    reptileCoeff₁_pos hL hG₁ hκ₂ hβ₀ hβ_hi,
    reptileCoeff₂_pos hκ₀,
    reptileCoeff₃_pos hL,
    reptileCoeff₄_pos hL hC,
    rfl, rfl, rfl, rfl⟩

/-! ### Deterministic Quadratic Step and Conditional Expectation Helpers -/

/-- Deterministic squared-norm split for `Δφ = β_R • (r + e)` (`arxiv.tex:796`):
`‖β_R • (r + e)‖^2 ≤ 2 β_R^2 ‖r‖^2 + 2 β_R^2 ‖e‖^2`. -/
theorem norm_sq_reptile_increment_le {D : ℕ} (βR : ℝ)
    (r e : EuclideanSpace ℝ (Fin D)) :
    ‖βR • (r + e)‖ ^ 2 ≤ 2 * βR ^ 2 * ‖r‖ ^ 2 + 2 * βR ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have htri : ‖r + e‖ ≤ ‖r‖ + ‖e‖ := norm_add_le r e
  have hsq : ‖r + e‖ ^ 2 ≤ 2 * ‖r‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
    have h1 : ‖r + e‖ ^ 2 ≤ (‖r‖ + ‖e‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖r‖ - ‖e‖)]
  have hβ2 : 0 ≤ βR ^ 2 := sq_nonneg βR
  nlinarith

/-- Deterministic Young inequality for the biased gradient inner product (`arxiv.tex:776`):
`⟪g, β_R • (-g + b)⟫ ≤ -β_R (1 - κ / 2) ‖g‖^2 + (β_R / (2 κ)) ‖b‖^2` for `β_R ≥ 0` and `κ > 0`. -/
theorem inner_grad_biased_step_le {D : ℕ} {βR κ : ℝ} (hβ : 0 ≤ βR) (hκ : 0 < κ)
    (g b : EuclideanSpace ℝ (Fin D)) :
    inner ℝ g (βR • (-g + b)) ≤
      -βR * (1 - κ / 2) * ‖g‖ ^ 2 + (βR / (2 * κ)) * ‖b‖ ^ 2 := by
  rw [inner_smul_right, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have hcs : inner ℝ g b ≤ ‖g‖ * ‖b‖ := real_inner_le_norm g b
  have hyoung : ‖g‖ * ‖b‖ ≤ (κ / 2) * ‖g‖ ^ 2 + (1 / (2 * κ)) * ‖b‖ ^ 2 := by
    have h2κ : 0 < 2 * κ := mul_pos two_pos hκ
    have hκne : κ ≠ 0 := hκ.ne'
    have hrhs : (κ / 2) * ‖g‖ ^ 2 + (1 / (2 * κ)) * ‖b‖ ^ 2 =
        (κ ^ 2 * ‖g‖ ^ 2 + ‖b‖ ^ 2) / (2 * κ) := by
      field_simp [hκne]
    rw [hrhs, le_div_iff₀ h2κ]
    have hsq : 0 ≤ (κ * ‖g‖ - ‖b‖) ^ 2 := sq_nonneg (κ * ‖g‖ - ‖b‖)
    nlinarith
  have hinner : -‖g‖ ^ 2 + inner ℝ g b ≤ -(1 - κ / 2) * ‖g‖ ^ 2 + (1 / (2 * κ)) * ‖b‖ ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner hβ
  calc
    βR * (-‖g‖ ^ 2 + inner ℝ g b)
        ≤ βR * (-(1 - κ / 2) * ‖g‖ ^ 2 + (1 / (2 * κ)) * ‖b‖ ^ 2) := hmul
    _ = -βR * (1 - κ / 2) * ‖g‖ ^ 2 + (βR / (2 * κ)) * ‖b‖ ^ 2 := by ring

private noncomputable def realInnerBilin (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  @innerSL ℝ E _ _ _

private lemma realInnerBilin_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    realInnerBilin E x y = inner ℝ x y := rfl

private lemma condExp_inner_of_aestronglyMeasurable_left {Ω E : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {g v : Ω → E}
    (hg_meas : AEStronglyMeasurable[m] g μ)
    (hg_int2 : Integrable (fun u ↦ ‖g u‖ ^ 2) μ)
    (hv_int : Integrable v μ)
    (hv_int2 : Integrable (fun u ↦ ‖v u‖ ^ 2) μ) :
    μ[fun u ↦ inner ℝ (g u) (v u) | m] =ᵐ[μ] fun u ↦ inner ℝ (g u) (μ[v | m] u) := by
  have hinner_aesm : AEStronglyMeasurable (fun u ↦ realInnerBilin E (g u) (v u)) μ :=
    (realInnerBilin E).continuous₂.comp_aestronglyMeasurable
      ((hg_meas.mono hm).prodMk hv_int.aestronglyMeasurable)
  have hinner_int : Integrable (fun u ↦ realInnerBilin E (g u) (v u)) μ := by
    refine ((hg_int2.add hv_int2).div_const 2).mono' hinner_aesm ?_
    filter_upwards with u
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (g u) (v u)
    have hsq : ‖g u‖ * ‖v u‖ ≤ (‖g u‖ ^ 2 + ‖v u‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g u‖ - ‖v u‖)]
    simpa [realInnerBilin_apply, Real.norm_eq_abs] using hcs.trans hsq
  exact condExp_bilin_of_aestronglyMeasurable_left (realInnerBilin E) hg_meas hinner_int hv_int

/-! ### Theorem 1: One-Step Conditional Descent Under OTA Distortion -/

/-- **Theorem 1 One-Step Conditional Descent** (`eq:cond1`, `eq:app_one_step`, Appendix B):
Under `L`-smoothness (`A1`), biased Reptile descent alignment `E[r_φ^r | 𝒢] = -∇F(φ^r) + b^r`
with `‖b^r‖_2^2 ≤ B_het^r` (`A2`), local second-moment growth
`E[‖r_φ^r‖_2^2 | 𝒢] ≤ G₁ ‖∇F(φ^r)‖_2^2 + σ_loc^{2,r}`, zero-mean OTA error
`E[e_OTA^r | 𝒢] = 0`, and Lemma 1's second-moment bound
`E[‖e_OTA^r‖_2^2 | 𝒢] ≤ CBar * NMSE_proxy^r` (`A3`), the Reptile update
`φ^{r+1} = φ^r + β_R (r_φ^r + e_OTA^r)` satisfies
`E[F(φ^{r+1}) | 𝒢] ≤ F(φ^r) - c₁ ‖∇F(φ^r)‖_2^2 + c₂ β_R B_het^r + c₃ β_R^2 σ_loc^{2,r}
  + c₄ β_R^2 NMSE_proxy^r` a.e. -/
theorem theorem1_oneStep_condExp_descent {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m₀)
    {D : ℕ} {L G₁ CBar βR κ : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ βR) (hκ : 0 < κ)
    {F : EuclideanSpace ℝ (Fin D) → ℝ} {gradF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hSmooth : TauCeti.HasLipschitzGrad L F gradF)
    {φ rIdeal eOTA bias : Ω → EuclideanSpace ℝ (Fin D)}
    {Bhet σlocSq nmse : Ω → ℝ}
    (hφ_meas : AEStronglyMeasurable[𝒢] φ μ)
    (hr_meas : AEStronglyMeasurable[m₀] rIdeal μ)
    (he_meas : AEStronglyMeasurable[m₀] eOTA μ)
    (hF_int : Integrable (fun u ↦ F (φ u)) μ)
    (hg_int2 : Integrable (fun u ↦ ‖gradF (φ u)‖ ^ 2) μ)
    (hr_int2 : Integrable (fun u ↦ ‖rIdeal u‖ ^ 2) μ)
    (he_int2 : Integrable (fun u ↦ ‖eOTA u‖ ^ 2) μ)
    (hr_mean : μ[rIdeal | 𝒢] =ᵐ[μ] fun u ↦ -gradF (φ u) + bias u)
    (he_mean : μ[eOTA | 𝒢] =ᵐ[μ] 0)
    (hBias_bound : ∀ᵐ u ∂μ, ‖bias u‖ ^ 2 ≤ Bhet u)
    (hr_sq_bound : μ[fun u ↦ ‖rIdeal u‖ ^ 2 | 𝒢] ≤ᵐ[μ]
      fun u ↦ G₁ * ‖gradF (φ u)‖ ^ 2 + σlocSq u)
    (he_sq_bound : μ[fun u ↦ ‖eOTA u‖ ^ 2 | 𝒢] ≤ᵐ[μ]
      fun u ↦ CBar * nmse u) :
    μ[fun u ↦ F (reptileMetaUpdate (φ u) βR (rIdeal u + eOTA u)) | 𝒢] ≤ᵐ[μ]
      fun u ↦ F (φ u)
        - reptileCoeff₁ βR κ L G₁ * ‖gradF (φ u)‖ ^ 2
        + reptileCoeff₂ κ * βR * Bhet u
        + reptileCoeff₃ L * βR ^ 2 * σlocSq u
        + reptileCoeff₄ L CBar * βR ^ 2 * nmse u := by
  let Δφ : Ω → EuclideanSpace ℝ (Fin D) := fun u ↦ βR • (rIdeal u + eOTA u)
  let φNext : Ω → EuclideanSpace ℝ (Fin D) :=
    fun u ↦ reptileMetaUpdate (φ u) βR (rIdeal u + eOTA u)
  have hg_meas : AEStronglyMeasurable[𝒢] (fun u ↦ gradF (φ u)) μ :=
    hSmooth.continuous_grad.comp_aestronglyMeasurable hφ_meas
  have hr_int : Integrable rIdeal μ :=
    ((memLp_two_iff_integrable_sq_norm hr_meas).mpr hr_int2).integrable one_le_two
  have he_int : Integrable eOTA μ :=
    ((memLp_two_iff_integrable_sq_norm he_meas).mpr he_int2).integrable one_le_two
  have hΔ_meas : AEStronglyMeasurable[m₀] Δφ μ :=
    (hr_meas.add he_meas).const_smul βR
  have hΔ_int : Integrable Δφ μ := (hr_int.add he_int).smul βR
  have hΔ_int2 : Integrable (fun u ↦ ‖Δφ u‖ ^ 2) μ := by
    have hdom : Integrable (fun u ↦ 2 * βR ^ 2 * ‖rIdeal u‖ ^ 2 + 2 * βR ^ 2 * ‖eOTA u‖ ^ 2) μ :=
      (hr_int2.const_mul (2 * βR ^ 2)).add (he_int2.const_mul (2 * βR ^ 2))
    refine hdom.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable hΔ_meas) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_reptile_increment_le βR (rIdeal u) (eOTA u)
  have hinner_aesm : AEStronglyMeasurable[m₀] (fun u ↦ inner ℝ (gradF (φ u)) (Δφ u)) μ :=
    (realInnerBilin (EuclideanSpace ℝ (Fin D))).continuous₂.comp_aestronglyMeasurable
      ((hg_meas.mono h𝒢).prodMk hΔ_meas)
  have hinner_int : Integrable (fun u ↦ inner ℝ (gradF (φ u)) (Δφ u)) μ := by
    refine ((hg_int2.add hΔ_int2).div_const 2).mono' hinner_aesm ?_
    filter_upwards with u
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (gradF (φ u)) (Δφ u)
    have hsq : ‖gradF (φ u)‖ * ‖Δφ u‖ ≤ (‖gradF (φ u)‖ ^ 2 + ‖Δφ u‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖gradF (φ u)‖ - ‖Δφ u‖)]
    simpa [Real.norm_eq_abs] using hcs.trans hsq
  have hφNext_meas : AEStronglyMeasurable[m₀] φNext μ := by
    have heq : φNext = fun u ↦ φ u + Δφ u := by
      ext u d
      simp [φNext, Δφ, reptileMetaUpdate_def]
    rw [heq]
    exact (hφ_meas.mono h𝒢).add hΔ_meas
  have hFNext_int : Integrable (fun u ↦ F (φNext u)) μ := by
    have hdom : Integrable (fun u ↦
        |F (φ u)| + (‖gradF (φ u)‖ ^ 2 + ‖Δφ u‖ ^ 2) / 2 + (L / 2) * ‖Δφ u‖ ^ 2) μ :=
      (hF_int.norm.add ((hg_int2.add hΔ_int2).div_const 2)).add (hΔ_int2.const_mul (L / 2))
    refine hdom.mono' (hSmooth.continuous.comp_aestronglyMeasurable hφNext_meas) ?_
    filter_upwards with u
    have hdiff : φNext u - φ u = Δφ u := by
      ext d
      simp [φNext, Δφ, reptileMetaUpdate_def]
    have hsand := hSmooth.abs_sub_sub_inner_le (φ u) (φNext u)
    rw [hdiff] at hsand
    have htri : |F (φNext u)| ≤ |F (φ u)| + |inner ℝ (gradF (φ u)) (Δφ u)| +
        (L / 2) * ‖Δφ u‖ ^ 2 := by
      have habs : |F (φNext u)| - |F (φ u)| - |inner ℝ (gradF (φ u)) (Δφ u)| ≤
          |F (φNext u) - F (φ u) - inner ℝ (gradF (φ u)) (Δφ u)| := by
        have h1 : |F (φNext u)| ≤ |F (φNext u) - F (φ u)| + |F (φ u)| := by
          simpa using norm_add_le (F (φNext u) - F (φ u)) (F (φ u))
        have h2 : |F (φNext u) - F (φ u)| ≤
            |F (φNext u) - F (φ u) - inner ℝ (gradF (φ u)) (Δφ u)| +
              |inner ℝ (gradF (φ u)) (Δφ u)| := by
          simpa using norm_add_le
            (F (φNext u) - F (φ u) - inner ℝ (gradF (φ u)) (Δφ u))
            (inner ℝ (gradF (φ u)) (Δφ u))
        linarith
      linarith
    have hcs : |inner ℝ (gradF (φ u)) (Δφ u)| ≤ (‖gradF (φ u)‖ ^ 2 + ‖Δφ u‖ ^ 2) / 2 := by
      have h1 := norm_inner_le_norm (𝕜 := ℝ) (gradF (φ u)) (Δφ u)
      have h2 : ‖gradF (φ u)‖ * ‖Δφ u‖ ≤ (‖gradF (φ u)‖ ^ 2 + ‖Δφ u‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖gradF (φ u)‖ - ‖Δφ u‖)]
      simpa [Real.norm_eq_abs] using h1.trans h2
    rw [Real.norm_eq_abs]
    linarith
  have hQuad_bound : ∀ u : Ω,
      F (φNext u) ≤ F (φ u) + inner ℝ (gradF (φ u)) (Δφ u) + (L / 2) * ‖Δφ u‖ ^ 2 := fun u ↦ by
    have hdiff : φNext u - φ u = Δφ u := by
      ext d
      simp [φNext, Δφ, reptileMetaUpdate_def]
    have hdesc := hSmooth.apply_le_add_inner_add_div_norm_sq (φ u) (φNext u)
    rw [hdiff] at hdesc
    exact hdesc
  have hrhs_int : Integrable (fun u ↦
      F (φ u) + inner ℝ (gradF (φ u)) (Δφ u) + (L / 2) * ‖Δφ u‖ ^ 2) μ :=
    (hF_int.add hinner_int).add (hΔ_int2.const_mul (L / 2))
  have hcond_step1 :
      μ[fun u ↦ F (φNext u) | 𝒢] ≤ᵐ[μ]
        μ[fun u ↦ F (φ u) + inner ℝ (gradF (φ u)) (Δφ u) + (L / 2) * ‖Δφ u‖ ^ 2 | 𝒢] :=
    condExp_mono hFNext_int hrhs_int (Filter.Eventually.of_forall hQuad_bound)
  have hcond_F : μ[fun u ↦ F (φ u) | 𝒢] =ᵐ[μ] fun u ↦ F (φ u) :=
    condExp_of_aestronglyMeasurable' h𝒢
      (hSmooth.continuous.comp_aestronglyMeasurable hφ_meas) hF_int
  have hcond_add1 :=
    condExp_add (hF_int.add hinner_int) (hΔ_int2.const_mul (L / 2)) 𝒢
  have hcond_add2 := condExp_add hF_int hinner_int 𝒢
  have hcond_L2 :
      μ[fun u ↦ (L / 2) * ‖Δφ u‖ ^ 2 | 𝒢] =ᵐ[μ]
        (L / 2) • μ[fun u ↦ ‖Δφ u‖ ^ 2 | 𝒢] :=
    condExp_smul (L / 2) (fun u ↦ ‖Δφ u‖ ^ 2) 𝒢
  have hcond_inner_pull :=
    condExp_inner_of_aestronglyMeasurable_left h𝒢 hg_meas hg_int2 hΔ_int hΔ_int2
  have hcond_Δ : μ[Δφ | 𝒢] =ᵐ[μ] fun u ↦ βR • (-gradF (φ u) + bias u) := by
    have hsmul : μ[Δφ | 𝒢] =ᵐ[μ] βR • μ[rIdeal + eOTA | 𝒢] :=
      condExp_smul βR (rIdeal + eOTA) 𝒢
    have hadd : μ[rIdeal + eOTA | 𝒢] =ᵐ[μ] μ[rIdeal | 𝒢] + μ[eOTA | 𝒢] :=
      condExp_add hr_int he_int 𝒢
    filter_upwards [hsmul, hadd, hr_mean, he_mean] with u h1 h2 h3 h4
    simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, add_zero]
  have hΔ_sq_point : ∀ u : Ω,
      ‖Δφ u‖ ^ 2 ≤ 2 * βR ^ 2 * ‖rIdeal u‖ ^ 2 + 2 * βR ^ 2 * ‖eOTA u‖ ^ 2 := fun u ↦
    norm_sq_reptile_increment_le βR (rIdeal u) (eOTA u)
  have hΔ_sq_int_rhs :
      Integrable (fun u ↦ 2 * βR ^ 2 * ‖rIdeal u‖ ^ 2 + 2 * βR ^ 2 * ‖eOTA u‖ ^ 2) μ :=
    (hr_int2.const_mul (2 * βR ^ 2)).add (he_int2.const_mul (2 * βR ^ 2))
  have hcond_Δ_sq1 :
      μ[fun u ↦ ‖Δφ u‖ ^ 2 | 𝒢] ≤ᵐ[μ]
        μ[fun u ↦ 2 * βR ^ 2 * ‖rIdeal u‖ ^ 2 + 2 * βR ^ 2 * ‖eOTA u‖ ^ 2 | 𝒢] :=
    condExp_mono hΔ_int2 hΔ_sq_int_rhs (Filter.Eventually.of_forall hΔ_sq_point)
  have hcond_Δ_sq_add :=
    condExp_add (hr_int2.const_mul (2 * βR ^ 2)) (he_int2.const_mul (2 * βR ^ 2)) 𝒢
  have hcond_Δ_sq_r :=
    condExp_smul (μ := μ) (2 * βR ^ 2) (fun u ↦ ‖rIdeal u‖ ^ 2) 𝒢
  have hcond_Δ_sq_e :=
    condExp_smul (μ := μ) (2 * βR ^ 2) (fun u ↦ ‖eOTA u‖ ^ 2) 𝒢
  filter_upwards [hcond_step1, hcond_add1, hcond_add2, hcond_F, hcond_L2,
    hcond_inner_pull, hcond_Δ, hcond_Δ_sq1, hcond_Δ_sq_add, hcond_Δ_sq_r, hcond_Δ_sq_e,
    hBias_bound, hr_sq_bound, he_sq_bound] with
    u hs1 ha1 ha2 hF0 hL2 hin hΔm hΔsq1 hΔsqa hΔsqr hΔsqe hBbd hrsq hesq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hL2 hΔsqa hΔsqr hΔsqe
  change μ[fun u ↦ F (φNext u) | 𝒢] u ≤
    μ[((fun u ↦ F (φ u)) + fun u ↦ inner ℝ (gradF (φ u)) (Δφ u)) +
      fun x ↦ L / 2 * ‖Δφ x‖ ^ 2 | 𝒢] u at hs1
  rw [ha1, ha2, hF0, hL2, hin] at hs1
  change μ[fun u ↦ ‖Δφ u‖ ^ 2 | 𝒢] u ≤
    μ[(fun x ↦ 2 * βR ^ 2 * ‖rIdeal x‖ ^ 2) +
      fun x ↦ 2 * βR ^ 2 * ‖eOTA x‖ ^ 2 | 𝒢] u at hΔsq1
  rw [hΔsqa] at hΔsq1
  change μ[fun u ↦ ‖Δφ u‖ ^ 2 | 𝒢] u ≤
    μ[(2 * βR ^ 2) • fun u ↦ ‖rIdeal u‖ ^ 2 | 𝒢] u +
      μ[(2 * βR ^ 2) • fun u ↦ ‖eOTA u‖ ^ 2 | 𝒢] u at hΔsq1
  rw [hΔsqr, hΔsqe] at hΔsq1
  have hinner_le : inner ℝ (gradF (φ u)) (μ[Δφ | 𝒢] u) ≤
      -βR * (1 - κ / 2) * ‖gradF (φ u)‖ ^ 2 + reptileCoeff₂ κ * βR * Bhet u := by
    rw [hΔm]
    have hy := inner_grad_biased_step_le hβ hκ (gradF (φ u)) (bias u)
    have hcoeff2_nn : 0 ≤ βR / (2 * κ) := div_nonneg hβ (mul_nonneg two_pos.le hκ.le)
    have hbias_term : (βR / (2 * κ)) * ‖bias u‖ ^ 2 ≤ reptileCoeff₂ κ * βR * Bhet u := by
      have hmul := mul_le_mul_of_nonneg_left hBbd hcoeff2_nn
      have hrew : (βR / (2 * κ)) * Bhet u = reptileCoeff₂ κ * βR * Bhet u := by
        rw [reptileCoeff₂_def]
        ring
      linarith
    linarith
  have hΔ_sq_le : μ[fun u ↦ ‖Δφ u‖ ^ 2 | 𝒢] u ≤
      2 * βR ^ 2 * (G₁ * ‖gradF (φ u)‖ ^ 2 + σlocSq u) +
        2 * βR ^ 2 * (CBar * nmse u) := by
    have h2β2 : 0 ≤ 2 * βR ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hrsq h2β2
    have h2 := mul_le_mul_of_nonneg_left hesq h2β2
    linarith
  have hL2_le : (L / 2) * μ[fun u ↦ ‖Δφ u‖ ^ 2 | 𝒢] u ≤
      L * βR ^ 2 * G₁ * ‖gradF (φ u)‖ ^ 2 +
        reptileCoeff₃ L * βR ^ 2 * σlocSq u +
        reptileCoeff₄ L CBar * βR ^ 2 * nmse u := by
    have hL2_nn : 0 ≤ L / 2 := div_nonneg hL two_pos.le
    have hmul := mul_le_mul_of_nonneg_left hΔ_sq_le hL2_nn
    have hrew : (L / 2) * (2 * βR ^ 2 * (G₁ * ‖gradF (φ u)‖ ^ 2 + σlocSq u) +
        2 * βR ^ 2 * (CBar * nmse u)) =
      L * βR ^ 2 * G₁ * ‖gradF (φ u)‖ ^ 2 +
        reptileCoeff₃ L * βR ^ 2 * σlocSq u +
        reptileCoeff₄ L CBar * βR ^ 2 * nmse u := by
      rw [reptileCoeff₃_def, reptileCoeff₄_def]
      ring
    linarith
  have hcombine :
      F (φ u) + (-βR * (1 - κ / 2) * ‖gradF (φ u)‖ ^ 2 + reptileCoeff₂ κ * βR * Bhet u) +
        (L * βR ^ 2 * G₁ * ‖gradF (φ u)‖ ^ 2 +
          reptileCoeff₃ L * βR ^ 2 * σlocSq u +
          reptileCoeff₄ L CBar * βR ^ 2 * nmse u) =
      F (φ u)
        - reptileCoeff₁ βR κ L G₁ * ‖gradF (φ u)‖ ^ 2
        + reptileCoeff₂ κ * βR * Bhet u
        + reptileCoeff₃ L * βR ^ 2 * σlocSq u
        + reptileCoeff₄ L CBar * βR ^ 2 * nmse u := by
    rw [reptileCoeff₁_def]
    ring
  linarith

private lemma aestronglyMeasurable_finset_sum_rep {Ω β E : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E]
    (s : Finset β) (f : β → Ω → E)
    (hf : ∀ b ∈ s, AEStronglyMeasurable[m] (f b) μ) :
    AEStronglyMeasurable[m] (fun u ↦ ∑ b ∈ s, f b u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | @insert b t hbt ih =>
    have heq : (fun u ↦ ∑ x ∈ insert b t, f x u) = fun u ↦ f b u + ∑ x ∈ t, f x u := by
      ext u
      exact Finset.sum_insert hbt
    rw [heq]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma aestronglyMeasurable_div_real_rep {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable[m] f μ) (hg : AEStronglyMeasurable[m] g μ) :
    AEStronglyMeasurable[m] (fun u ↦ f u / g u) μ := by
  have hmk : Measurable[m] (fun u ↦ hf.mk f u / hg.mk g u) :=
    hf.stronglyMeasurable_mk.measurable.div hg.stronglyMeasurable_mk.measurable
  exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
    (by filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with u hu1 hu2; rw [hu1, hu2])

private lemma aestronglyMeasurable_div_complex_rep {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {f g : Ω → ℂ}
    (hf : AEStronglyMeasurable[m] f μ) (hg : AEStronglyMeasurable[m] g μ) :
    AEStronglyMeasurable[m] (fun u ↦ f u / g u) μ := by
  have hmk : Measurable[m] (fun u ↦ hf.mk f u / hg.mk g u) :=
    hf.stronglyMeasurable_mk.measurable.div hg.stronglyMeasurable_mk.measurable
  exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
    (by filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with u hu1 hu2; rw [hu1, hu2])

private lemma aestronglyMeasurable_finset_inf'_rep {Ω β : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    (s : Finset β) (hs : s.Nonempty) (f : β → Ω → ℝ)
    (hf : ∀ b ∈ s, AEStronglyMeasurable[m] (f b) μ) :
    AEStronglyMeasurable[m] (fun u ↦ s.inf' hs (fun b ↦ f b u)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => cases Finset.not_nonempty_empty hs
  | @insert b t hbt ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun u ↦ (insert b t).inf' hs (fun x ↦ f x u)) =
          fun u ↦ min (f b u) (t.inf' ht (fun x ↦ f x u)) := by
        ext u
        exact Finset.inf'_insert ht _
      rw [heq]
      have ha := hf b (Finset.mem_insert_self b t)
      have hb := ih ht fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
      have hmk : Measurable[m] (fun u ↦ min (ha.mk (f b) u) (hb.mk _ u)) :=
        ha.stronglyMeasurable_mk.measurable.min hb.stronglyMeasurable_mk.measurable
      exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
        (by filter_upwards [ha.ae_eq_mk, hb.ae_eq_mk] with u hu1 hu2; rw [hu1, hu2])
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte
      simpa using hf b (Finset.mem_insert_self b ∅)

private lemma aestronglyMeasurable_inv_real_rep {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[m] f μ) :
    AEStronglyMeasurable[m] (fun u ↦ (f u)⁻¹) μ := by
  have hmk : Measurable[m] (fun u ↦ (hf.mk f u)⁻¹) :=
    hf.stronglyMeasurable_mk.measurable.inv
  exact hmk.stronglyMeasurable.aestronglyMeasurable.congr
    (hf.ae_eq_mk.mono fun u hu ↦ by dsimp only; rw [hu])

private lemma aestronglyMeasurable_otaErrorReal {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ m₀)
    {D K : ℕ} [NeZero K] (Pt : ℝ)
    {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    {c cHat : Ω → Fin K → ℂ} {noise : Ω → EuclideanSpace ℂ (Fin D)}
    (hω : AEStronglyMeasurable[ℋ] ω μ)
    (hdw : AEStronglyMeasurable[ℋ] dw μ)
    (hc : AEStronglyMeasurable[ℋ] c μ)
    (hcHat : AEStronglyMeasurable[ℋ] cHat μ)
    (hnoise : AEStronglyMeasurable[m₀] noise μ) :
    AEStronglyMeasurable[m₀]
      (fun u ↦ otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u)) μ := by
  have hdw_coord : ∀ (k : Fin K) (i : Fin D), AEStronglyMeasurable[ℋ] (fun u ↦ dw u k i) μ :=
    fun k i ↦ (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) i).comp_aestronglyMeasurable
      ((continuous_apply k).comp_aestronglyMeasurable hdw)
  have hmean : ∀ k : Fin K, AEStronglyMeasurable[ℋ] (fun u ↦ updateMean (dw u k)) μ := fun k ↦ by
    simp_rw [updateMean_def, div_eq_mul_inv]
    exact (aestronglyMeasurable_finset_sum_rep Finset.univ (fun i u ↦ dw u k i)
      fun i _ ↦ hdw_coord k i).mul_const _
  have hstd : ∀ k : Fin K, AEStronglyMeasurable[ℋ] (fun u ↦ updateStd (dw u k)) μ := fun k ↦ by
    simp_rw [updateStd_def, updateVariance_def, div_eq_mul_inv]
    have hvar : AEStronglyMeasurable[ℋ]
        (fun u ↦ (∑ i : Fin D, (dw u k i - updateMean (dw u k)) ^ 2) * (D : ℝ)⁻¹) μ :=
      (aestronglyMeasurable_finset_sum_rep Finset.univ
        (fun i u ↦ (dw u k i - updateMean (dw u k)) ^ 2) fun i _ ↦
          ((hdw_coord k i).sub (hmean k)).pow 2).mul_const _
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hvar
  have hη : AEStronglyMeasurable[ℋ]
      (fun u ↦ aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k))) μ := by
    simp_rw [aircompRecoveryScale_def, userRecoveryScale_def]
    refine aestronglyMeasurable_finset_inf'_rep Finset.univ Finset.univ_nonempty
      (fun k u ↦ Pt * ‖cHat u k‖ ^ 2 / ((ω u k) ^ 2 * (updateStd (dw u k)) ^ 2)) fun k _ ↦ ?_
    have hcHatk := (continuous_apply k).comp_aestronglyMeasurable hcHat
    have hωk := (continuous_apply k).comp_aestronglyMeasurable hω
    exact aestronglyMeasurable_div_real_rep
      (aestronglyMeasurable_const.mul ((continuous_norm.pow 2).comp_aestronglyMeasurable hcHatk))
      ((hωk.pow 2).mul ((hstd k).pow 2))
  have hre_coord : ∀ d : Fin D, AEStronglyMeasurable[m₀]
      (fun u ↦ otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u) d) μ := by
    intro d
    simp only [otaErrorReal_apply, otaError_def, idealWeightedUpdate_apply]
    have hnoise_d : AEStronglyMeasurable[m₀] (fun u ↦ noise u d) μ :=
      (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℂ) d).comp_aestronglyMeasurable hnoise
    have hsum_y : AEStronglyMeasurable[m₀] (fun u ↦ ∑ k : Fin K,
        c u k * transmitEqualizer (ω u k)
          (aircompRecoveryScale Pt (cHat u) (ω u) (fun j ↦ updateStd (dw u j)))
          (updateStd (dw u k)) (cHat u k) * (normalizedSymbol (dw u k) d : ℂ)) μ := by
      refine aestronglyMeasurable_finset_sum_rep Finset.univ _ fun k _ ↦ ?_
      have hck := ((continuous_apply k).comp_aestronglyMeasurable hc).mono hℋ
      have hcHatk := ((continuous_apply k).comp_aestronglyMeasurable hcHat).mono hℋ
      have hωk := ((continuous_apply k).comp_aestronglyMeasurable hω).mono hℋ
      have hp : AEStronglyMeasurable[m₀] (fun u ↦ transmitEqualizer (ω u k)
          (aircompRecoveryScale Pt (cHat u) (ω u) (fun j ↦ updateStd (dw u j)))
          (updateStd (dw u k)) (cHat u k)) μ := by
        simp_rw [transmitEqualizer_def]
        have h1 : AEStronglyMeasurable[m₀] (fun u ↦
            ((ω u k * Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
              (fun j ↦ updateStd (dw u j))) * updateStd (dw u k) : ℝ) : ℂ)) μ :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((hωk.mul (Real.continuous_sqrt.comp_aestronglyMeasurable (hη.mono hℋ))).mul
              ((hstd k).mono hℋ))
        have h2 : AEStronglyMeasurable[m₀]
            (fun u ↦ star (cHat u k) / ((‖cHat u k‖ ^ 2 : ℝ) : ℂ)) μ :=
          aestronglyMeasurable_div_complex_rep
            (continuous_star.comp_aestronglyMeasurable hcHatk)
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              ((continuous_norm.pow 2).comp_aestronglyMeasurable hcHatk))
        exact h1.mul h2
      have hs : AEStronglyMeasurable[m₀] (fun u ↦ (normalizedSymbol (dw u k) d : ℂ)) μ := by
        simp_rw [normalizedSymbol_apply]
        exact Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_div_real_rep
            (((hdw_coord k d).sub (hmean k)).mono hℋ) ((hstd k).mono hℋ))
      exact (hck.mul hp).mul hs
    have hinv : AEStronglyMeasurable[m₀] (fun u ↦
        ((Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
          (fun j ↦ updateStd (dw u j))))⁻¹ : ℂ)) μ := by
      have h1 : AEStronglyMeasurable[m₀] (fun u ↦
          (((Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
            (fun j ↦ updateStd (dw u j))))⁻¹ : ℝ) : ℂ)) μ :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_inv_real_rep
            (Real.continuous_sqrt.comp_aestronglyMeasurable (hη.mono hℋ)))
      simpa only [Complex.ofReal_inv] using h1
    have hmu : AEStronglyMeasurable[m₀]
        (fun u ↦ ((∑ k : Fin K, ω u k * updateMean (dw u k) : ℝ) : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_finset_sum_rep Finset.univ _ fun k _ ↦
          (((continuous_apply k).comp_aestronglyMeasurable hω).mul (hmean k)).mono hℋ)
    have hideal : AEStronglyMeasurable[m₀]
        (fun u ↦ ((∑ k : Fin K, ω u k * dw u k d : ℝ) : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_finset_sum_rep Finset.univ _ fun k _ ↦
          (((continuous_apply k).comp_aestronglyMeasurable hω).mul (hdw_coord k d)).mono hℋ)
    exact Complex.continuous_re.comp_aestronglyMeasurable
      (((hinv.mul (hsum_y.add hnoise_d)).add hmu).sub hideal)
  have hvec : AEStronglyMeasurable[m₀] (fun u ↦
      ∑ d : Fin D, (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single d (1 : ℝ)))
        (otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u) d)) μ :=
    aestronglyMeasurable_finset_sum_rep Finset.univ _ fun d _ ↦
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single d (1 : ℝ))).continuous.comp_aestronglyMeasurable (hre_coord d)
  have heq : (fun u ↦ ∑ d : Fin D, (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single d (1 : ℝ)))
      (otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u) d)) =
      fun u ↦ otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u) := by
    ext u d'
    have hproj : (∑ d : Fin D, (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single d (1 : ℝ)))
        (otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u) d)) d' =
      ∑ d : Fin D, ((ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single d (1 : ℝ)))
        (otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u) d)) d' :=
      map_sum (EuclideanSpace.proj d' : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ) _ Finset.univ
    rw [hproj]
    simp [ContinuousLinearMap.toSpanSingleton_apply, PiLp.single_apply]
  exact heq ▸ hvec

/-- **End-to-End Lemma 1 + Theorem 1 Coupling** (`eq:lemma1_uni` + `eq:cond1`, Section IV.A):
Instantiating the OTA perturbation in `theorem1_oneStep_condExp_descent` with the real-projected
AirComp error `otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u)` and Lemma 1's uniform
constant `CBar = lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma` yields the explicit
`proxyNmse` descent bound. -/
theorem theorem1_ota_oneStep_condExp_descent {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ m₀)
    {D K : ℕ} (hD : 0 < D) [NeZero K]
    {Pt σnSq ωBar Cchat Cgamma S_lb L G₁ βR κ : ℝ}
    (hPt : 0 < Pt) (hσ : 0 < σnSq) (hSlb : 0 < S_lb)
    (hL : 0 ≤ L) (hβ : 0 ≤ βR) (hκ : 0 < κ)
    {F : EuclideanSpace ℝ (Fin D) → ℝ} {gradF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hSmooth : TauCeti.HasLipschitzGrad L F gradF)
    {φ rIdeal bias : Ω → EuclideanSpace ℝ (Fin D)}
    {Bhet σlocSq : Ω → ℝ}
    {ω : Ω → Fin K → ℝ} {dw : Ω → Fin K → EuclideanSpace ℝ (Fin D)}
    {c cHat : Ω → Fin K → ℂ} {noise : Ω → EuclideanSpace ℂ (Fin D)}
    (hφ_meas : AEStronglyMeasurable[ℋ] φ μ)
    (hr_meas : AEStronglyMeasurable[m₀] rIdeal μ)
    (hω_meas : AEStronglyMeasurable[ℋ] ω μ)
    (hdw_meas : AEStronglyMeasurable[ℋ] dw μ)
    (hc_meas : AEStronglyMeasurable[ℋ] c μ)
    (hcHat_meas : AEStronglyMeasurable[ℋ] cHat μ)
    (hpos : ∀ᵐ u ∂μ, ∀ k : Fin K, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ cHat u k ≠ 0)
    (hnoise_mean : μ[noise | ℋ] =ᵐ[μ] 0)
    (hnoise_sq : μ[fun u ↦ ‖noise u‖ ^ 2 | ℋ] =ᵐ[μ] fun _ ↦ (D : ℝ) * σnSq)
    (hnoise_int : Integrable noise μ)
    (hnoise_int2 : Integrable (fun u ↦ ‖noise u‖ ^ 2) μ)
    (hscaled_int2 : Integrable (fun u ↦
      ‖(Real.sqrt (aircompRecoveryScale Pt (cHat u) (ω u)
        (fun k ↦ updateStd (dw u k))))⁻¹ • noise u‖ ^ 2) μ)
    (heOTA_int2 : Integrable (fun u ↦ ‖otaError Pt (ω u) (dw u) (c u) (cHat u) (noise u)‖ ^ 2) μ)
    (hbd : ∀ᵐ u ∂μ,
      (∑ k : Fin K, ‖cHat u k‖ ^ 2 ≤ Cchat) ∧
      (∑ k : Fin K, ‖misalignmentCoeff (c u k) (cHat u k)‖ ^ 2 ≤ Cgamma) ∧
      S_lb ≤ ∑ k : Fin K, ω u k ∧
      ∑ k : Fin K, ω u k ≤ (K : ℝ) * ωBar)
    (hF_int : Integrable (fun u ↦ F (φ u)) μ)
    (hg_int2 : Integrable (fun u ↦ ‖gradF (φ u)‖ ^ 2) μ)
    (hr_int2 : Integrable (fun u ↦ ‖rIdeal u‖ ^ 2) μ)
    (hr_mean : μ[rIdeal | ℋ] =ᵐ[μ] fun u ↦ -gradF (φ u) + bias u)
    (heReal_mean : μ[fun u ↦ otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u) | ℋ] =ᵐ[μ] 0)
    (hBias_bound : ∀ᵐ u ∂μ, ‖bias u‖ ^ 2 ≤ Bhet u)
    (hr_sq_bound : μ[fun u ↦ ‖rIdeal u‖ ^ 2 | ℋ] ≤ᵐ[μ]
      fun u ↦ G₁ * ‖gradF (φ u)‖ ^ 2 + σlocSq u) :
    let CBar := lemma1UniformCoeff D K ωBar Pt σnSq Cchat Cgamma
    let nmse := fun u ↦ proxyNmse σnSq Pt
      (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
      (∑ k : Fin K, ω u k)
    let eReal := fun u ↦ otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise u)
    μ[fun u ↦ F (reptileMetaUpdate (φ u) βR (rIdeal u + eReal u)) | ℋ] ≤ᵐ[μ]
      fun u ↦ F (φ u)
        - reptileCoeff₁ βR κ L G₁ * ‖gradF (φ u)‖ ^ 2
        + reptileCoeff₂ κ * βR * Bhet u
        + reptileCoeff₃ L * βR ^ 2 * σlocSq u
        + reptileCoeff₄ L CBar * βR ^ 2 * nmse u := by
  intro CBar nmse eReal
  have heReal_meas : AEStronglyMeasurable[m₀] eReal μ :=
    aestronglyMeasurable_otaErrorReal hℋ Pt hω_meas hdw_meas hc_meas hcHat_meas
      hnoise_int.aestronglyMeasurable
  have heReal_int2 : Integrable (fun u ↦ ‖eReal u‖ ^ 2) μ := by
    refine heOTA_int2.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable heReal_meas) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_otaErrorReal_le Pt (ω u) (dw u) (c u) (cHat u) (noise u)
  have hL1 := lemma1_realPart_uniform_condExp_le hℋ hD hPt hσ hSlb hω_meas hdw_meas
    hc_meas hcHat_meas hpos hnoise_mean hnoise_sq hnoise_int hnoise_int2 hscaled_int2
    heOTA_int2 hbd
  exact theorem1_oneStep_condExp_descent hℋ hL hβ hκ hSmooth hφ_meas hr_meas heReal_meas
    hF_int hg_int2 hr_int2 heReal_int2 hr_mean
    heReal_mean hBias_bound hr_sq_bound hL1

/-! ### Multi-Round Telescoping Stationarity Bound and Asymptotic Behavior -/

/-- **Theorem 1 Telescoping Stationarity Bound** (`app:theorem1` display `(851)`):
Summing the one-step conditional descent inequality over `r = 0, ..., R - 1` (`R ≥ 1`), taking
total expectation, and using `F ≥ F_inf` and `c₁ > 0` yields
`(1 / R) ∑_{r=0}^{R-1} E‖∇F(φ^r)‖_2^2 ≤ (E[F(φ^0)] - F_inf) / (c₁ R)
  + (c₂ β_R / (c₁ R)) ∑_{r=0}^{R-1} E[B_het^r]
  + (c₃ β_R^2 / (c₁ R)) ∑_{r=0}^{R-1} E[σ_loc^{2,r}]
  + (c₄ β_R^2 / (c₁ R)) ∑_{r=0}^{R-1} E[NMSE_proxy^r]`. -/
theorem theorem1_stationarity_sum_bound {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ r, 𝒢 r ≤ m₀)
    {D R : ℕ} (hR : 0 < R)
    {c₁ c₂ c₃ c₄ βR Finf : ℝ} (hc₁ : 0 < c₁)
    {F : EuclideanSpace ℝ (Fin D) → ℝ} {gradF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φ : ℕ → Ω → EuclideanSpace ℝ (Fin D)}
    {Bhet σlocSq nmse : ℕ → Ω → ℝ}
    (hFinf : ∀ x : EuclideanSpace ℝ (Fin D), Finf ≤ F x)
    (hF_int : ∀ r : ℕ, Integrable (fun u ↦ F (φ r u)) μ)
    (hg_int2 : ∀ r : ℕ, Integrable (fun u ↦ ‖gradF (φ r u)‖ ^ 2) μ)
    (hB_int : ∀ r : ℕ, Integrable (Bhet r) μ)
    (hσ_int : ∀ r : ℕ, Integrable (σlocSq r) μ)
    (hnmse_int : ∀ r : ℕ, Integrable (nmse r) μ)
    (hstep : ∀ r : ℕ,
      μ[fun u ↦ F (φ (r + 1) u) | 𝒢 r] ≤ᵐ[μ]
        fun u ↦ F (φ r u)
          - c₁ * ‖gradF (φ r u)‖ ^ 2
          + c₂ * βR * Bhet r u
          + c₃ * βR ^ 2 * σlocSq r u
          + c₄ * βR ^ 2 * nmse r u) :
    (1 / (R : ℝ)) * ∑ r ∈ Finset.range R, ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ ≤
      ((∫ u, F (φ 0 u) ∂μ) - Finf) / (c₁ * (R : ℝ))
        + (c₂ * βR / (c₁ * (R : ℝ))) * ∑ r ∈ Finset.range R, ∫ u, Bhet r u ∂μ
        + (c₃ * βR ^ 2 / (c₁ * (R : ℝ))) * ∑ r ∈ Finset.range R, ∫ u, σlocSq r u ∂μ
        + (c₄ * βR ^ 2 / (c₁ * (R : ℝ))) * ∑ r ∈ Finset.range R, ∫ u, nmse r u ∂μ := by
  have hone_step_exp : ∀ r : ℕ,
      c₁ * ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ ≤
        ((∫ u, F (φ r u) ∂μ) - (∫ u, F (φ (r + 1) u) ∂μ))
          + c₂ * βR * ∫ u, Bhet r u ∂μ
          + c₃ * βR ^ 2 * ∫ u, σlocSq r u ∂μ
          + c₄ * βR ^ 2 * ∫ u, nmse r u ∂μ := by
    intro r
    have hrhs_int : Integrable (fun u ↦
        F (φ r u)
          - c₁ * ‖gradF (φ r u)‖ ^ 2
          + c₂ * βR * Bhet r u
          + c₃ * βR ^ 2 * σlocSq r u
          + c₄ * βR ^ 2 * nmse r u) μ :=
      ((((hF_int r).sub ((hg_int2 r).const_mul c₁)).add ((hB_int r).const_mul (c₂ * βR))).add
        ((hσ_int r).const_mul (c₃ * βR ^ 2))).add ((hnmse_int r).const_mul (c₄ * βR ^ 2))
    have hint_le : ∫ u, μ[fun v ↦ F (φ (r + 1) v) | 𝒢 r] u ∂μ ≤
        ∫ u, (F (φ r u)
          - c₁ * ‖gradF (φ r u)‖ ^ 2
          + c₂ * βR * Bhet r u
          + c₃ * βR ^ 2 * σlocSq r u
          + c₄ * βR ^ 2 * nmse r u) ∂μ :=
      integral_mono_ae integrable_condExp hrhs_int (hstep r)
    rw [integral_condExp (h𝒢 r)] at hint_le
    have hsplit :
        ∫ u, (F (φ r u)
          - c₁ * ‖gradF (φ r u)‖ ^ 2
          + c₂ * βR * Bhet r u
          + c₃ * βR ^ 2 * σlocSq r u
          + c₄ * βR ^ 2 * nmse r u) ∂μ =
        (∫ u, F (φ r u) ∂μ)
          - c₁ * ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ
          + c₂ * βR * ∫ u, Bhet r u ∂μ
          + c₃ * βR ^ 2 * ∫ u, σlocSq r u ∂μ
          + c₄ * βR ^ 2 * ∫ u, nmse r u ∂μ := by
      have h1 := integral_add
        ((((hF_int r).sub ((hg_int2 r).const_mul c₁)).add ((hB_int r).const_mul (c₂ * βR))).add
          ((hσ_int r).const_mul (c₃ * βR ^ 2)))
        ((hnmse_int r).const_mul (c₄ * βR ^ 2))
      have h2 := integral_add
        (((hF_int r).sub ((hg_int2 r).const_mul c₁)).add ((hB_int r).const_mul (c₂ * βR)))
        ((hσ_int r).const_mul (c₃ * βR ^ 2))
      have h3 := integral_add
        ((hF_int r).sub ((hg_int2 r).const_mul c₁))
        ((hB_int r).const_mul (c₂ * βR))
      have h4 := integral_sub (hF_int r) ((hg_int2 r).const_mul c₁)
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
      rw [h1, h2, h3, h4, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul]
    linarith
  have hsum :
      c₁ * ∑ r ∈ Finset.range R, ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ ≤
        ((∫ u, F (φ 0 u) ∂μ) - (∫ u, F (φ R u) ∂μ))
          + c₂ * βR * ∑ r ∈ Finset.range R, ∫ u, Bhet r u ∂μ
          + c₃ * βR ^ 2 * ∑ r ∈ Finset.range R, ∫ u, σlocSq r u ∂μ
          + c₄ * βR ^ 2 * ∑ r ∈ Finset.range R, ∫ u, nmse r u ∂μ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.range R) ↦ hone_step_exp r
    have htele :
        ∑ r ∈ Finset.range R, ((∫ u, F (φ r u) ∂μ) - (∫ u, F (φ (r + 1) u) ∂μ)) =
          (∫ u, F (φ 0 u) ∂μ) - (∫ u, F (φ R u) ∂μ) :=
      Finset.sum_range_sub' (fun r ↦ ∫ u, F (φ r u) ∂μ) R
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, htele] at hsum_le
    exact hsum_le
  have hFinf_exp : Finf ≤ ∫ u, F (φ R u) ∂μ := by
    have hconst : ∫ _ : Ω, Finf ∂μ = Finf := by simp
    calc
      Finf = ∫ _ : Ω, Finf ∂μ := hconst.symm
      _ ≤ ∫ u, F (φ R u) ∂μ :=
        integral_mono (integrable_const Finf) (hF_int R) (fun u ↦ hFinf (φ R u))
  have hc₁R : 0 < c₁ * (R : ℝ) := mul_pos hc₁ (Nat.cast_pos.mpr hR)
  have hdiv :
      (c₁ * ∑ r ∈ Finset.range R, ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ) / (c₁ * (R : ℝ)) ≤
        (((∫ u, F (φ 0 u) ∂μ) - Finf)
          + c₂ * βR * ∑ r ∈ Finset.range R, ∫ u, Bhet r u ∂μ
          + c₃ * βR ^ 2 * ∑ r ∈ Finset.range R, ∫ u, σlocSq r u ∂μ
          + c₄ * βR ^ 2 * ∑ r ∈ Finset.range R, ∫ u, nmse r u ∂μ) / (c₁ * (R : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) hc₁R.le
  have hleft :
      (c₁ * ∑ r ∈ Finset.range R, ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ) / (c₁ * (R : ℝ)) =
        (1 / (R : ℝ)) * ∑ r ∈ Finset.range R, ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ := by
    have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
    have hR_ne : (R : ℝ) ≠ 0 := (Nat.cast_pos.mpr hR).ne'
    field_simp [hc₁_ne, hR_ne]
  have hright :
      (((∫ u, F (φ 0 u) ∂μ) - Finf)
        + c₂ * βR * ∑ r ∈ Finset.range R, ∫ u, Bhet r u ∂μ
        + c₃ * βR ^ 2 * ∑ r ∈ Finset.range R, ∫ u, σlocSq r u ∂μ
        + c₄ * βR ^ 2 * ∑ r ∈ Finset.range R, ∫ u, nmse r u ∂μ) / (c₁ * (R : ℝ)) =
      ((∫ u, F (φ 0 u) ∂μ) - Finf) / (c₁ * (R : ℝ))
        + (c₂ * βR / (c₁ * (R : ℝ))) * ∑ r ∈ Finset.range R, ∫ u, Bhet r u ∂μ
        + (c₃ * βR ^ 2 / (c₁ * (R : ℝ))) * ∑ r ∈ Finset.range R, ∫ u, σlocSq r u ∂μ
        + (c₄ * βR ^ 2 / (c₁ * (R : ℝ))) * ∑ r ∈ Finset.range R, ∫ u, nmse r u ∂μ := by
    ring
  linarith

/-- **Asymptotic Decay of the Initial-Gap Term** (`arxiv.tex:871`):
As `R → ∞`, `(E[F(φ^0)] - F_inf) / (c₁ R) → 0`. -/
theorem theorem1_asymptotic_vanish_initial_gap (EF0 Finf c₁ : ℝ) :
    Tendsto (fun R : ℕ ↦ (EF0 - Finf) / (c₁ * (R : ℝ))) atTop (𝓝 0) := by
  have hrew : (fun R : ℕ ↦ (EF0 - Finf) / (c₁ * (R : ℝ))) =
      fun R : ℕ ↦ ((EF0 - Finf) / c₁) * ((R : ℝ)⁻¹) := by
    ext R
    ring
  rw [hrew]
  simpa using tendsto_const_nhds.mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- **Vanishing-Disturbance Stationary Convergence** (`arxiv.tex:871`):
If the time-averaged heterogeneity, local stochasticity, and OTA distortion averages converge to
`0` as `R → ∞`, then the time-averaged expected squared gradient norm converges to `0`. -/
theorem theorem1_vanish_when_disturbances_vanish
    {gradAvg hetAvg locAvg nmseAvg : ℕ → ℝ}
    {EF0 Finf c₁ c₂ c₃ c₄ βR : ℝ}
    (hnonneg : ∀ R : ℕ, 0 ≤ gradAvg R)
    (hbound : ∀ R : ℕ, 0 < R →
      gradAvg R ≤ (EF0 - Finf) / (c₁ * (R : ℝ))
        + (c₂ * βR / c₁) * hetAvg R
        + (c₃ * βR ^ 2 / c₁) * locAvg R
        + (c₄ * βR ^ 2 / c₁) * nmseAvg R)
    (hhet : Tendsto hetAvg atTop (𝓝 0))
    (hloc : Tendsto locAvg atTop (𝓝 0))
    (hnmse : Tendsto nmseAvg atTop (𝓝 0)) :
    Tendsto gradAvg atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℕ ↦
      (EF0 - Finf) / (c₁ * (R : ℝ))
        + (c₂ * βR / c₁) * hetAvg R
        + (c₃ * βR ^ 2 / c₁) * locAvg R
        + (c₄ * βR ^ 2 / c₁) * nmseAvg R) atTop (𝓝 0) := by
    have h0 := theorem1_asymptotic_vanish_initial_gap EF0 Finf c₁
    have h1 := (tendsto_const_nhds (x := c₂ * βR / c₁)).mul hhet
    have h2 := (tendsto_const_nhds (x := c₃ * βR ^ 2 / c₁)).mul hloc
    have h3 := (tendsto_const_nhds (x := c₄ * βR ^ 2 / c₁)).mul hnmse
    simpa using ((h0.add h1).add h2).add h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ ↦ (0 : ℝ))
    tendsto_const_nhds hlim
    (Eventually.of_forall hnonneg)
    (eventually_atTop.mpr ⟨1, fun R hR ↦ hbound R (Nat.succ_le_iff.mp hR)⟩)

/-- **OTA Neighborhood Monotonicity in Worst-User Reliability `η^r`** (`arxiv.tex:871`):
Because `NMSE_proxy^r` decreases as `η^r` increases, improving worst-user reliability `η₁ ≤ η₂`
strictly tightens the OTA-induced neighborhood contribution in Theorem 1. -/
theorem theorem1_ota_neighborhood_antitone_in_eta
    {c₁ c₄ βR σnSq Pt η₁ η₂ sumWeights : ℝ}
    (hc₁ : 0 < c₁) (hc₄ : 0 ≤ c₄) (hσ : 0 ≤ σnSq) (hPt : 0 ≤ Pt)
    (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) (hS : sumWeights ≠ 0) :
    (c₄ * βR ^ 2 / c₁) * proxyNmse σnSq Pt η₂ sumWeights ≤
      (c₄ * βR ^ 2 / c₁) * proxyNmse σnSq Pt η₁ sumWeights := by
  have hcoeff : 0 ≤ c₄ * βR ^ 2 / c₁ :=
    div_nonneg (mul_nonneg hc₄ (sq_nonneg βR)) hc₁.le
  exact mul_le_mul_of_nonneg_left
    (proxyNmse_antitone_in_eta hσ hPt hη₁ hη hS) hcoeff

/-! ### Concrete Non-Vacuous Joint Stochastic Witness -/

/-- Concrete non-vacuous stochastic witness (with `D = 2`, `K = 2`, `L = 1`, `G₁ = 1`, `κ = 1`,
`β_R = 1 / 4`, `c₁ = 1 / 16 > 0`, nonzero initial gradient `‖∇F(φ^0)‖ = 1 > 0`, and complex
Gaussian AirComp noise) satisfying all hypotheses and conclusions of
`theorem1_ota_oneStep_condExp_descent` and `theorem1_stationarity_sum_bound` for every round
`r : ℕ` and horizon `R > 0`. -/
theorem exists_theorem1_joint_witness :
    ∃ (μ : Measure ((Fin 2 × Fin 2 × Bool) → ℝ)) (_ : IsProbabilityMeasure μ)
      (ℋ : ℕ → MeasurableSpace ((Fin 2 × Fin 2 × Bool) → ℝ))
      (_ : ∀ r, ℋ r ≤ MeasurableSpace.pi)
      (Pt σnSq ωBar Cchat Cgamma S_lb L G₁ βR κ Finf : ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → ((Fin 2 × Fin 2 × Bool) → ℝ) → EuclideanSpace ℝ (Fin 2))
      (rIdeal : ℕ → ((Fin 2 × Fin 2 × Bool) → ℝ) → EuclideanSpace ℝ (Fin 2))
      (Bhet σlocSq : ℕ → ((Fin 2 × Fin 2 × Bool) → ℝ) → ℝ)
      (ω : ((Fin 2 × Fin 2 × Bool) → ℝ) → Fin 2 → ℝ)
      (dw : ((Fin 2 × Fin 2 × Bool) → ℝ) → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (c cHat : ((Fin 2 × Fin 2 × Bool) → ℝ) → Fin 2 → ℂ)
      (noise : ℕ → ((Fin 2 × Fin 2 × Bool) → ℝ) → EuclideanSpace ℂ (Fin 2)),
      0 < Pt ∧ 0 < σnSq ∧ 0 < S_lb ∧ 0 < L ∧ 0 < G₁ ∧ 0 < κ ∧ κ < 2 ∧ 0 < βR ∧
      0 < reptileCoeff₁ βR κ L G₁ ∧
      TauCeti.HasLipschitzGrad L F gradF ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Finf ≤ F x) ∧
      (∀ u, gradF (φ 0 u) ≠ 0) ∧
      (∀ r u, φ (r + 1) u = reptileMetaUpdate (φ r u) βR
        (rIdeal r u + otaErrorReal Pt (ω u) (dw u) (c u) (cHat u) (noise r u))) ∧
      (∀ r : ℕ,
        μ[fun u ↦ F (φ (r + 1) u) | ℋ r] ≤ᵐ[μ]
          fun u ↦ F (φ r u)
            - reptileCoeff₁ βR κ L G₁ * ‖gradF (φ r u)‖ ^ 2
            + reptileCoeff₂ κ * βR * Bhet r u
            + reptileCoeff₃ L * βR ^ 2 * σlocSq r u
            + reptileCoeff₄ L (lemma1UniformCoeff 2 2 ωBar Pt σnSq Cchat Cgamma) *
                βR ^ 2 * proxyNmse σnSq Pt
                  (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
                  (∑ k : Fin 2, ω u k)) ∧
      (∀ R : ℕ, 0 < R →
        (1 / (R : ℝ)) * ∑ r ∈ Finset.range R, ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ ≤
          ((∫ u, F (φ 0 u) ∂μ) - Finf) / (reptileCoeff₁ βR κ L G₁ * (R : ℝ))
            + (reptileCoeff₂ κ * βR / (reptileCoeff₁ βR κ L G₁ * (R : ℝ))) *
                ∑ r ∈ Finset.range R, ∫ u, Bhet r u ∂μ
            + (reptileCoeff₃ L * βR ^ 2 / (reptileCoeff₁ βR κ L G₁ * (R : ℝ))) *
                ∑ r ∈ Finset.range R, ∫ u, σlocSq r u ∂μ
            + (reptileCoeff₄ L (lemma1UniformCoeff 2 2 ωBar Pt σnSq Cchat Cgamma) * βR ^ 2 /
                (reptileCoeff₁ βR κ L G₁ * (R : ℝ))) *
                ∑ _ ∈ Finset.range R, ∫ u, proxyNmse σnSq Pt
                  (aircompRecoveryScale Pt (cHat u) (ω u) (fun k ↦ updateStd (dw u k)))
                  (∑ k : Fin 2, ω u k) ∂μ) := by
  let Idx := Fin 2 × Fin 2 × Bool
  let Ω := Idx → ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Idx ↦ ProbabilityTheory.gaussianReal 0 1)
  have hprob : IsProbabilityMeasure μ :=
    show IsProbabilityMeasure (Measure.pi (fun _ : Fin 2 × Fin 2 × Bool ↦
      ProbabilityTheory.gaussianReal 0 1)) from inferInstance
  let S : Fin 2 → Finset Idx := fun i ↦ ({i} : Finset (Fin 2)) ×ˢ (Finset.univ ×ˢ Finset.univ)
  let T : ℕ → Finset Idx := fun r ↦
    (Finset.univ.filter fun j : Fin 2 ↦ j.1 < r) ×ˢ (Finset.univ ×ˢ Finset.univ)
  let projS : ∀ i : Fin 2, Ω → (S i → ℝ) := fun i u idx ↦ u idx.1
  let projT : ∀ r : ℕ, Ω → (T r → ℝ) := fun r u idx ↦ u idx.1
  let mInnov : Fin 2 → MeasurableSpace Ω := fun i ↦
    MeasurableSpace.comap (projS i) MeasurableSpace.pi
  let ℋ : ℕ → MeasurableSpace Ω := fun r ↦ MeasurableSpace.comap (projT r) MeasurableSpace.pi
  have hmInnov_le : ∀ i : Fin 2, mInnov i ≤ MeasurableSpace.pi := fun i ↦
    (Measurable.of_eval fun idx : S i ↦ measurable_pi_apply idx.1).comap_le
  have hℋ_le : ∀ r : ℕ, ℋ r ≤ MeasurableSpace.pi := fun r ↦
    (Measurable.of_eval fun idx : T r ↦ measurable_pi_apply idx.1).comap_le
  have hindep : ∀ (i : Fin 2) (r : ℕ), i.1 = r → ProbabilityTheory.Indep (mInnov i) (ℋ r) μ := by
    intro i r hir
    have hdisj : Disjoint (S i) (T r) := by
      refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
      have hi1 : idx.1 = i := by
        simpa [S] using (Finset.mem_product.mp h1).1
      have hi2 : idx.1.1 < r := by
        simpa [T] using (Finset.mem_product.mp h2).1
      omega
    have hpi : ProbabilityTheory.iIndepFun
        (fun (idx : Fin 2 × Fin 2 × Bool) (u : (Fin 2 × Fin 2 × Bool) → ℝ) ↦ u idx)
        (Measure.pi (fun _ : Fin 2 × Fin 2 × Bool ↦ ProbabilityTheory.gaussianReal 0 1)) :=
      ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin 2 × Fin 2 × Bool ↦ ProbabilityTheory.gaussianReal 0 1)
        (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    exact hpi.indepFun_finset (S i) (T r) hdisj (fun idx ↦ measurable_pi_apply idx)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  have hSmooth : TauCeti.HasLipschitzGrad 1 F gradF := TauCeti.hasLipschitzGrad_half_norm_sq
  let ω₀ : Fin 2 → ℝ := fun _ ↦ 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 1]
  let dw₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
  let c₀ : Fin 2 → ℂ := fun _ ↦ 1
  let ω : Ω → Fin 2 → ℝ := fun _ ↦ ω₀
  let dw : Ω → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ dw₀
  let c : Ω → Fin 2 → ℂ := fun _ ↦ c₀
  let noise : ℕ → Ω → EuclideanSpace ℂ (Fin 2) := fun r u ↦
    if hr : r < 2 then
      WithLp.toLp 2 (fun d : Fin 2 ↦
        (u (⟨r, hr⟩, d, true) : ℂ) + (u (⟨r, hr⟩, d, false) : ℂ) * Complex.I)
    else 0
  have hnoise_pos : ∀ (r : ℕ) (hr : r < 2) (u : Ω) (d : Fin 2),
      noise r u d = (u (⟨r, hr⟩, d, true) : ℂ) + (u (⟨r, hr⟩, d, false) : ℂ) * Complex.I := by
    intro r hr u d
    simp only [noise, dite_eq_left hr, WithLp.ofLp_toLp]
  have hnoise_neg : ∀ (r : ℕ) (hr : ¬ r < 2), noise r = 0 := by
    intro r hr
    ext u d
    simp only [noise, dite_eq_right hr, Pi.zero_apply, WithLp.ofLp_zero]
  let eReal : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun r u ↦
    otaErrorReal 1 (ω u) (dw u) (c u) (c u) (noise r u)
  let φ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let φ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (fun _ ↦ φ₀)
      (fun r φr u ↦ reptileMetaUpdate (φr u) (1 / 4 : ℝ) (-φr u + eReal r u))
  let rIdeal : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun r u ↦ -φ r u
  let bias : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let Bhet : ℕ → Ω → ℝ := fun _ _ ↦ 0
  let σlocSq : ℕ → Ω → ℝ := fun _ _ ↦ 0
  have hmean_v₀ : updateMean v₀ = 0 := by
    rw [updateMean_def, Fin.sum_univ_two]
    norm_num [v₀]
  have hvar_v₀ : updateVariance v₀ = 1 := by
    rw [updateVariance_def, hmean_v₀, Fin.sum_univ_two]
    norm_num [v₀]
  have hstd_v₀ : updateStd v₀ = 1 := by
    rw [updateStd_def, hvar_v₀, Real.sqrt_one]
  have hη_eq : ∀ u : Ω,
      aircompRecoveryScale 1 (c u) (ω u) (fun k ↦ updateStd (dw u k)) = 1 := fun u ↦ by
    rw [aircompRecoveryScale_def]
    have hconst : ∀ k : Fin 2, userRecoveryScale 1 (c₀ k) (ω₀ k) (updateStd (dw₀ k)) = 1 :=
      fun k ↦ by
        rw [userRecoveryScale_def]
        norm_num [ω₀, dw₀, c₀, hstd_v₀]
    simp only [ω, dw, c, hconst]
    exact Finset.inf'_const Finset.univ_nonempty 1
  have hpos : ∀ᵐ u ∂μ, ∀ k : Fin 2, 0 < ω u k ∧ 0 < updateStd (dw u k) ∧ c u k ≠ 0 :=
    Filter.Eventually.of_forall fun _ _ ↦ ⟨one_pos, by rw [hstd_v₀]; exact one_pos, one_ne_zero⟩
  have heReal_eq_noise : ∀ (r : ℕ) (u : Ω),
      eReal r u = WithLp.toLp 2 (fun d : Fin 2 ↦ (noise r u d).re) := by
    intro r u
    ext d
    simp only [eReal, otaErrorReal_apply, otaError_def]
    have hperf := otaError_perfect_csi_eq_noise (η := 1) one_pos ω₀ dw₀
      (fun _ ↦ one_ne_zero) (fun _ ↦ by rw [hstd_v₀]; exact one_pos) (noise r u)
    dsimp only at hperf
    have hηu : aircompRecoveryScale 1 c₀ ω₀ (fun k ↦ updateStd (dw₀ k)) = 1 := hη_eq u
    simp only [ω, dw, c, hηu, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul] at hperf ⊢
    rw [hperf]
  have hcoord_sq_int : ∀ idx : Idx, Integrable (fun u : Ω ↦ (u idx) ^ 2) μ := fun idx ↦ by
    have hmp := measurePreserving_eval (fun _ : Idx ↦ ProbabilityTheory.gaussianReal 0 1) idx
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
        (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    exact (hmp.integrable_comp hsq.aestronglyMeasurable).2 hsq
  have hcoord_mean : ∀ idx : Idx, ∫ u : Ω, u idx ∂μ = 0 := fun idx ↦ by
    have hmp := measurePreserving_eval (fun _ : Idx ↦ ProbabilityTheory.gaussianReal 0 1) idx
    have hint_map : ∫ x : ℝ, x ∂(μ.map (Function.eval idx)) = ∫ u : Ω, u idx ∂μ :=
      integral_map (measurable_pi_apply idx).aemeasurable aestronglyMeasurable_id
    rw [← hint_map, hmp.map_eq]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hcoord_sq_mean : ∀ idx : Idx, ∫ u : Ω, (u idx) ^ 2 ∂μ = 1 := fun idx ↦ by
    have hmp := measurePreserving_eval (fun _ : Idx ↦ ProbabilityTheory.gaussianReal 0 1) idx
    have hint_map : ∫ x : ℝ, x ^ 2 ∂(μ.map (Function.eval idx)) = ∫ u : Ω, (u idx) ^ 2 ∂μ :=
      integral_map (measurable_pi_apply idx).aemeasurable (by fun_prop)
    rw [← hint_map, hmp.map_eq]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hmemS : ∀ (i d : Fin 2) (b : Bool), (i, d, b) ∈ S i := fun i d b ↦
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self i,
      Finset.mem_product.mpr ⟨Finset.mem_univ d, Finset.mem_univ b⟩⟩
  have hnoise_sm : ∀ (r : ℕ) (hr : r < 2), StronglyMeasurable[mInnov ⟨r, hr⟩] (noise r) := by
    intro r hr
    let i : Fin 2 := ⟨r, hr⟩
    let f : (S i → ℝ) → EuclideanSpace ℂ (Fin 2) := fun v ↦
      WithLp.toLp 2 (fun d : Fin 2 ↦
        (v ⟨(i, d, true), hmemS i d true⟩ : ℂ) +
          (v ⟨(i, d, false), hmemS i d false⟩ : ℂ) * Complex.I)
    have hf_cont : Continuous f := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
      (continuous_pi fun _ ↦ (Complex.continuous_ofReal.comp (continuous_apply _)).add
        ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const))
    have heq : noise r = f ∘ projS i := by
      ext u d; rw [hnoise_pos r hr]; rfl
    rw [heq]
    exact (hf_cont.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have heReal_sm : ∀ (r : ℕ) (hr : r < 2), StronglyMeasurable[mInnov ⟨r, hr⟩] (eReal r) := by
    intro r hr
    let i : Fin 2 := ⟨r, hr⟩
    let f : (S i → ℝ) → EuclideanSpace ℝ (Fin 2) := fun v ↦
      WithLp.toLp 2 (fun d : Fin 2 ↦ v ⟨(i, d, true), hmemS i d true⟩)
    have hf_cont : Continuous f :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_apply _)
    have heq : eReal r = f ∘ projS i := by
      ext u d
      rw [heReal_eq_noise, WithLp.ofLp_toLp, hnoise_pos r hr]
      simp [f, projS, i]
    rw [heq]
    exact (hf_cont.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hnoise_sq_eq : ∀ (r : ℕ) (hr : r < 2) (u : Ω), ‖noise r u‖ ^ 2 =
      ∑ d : Fin 2, ((u (⟨r, hr⟩, d, true)) ^ 2 + (u (⟨r, hr⟩, d, false)) ^ 2) := fun r hr u ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnoise_pos r hr]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.ofReal_im, zero_sub, neg_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  have hnoise_int2 : ∀ r : ℕ, Integrable (fun u ↦ ‖noise r u‖ ^ 2) μ := by
    intro r
    by_cases hr : r < 2
    · simp_rw [hnoise_sq_eq r hr]
      exact integrable_finsetSum _ fun d _ ↦
        (hcoord_sq_int (⟨r, hr⟩, d, true)).add (hcoord_sq_int (⟨r, hr⟩, d, false))
    · rw [hnoise_neg r hr]; simp
  have hnoise_int : ∀ r : ℕ, Integrable (noise r) μ := by
    intro r
    by_cases hr : r < 2
    · exact ((memLp_two_iff_integrable_sq_norm
        ((hnoise_sm r hr).mono (hmInnov_le ⟨r, hr⟩)).aestronglyMeasurable).mpr
        (hnoise_int2 r)).integrable one_le_two
    · rw [hnoise_neg r hr]; exact integrable_zero _ _ _
  have hnoise_mean : ∀ (r : ℕ) (hr : r < 2), μ[noise r | ℋ r] =ᵐ[μ] 0 := by
    intro r hr
    refine (MeasureTheory.condExp_indep_eq (hmInnov_le ⟨r, hr⟩) (hℋ_le r)
      (hnoise_sm r hr) (hindep ⟨r, hr⟩ r rfl)).trans (Filter.Eventually.of_forall fun _ ↦ ?_)
    refine PiLp.ext fun d ↦ Complex.ext ?_ ?_
    · have hre := (Complex.reCLM.comp
          ((EuclideanSpace.proj d : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
            ℝ)).integral_comp_comm (hnoise_int r)
      change ∫ u : Ω, (noise r u d).re ∂μ = ((∫ u : Ω, noise r u ∂μ) d).re at hre
      have hcoord : (fun u : Ω ↦ (noise r u d).re) = fun u ↦ u (⟨r, hr⟩, d, true) := by
        ext u; rw [hnoise_pos r hr]; simp
      change ((∫ u, noise r u ∂μ) d).re = 0
      rw [← hre, hcoord, hcoord_mean (⟨r, hr⟩, d, true)]
    · have him := (Complex.imCLM.comp
          ((EuclideanSpace.proj d : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
            ℝ)).integral_comp_comm (hnoise_int r)
      change ∫ u : Ω, (noise r u d).im ∂μ = ((∫ u : Ω, noise r u ∂μ) d).im at him
      have hcoord : (fun u : Ω ↦ (noise r u d).im) = fun u ↦ u (⟨r, hr⟩, d, false) := by
        ext u; rw [hnoise_pos r hr]; simp
      change ((∫ u, noise r u ∂μ) d).im = 0
      rw [← him, hcoord, hcoord_mean (⟨r, hr⟩, d, false)]
  have hnoise_sq_mean : ∀ (r : ℕ) (hr : r < 2),
      μ[fun u ↦ ‖noise r u‖ ^ 2 | ℋ r] =ᵐ[μ] fun _ ↦ (2 : ℝ) * 2 := by
    intro r hr
    refine (MeasureTheory.condExp_indep_eq (hmInnov_le ⟨r, hr⟩) (hℋ_le r)
      ((continuous_norm.pow 2).comp_stronglyMeasurable (hnoise_sm r hr))
      (hindep ⟨r, hr⟩ r rfl)).trans (Filter.Eventually.of_forall fun _ ↦ ?_)
    change ∫ u : Ω, (fun v ↦ ‖noise r v‖ ^ 2) u ∂μ = (2 : ℝ) * 2
    rw [funext (hnoise_sq_eq r hr), integral_finsetSum
      (f := fun (d : Fin 2) (u : Ω) ↦ (u (⟨r, hr⟩, d, true)) ^ 2 + (u (⟨r, hr⟩, d, false)) ^ 2)
      Finset.univ (fun d _ ↦
        (hcoord_sq_int (⟨r, hr⟩, d, true)).add (hcoord_sq_int (⟨r, hr⟩, d, false)))]
    have hsum : ∑ d : Fin 2,
        ∫ u : Ω, ((u (⟨r, hr⟩, d, true)) ^ 2 + (u (⟨r, hr⟩, d, false)) ^ 2) ∂μ =
        ∑ d : Fin 2, ((1 : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_add (hcoord_sq_int (⟨r, hr⟩, d, true)) (hcoord_sq_int (⟨r, hr⟩, d, false)),
        hcoord_sq_mean (⟨r, hr⟩, d, true), hcoord_sq_mean (⟨r, hr⟩, d, false)]
    rw [hsum]; norm_num
  have hscaled_int2 : ∀ r : ℕ, Integrable (fun u ↦
      ‖(Real.sqrt (aircompRecoveryScale 1 (c u) (ω u)
        (fun k ↦ updateStd (dw u k))))⁻¹ • noise r u‖ ^ 2) μ := fun r ↦ by
    simpa [hη_eq] using hnoise_int2 r
  have heOTA_int2 : ∀ r : ℕ,
      Integrable (fun u ↦ ‖otaError 1 (ω u) (dw u) (c u) (c u) (noise r u)‖ ^ 2) μ := by
    intro r
    have heq : (fun u ↦ ‖otaError 1 (ω u) (dw u) (c u) (c u) (noise r u)‖ ^ 2) =
        fun u ↦ ‖noise r u‖ ^ 2 := by
      ext u; rw [otaError_def]
      have hperf := otaError_perfect_csi_eq_noise (η := 1) one_pos ω₀ dw₀
        (fun _ ↦ one_ne_zero) (fun _ ↦ by rw [hstd_v₀]; exact one_pos) (noise r u)
      dsimp only at hperf
      have hηu : aircompRecoveryScale 1 c₀ ω₀ (fun k ↦ updateStd (dw₀ k)) = 1 := hη_eq u
      simp only [ω, dw, c, hηu, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul] at hperf ⊢
      rw [hperf]
    rw [heq]; exact hnoise_int2 r
  have heReal_int : ∀ r : ℕ, Integrable (eReal r) μ := by
    intro r
    have heReal_meas : AEStronglyMeasurable[MeasurableSpace.pi] (eReal r) μ := by
      by_cases hr : r < 2
      · exact ((heReal_sm r hr).mono (hmInnov_le ⟨r, hr⟩)).aestronglyMeasurable
      · have heq : eReal r = 0 := by ext u d; rw [heReal_eq_noise, hnoise_neg r hr]; simp
        rw [heq]; exact stronglyMeasurable_const.aestronglyMeasurable
    refine (hnoise_int r).norm.mono' heReal_meas ?_
    filter_upwards with u
    have hsq : ‖eReal r u‖ ^ 2 ≤ ‖noise r u‖ ^ 2 := by
      rw [heReal_eq_noise, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, sq]
      exact Complex.re_sq_le_normSq (noise r u d)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have heReal_mean : ∀ (r : ℕ) (hr : r < 2), μ[eReal r | ℋ r] =ᵐ[μ] 0 := by
    intro r hr
    refine (MeasureTheory.condExp_indep_eq (hmInnov_le ⟨r, hr⟩) (hℋ_le r)
      (heReal_sm r hr) (hindep ⟨r, hr⟩ r rfl)).trans (Filter.Eventually.of_forall fun _ ↦ ?_)
    refine PiLp.ext fun d ↦ ?_
    have hproj := ((EuclideanSpace.proj d :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).integral_comp_comm (heReal_int r)
    change ∫ u : Ω, eReal r u d ∂μ = (∫ u : Ω, eReal r u ∂μ) d at hproj
    have hcoord : (fun u : Ω ↦ eReal r u d) = fun u ↦ u (⟨r, hr⟩, d, true) := by
      ext u; rw [heReal_eq_noise, WithLp.ofLp_toLp, hnoise_pos r hr]; simp
    change (∫ u : Ω, eReal r u ∂μ) d = 0
    rw [← hproj, hcoord, hcoord_mean (⟨r, hr⟩, d, true)]
  have hT_sub : ∀ r : ℕ, T r ⊆ T (r + 1) := by
    intro r idx hidx
    have h1 : idx.1.1 < r := (Finset.mem_filter.mp (Finset.mem_product.mp hidx).1).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      (Finset.mem_product.mp hidx).2⟩
  have hφ_ind : ∀ r : ℕ,
      (∀ u : Ω, ‖φ r u‖ ^ 2 ≤ (4 : ℝ) ^ r * (1 + ∑ idx : T r, (u idx.1) ^ 2)) ∧
      StronglyMeasurable[ℋ r] (φ r) ∧
      Integrable (fun u ↦ ‖φ r u‖ ^ 2) μ := by
    intro r
    induction r with
    | zero =>
      have hnorm0 : ∀ u : Ω, ‖φ 0 u‖ ^ 2 ≤ (4 : ℝ) ^ 0 * (1 + ∑ idx : T 0, (u idx.1) ^ 2) := by
        intro u
        have h1 : ‖φ₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [φ₀]
        change ‖φ₀‖ ^ 2 ≤ _
        rw [h1, pow_zero, one_mul]
        have hsum_nn : 0 ≤ ∑ idx : T 0, (u idx.1) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      exact ⟨hnorm0, stronglyMeasurable_const,
        by change Integrable (fun _ : Ω ↦ ‖φ₀‖ ^ 2) μ; exact integrable_const _⟩
    | succ r ih =>
      have hstep_eq : ∀ u : Ω, φ (r + 1) u = (3 / 4 : ℝ) • φ r u + (1 / 4 : ℝ) • eReal r u := by
        intro u; ext d
        change (φ r u + (1 / 4 : ℝ) • (-φ r u + eReal r u)) d =
          ((3 / 4 : ℝ) • φ r u + (1 / 4 : ℝ) • eReal r u) d
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      have hℋ_mono : ℋ r ≤ ℋ (r + 1) := by
        let restr : (T (r + 1) → ℝ) → (T r → ℝ) := fun v idx ↦ v ⟨idx.1, hT_sub r idx.2⟩
        have hrestr_meas : Measurable restr := Measurable.of_eval fun idx ↦ measurable_pi_apply _
        have hcomp : projT r = restr ∘ projT (r + 1) := rfl
        rw [show ℋ r = MeasurableSpace.comap (projT r) MeasurableSpace.pi from rfl,
          hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hrestr_meas.comap_le
      have heReal_sm_next : StronglyMeasurable[ℋ (r + 1)] (eReal r) := by
        by_cases hr : r < 2
        · have hsub : S ⟨r, hr⟩ ⊆ T (r + 1) := by
            intro idx hidx
            have hi1 : idx.1 = ⟨r, hr⟩ := Finset.mem_singleton.mp (Finset.mem_product.mp hidx).1
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi1]⟩,
              (Finset.mem_product.mp hidx).2⟩
          let restr : (T (r + 1) → ℝ) → (S ⟨r, hr⟩ → ℝ) := fun v idx ↦ v ⟨idx.1, hsub idx.2⟩
          have hrestr_meas : Measurable restr := Measurable.of_eval fun idx ↦ measurable_pi_apply _
          have hcomp : projS ⟨r, hr⟩ = restr ∘ projT (r + 1) := rfl
          have hm_le : mInnov ⟨r, hr⟩ ≤ ℋ (r + 1) := by
            rw [show mInnov ⟨r, hr⟩ =
              MeasurableSpace.comap (projS ⟨r, hr⟩) MeasurableSpace.pi from rfl,
              hcomp, ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono hrestr_meas.comap_le
          exact (heReal_sm r hr).mono hm_le
        · have heq : eReal r = 0 := by ext u d; rw [heReal_eq_noise, hnoise_neg r hr]; simp
          rw [heq]; exact stronglyMeasurable_const
      have hsm_next : StronglyMeasurable[ℋ (r + 1)] (φ (r + 1)) := by
        have heq : φ (r + 1) = fun u ↦ (3 / 4 : ℝ) • φ r u + (1 / 4 : ℝ) • eReal r u :=
          funext hstep_eq
        rw [heq]
        exact ((ih.2.1.mono hℋ_mono).const_smul (3 / 4 : ℝ)).add
          (heReal_sm_next.const_smul (1 / 4 : ℝ))
      have heReal_sq_le : ∀ u : Ω, ‖eReal r u‖ ^ 2 ≤ ∑ idx : T (r + 1), (u idx.1) ^ 2 := by
        intro u
        by_cases hr : r < 2
        · rw [heReal_eq_noise, PiLp.norm_sq_eq_of_L2]
          simp_rw [hnoise_pos r hr]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.I_im, mul_one, Complex.ofReal_im, zero_sub, neg_zero, add_zero,
            Real.norm_eq_abs, sq_abs]
          let emb : Fin 2 ↪ T (r + 1) :=
            ⟨fun d ↦ ⟨(⟨r, hr⟩, d, true), Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self r⟩,
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩,
              fun d₁ d₂ h ↦ by
                have := congr_arg (fun x : T (r + 1) ↦ x.1.2.1) h
                simpa using this⟩
          change ∑ d : Fin 2, (u (emb d).1) ^ 2 ≤ ∑ idx : T (r + 1), (u idx.1) ^ 2
          rw [← Finset.sum_map (f := fun x : T (r + 1) ↦ (u x.1) ^ 2) Finset.univ emb]
          exact Finset.sum_le_univ_sum_of_nonneg
            (f := fun x : T (r + 1) ↦ (u x.1) ^ 2) (fun _ ↦ sq_nonneg _)
        · have heq : eReal r u = 0 := by ext d; rw [heReal_eq_noise, hnoise_neg r hr]; simp
          rw [heq, norm_zero]; norm_num
          exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hT_mono_sum : ∀ u : Ω,
          ∑ idx : T r, (u idx.1) ^ 2 ≤ ∑ idx : T (r + 1), (u idx.1) ^ 2 := by
        intro u
        let emb : T r ↪ T (r + 1) :=
          ⟨fun idx ↦ ⟨idx.1, hT_sub r idx.2⟩,
            fun a b h ↦ Subtype.ext (congr_arg (Subtype.val : T (r + 1) → Idx) h)⟩
        change ∑ idx : T r, (u (emb idx).1) ^ 2 ≤ ∑ idx : T (r + 1), (u idx.1) ^ 2
        rw [← Finset.sum_map (f := fun x : T (r + 1) ↦ (u x.1) ^ 2) Finset.univ emb]
        exact Finset.sum_le_univ_sum_of_nonneg
          (f := fun x : T (r + 1) ↦ (u x.1) ^ 2) (fun _ ↦ sq_nonneg _)
      have hnorm_next : ∀ u : Ω,
          ‖φ (r + 1) u‖ ^ 2 ≤ (4 : ℝ) ^ (r + 1) * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2) := by
        intro u
        rw [hstep_eq]
        have htri : ‖(3 / 4 : ℝ) • φ r u + (1 / 4 : ℝ) • eReal r u‖ ≤
            (3 / 4 : ℝ) * ‖φ r u‖ + (1 / 4 : ℝ) * ‖eReal r u‖ := by
          calc
            ‖(3 / 4 : ℝ) • φ r u + (1 / 4 : ℝ) • eReal r u‖
                ≤ ‖(3 / 4 : ℝ) • φ r u‖ + ‖(1 / 4 : ℝ) • eReal r u‖ := norm_add_le _ _
            _ = (3 / 4 : ℝ) * ‖φ r u‖ + (1 / 4 : ℝ) * ‖eReal r u‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
        have hsq1 : ‖(3 / 4 : ℝ) • φ r u + (1 / 4 : ℝ) • eReal r u‖ ^ 2 ≤
            2 * ‖φ r u‖ ^ 2 + ‖eReal r u‖ ^ 2 := by
          have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖φ r u‖ - ‖eReal r u‖), sq_nonneg ‖φ r u‖, sq_nonneg ‖eReal r u‖]
        have hih_u := (ih.1 u).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (hT_mono_sum u) 1) (by positivity))
        have hpow4 : (4 : ℝ) ^ (r + 1) = 4 * (4 : ℝ) ^ r := by ring
        have h4r_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        have h4e : ‖eReal r u‖ ^ 2 ≤ (4 : ℝ) ^ r * ‖eReal r u‖ ^ 2 := by
          nlinarith [sq_nonneg ‖eReal r u‖]
        have h4S : (4 : ℝ) ^ r * ‖eReal r u‖ ^ 2 ≤
            (4 : ℝ) ^ r * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2) :=
          mul_le_mul_of_nonneg_left ((heReal_sq_le u).trans (by linarith)) (by positivity)
        have h2φ : 2 * ‖φ r u‖ ^ 2 ≤
            2 * ((4 : ℝ) ^ r * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hih_u zero_le_two
        have h4r_nn : 0 ≤ (4 : ℝ) ^ r * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2) := by
          have : 0 ≤ ∑ idx : T (r + 1), (u idx.1) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          positivity
        calc
          ‖(3 / 4 : ℝ) • φ r u + (1 / 4 : ℝ) • eReal r u‖ ^ 2
              ≤ 2 * ‖φ r u‖ ^ 2 + ‖eReal r u‖ ^ 2 := hsq1
          _ ≤ 2 * ((4 : ℝ) ^ r * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2)) +
                (4 : ℝ) ^ r * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2) := by linarith
          _ ≤ 4 * ((4 : ℝ) ^ r * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2)) := by linarith
          _ = (4 : ℝ) ^ (r + 1) * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2) := by
                rw [hpow4]; ring
      have hint_next : Integrable (fun u ↦ ‖φ (r + 1) u‖ ^ 2) μ := by
        have hdom : Integrable (fun u : Ω ↦
            (4 : ℝ) ^ (r + 1) * (1 + ∑ idx : T (r + 1), (u idx.1) ^ 2)) μ :=
          ((integrable_const (1 : ℝ)).add
            (integrable_finsetSum _ fun idx _ ↦ hcoord_sq_int idx.1)).const_mul _
        refine hdom.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable
          (hsm_next.mono (hℋ_le (r + 1))).aestronglyMeasurable) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hnorm_next u
      exact ⟨hnorm_next, hsm_next, hint_next⟩
  have hbd : ∀ᵐ u ∂μ,
      (∑ k : Fin 2, ‖c u k‖ ^ 2 ≤ (2 : ℝ)) ∧
      (∑ k : Fin 2, ‖misalignmentCoeff (c u k) (c u k)‖ ^ 2 ≤ (0 : ℝ)) ∧
      (1 : ℝ) ≤ ∑ k : Fin 2, ω u k ∧
      ∑ k : Fin 2, ω u k ≤ (2 : ℝ) * 1 := by
    refine Filter.Eventually.of_forall fun _ ↦ ⟨?_, ?_, ?_, ?_⟩
    · simp [c, c₀]
    · simp [c, c₀, misalignmentCoeff_self one_ne_zero]
    · simp [ω, ω₀]
    · simp [ω, ω₀]
  have hnmse_const : (fun u ↦ proxyNmse 2 1
      (aircompRecoveryScale 1 (c u) (ω u) (fun k ↦ updateStd (dw u k)))
      (∑ k : Fin 2, ω u k)) = fun _ ↦ (1 / 2 : ℝ) := by
    ext u
    rw [hη_eq u, proxyNmse_def]
    norm_num [ω, ω₀]
  have hnmse_int : Integrable (fun u ↦ proxyNmse 2 1
      (aircompRecoveryScale 1 (c u) (ω u) (fun k ↦ updateStd (dw u k)))
      (∑ k : Fin 2, ω u k)) μ := by
    rw [hnmse_const]
    exact integrable_const _
  have hstep_all : ∀ r : ℕ,
      μ[fun u ↦ F (φ (r + 1) u) | ℋ r] ≤ᵐ[μ]
        fun u ↦ F (φ r u)
          - reptileCoeff₁ (1 / 4) 1 1 1 * ‖gradF (φ r u)‖ ^ 2
          + reptileCoeff₂ 1 * (1 / 4) * Bhet r u
          + reptileCoeff₃ 1 * (1 / 4 : ℝ) ^ 2 * σlocSq r u
          + reptileCoeff₄ 1 (lemma1UniformCoeff 2 2 1 1 2 2 0) *
              (1 / 4 : ℝ) ^ 2 * proxyNmse 2 1
                (aircompRecoveryScale 1 (c u) (ω u) (fun k ↦ updateStd (dw u k)))
                (∑ k : Fin 2, ω u k) := by
    intro r
    have hφ_meas : AEStronglyMeasurable[ℋ r] (φ r) μ := (hφ_ind r).2.1.aestronglyMeasurable
    have hr_meas : AEStronglyMeasurable[MeasurableSpace.pi] (rIdeal r) μ :=
      ((hφ_ind r).2.1.mono (hℋ_le r)).neg.aestronglyMeasurable
    have hF_int : Integrable (fun u ↦ F (φ r u)) μ := (hφ_ind r).2.2.div_const 2
    have hg_int2 : Integrable (fun u ↦ ‖gradF (φ r u)‖ ^ 2) μ := (hφ_ind r).2.2
    have hr_int2 : Integrable (fun u ↦ ‖rIdeal r u‖ ^ 2) μ := by
      simpa [rIdeal] using (hφ_ind r).2.2
    have hr_mean : μ[rIdeal r | ℋ r] =ᵐ[μ] fun u ↦ -gradF (φ r u) + bias r u := by
      have hsm : StronglyMeasurable[ℋ r] (rIdeal r) := (hφ_ind r).2.1.neg
      have hr_int : Integrable (rIdeal r) μ :=
        ((memLp_two_iff_integrable_sq_norm hr_meas).mpr hr_int2).integrable one_le_two
      refine (condExp_of_stronglyMeasurable (hℋ_le r) hsm hr_int).eventuallyEq.trans ?_
      filter_upwards with u
      simp [rIdeal, gradF, bias]
    have hr_sq_bound : μ[fun u ↦ ‖rIdeal r u‖ ^ 2 | ℋ r] ≤ᵐ[μ]
        fun u ↦ (1 : ℝ) * ‖gradF (φ r u)‖ ^ 2 + σlocSq r u := by
      have hsm : StronglyMeasurable[ℋ r] (fun u ↦ ‖rIdeal r u‖ ^ 2) :=
        (continuous_norm.pow 2).comp_stronglyMeasurable (hφ_ind r).2.1.neg
      refine (condExp_of_stronglyMeasurable (hℋ_le r) hsm hr_int2).eventuallyEq.trans_le ?_
      filter_upwards with u
      simp [rIdeal, gradF, σlocSq]
    by_cases hr : r < 2
    · exact theorem1_ota_oneStep_condExp_descent (hℋ_le r) (by norm_num) one_pos (by norm_num)
        one_pos zero_le_one (by norm_num) zero_lt_one hSmooth hφ_meas hr_meas
        stronglyMeasurable_const.aestronglyMeasurable stronglyMeasurable_const.aestronglyMeasurable
        stronglyMeasurable_const.aestronglyMeasurable stronglyMeasurable_const.aestronglyMeasurable
        hpos (hnoise_mean r hr) (hnoise_sq_mean r hr) (hnoise_int r) (hnoise_int2 r)
        (hscaled_int2 r) (heOTA_int2 r) hbd hF_int hg_int2 hr_int2
        hr_mean (heReal_mean r hr)
        (Filter.Eventually.of_forall fun _ ↦ by simp [bias, Bhet]) hr_sq_bound
    · have heZero : eReal r = 0 := by
        ext u d
        rw [heReal_eq_noise, hnoise_neg r hr]
        simp
      have he_meas : AEStronglyMeasurable[MeasurableSpace.pi] (eReal r) μ := by
        rw [heZero]
        exact stronglyMeasurable_const.aestronglyMeasurable
      have he_int2 : Integrable (fun u ↦ ‖eReal r u‖ ^ 2) μ := by
        simp [heZero]
      have he_mean0 : μ[eReal r | ℋ r] =ᵐ[μ] 0 := by
        rw [heZero]
        exact (condExp_zero (μ := μ) (m := ℋ r)).eventuallyEq
      have he_sq0 : μ[fun u ↦ ‖eReal r u‖ ^ 2 | ℋ r] ≤ᵐ[μ]
          fun u ↦ lemma1UniformCoeff 2 2 1 1 2 2 0 *
            proxyNmse 2 1
              (aircompRecoveryScale 1 (c u) (ω u) (fun k ↦ updateStd (dw u k)))
              (∑ k : Fin 2, ω u k) := by
        have hlhs : (fun u ↦ ‖eReal r u‖ ^ 2) = (0 : Ω → ℝ) := by
          ext u
          simp [heZero]
        rw [hlhs]
        refine (condExp_zero (μ := μ) (m := ℋ r)).eventuallyEq.trans_le ?_
        filter_upwards with u
        simp only [Pi.zero_apply]
        rw [congr_fun hnmse_const u]
        have hC_nn : 0 ≤ lemma1UniformCoeff 2 2 1 1 2 2 0 :=
          lemma1UniformCoeff_nonneg 2 2 1 zero_le_one (by norm_num) (by norm_num) le_rfl
        positivity
      exact theorem1_oneStep_condExp_descent (hℋ_le r) zero_le_one (by norm_num) zero_lt_one
        hSmooth hφ_meas hr_meas he_meas hF_int hg_int2 hr_int2 he_int2
        hr_mean he_mean0
        (Filter.Eventually.of_forall fun _ ↦ by simp [bias, Bhet]) hr_sq_bound he_sq0
  have hc1_pos : 0 < reptileCoeff₁ (1 / 4) 1 1 1 :=
    reptileCoeff₁_pos zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hstat_all : ∀ R : ℕ, 0 < R →
      (1 / (R : ℝ)) * ∑ r ∈ Finset.range R, ∫ u, ‖gradF (φ r u)‖ ^ 2 ∂μ ≤
        ((∫ u, F (φ 0 u) ∂μ) - (0 : ℝ)) / (reptileCoeff₁ (1 / 4) 1 1 1 * (R : ℝ))
          + (reptileCoeff₂ 1 * (1 / 4) / (reptileCoeff₁ (1 / 4) 1 1 1 * (R : ℝ))) *
              ∑ r ∈ Finset.range R, ∫ u, Bhet r u ∂μ
          + (reptileCoeff₃ 1 * (1 / 4 : ℝ) ^ 2 / (reptileCoeff₁ (1 / 4) 1 1 1 * (R : ℝ))) *
              ∑ r ∈ Finset.range R, ∫ u, σlocSq r u ∂μ
          + (reptileCoeff₄ 1 (lemma1UniformCoeff 2 2 1 1 2 2 0) * (1 / 4 : ℝ) ^ 2 /
              (reptileCoeff₁ (1 / 4) 1 1 1 * (R : ℝ))) *
              ∑ r ∈ Finset.range R, ∫ u, proxyNmse 2 1
                (aircompRecoveryScale 1 (c u) (ω u) (fun k ↦ updateStd (dw u k)))
                (∑ k : Fin 2, ω u k) ∂μ := fun R hR ↦
    theorem1_stationarity_sum_bound hℋ_le hR hc1_pos
      (fun x ↦ div_nonneg (sq_nonneg ‖x‖) two_pos.le)
      (fun r ↦ (hφ_ind r).2.2.div_const 2) (fun r ↦ (hφ_ind r).2.2)
      (fun _ ↦ integrable_const 0) (fun _ ↦ integrable_const 0)
      (fun _ ↦ hnmse_int) hstep_all
  refine ⟨μ, hprob, ℋ, hℋ_le, 1, 2, 1, 2, 0, 1, 1, 1, 1 / 4, 1, 0,
    F, gradF, φ, rIdeal, Bhet, σlocSq, ω, dw, c, c, noise,
    one_pos, by norm_num, one_pos, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, hc1_pos, hSmooth, fun x ↦ div_nonneg (sq_nonneg ‖x‖) two_pos.le,
    ?_, fun _ _ ↦ rfl, hstep_all, hstat_all⟩
  intro u h0
  have hcoord0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  norm_num [gradF, φ, φ₀] at hcoord0

end

end Papers.arxiv_2607_17169
