module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.ConditionalMoments

/-!
# Fixed-Horizon Noise Sums and Horizon-`K` Trajectory Bounds

Helper module supporting `InExpectationFixedN` for Section 4.2.1 of `arXiv:2604.06525`.
Provides fixed-horizon stepsize monotonicity and congruence lemmas, the repaired fixed-horizon
noise sum bound (`\label{eqn:intermedia-noise-e_k'}`), the initial `z_1` bound, and the
horizon-`K` trajectory upper bound (`fixedN_horizon_bound`) deriving martingale and
smoothness-fluctuation integrability internally.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_06525

/-! ### 1. Fixed-horizon stepsize and integration helpers -/

section FixedNHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Uniform growth bound `stepsizeFixedN β η₁ barL k ≤ 2 * stepsizeFixedN β η₁ barL (k - 1)`. -/
theorem stepsizeFixedN_le_two_mul_pred {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη₁ : 0 < η₁) {k : ℕ} (hk : 2 ≤ k) :
    stepsizeFixedN β η₁ barL k ≤ 2 * stepsizeFixedN β η₁ barL (k - 1) := by
  match k with
  | 2 =>
    rw [stepsizeFixedN_two, show (2 : ℕ) - 1 = 1 from rfl, stepsizeFixedN_one]
    have hle := (guardedMin_le_growth (1 / 16) (barL 1)
      (min (2 * (1 - β) * η₁) (2 * η₁ / β))).trans (min_le_left _ _); nlinarith
  | m + 3 =>
    rw [stepsizeFixedN_succ_succ_succ, show m + 3 - 1 = m + 2 from rfl]
    refine (guardedMin_le_growth _ _ _).trans (mul_le_mul_of_nonneg_right
      (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
      (stepsizeFixedN_pos (barL := barL) hβ0 hβ1 hη₁ (m + 2)).le)

/-- `stepsizeFixedN` at `k ≤ N + 1` depends only on `barL j` for `j ∈ Icc 1 N`. -/
theorem stepsizeFixedN_congr_Icc {β η₁ : ℝ} {barL₁ barL₂ : ℕ → ℝ} {N : ℕ}
    (h : ∀ j ∈ Icc 1 N, barL₁ j = barL₂ j) :
    ∀ k ≤ N + 1, stepsizeFixedN β η₁ barL₁ k = stepsizeFixedN β η₁ barL₂ k
  | 0, _ | 1, _ => rfl
  | 2, hk => by rw [stepsizeFixedN_two, stepsizeFixedN_two, h 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)]
  | m + 3, hk => by
    rw [stepsizeFixedN_succ_succ_succ, stepsizeFixedN_succ_succ_succ,
      h (m + 2) (mem_Icc.mpr ⟨by omega, by omega⟩), stepsizeFixedN_congr_Icc h (m + 2) (by omega)]

/-- Squared fixed-horizon stepsize growth bound `η_k² ≤ 4 η_{k-1}²`. -/
theorem stepsizeFixedN_sq_le_four_mul_pred {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη₁ : 0 < η₁) {k : ℕ} (hk : 2 ≤ k) :
    stepsizeFixedN β η₁ barL k ^ 2 ≤ 4 * stepsizeFixedN β η₁ barL (k - 1) ^ 2 := by
  have h1 := pow_le_pow_left₀ (stepsizeFixedN_pos (barL := barL) hβ0 hβ1 hη₁ k).le
    (stepsizeFixedN_le_two_mul_pred (barL := barL) hβ0 hβ1 hη₁ hk) 2; nlinarith only [h1]

/-- Pointwise addition of integrable real-valued functions. -/
theorem integrable_add_fun {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg

/-- Pointwise quotient of `AEStronglyMeasurable` real-valued functions. -/
theorem aesm_div {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ f ω / g ω) μ := by
  convert hf.mul hg.aemeasurable.inv.aestronglyMeasurable using 1; ext ω; exact div_eq_mul_inv _ _

/-- Positive-scalar division rearrangement helper. -/
theorem le_of_pos_mul_le {a b c : ℝ} (hc : 0 < c) (h : c * a ≤ b) : a ≤ b / c :=
  (le_div_iff₀ hc).mpr (by linarith only [h, mul_comm a c])

/-- Scaling integral domination for nonnegative measurable `f`. -/
theorem mul_integral_le_of_le {f g : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_m : AEStronglyMeasurable f μ) (hg : Integrable g μ) (hle : ∀ ω, c * f ω ≤ g ω) :
    c * ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  have hf : Integrable f μ := (hg.const_mul c⁻¹).mono' hf_m (Eventually.of_forall fun ω ↦ by
    rw [norm_of_nonneg (hf_nn ω)]; have := mul_le_mul_of_nonneg_left (hle ω) (inv_pos.mpr hc).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this)
  exact (integral_const_mul c f).symm ▸ integral_mono (hf.const_mul c) hg hle

/-- Cauchy–Schwarz decoupling bound for `(∫ √f)²` under weighted domination `c f / w ≤ g` and
`w ≤ M u`. -/
theorem cs_sqrt_div_bound {f w g u : Ω → ℝ} {c M : ℝ} (hc : 0 < c)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hw_pos : ∀ ω, 0 < w ω) (hf_m : AEStronglyMeasurable f μ)
    (hw_m : AEStronglyMeasurable w μ) (hg_i : Integrable g μ) (hu_i : Integrable u μ)
    (hfg : ∀ ω, c * f ω / w ω ≤ g ω) (hwu : ∀ ω, w ω ≤ M * u ω) :
    (∫ ω, sqrt (f ω) ∂μ) ^ 2 ≤ (∫ ω, g ω ∂μ) * ((M / c) * ∫ ω, u ω ∂μ) := by
  let A : Ω → ℝ := fun ω ↦ sqrt (c * f ω / w ω); let B : Ω → ℝ := fun ω ↦ sqrt (w ω / c)
  have hA2 : ∀ ω, A ω ^ 2 = c * f ω / w ω := fun ω ↦
    sq_sqrt (div_nonneg (mul_nonneg hc.le (hf_nn ω)) (hw_pos ω).le)
  have hB2 : ∀ ω, B ω ^ 2 = w ω / c := fun ω ↦ sq_sqrt (div_nonneg (hw_pos ω).le hc.le)
  have hA2_i : Integrable (fun ω ↦ A ω ^ 2) μ := hg_i.mono'
    (by simp_rw [hA2]; exact aesm_div (hf_m.const_mul c) hw_m)
    (Eventually.of_forall fun ω ↦ by rw [norm_of_nonneg (sq_nonneg _), hA2]; exact hfg ω)
  have hB2_i : Integrable (fun ω ↦ B ω ^ 2) μ := (hu_i.const_mul (M / c)).mono'
    (by simp_rw [hB2]; exact aesm_div hw_m aestronglyMeasurable_const)
    (Eventually.of_forall fun ω ↦ by
      rw [norm_of_nonneg (sq_nonneg _), hB2]
      exact (div_le_div_of_nonneg_right (hwu ω) hc.le).trans_eq (by ring))
  have hAB : ∀ ω, A ω * B ω = sqrt (f ω) := fun ω ↦ by
    dsimp only [A, B]; rw [← sqrt_mul (div_nonneg (mul_nonneg hc.le (hf_nn ω)) (hw_pos ω).le)]
    congr 1; field_simp [hc.ne', (hw_pos ω).ne']
  have hAB_i : Integrable (fun ω ↦ A ω * B ω) μ :=
    ((integrable_add_fun hA2_i hB2_i).const_mul (1 / 2 : ℝ)).mono'
      (by convert continuous_sqrt.comp_aestronglyMeasurable hf_m using 1; exact funext hAB)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|A ω| - |B ω|), sq_abs (A ω), sq_abs (B ω)])
  have hcs : (∫ ω, sqrt (f ω) ∂μ) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂μ) * (∫ ω, B ω ^ 2 ∂μ) := by
    simpa only [hAB] using sq_integral_mul_le_mul_integral_sq hA2_i hB2_i hAB_i
  have hB_le : ∫ ω, B ω ^ 2 ∂μ ≤ M / c * ∫ ω, u ω ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hB2_i (hu_i.const_mul (M / c)) fun ω ↦ by
      rw [hB2]; exact (div_le_div_of_nonneg_right (hwu ω) hc.le).trans_eq (by ring)
  exact hcs.trans (mul_le_mul (integral_mono hA2_i hg_i fun ω ↦ hA2 ω ▸ hfg ω) hB_le
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun ω ↦ (div_nonneg (mul_nonneg hc.le (hf_nn ω)) (hw_pos ω).le).trans (hfg ω)))

end FixedNHelpers


/-! ### 2. Repaired Fixed-N noise bound (`\label{eqn:intermedia-noise-e_k'}`) -/

section FixedNNoiseBound

variable {E : Type*} [NormedAddCommGroup E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Main-step weighted gradient noise integrability and expectation bound for fixed horizon. -/
theorem fixedN_main_step_int_and_bound {ℱ : Filtration ℕ mΩ} {gradF : E → E}
    {x g : ℕ → Ω → E} {η σ : ℕ → Ω → ℝ} {m : ℕ → Ω → ℕ} {β tildeD : ℝ} {N k : ℕ}
    (hβ0 : 0 < β) (htildeD : 0 < tildeD)
    (hη_meas : StronglyMeasurable[fFull ℱ (k - 1)] (η k))
    (hσ_meas : StronglyMeasurable[fFull ℱ (k - 1)] (σ (k - 1)))
    (hm_meas : Measurable[fFull ℱ (k - 1)] (m k)) (hm_pos : ∀ ω, 1 ≤ m k ω)
    (hm_ge : ∀ ω,
      ((N : ℝ) + 2) * η k ω ^ 2 * cFixedN * σ (k - 1) ω ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (m k ω : ℝ))
    (hd1_int : Integrable (fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
    (hg_var : μ[fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 | fFull ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (m k ω : ℝ)) :
    Integrable (fun ω ↦ η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ ∧
    ∫ ω, η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ∂μ ≤
      β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN) := by
  have hcF : (0 : ℝ) < cFixedN := by rw [cFixedN_def]; norm_num
  set cap : ℝ := β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN)
  have hmk : StronglyMeasurable[fFull ℱ (k - 1)] (fun ω ↦ (m k ω : ℝ)) :=
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp hm_meas).stronglyMeasurable
  have hpt : ∀ ω, η k ω ^ 2 * (σ (k - 1) ω ^ 2 / (m k ω : ℝ)) ≤ cap := fun ω ↦ by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < β ^ 2 * tildeD ^ 2)).mp (hm_ge ω)
    rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr (hm_pos ω)) (by positivity)]; linarith
  have hmid : Integrable (fun ω ↦ η k ω ^ 2 * (σ (k - 1) ω ^ 2 / (m k ω : ℝ))) μ :=
    (integrable_const cap).mono' (((hη_meas.pow 2).mul ((hσ_meas.pow 2).div hmk)).mono
      (fFull_le ℱ (k - 1))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [norm_of_nonneg (by positivity)]; exact hpt ω)
  obtain ⟨hi, hle⟩ := integrable_mul_and_integral_le_of_condExp_le (fFull_le ℱ (k - 1))
    (hη_meas.pow 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hd1_int (fun _ ↦ by positivity)
    hmid hg_var
  exact ⟨hi, hle.trans ((integral_mono hmid (integrable_const cap) hpt).trans_eq (by simp))⟩

section NoiseSum

variable {ℱ : Filtration ℕ mΩ} {gradF : E → E} {x g gBarCurr gBarPrev : ℕ → Ω → E}
variable {barL η a σ δ : ℕ → Ω → ℝ} {m n : ℕ → Ω → ℕ} {β η₁ tildeD a₀ : ℝ} {N : ℕ}
variable (hβ0 : 0 < β) (hβ1 : β < 1) (hη₁ : 0 < η₁) (htildeD : 0 < tildeD) (ha₀ : 0 < a₀)
variable (hη_eq : ∀ k ∈ Icc 1 (N + 1), ∀ ω, η k ω = stepsizeFixedN β η₁ (fun j ↦ barL j ω) k)
variable (ha_ge : ∀ k ∈ Icc 1 N, ∀ ω, a₀ ≤ a k ω)
variable (hη_meas : ∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[fFull ℱ (k - 1)] (η k))
variable (ha_meas : ∀ k ∈ Icc 1 N, StronglyMeasurable[fFull ℱ k] (a k))
variable (hσ_meas : ∀ j ≤ N, StronglyMeasurable[fFull ℱ j] (σ j))
variable (hδ_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fStep1 ℱ j] (δ j))
variable (hm_meas : ∀ k ∈ Icc 1 (N + 1), Measurable[fFull ℱ (k - 1)] (m k))
variable (hn_meas : ∀ j ∈ Icc 1 N, Measurable[fStep1 ℱ j] (n j))
variable (hm_pos : ∀ k ∈ Icc 1 (N + 1), ∀ ω, 1 ≤ m k ω) (hn_pos : ∀ j ∈ Icc 1 N, ∀ ω, 1 ≤ n j ω)
variable (hm_ge : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
    ((N : ℝ) + 2) * η k ω ^ 2 * cFixedN * σ (k - 1) ω ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (m k ω : ℝ))
variable (hn_ge : ∀ j ∈ Icc 1 N, ∀ ω,
    ((N : ℝ) + 2) * η j ω ^ 2 * cFixedN * (σ (j - 1) ω ^ 2 + δ j ω ^ 2) / (β ^ 2 * tildeD ^ 2) ≤
      (n j ω : ℝ))
variable (hd1_int : ∀ k ∈ Icc 1 (N + 1), Integrable (fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
variable (hd3_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2) μ)
variable (hd4_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2) μ)
variable (hg_var : ∀ k ∈ Icc 1 (N + 1),
    μ[fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 | fFull ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (m k ω : ℝ))
variable (hgBarCurr_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2 | fStep1 ℱ j] ≤ᵐ[μ]
      fun ω ↦ δ j ω ^ 2 / (n j ω : ℝ))
variable (hgBarPrev_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2 | fStep1 ℱ j] ≤ᵐ[μ]
      fun ω ↦ σ (j - 1) ω ^ 2 / (n j ω : ℝ))

include hβ0 hβ1 hη₁ htildeD ha₀ hη_eq ha_ge hη_meas ha_meas hσ_meas hδ_meas hm_meas hn_meas
  hm_pos hn_pos hm_ge hn_ge hd1_int hd3_int hd4_int hg_var hgBarCurr_var hgBarPrev_var

/-- Fixed-horizon noise sum integrability and expectation upper bound. -/
theorem fixedN_noise_sum_int_and_le :
    let Δ := fun k ω ↦ gradNoiseSq (g k ω - gradF (x (k - 1) ω))
      (g (k - 1) ω - gradF (x (k - 2) ω)) (gBarCurr (k - 1) ω - gradF (x (k - 1) ω))
      (gBarPrev (k - 1) ω - gradF (x (k - 2) ω))
    (∀ k ∈ Icc 2 (N + 1), Integrable (fun ω ↦ 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω) μ) ∧
    ∫ ω, ∑ k ∈ Icc 2 (N + 1), 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω ∂μ ≤
      144 * β ^ 3 * tildeD ^ 2 / (cFixedN * a₀) := by
  intro Δ; have hcF : (0 : ℝ) < cFixedN := by rw [cFixedN_def]; norm_num
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  set cap : ℝ := β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN)
  have hmain : ∀ k ∈ Icc 1 (N + 1),
      Integrable (fun ω ↦ η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ ∧
      ∫ ω, η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ∂μ ≤ cap := fun k hk ↦
    fixedN_main_step_int_and_bound hβ0 htildeD (hη_meas k hk)
      (hσ_meas (k - 1) (by have := (mem_Icc.mp hk).2; omega))
      (hm_meas k hk) (hm_pos k hk) (hm_ge k hk) (hd1_int k hk) (hg_var k hk)
  have hbar : ∀ j ∈ Icc 1 N,
      Integrable (fun ω ↦ η j ω ^ 2 * ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2) μ ∧
      Integrable (fun ω ↦ η j ω ^ 2 * ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2) μ ∧
      ∫ ω, η j ω ^ 2 * ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2 ∂μ +
      ∫ ω, η j ω ^ 2 * ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2 ∂μ ≤ cap := fun j hj ↦ by
    rcases mem_Icc.mp hj with ⟨hj1, hjN⟩
    have hη_s1 := (hη_meas j (mem_Icc.mpr ⟨hj1, by omega⟩)).mono (fFull_pred_le_fStep1 ℱ hj1)
    have hσ_s1 := (hσ_meas (j - 1) (by omega)).mono (fFull_pred_le_fStep1 ℱ hj1)
    have hnj : StronglyMeasurable[fStep1 ℱ j] (fun ω ↦ (n j ω : ℝ)) :=
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (hn_meas j hj)).stronglyMeasurable
    have hpt : ∀ ω, η j ω ^ 2 * (δ j ω ^ 2 / (n j ω : ℝ)) +
        η j ω ^ 2 * (σ (j - 1) ω ^ 2 / (n j ω : ℝ)) ≤ cap := fun ω ↦ by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < β ^ 2 * tildeD ^ 2)).mp (hn_ge j hj ω)
      rw [show η j ω ^ 2 * (δ j ω ^ 2 / (n j ω : ℝ)) + η j ω ^ 2 * (σ (j - 1) ω ^ 2 / (n j ω : ℝ))
          = η j ω ^ 2 * (σ (j - 1) ω ^ 2 + δ j ω ^ 2) / (n j ω : ℝ) by ring,
        div_le_div_iff₀ (Nat.cast_pos.mpr (hn_pos j hj ω)) (by positivity)]; linarith only [hmul]
    have hcap_i : ∀ {u : Ω → ℝ}, StronglyMeasurable[fStep1 ℱ j] u →
        (∀ ω, η j ω ^ 2 * (u ω ^ 2 / (n j ω : ℝ)) ≤ cap) →
        Integrable (fun ω ↦ η j ω ^ 2 * (u ω ^ 2 / (n j ω : ℝ))) μ := fun hu hle ↦
      (integrable_const cap).mono' (((hη_s1.pow 2).mul ((hu.pow 2).div hnj)).mono
        (fStep1_le ℱ j)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [norm_of_nonneg (by positivity)]; exact hle ω)
    have hm3 := hcap_i (hδ_meas j hj) fun ω ↦ by
      linarith only [hpt ω, (by positivity : 0 ≤ η j ω ^ 2 * (σ (j - 1) ω ^ 2 / (n j ω : ℝ)))]
    have hm4 := hcap_i hσ_s1 fun ω ↦ by
      linarith only [hpt ω, (by positivity : 0 ≤ η j ω ^ 2 * (δ j ω ^ 2 / (n j ω : ℝ)))]
    obtain ⟨h3i, h3le⟩ := integrable_mul_and_integral_le_of_condExp_le (fStep1_le ℱ j)
      (hη_s1.pow 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (hd3_int j hj)
      (fun _ ↦ by positivity) hm3 (hgBarCurr_var j hj)
    obtain ⟨h4i, h4le⟩ := integrable_mul_and_integral_le_of_condExp_le (fStep1_le ℱ j)
      (hη_s1.pow 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (hd4_int j hj)
      (fun _ ↦ by positivity) hm4 (hgBarPrev_var j hj)
    exact ⟨h3i, h4i, (add_le_add h3le h4le).trans ((integral_add hm3 hm4).symm ▸
      (integral_mono (integrable_add_fun hm3 hm4) (integrable_const cap) hpt).trans_eq (by simp))⟩
  have hstep : ∀ k ∈ Icc 2 (N + 1),
      Integrable (fun ω ↦ 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω) μ ∧
      ∫ ω, 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω ∂μ ≤ (16 * β / a₀) * (9 * cap) := fun k hk ↦ by
    rcases mem_Icc.mp hk with ⟨hk2, hkN⟩
    have hkm : k ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨by omega, hkN⟩
    have hk1m : k - 1 ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1N : k - 1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    have hsub : k - 1 - 1 = k - 2 := by omega
    let d1 : Ω → ℝ := fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2
    let d2 : Ω → ℝ := fun ω ↦ ‖g (k - 1) ω - gradF (x (k - 2) ω)‖ ^ 2
    let d3 : Ω → ℝ := fun ω ↦ ‖gBarCurr (k - 1) ω - gradF (x (k - 1) ω)‖ ^ 2
    let d4 : Ω → ℝ := fun ω ↦ ‖gBarPrev (k - 1) ω - gradF (x (k - 2) ω)‖ ^ 2
    have h1i : Integrable (fun ω ↦ η k ω ^ 2 * d1 ω) μ := (hmain k hkm).1
    have h2i : Integrable (fun ω ↦ η (k - 1) ω ^ 2 * d2 ω) μ := by
      simpa only [hsub] using (hmain (k - 1) hk1m).1
    have h3i : Integrable (fun ω ↦ η (k - 1) ω ^ 2 * d3 ω) μ := (hbar (k - 1) hk1N).1
    have h4i : Integrable (fun ω ↦ η (k - 1) ω ^ 2 * d4 ω) μ := by
      simpa only [hsub] using (hbar (k - 1) hk1N).2.1
    have h12 := integrable_add_fun h1i (h2i.const_mul 4)
    have h123 := integrable_add_fun h12 (h3i.const_mul 4)
    have hdom := (integrable_add_fun h123 (h4i.const_mul 4)).const_mul (16 * β / a₀)
    have hΔ_nn : ∀ ω, 0 ≤ Δ k ω := fun ω ↦ gradNoiseSq_nonneg (g k ω - gradF (x (k - 1) ω)) _ _ _
    have hpt : ∀ ω, 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω ≤ (16 * β / a₀) *
        (η k ω ^ 2 * d1 ω + 4 * (η (k - 1) ω ^ 2 * d2 ω) +
          4 * (η (k - 1) ω ^ 2 * d3 ω) + 4 * (η (k - 1) ω ^ 2 * d4 ω)) := fun ω ↦ by
      have hη_sq : η k ω ^ 2 ≤ 4 * η (k - 1) ω ^ 2 := by
        rw [hη_eq k hkm ω, hη_eq (k - 1) hk1m ω]
        exact stepsizeFixedN_sq_le_four_mul_pred (barL := fun j ↦ barL j ω) hβ0 hβ1 hη₁ hk2
      have hdiv := div_le_div_of_nonneg_left
        (mul_nonneg (by positivity : 0 ≤ 16 * β * η k ω ^ 2) (hΔ_nn ω)) ha₀ (ha_ge (k - 1) hk1N ω)
      refine hdiv.trans ((show 16 * β * η k ω ^ 2 * Δ k ω / a₀ = (16 * β / a₀) *
        (η k ω ^ 2 * d1 ω + η k ω ^ 2 * d2 ω + η k ω ^ 2 * d3 ω + η k ω ^ 2 * d4 ω) by
          dsimp only [Δ, d1, d2, d3, d4]; rw [gradNoiseSq_def]; ring) ▸
            mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith only [hη_sq, show 0 ≤ d2 ω from sq_nonneg _, show 0 ≤ d3 ω from sq_nonneg _,
        show 0 ≤ d4 ω from sq_nonneg _]
    have hΔm : AEStronglyMeasurable (Δ k) μ :=
      ((((hd1_int k hkm).aestronglyMeasurable.add
        (by simpa only [hsub] using (hd1_int (k - 1) hk1m).aestronglyMeasurable)).add
        (hd3_int (k - 1) hk1N).aestronglyMeasurable).add
        (by simpa only [hsub] using (hd4_int (k - 1) hk1N).aestronglyMeasurable))
    have hti : Integrable (fun ω ↦ 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω) μ :=
      hdom.mono' (aesm_div (((((hη_meas k hkm).mono (fFull_le ℱ (k - 1))).aestronglyMeasurable.pow
        2).const_mul (16 * β)).mul hΔm)
        (((ha_meas (k - 1) hk1N).mono (fFull_le ℱ (k - 1))).aestronglyMeasurable))
        (Eventually.of_forall fun ω ↦ by
          rw [norm_of_nonneg (div_nonneg (mul_nonneg (by positivity) (hΔ_nn ω))
            (lt_of_lt_of_le ha₀ (ha_ge (k - 1) hk1N ω)).le)]; exact hpt ω)
    refine ⟨hti, ?_⟩
    have hb2 : ∫ ω, η (k - 1) ω ^ 2 * d2 ω ∂μ ≤ cap := by
      simpa only [hsub] using (hmain (k - 1) hk1m).2
    have hb34 : ∫ ω, η (k - 1) ω ^ 2 * d3 ω ∂μ + ∫ ω, η (k - 1) ω ^ 2 * d4 ω ∂μ ≤ cap := by
      simpa only [hsub] using (hbar (k - 1) hk1N).2.2
    have hmono := integral_mono hti hdom hpt
    rw [integral_const_mul, integral_add h123 (h4i.const_mul 4), integral_add h12 (h3i.const_mul 4),
      integral_add h1i (h2i.const_mul 4), integral_const_mul, integral_const_mul,
      integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left
      (by linarith only [(hmain k hkm).2, hb2, hb34]) (by positivity))
  refine ⟨fun k hk ↦ (hstep k hk).1, ?_⟩
  rw [integral_finsetSum _ (fun k hk ↦ (hstep k hk).1)]
  calc ∑ k ∈ Icc 2 (N + 1), ∫ ω, 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω ∂μ
      ≤ ∑ _k ∈ Icc 2 (N + 1), (16 * β / a₀) * (9 * cap) := sum_le_sum fun k hk ↦ (hstep k hk).2
    _ = ((N : ℝ) / ((N : ℝ) + 2)) * (144 * β ^ 3 * tildeD ^ 2 / (cFixedN * a₀)) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show N + 1 + 1 - 2 = N by omega]
        dsimp only [cap]; field_simp [hN2.ne', hcF.ne', ha₀.ne']; ring
    _ ≤ 144 * β ^ 3 * tildeD ^ 2 / (cFixedN * a₀) := by
        simpa using mul_le_mul_of_nonneg_right ((div_le_one hN2).mpr (by linarith)) (by positivity)

/-- **Repaired Fixed-N noise bound** (`\label{eqn:intermedia-noise-e_k'}`):
retaining the unrelaxed `16 * β * η_k² * Δ_k / a_{k-1}` weighting yields the sharp bound
`144 * β³ * tildeD² / (cFixedN * a₀)`. -/
theorem fixedN_noise_sum_bound :
    let Δ := fun k ω ↦ gradNoiseSq (g k ω - gradF (x (k - 1) ω))
      (g (k - 1) ω - gradF (x (k - 2) ω)) (gBarCurr (k - 1) ω - gradF (x (k - 1) ω))
      (gBarPrev (k - 1) ω - gradF (x (k - 2) ω))
    ∫ ω, ∑ k ∈ Icc 2 (N + 1), 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω ∂μ ≤
      144 * β ^ 3 * tildeD ^ 2 / (cFixedN * a₀) :=
  (fixedN_noise_sum_int_and_le hβ0 hβ1 hη₁ htildeD ha₀ hη_eq ha_ge hη_meas ha_meas hσ_meas hδ_meas
    hm_meas hn_meas hm_pos hn_pos hm_ge hn_ge hd1_int hd3_int hd4_int hg_var hgBarCurr_var
    hgBarPrev_var).2

end NoiseSum

/-- Companion bound `144 * β³ * tildeD² / (cFixedN * a₀) ≤ 32 * β * tildeD² / (cFixedN * a₀)`
for `β ∈ (0, 1/8]`. -/
theorem fixedN_noise_const_le_32 {β tildeD a₀ : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (ha₀ : 0 < a₀) :
    144 * β ^ 3 * tildeD ^ 2 / (cFixedN * a₀) ≤ 32 * β * tildeD ^ 2 / (cFixedN * a₀) := by
  have hcF : (0 : ℝ) < cFixedN := by rw [cFixedN_def]; norm_num
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (show 144 * β ^ 2 ≤ 32 by nlinarith)
    (mul_nonneg hβ0.le (sq_nonneg tildeD))]

end FixedNNoiseBound

/-! ### 3. Theorem 1 (`\label{cor:main-fixed-T-const}`) and Corollary 1 -/

section FixedNConvergence

/-- Elementary Cauchy-Young norm inequality `(3/8) ‖u‖² ≤ (15/32) ‖v‖² + (15/8) ‖u - v‖²`. -/
theorem three_eighths_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : (3 / 8 : ℝ) * ‖u‖ ^ 2 ≤ (15 / 32 : ℝ) * ‖v‖ ^ 2 + (15 / 8 : ℝ) * ‖u - v‖ ^ 2 := by
  have h1 : 0 ≤ ‖(5 : ℝ) • v - (4 : ℝ) • u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos (by norm_num : (0 : ℝ) < 4),
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, real_inner_comm u v] at h1
  ring_nf at h1; linarith only [h1, norm_sub_sq_real u v]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration ℕ mΩ} {X : Set E} {f h : E → ℝ} {gradF : E → E}
variable {x y z g gBarCurr gBarPrev : ℕ → Ω → E}
variable {tRem Ltilde Lpop barL η v a σ δ : ℕ → Ω → ℝ} {m n : ℕ → Ω → ℕ}
variable {x₀ xStar s₀ : E} {β η₁ tildeD v₀ : ℝ} {N : ℕ}
variable (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
variable (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
variable (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x)
variable (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
variable (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀)
variable (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (htildeD : 0 < tildeD)
variable (hv₀ : 0 < v₀) (hx0_mem : x₀ ∈ X) (hx0_eq : ∀ ω, x 0 ω = x₀)
variable (hy0 : ∀ ω, y 0 ω = x₀) (hy1 : ∀ ω, y 1 ω = x₀)
variable (hz_rec : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
    z k ω = anchoredProxStep X h (y (k - 1) ω) x₀ (g k ω) (η k ω) 0)
variable (hx_rec : ∀ k ∈ Icc 1 N, ∀ ω,
    x k ω = (((k : ℝ) / 2) / (1 + (k : ℝ) / 2)) • x (k - 1) ω + (1 / (1 + (k : ℝ) / 2)) • z k ω)
variable (hy_rec : ∀ k ∈ Icc 2 (N + 1), ∀ ω, y k ω = (1 - β) • y (k - 1) ω + β • z k ω)
variable (ht_nn : ∀ j ∈ Icc 1 N, ∀ ω, 0 ≤ tRem j ω)
variable (ht_zero : ∀ j ∈ Icc 1 N, ∀ ω, tRem j ω = 0 → gBarCurr j ω - gBarPrev j ω = 0)
variable (hLtilde : ∀ j ∈ Icc 1 N, ∀ ω, Ltilde j ω * ‖x j ω - x (j - 1) ω‖ ^ 2 = 2 * tRem j ω)
variable (hLpop : ∀ j ∈ Icc 1 N, ∀ ω, Lpop j ω * ‖x j ω - x (j - 1) ω‖ ^ 2 =
    2 * (f (x (j - 1) ω) - f (x j ω) - ⟪gradF (x j ω), x (j - 1) ω - x j ω⟫))
variable (hbarL_eq : ∀ j ∈ Icc 1 N, ∀ ω,
    barL j ω = empLocalSmooth (gBarCurr j ω - gBarPrev j ω) (tRem j ω))
variable (hη_eq : ∀ k ∈ Icc 1 (N + 1), ∀ ω, η k ω = stepsizeFixedN β η₁ (fun j ↦ barL j ω) k)
variable (hv_zero : ∀ ω, v 0 ω = v₀) (hv_nn : ∀ j ∈ Icc 1 N, ∀ ω, 0 ≤ v j ω)
variable (ha_eq : ∀ k ≤ N + 1, ∀ ω, a k ω = aSeq ctildeFixedN β (fun i ↦ v i ω) k)
variable (hm_pos : ∀ k ∈ Icc 1 (N + 1), ∀ ω, 1 ≤ m k ω) (hn_pos : ∀ j ∈ Icc 1 N, ∀ ω, 1 ≤ n j ω)
variable (hm_ge : ∀ k ∈ Icc 1 (N + 1), ∀ ω,
    ((N : ℝ) + 2) * η k ω ^ 2 * cFixedN * σ (k - 1) ω ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (m k ω : ℝ))
variable (hn_ge_var : ∀ j ∈ Icc 1 N, ∀ ω,
    ((N : ℝ) + 2) * η j ω ^ 2 * cFixedN * (σ (j - 1) ω ^ 2 + δ j ω ^ 2) / (β ^ 2 * tildeD ^ 2) ≤
      (n j ω : ℝ))
variable (hn_ge_a : ∀ j ∈ Icc 1 N, ∀ ω,
    ctildeFixedN * ((N : ℝ) + 2) * η j ω ^ 2 * vMax (fun i ↦ v i ω) (j - 1) / β ^ 3 ≤ (n j ω : ℝ))
variable (hbarL_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fFull ℱ j] (barL j))
variable (hv_meas : ∀ j ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ j] (v j))
variable (hz_meas : ∀ j ∈ Icc 1 (N + 1), StronglyMeasurable[fStep1 ℱ j] (z j))
variable (hσ_meas : ∀ j ≤ N, StronglyMeasurable[fFull ℱ j] (σ j))
variable (hδ_meas : ∀ j ∈ Icc 1 N, StronglyMeasurable[fStep1 ℱ j] (δ j))
variable (hm_meas : ∀ k ∈ Icc 1 (N + 1), Measurable[fFull ℱ (k - 1)] (m k))
variable (hn_meas : ∀ j ∈ Icc 1 N, Measurable[fStep1 ℱ j] (n j))
variable (hg_ce : ∀ k ∈ Icc 1 (N + 1), μ[g k | fFull ℱ (k - 1)] =ᵐ[μ] fun ω ↦ gradF (x (k - 1) ω))
variable (hg_var : ∀ k ∈ Icc 1 (N + 1),
    μ[fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 | fFull ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (m k ω : ℝ))
variable (hgBarCurr_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2 | fStep1 ℱ j] ≤ᵐ[μ]
      fun ω ↦ δ j ω ^ 2 / (n j ω : ℝ))
variable (hgBarPrev_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2 | fStep1 ℱ j] ≤ᵐ[μ]
      fun ω ↦ σ (j - 1) ω ^ 2 / (n j ω : ℝ))
variable (hL_var : ∀ j ∈ Icc 1 N,
    μ[fun ω ↦ (Ltilde j ω - Lpop j ω) ^ 2 | fStep1 ℱ j] ≤ᵐ[μ] fun ω ↦ v j ω / (n j ω : ℝ))
variable (hg_int : ∀ k ∈ Icc 1 (N + 1), Integrable (g k) μ)
variable (hd1_int : ∀ k ∈ Icc 1 (N + 1), Integrable (fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
variable (hd3_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ ‖gBarCurr j ω - gradF (x j ω)‖ ^ 2) μ)
variable (hd4_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ ‖gBarPrev j ω - gradF (x (j - 1) ω)‖ ^ 2) μ)
variable (hL_int : ∀ j ∈ Icc 1 N, Integrable (fun ω ↦ (Ltilde j ω - Lpop j ω) ^ 2) μ)

include hX_ne hX_closed hX_conv hh_conv hh_lsc hβ0 hβ hη₁ hv₀ hx0_mem hx0_eq hz_rec hx_rec hη_eq
  hv_zero ha_eq hbarL_meas hv_meas hz_meas in
/-- Basic positivity, monotonicity, measurability, and feasibility for fixed-horizon iterates. -/
theorem fixedN_basic :
    (∀ ω, a 0 ω = ctildeFixedN / β * v₀) ∧ (∀ {i j}, i ≤ j → j ≤ N + 1 → ∀ ω, a i ω ≤ a j ω) ∧
    (∀ j ≤ N + 1, ∀ ω, 0 < a j ω) ∧ (∀ k ∈ Icc 1 (N + 1), ∀ ω, 0 < η k ω) ∧
    (∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[fFull ℱ (k - 1)] (η k)) ∧
    (∀ j ≤ N + 1, StronglyMeasurable[fStep1 ℱ j] (v j)) ∧
    (∀ k ≤ N + 1, StronglyMeasurable[fStep1 ℱ k] (a k)) ∧
    (∀ j ≤ N, StronglyMeasurable[fStep1 ℱ j] (x j)) ∧
    (∀ k ∈ Icc 1 (N + 1), ∀ ω, z k ω ∈ X) ∧ (∀ k ≤ N, ∀ ω, x k ω ∈ X) := by
  have hβ1 : β < 1 := by linarith only [hβ]
  have hctF : (0 : ℝ) < ctildeFixedN := by rw [ctildeFixedN_def]; norm_num
  have ha0 : ∀ ω, a 0 ω = ctildeFixedN / β * v₀ := fun ω ↦ by
    rw [ha_eq 0 (Nat.zero_le _) ω, aSeq_def, vMax_zero, hv_zero ω]
  have ham : ∀ {i j}, i ≤ j → j ≤ N + 1 → ∀ ω, a i ω ≤ a j ω := fun {i j} hij hj ω ↦ by
    rw [ha_eq i (hij.trans hj) ω, ha_eq j hj ω]; exact monotone_aSeq (by positivity) _ hij
  have hap : ∀ j ≤ N + 1, ∀ ω, 0 < a j ω := fun j hj ω ↦
    lt_of_lt_of_le (by positivity : 0 < ctildeFixedN / β * v₀) ((ha0 ω) ▸ ham (Nat.zero_le j) hj ω)
  have hηp : ∀ k ∈ Icc 1 (N + 1), ∀ ω, 0 < η k ω := fun k hk ω ↦ by
    rw [hη_eq k hk ω]; exact stepsizeFixedN_pos hβ0 hβ1 hη₁ k
  have hηm : ∀ k ∈ Icc 1 (N + 1), StronglyMeasurable[fFull ℱ (k - 1)] (η k) := fun k hk ↦
    (funext (hη_eq k hk) : η k = _) ▸
      stronglyMeasurable_stepsizeFixedN ℱ hbarL_meas k (mem_Icc.mp hk).2
  have hva : ∀ j ≤ N + 1, StronglyMeasurable[fStep1 ℱ j] (v j) := fun j hj ↦ by
    cases j with
    | zero => exact (funext hv_zero : v 0 = fun _ ↦ v₀) ▸ stronglyMeasurable_const
    | succ r => exact hv_meas (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, hj⟩)
  have ha_m : ∀ k ≤ N + 1, StronglyMeasurable[fStep1 ℱ k] (a k) := fun k hk ↦
    (funext (ha_eq k hk) : a k = _) ▸ stronglyMeasurable_aSeq ℱ fun i hi ↦ hva i (hi.trans hk)
  have hxm : ∀ j ≤ N, StronglyMeasurable[fStep1 ℱ j] (x j) := fun j hj ↦ by
    induction j with
    | zero => exact (funext hx0_eq : x 0 = fun _ ↦ x₀) ▸ stronglyMeasurable_const
    | succ r ih =>
      have hr : r + 1 ∈ Icc 1 N := mem_Icc.mpr ⟨Nat.succ_pos r, hj⟩
      rw [show x (r + 1) = fun ω ↦ (((r + 1 : ℕ) : ℝ) / 2 / (1 + ((r + 1 : ℕ) : ℝ) / 2)) • x r ω +
        (1 / (1 + ((r + 1 : ℕ) : ℝ) / 2)) • z (r + 1) ω from
        funext fun ω ↦ by simpa only [Nat.add_sub_cancel] using hx_rec (r + 1) hr ω]
      exact (((ih (by omega)).mono (fStep1_mono ℱ (Nat.le_succ r))).const_smul _).add
        ((hz_meas (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩)).const_smul _)
  have hzm : ∀ k ∈ Icc 1 (N + 1), ∀ ω, z k ω ∈ X := fun k hk ω ↦
    hz_rec k hk ω ▸ anchoredProxStep_mem hX_ne hX_closed hX_conv hh_conv hh_lsc (hηp k hk ω) le_rfl
  have hxX : ∀ k ≤ N, ∀ ω, x k ω ∈ X := fun k hk ω ↦ by
    induction k with
    | zero => rw [hx0_eq ω]; exact hx0_mem
    | succ r ih =>
      have hr : r + 1 ∈ Icc 1 N := mem_Icc.mpr ⟨Nat.succ_pos r, hk⟩
      have h1τ : (0 : ℝ) < 1 + ((r + 1 : ℕ) : ℝ) / 2 := by positivity
      rw [hx_rec (r + 1) hr ω, Nat.add_sub_cancel]
      exact hX_conv (ih (by omega)) (hzm (r + 1) (mem_Icc.mpr ⟨Nat.succ_pos r, by omega⟩) ω)
        (by positivity) (by positivity) (by field_simp [h1τ.ne']; ring)
  exact ⟨ha0, ham, hap, hηp, hηm, hva, ha_m, hxm, hzm, hxX⟩

include hx0_eq hg_ce hg_int in
private theorem fixedN_g1_orth {a₀ : ℝ} (h1m : 1 ∈ Icc 1 (N + 1)) :
    Integrable (fun ω ↦ η₁ * ⟪g 1 ω - gradF x₀, xStar - x₀⟫ / a₀) μ ∧
    ∫ ω, η₁ * ⟪g 1 ω - gradF x₀, xStar - x₀⟫ / a₀ ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ η₁ * ⟪g 1 ω - gradF x₀, xStar - x₀⟫ / a₀) μ := by
    convert (innerSL ℝ ((η₁ / a₀) • (xStar - x₀))).integrable_comp
      ((hg_int 1 h1m).sub (integrable_const (gradF x₀))) using 1
    ext ω; rw [innerSL_apply_apply, real_inner_smul_left, real_inner_comm]; dsimp; ring
  refine ⟨hint, ?_⟩
  simpa only [Nat.sub_self, hx0_eq, gammaProd_zero_gamma, add_zero, one_mul, mul_one] using
    exp_martingale_inner_zero (x := x) (z := fun _ _ ↦ x₀) (g := g) (η := fun _ _ ↦ η₁)
      (a := fun _ _ ↦ a₀) (γ := fun _ ↦ 0) (β := 1) (xStar := xStar) (k := 1)
      stronglyMeasurable_const stronglyMeasurable_const stronglyMeasurable_const
      (hg_int 1 h1m) (hg_ce 1 h1m) (by
        simpa only [Nat.sub_self, hx0_eq, gammaProd_zero_gamma, add_zero, one_mul, mul_one] using
          hint)

include hX_ne hX_closed hX_conv hf_conv hh_conv hh_lsc hgradF hxStar hs₀ hN hβ0 hβ hη₁ htildeD
  hv₀ hx0_mem hx0_eq hy0 hz_rec hx_rec hy_rec hη_eq hv_zero ha_eq hm_pos hm_ge hbarL_meas hv_meas
  hz_meas hσ_meas hm_meas hg_ce hg_var hg_int hd1_int in
/-- Initial `z₁` expectation bound and pointwise `z_k`, `x_k` recursion inequalities. -/
theorem fixedN_z1_and_iter_pt :
    let a₀ := ctildeFixedN / β * v₀
    let D0Sq := D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    (Integrable (fun ω ↦ ‖z 1 ω - xStar‖ ^ 2 / a 0 ω) μ ∧
      ∫ ω, ‖z 1 ω - xStar‖ ^ 2 / a 0 ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀)) ∧
    (∀ k ∈ Icc 2 N, ∀ ω, ‖z k ω - xStar‖ ^ 2 / a (k - 1) ω ≤
      (2 / β ^ 2) * (‖y k ω - xStar‖ ^ 2 / a (k - 1) ω + ‖y (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω)) ∧
    (∀ k ∈ Icc 1 N, ∀ ω, ‖x k ω - xStar‖ ^ 2 / a (k - 1) ω ≤
      (((k : ℝ) / 2) / (1 + (k : ℝ) / 2)) * (‖x (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω) +
      (1 / (1 + (k : ℝ) / 2)) * (‖z k ω - xStar‖ ^ 2 / a (k - 1) ω)) := by
  intro a₀ D0Sq; have hβ1 : β < 1 := by linarith only [hβ]
  have hcF : (0 : ℝ) < cFixedN := by rw [cFixedN_def]; norm_num
  have hctF : (0 : ℝ) < ctildeFixedN := by rw [ctildeFixedN_def]; norm_num
  have ha₀ : 0 < a₀ := by positivity
  have hD0_def : D0Sq = 36 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 18 * (‖xStar - x₀‖ ^ 2 + tildeD ^ 2) :=
    rfl
  have hD0_nn : 0 ≤ D0Sq := by rw [hD0_def]; positivity
  obtain ⟨ha0_eq, ha_mono, ha_pos, hη_pos, hη_meas, _, ha_meas, _, hz_mem, _⟩ :=
    fixedN_basic hX_ne hX_closed hX_conv hh_conv hh_lsc hβ0 hβ hη₁ hv₀ hx0_mem hx0_eq hz_rec hx_rec
      hη_eq hv_zero ha_eq hbarL_meas hv_meas hz_meas
  change ∀ ω, a 0 ω = a₀ at ha0_eq
  have h1m : 1 ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hη1_eq : ∀ ω, η 1 ω = η₁ := fun ω ↦ by rw [hη_eq 1 h1m ω, stepsizeFixedN_one]
  have hg1_orth := fixedN_g1_orth (η₁ := η₁) (xStar := xStar) (a₀ := a₀) hx0_eq hg_ce hg_int h1m
  obtain ⟨hηd1_1, hηd1_1_le⟩ := fixedN_main_step_int_and_bound hβ0 htildeD (hη_meas 1 h1m)
    (hσ_meas 0 (Nat.zero_le _)) (hm_meas 1 h1m) (hm_pos 1 h1m) (hm_ge 1 h1m) (hd1_int 1 h1m)
    (hg_var 1 h1m)
  have hz1_int_le : Integrable (fun ω ↦ ‖z 1 ω - xStar‖ ^ 2 / a 0 ω) μ ∧
      ∫ ω, ‖z 1 ω - xStar‖ ^ 2 / a 0 ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
    set c0 : ℝ := 16 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / a₀ + 6 * ‖xStar - x₀‖ ^ 2 / a₀
    have hpt : ∀ ω, ‖z 1 ω - xStar‖ ^ 2 / a 0 ω ≤
        c0 + (16 / a₀) * (η 1 ω ^ 2 * ‖g 1 ω - gradF (x 0 ω)‖ ^ 2) +
        8 * (η₁ * ⟪g 1 ω - gradF x₀, xStar - x₀⟫ / a₀) := fun ω ↦ by
      have hopt1 := anchoredProxStep_optimality hX_ne hX_closed hX_conv hh_conv hh_lsc
        (yPrev := y 0 ω) (y₀ := x₀) (g := g 1 ω) (hη_pos 1 h1m ω) le_rfl hxStar.1
      rw [← hz_rec 1 h1m ω, hy0 ω, hη1_eq ω] at hopt1
      have hpr := initial_prox_step_bound hη₁ le_rfl ha₀ hx0_mem (hz_mem 1 h1m ω) hs₀ hopt1
      simp only [add_zero, mul_one, one_pow] at hpr
      have hsd := div_le_div_of_nonneg_right (show ‖z 1 ω - xStar‖ ^ 2 ≤
        2 * ‖z 1 ω - x₀‖ ^ 2 + 2 * ‖x₀ - xStar‖ ^ 2 by
          simpa only [sub_add_sub_cancel] using norm_add_sq_le_two_mul (z 1 ω - x₀) (x₀ - xStar))
        ha₀.le
      have hmg := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show ‖g 1 ω + s₀‖ ^ 2 ≤
        2 * ‖gradF x₀ + s₀‖ ^ 2 + 2 * ‖g 1 ω - gradF x₀‖ ^ 2 by
          rw [show g 1 ω + s₀ = (gradF x₀ + s₀) + (g 1 ω - gradF x₀) by abel]
          exact norm_add_sq_le_two_mul _ _) (sq_nonneg η₁)) ha₀.le
      have hmh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show
        ⟪g 1 ω, xStar - x₀⟫ + h xStar - h x₀ ≤ ⟪g 1 ω - gradF x₀, xStar - x₀⟫ by
          have hconv := convexOn_add_inner_le hf_conv hx0_mem hxStar.1 (hgradF x₀ hx0_mem)
          have hΨ0 : compositeObj f h xStar ≤ compositeObj f h x₀ := hxStar.2 x₀ hx0_mem
          rw [inner_sub_left]; rw [compositeObj_def, compositeObj_def] at hΨ0
          linarith only [hconv, hΨ0])
        hη₁.le) ha₀.le
      dsimp only [c0]; rw [ha0_eq ω, hη1_eq ω, hx0_eq ω, norm_sub_rev xStar x₀]
      simp only [div_eq_mul_inv, mul_inv] at hsd hpr hmg hmh ⊢
      ring_nf at hsd hpr hmg hmh ⊢; linarith only [hsd, hpr, hmg, hmh]
    have h1i : Integrable (fun ω ↦ η 1 ω ^ 2 * ‖g 1 ω - gradF (x 0 ω)‖ ^ 2) μ := by
      simpa only [Nat.sub_self] using hηd1_1
    have hdoma := integrable_add_fun (integrable_const c0) (h1i.const_mul (16 / a₀))
    have hdom := integrable_add_fun hdoma (hg1_orth.1.const_mul 8)
    have hz1i : Integrable (fun ω ↦ ‖z 1 ω - xStar‖ ^ 2 / a 0 ω) μ := hdom.mono'
      (((((hz_meas 1 h1m).sub stronglyMeasurable_const).norm.pow 2).div
        ((ha_meas 0 (Nat.zero_le _)).mono (fStep1_mono ℱ (Nat.zero_le 1)))).mono
          (fStep1_le ℱ 1)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [norm_of_nonneg (div_nonneg (sq_nonneg _) (ha_pos 0 (Nat.zero_le _) ω).le)]; exact hpt ω)
    refine ⟨hz1i, ?_⟩
    have hmono := integral_mono hz1i hdom hpt
    rw [integral_add hdoma (hg1_orth.1.const_mul 8),
      integral_add (integrable_const c0) (h1i.const_mul (16 / a₀)), integral_const,
      integral_const_mul, integral_const_mul, hg1_orth.2, mul_zero, add_zero, probReal_univ,
      one_smul] at hmono
    have hms1 : (16 / a₀) * ∫ ω, η 1 ω ^ 2 * ‖g 1 ω - gradF (x 0 ω)‖ ^ 2 ∂μ ≤
        (16 / a₀) * (β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Nat.sub_self] using hηd1_1_le) (by positivity)
    have hfac : 16 * β ^ 2 / (((N : ℝ) + 2) * cFixedN) ≤ 18 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
      nlinarith only [hβ0, hβ, hcF, h1, cFixedN_def]
    have hnoise1 : (16 / a₀) * (β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN)) ≤
        18 * tildeD ^ 2 / a₀ := (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hfac
      (by positivity : 0 ≤ tildeD ^ 2 / a₀)).trans_eq (by ring))
    have hD_le : D0Sq / a₀ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
      rw [div_le_div_iff₀ ha₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (show β ^ 2 ≤ 4 by nlinarith only [hβ0, hβ])
        (mul_nonneg hD0_nn ha₀.le)]
    have hsum_le : c0 + 18 * tildeD ^ 2 / a₀ ≤ D0Sq / a₀ := by
      have hsub : D0Sq / a₀ - (c0 + 18 * tildeD ^ 2 / a₀) =
          20 * (η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / a₀) + 12 * (‖xStar - x₀‖ ^ 2 / a₀) := by
        dsimp only [c0]; rw [hD0_def]; ring
      linarith only [hsub, (by positivity : 0 ≤ η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / a₀),
        (by positivity : 0 ≤ ‖xStar - x₀‖ ^ 2 / a₀)]
    linarith only [hmono, hms1, hnoise1, hsum_le, hD_le]
  have hz_pt : ∀ k ∈ Icc 2 N, ∀ ω, ‖z k ω - xStar‖ ^ 2 / a (k - 1) ω ≤ (2 / β ^ 2) *
      (‖y k ω - xStar‖ ^ 2 / a (k - 1) ω + ‖y (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω) :=
    fun k hk ω ↦ by
      rcases mem_Icc.mp hk with ⟨hk2, hkN⟩
      have hdiff : z k ω - xStar = β⁻¹ • ((y k ω - xStar) - (1 - β) • (y (k - 1) ω - xStar)) := by
        have : β • (z k ω - xStar) = (y k ω - xStar) - (1 - β) • (y (k - 1) ω - xStar) := by
          rw [hy_rec k (mem_Icc.mpr ⟨hk2, by omega⟩) ω]; module
        rw [← this, inv_smul_smul₀ hβ0.ne']
      have hnsq : ‖z k ω - xStar‖ ^ 2 ≤
          (2 / β ^ 2) * (‖y k ω - xStar‖ ^ 2 + ‖y (k - 1) ω - xStar‖ ^ 2) := by
        rw [hdiff, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hβ0), mul_pow, inv_pow]
        have h1 := norm_sub_sq_le_two_mul (y k ω - xStar) ((1 - β) • (y (k - 1) ω - xStar))
        rw [norm_smul, norm_eq_abs, abs_of_pos (by linarith only [hβ1]), mul_pow] at h1
        have h2 := mul_le_mul_of_nonneg_right (show (1 - β) ^ 2 ≤ 1 by nlinarith only [hβ0, hβ1])
          (sq_nonneg ‖y (k - 1) ω - xStar‖)
        exact (mul_le_mul_of_nonneg_left (show ‖(y k ω - xStar) - (1 - β) • (y (k - 1) ω - xStar)‖
          ^ 2 ≤ 2 * (‖y k ω - xStar‖ ^ 2 + ‖y (k - 1) ω - xStar‖ ^ 2) by linarith only [h1, h2])
          (by positivity)).trans_eq (by ring)
      exact (div_le_div_of_nonneg_right hnsq (ha_pos (k - 1) (by omega) ω).le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (div_le_div_of_nonneg_left (sq_nonneg _) (ha_pos (k - 2) (by omega) ω)
            (ha_mono (by omega : k - 2 ≤ k - 1) (by omega) ω))) (by positivity)))
  have hx_pt : ∀ k ∈ Icc 1 N, ∀ ω, ‖x k ω - xStar‖ ^ 2 / a (k - 1) ω ≤
      (((k : ℝ) / 2) / (1 + (k : ℝ) / 2)) * (‖x (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω) +
      (1 / (1 + (k : ℝ) / 2)) * (‖z k ω - xStar‖ ^ 2 / a (k - 1) ω) := fun k hk ω ↦ by
    rcases mem_Icc.mp hk with ⟨hk1, hkN⟩; set α : ℝ := ((k : ℝ) / 2) / (1 + (k : ℝ) / 2)
    have h1τ : (0 : ℝ) < 1 + (k : ℝ) / 2 := by positivity
    have h1α : 1 - α = 1 / (1 + (k : ℝ) / 2) := by dsimp only [α]; field_simp [h1τ.ne']; ring
    have hnsq : ‖x k ω - xStar‖ ^ 2 ≤ α * ‖x (k - 1) ω - xStar‖ ^ 2 + (1 - α) * ‖z k ω - xStar‖ ^ 2
        := by
      rw [show x k ω - xStar = α • (x (k - 1) ω - xStar) + (1 - α) • (z k ω - xStar) by
        rw [hx_rec k hk ω, ← h1α]; module, norm_affine_comb_sq]
      nlinarith only [mul_nonneg (mul_nonneg (by dsimp only [α]; positivity : 0 ≤ α)
        (by rw [h1α]; positivity : 0 ≤ 1 - α)) (sq_nonneg ‖x (k - 1) ω - xStar - (z k ω - xStar)‖)]
    rw [← h1α]
    exact (div_le_div_of_nonneg_right hnsq (ha_pos (k - 1) (by omega) ω).le).trans
      ((le_of_eq (by ring)).trans (add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) (ha_pos (k - 2) (by omega) ω)
          (ha_mono (by omega : k - 2 ≤ k - 1) (by omega) ω))
        (by dsimp only [α]; positivity)) le_rfl))
  exact ⟨hz1_int_le, hz_pt, hx_pt⟩

include hX_ne hX_closed hX_conv hf_conv hh_conv hh_lsc hgradF hxStar hs₀ hβ0 hβ hη₁ htildeD hv₀
  hx0_mem hx0_eq hy0 hy1 hz_rec hx_rec hy_rec ht_nn ht_zero hLtilde hLpop hbarL_eq hη_eq hv_zero
  hv_nn ha_eq hm_pos hn_pos hm_ge hn_ge_var hn_ge_a hbarL_meas hv_meas hz_meas hσ_meas hδ_meas
  hm_meas hn_meas hg_ce hg_var hgBarCurr_var hgBarPrev_var hL_var hg_int hd1_int hd3_int hd4_int
  hL_int in
/-- Horizon-`K` trajectory upper bound given iterate integrability and expectation bounds up to `K`,
deriving martingale and smoothness-fluctuation integrability internally. -/
theorem fixedN_horizon_bound (K : ℕ) (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (hz_int : ∀ j ∈ Finset.Icc 1 K, Integrable (fun ω ↦ ‖z j ω - xStar‖ ^ 2 / a (j - 1) ω) μ)
    (hx_int : ∀ j < K, Integrable (fun ω ↦ ‖x j ω - xStar‖ ^ 2 / a (j - 1) ω) μ)
    (hzB : ∀ j ∈ Finset.Icc 1 K, ∫ ω, ‖z j ω - xStar‖ ^ 2 / a (j - 1) ω ∂μ ≤
      4 * D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
        (β ^ 2 * (ctildeFixedN / β * v₀)))
    (hxB : ∀ j < K, ∫ ω, ‖x j ω - xStar‖ ^ 2 / a (j - 1) ω ∂μ ≤
      4 * D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD /
        (β ^ 2 * (ctildeFixedN / β * v₀))) :
    let a₀ := ctildeFixedN / β * v₀
    let D0Sq := D0SqFixedN η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let Ψ := compositeObj f h
    ∃ U : Ω → ℝ, Integrable U μ ∧
      (∀ ω, η (K + 1) ω * β * ((K : ℝ) / 2 + 1) * (Ψ (x K ω) - Ψ xStar) / a (K + 1) ω +
        ‖y (K + 1) ω - xStar‖ ^ 2 / (2 * a K ω) +
        ∑ k ∈ Finset.Icc 3 (K + 1),
          β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 / (4 * a (k - 1) ω) ≤ U ω) ∧
      ∫ ω, U ω ∂μ ≤ D0Sq / (2 * a₀) - (15 / 8) * β ^ 4 * tildeD ^ 2 / (cFixedN * a₀) := by
  intro a₀ D0Sq Ψ
  have hβ1 : β < 1 := by linarith only [hβ]
  have hcF : (0 : ℝ) < cFixedN := by rw [cFixedN_def]; norm_num
  have hctF : (0 : ℝ) < ctildeFixedN := by rw [ctildeFixedN_def]; norm_num
  have ha₀ : 0 < a₀ := by positivity
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hD0_def : D0Sq = 36 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 18 * (‖xStar - x₀‖ ^ 2 + tildeD ^ 2) :=
    rfl
  have hD0_nn : 0 ≤ D0Sq := by rw [hD0_def]; positivity
  obtain ⟨ha0_eq, ha_mono, ha_pos, hη_pos, hη_meas, _, ha_meas, hx_meas, hz_mem, _⟩ :=
    fixedN_basic hX_ne hX_closed hX_conv hh_conv hh_lsc hβ0 hβ hη₁ hv₀ hx0_mem hx0_eq hz_rec hx_rec
      hη_eq hv_zero ha_eq hbarL_meas hv_meas hz_meas
  change ∀ ω, a 0 ω = a₀ at ha0_eq
  have ha_ge : ∀ j ≤ N + 1, ∀ ω, a₀ ≤ a j ω := fun j hj ω ↦
    (ha0_eq ω).symm ▸ ha_mono (Nat.zero_le j) hj ω
  have h1m : 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hη1_eq : ∀ ω, η 1 ω = η₁ := fun ω ↦ by rw [hη_eq 1 h1m ω, stepsizeFixedN_one]
  have hg1_orth := fixedN_g1_orth (η₁ := η₁) (xStar := xStar) (a₀ := a₀) hx0_eq hg_ce hg_int h1m
  have hmain_step : ∀ k ∈ Icc 1 (N + 1),
      Integrable (fun ω ↦ η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ ∧
      ∫ ω, η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ∂μ ≤
        β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN) := fun k hk ↦
    fixedN_main_step_int_and_bound hβ0 htildeD (hη_meas k hk)
      (hσ_meas (k - 1) (by have := (mem_Icc.mp hk).2; omega))
      (hm_meas k hk) (hm_pos k hk) (hm_ge k hk) (hd1_int k hk) (hg_var k hk)
  have hnoise := fixedN_noise_sum_int_and_le hβ0 hβ1 hη₁ htildeD ha₀ hη_eq
    (fun k hk ↦ ha_ge k (by have := (Finset.mem_Icc.mp hk).2; omega)) hη_meas
    (fun k hk ↦ (ha_meas k (by have := (Finset.mem_Icc.mp hk).2; omega)).mono (fStep1_le_fFull ℱ k))
    hσ_meas hδ_meas hm_meas hn_meas hm_pos hn_pos hm_ge hn_ge_var
    hd1_int hd3_int hd4_int hg_var hgBarCurr_var hgBarPrev_var
  have hdist_i : ∀ k ∈ Finset.Icc 2 (K + 1), Integrable (fun ω ↦
      ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) μ := by
    intro k hk; have hk2 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
    exact integrable_add_fun
      (by simpa only [show k - 1 - 1 = k - 2 by omega] using
        hz_int (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (by simpa only [show ∀ ω, ‖xStar - x (k - 2) ω‖ = ‖x (k - 2) ω - xStar‖ from
        fun ω ↦ norm_sub_rev _ _, show k - 2 - 1 = k - 3 by omega] using hx_int (k - 2) (by omega))
  have hnorm_both := exp_smoothness_var_normalize (γ := fun _ ↦ 0) (τ := fun j ↦ (j : ℝ) / 2)
    (lam := 4) (ctilde := ctildeFixedN) (N := K) hβ0 hβ1 (by norm_num) hctF (fun _ ↦ le_rfl)
    (fun ω ↦ hv_zero ω ▸ hv₀) (fun j hj ↦ hv_nn j (Finset.Icc_subset_Icc_right hKN hj))
    (fun j hj ↦ ha_eq j (by omega)) (fun j hj ↦ hn_pos j (Finset.Icc_subset_Icc_right hKN hj))
    (fun j hj ↦ hn_meas j (Finset.Icc_subset_Icc_right hKN hj))
    (fun j hj ↦ hv_meas j (Finset.Icc_subset_Icc_right (by omega) hj))
    (fun k hk ↦ ⟨ha_meas (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega),
      (ha_meas (k - 2) (by have := (Finset.mem_Icc.mp hk).2; omega)).mono
        (fStep1_mono ℱ (by omega)),
      (ha_meas (k - 3) (by have := (Finset.mem_Icc.mp hk).2; omega)).mono
        (fStep1_mono ℱ (by omega))⟩)
    (fun j hj ↦ hz_meas j (Finset.Icc_subset_Icc_right (by omega) hj))
    (fun k hk ↦ (hx_meas (k - 2) (by have := (Finset.mem_Icc.mp hk).2; omega)).mono
      (fStep1_mono ℱ (by omega)))
    (fun j hj ↦ hL_int j (Finset.Icc_subset_Icc_right hKN hj))
    (fun j hj ↦ hL_var j (Finset.Icc_subset_Icc_right hKN hj))
    (fun k hk ↦ (hdist_i k hk).const_mul _)
  have hfluct_int : ∀ k ∈ Finset.Icc 2 (K + 1), Integrable (fun ω ↦
      (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
        (a (k - 1) ω * (((k - 1 : ℕ) : ℝ) / 2) ^ 2)) *
      (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω)) μ :=
    fun k hk ↦ by
      simpa only [gammaProd_zero_gamma, add_zero, mul_one, div_one, one_mul] using hnorm_both.1 k hk
  have hmart_int : ∀ k ∈ Finset.Icc 2 (K + 1), Integrable (fun ω ↦
      β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ / a (k - 1) ω) μ := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk2, hkK⟩
    have hkm : k ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1K : k - 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hgrad_m : AEStronglyMeasurable (fun ω ↦ gradF (x (k - 1) ω)) μ :=
      (integrable_condExp.congr (hg_ce k hkm)).aestronglyMeasurable
    have hdiff_m : AEStronglyMeasurable (fun ω ↦ g k ω - gradF (x (k - 1) ω)) μ :=
      (hg_int k hkm).aestronglyMeasurable.sub hgrad_m
    have hu_m : AEStronglyMeasurable (fun ω ↦
        (β * η k ω / a (k - 1) ω) • (xStar - z (k - 1) ω)) μ :=
      (((((hη_meas k hkm).mono (fFull_le ℱ (k - 1))).const_mul β).div
        ((ha_meas (k - 1) (by omega)).mono (fStep1_le ℱ (k - 1)))).smul
        (stronglyMeasurable_const.sub
          ((hz_meas (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mono
            (fStep1_le ℱ (k - 1))))).aestronglyMeasurable
    have heq_m : (fun ω ↦ β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
          a (k - 1) ω) =
        fun ω ↦ ⟪g k ω - gradF (x (k - 1) ω), (β * η k ω / a (k - 1) ω) • (xStar - z (k - 1) ω)⟫ :=
      funext fun ω ↦ by rw [real_inner_smul_right]; ring
    have hz_k_int : Integrable (fun ω ↦ ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω) μ := by
      simpa only [show k - 1 - 1 = k - 2 by omega] using hz_int (k - 1) hk1K
    have hdom : Integrable (fun ω ↦
        (β / (2 * a₀)) * (η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) +
        (β / 2) * (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω)) μ :=
      integrable_add_fun ((hmain_step k hkm).1.const_mul (β / (2 * a₀)))
        (hz_k_int.const_mul (β / 2))
    refine hdom.mono' (heq_m ▸ hdiff_m.inner hu_m) (Eventually.of_forall fun ω ↦ ?_)
    have hηp := hη_pos k hkm ω; have hp := ha_pos (k - 2) (by omega) ω
    have hq := ha_pos (k - 1) (by omega) ω
    have hcs := abs_real_inner_le_norm (g k ω - gradF (x (k - 1) ω)) (xStar - z (k - 1) ω)
    rw [norm_sub_rev xStar (z (k - 1) ω)] at hcs
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hβ0, abs_of_pos hηp, abs_of_pos hq]
    set r := η k ω * ‖g k ω - gradF (x (k - 1) ω)‖; set s := ‖z (k - 1) ω - xStar‖
    have hamgm : r * s / a (k - 1) ω ≤ r ^ 2 / (2 * a₀) + s ^ 2 / (2 * a (k - 2) ω) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hq (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (ha_ge (k - 1) (by omega) ω))
          (mul_nonneg hp.le (sq_nonneg r)),
        mul_nonneg (sub_nonneg.mpr (ha_mono (by omega : k - 2 ≤ k - 1) (by omega) ω))
          (mul_nonneg ha₀.le (sq_nonneg s)),
        mul_nonneg (mul_nonneg ha₀.le hp.le) (sq_nonneg (r - s))]
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (by positivity)) hq.le).trans
      ((le_of_eq (by dsimp only [r]; ring)).trans
        (mul_le_mul_of_nonneg_left hamgm hβ0.le))).trans_eq (by dsimp only [r, s]; ring)
  let Δ := fun k ω ↦ gradNoiseSq (g k ω - gradF (x (k - 1) ω))
    (g (k - 1) ω - gradF (x (k - 2) ω)) (gBarCurr (k - 1) ω - gradF (x (k - 1) ω))
    (gBarPrev (k - 1) ω - gradF (x (k - 2) ω))
  let U1 : Ω → ℝ := fun ω ↦ η₁ * ⟪g 1 ω - gradF x₀, xStar - x₀⟫ / a₀
  let U2 : ℝ := ‖xStar - x₀‖ ^ 2 / a₀ + 2 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / a₀
  let U3 : Ω → ℝ := fun ω ↦ (2 / a₀) * (η 1 ω ^ 2 * ‖g 1 ω - gradF (x 0 ω)‖ ^ 2)
  let U4 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 2 (K + 1),
    β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ / a (k - 1) ω
  let U5 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 2 (N + 1), 16 * β * η k ω ^ 2 * Δ k ω / a (k - 1) ω
  let U6 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 2 (K + 1),
    (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
      (a (k - 1) ω * (((k - 1 : ℕ) : ℝ) / 2) ^ 2)) *
    (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω)
  let U7 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 2 (K + 1), (β ^ 2 / (36 * ((N : ℝ) + 2))) *
    (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω + ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω)
  let U : Ω → ℝ := fun ω ↦ (((((U1 ω + U2) + U3 ω) + U4 ω) + U5 ω) + U6 ω) + U7 ω
  have hU3i : Integrable U3 μ := by
    simpa only [Nat.sub_self] using (hmain_step 1 h1m).1.const_mul (2 / a₀)
  have hU4i : Integrable U4 μ := integrable_finsetSum _ hmart_int
  have hU5i : Integrable U5 μ := integrable_finsetSum _ hnoise.1
  have hU6i : Integrable U6 μ := integrable_finsetSum _ hfluct_int
  have hU7i : Integrable U7 μ := integrable_finsetSum _ fun k hk ↦ (hdist_i k hk).const_mul _
  have h12 := integrable_add_fun hg1_orth.1 (integrable_const U2)
  have h123 := integrable_add_fun h12 hU3i
  have h1234 := integrable_add_fun h123 hU4i
  have h12345 := integrable_add_fun h1234 hU5i
  have h123456 := integrable_add_fun h12345 hU6i
  refine ⟨U, integrable_add_fun h123456 hU7i, ?_, ?_⟩
  · intro ω
    let barL' : ℕ → ℝ := fun j ↦ if j ∈ Finset.Icc 1 N then barL j ω else 0
    have hη_congr : ∀ k ∈ Finset.Icc 1 (N + 1), η k ω = stepsizeFixedN β η₁ barL' k :=
      fun k hk ↦ (hη_eq k hk ω).trans (stepsizeFixedN_congr_Icc (N := N)
        (fun j hj ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hj h).symm) k (Finset.mem_Icc.mp hk).2)
    have hadm := stepsizeFixedN_admissible (barL := barL') hβ0 hβ hη₁ fun j ↦ by
      dsimp only [barL']; split_ifs with hj
      · exact hbarL_eq j hj ω ▸ empLocalSmooth_nonneg (ht_nn j hj ω)
      · exact le_rfl
    have htr := prop_main_trajectory_unrelaxed hX_conv hf_conv hh_conv hgradF hK1 hβ0 hβ1
      (by norm_num : (0 : ℝ) < 4) (fun _ ↦ le_rfl)
      (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; positivity)
      (fun k hk ↦ hη_pos k (Finset.Icc_subset_Icc_right (by omega) hk) ω)
      (aSeq_pos hctF hβ0 (hv_zero ω ▸ hv₀) 0) (monotone_aSeq (by positivity) (fun i ↦ v i ω))
      (fun k hk ↦ hn_pos k (Finset.Icc_subset_Icc_right hKN hk) ω)
      (hx0_eq ω ▸ hx0_mem) (by rw [hy0 ω, hx0_eq ω]) (by rw [hy1 ω, hy0 ω])
      (fun k hk ↦ hz_mem k (Finset.Icc_subset_Icc_right (by omega) hk) ω)
      (fun k hk ↦ hx_rec k (Finset.Icc_subset_Icc_right hKN hk) ω)
      (fun k hk ↦ hy_rec k (Finset.Icc_subset_Icc_right (by omega) hk) ω)
      (fun k hk w hw ↦ by
        have hkm := Finset.Icc_subset_Icc_right (Nat.add_le_add_right hKN 1) hk
        simpa only [← hz_rec k hkm ω, hy0 ω] using
          anchoredProxStep_optimality hX_ne hX_closed hX_conv hh_conv hh_lsc
            (yPrev := y (k - 1) ω) (y₀ := x₀) (g := g k ω) (hη_pos k hkm ω) le_rfl hw)
      (fun k hk ↦ ht_nn k (Finset.Icc_subset_Icc_right hKN hk) ω)
      (fun k hk ↦ ht_zero k (Finset.Icc_subset_Icc_right hKN hk) ω)
      (fun k hk ↦ hLtilde k (Finset.Icc_subset_Icc_right hKN hk) ω)
      (fun k hk ↦ hLpop k (Finset.Icc_subset_Icc_right hKN hk) ω)
      (fun k hk ↦ by
        have hk2 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
        have hk1 : k - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [hη_congr k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ← hbarL_eq (k - 1) hk1 ω,
          zetaSeq_def]; simp only [zero_mul, add_zero, div_one, one_mul]
        simpa only [barL', hk1, ↓reduceIte] using hadm.1 k hk2)
      (fun k hk ↦ by
        have hk2 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
        simp only [gammaProd_zero_gamma, add_zero, mul_one, div_one]
        rw [hη_congr (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          hη_congr k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; exact hadm.2.1 k hk2)
      (by rw [hη_congr 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hη1_eq ω]; exact hadm.2.2.1)
      (fun k hk ↦ by
        have hk3 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
        rw [hη_congr k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          hη_congr (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]; exact hadm.2.2.2.2.1 k hk3)
      (fun _ _ ↦ by simp) hxStar (hx0_eq ω ▸ hs₀)
    dsimp only at htr
    simp only [gammaProd_zero_gamma, zetaSeq_def, zero_mul, mul_zero, zero_div,
      Finset.sum_const_zero, add_zero, mul_one, div_one, one_pow, one_mul, Nat.cast_one,
      hy0 ω, hx0_eq ω, hη1_eq ω] at htr
    have ha_sub : ∀ j ≤ K + 1, aSeq ctildeFixedN β (fun i ↦ v i ω) j = a j ω :=
      fun j hj ↦ (ha_eq j (by omega) ω).symm
    rw [ha_sub (K + 1) le_rfl, ha_sub K (by omega), ha_sub 0 (Nat.zero_le _), ha0_eq ω] at htr
    have hR14 : β * η 2 ω * ((1 : ℝ) / 2) * (Ψ x₀ - Ψ xStar) / a₀ +
        η₁ * (⟪g 1 ω, xStar - x₀⟫ + h xStar - h x₀) / a₀ ≤ U1 ω := by
      have hbm : β * η 2 ω * (1 / 2) ≤ η₁ := by
        have := mul_le_mul_of_nonneg_left
          ((hη_congr 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ▸ hadm.2.2.2.1) hβ0.le
        rw [mul_div_cancel₀ _ hβ0.ne'] at this; linarith only [this]
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbm
        (sub_nonneg.mpr (hxStar.2 x₀ hx0_mem))) ha₀.le
      have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show
        ⟪g 1 ω, xStar - x₀⟫ + h xStar - h x₀ ≤ ⟪g 1 ω - gradF x₀, xStar - x₀⟫ - (Ψ x₀ - Ψ xStar) by
          have := convexOn_add_inner_le hf_conv hx0_mem hxStar.1 (hgradF x₀ hx0_mem)
          rw [inner_sub_left]; dsimp only [Ψ]; rw [compositeObj_def, compositeObj_def]
          linarith only [this]) hη₁.le) ha₀.le
      dsimp only [U1]; ring_nf at h1 h3 ⊢; linarith only [h1, h3]
    have hR23 : ‖xStar - x₀‖ ^ 2 / 2 * (2 / a₀) + η₁ ^ 2 * ‖g 1 ω + s₀‖ ^ 2 / a₀ ≤ U2 + U3 ω := by
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show ‖g 1 ω + s₀‖ ^ 2 ≤
        2 * ‖gradF x₀ + s₀‖ ^ 2 + 2 * ‖g 1 ω - gradF x₀‖ ^ 2 by
          rw [show g 1 ω + s₀ = (gradF x₀ + s₀) + (g 1 ω - gradF x₀) by abel]
          exact norm_add_sq_le_two_mul _ _) (sq_nonneg η₁)) ha₀.le
      dsimp only [U2, U3]; rw [hη1_eq ω, hx0_eq ω]; ring_nf at hmul ⊢; linarith only [hmul]
    have hsum_z : ∑ k ∈ Finset.Icc 3 (K + 1), β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 /
          (4 * aSeq ctildeFixedN β (fun i ↦ v i ω) (k - 1)) =
        ∑ k ∈ Finset.Icc 3 (K + 1), β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 /
          (4 * a (k - 1) ω) := Finset.sum_congr rfl fun k hk ↦ by
      rw [ha_sub (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega)]
    have hsum_m : ∑ k ∈ Finset.Icc 2 (K + 1),
          β * η k ω * ⟪g k ω - gradF (x (k - 1) ω), xStar - z (k - 1) ω⟫ /
            aSeq ctildeFixedN β (fun i ↦ v i ω) (k - 1) = U4 ω := Finset.sum_congr rfl fun k hk ↦ by
      rw [ha_sub (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega)]
    have hsum_n : ∑ k ∈ Finset.Icc 2 (K + 1),
          16 * β * η k ω ^ 2 * Δ k ω / aSeq ctildeFixedN β (fun i ↦ v i ω) (k - 1) ≤ U5 ω := by
      rw [Finset.sum_congr rfl fun k hk ↦ by
        rw [ha_sub (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega)]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun k hk _ ↦ div_nonneg (mul_nonneg (by positivity) (gradNoiseSq_nonneg _ _ _ _))
          (ha_pos (k - 1) (by have := (Finset.mem_Icc.mp hk).2; omega) ω).le
    have hsum_f : ∑ k ∈ Finset.Icc 2 (K + 1),
          (9 * (n (k - 1) ω : ℝ) * β ^ 2 * 4 * (Ltilde (k - 1) ω - Lpop (k - 1) ω) ^ 2 /
              (aSeq ctildeFixedN β (fun i ↦ v i ω) (k - 1) * (((k - 1 : ℕ) : ℝ) / 2) ^ 2) +
            η k ω ^ 2 * aSeq ctildeFixedN β (fun i ↦ v i ω) (k - 2) /
              (36 * 4 * (n (k - 1) ω : ℝ))) *
          (‖z (k - 1) ω - xStar‖ ^ 2 / aSeq ctildeFixedN β (fun i ↦ v i ω) (k - 2) +
            ‖xStar - x (k - 2) ω‖ ^ 2 / aSeq ctildeFixedN β (fun i ↦ v i ω) (k - 3)) ≤
        U6 ω + U7 ω := by
      dsimp only [U6, U7]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk2 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
      rw [ha_sub (k - 1) (by omega), ha_sub (k - 2) (by omega), ha_sub (k - 3) (by omega), add_mul]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by
        have := ha_pos (k - 2) (by omega) ω; have := ha_pos (k - 3) (by omega) ω; positivity))
      have hη_sq : η k ω ^ 2 ≤ 4 * η (k - 1) ω ^ 2 := by
        rw [hη_eq k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ω,
          hη_eq (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ω]
        exact stepsizeFixedN_sq_le_four_mul_pred (barL := fun j ↦ barL j ω) hβ0 hβ1 hη₁ hk2
      have hn_p : (0 : ℝ) < (n (k - 1) ω : ℝ) :=
        Nat.cast_pos.mpr (hn_pos (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ω)
      have hna := hn_ge_a (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ω
      rw [show k - 1 - 1 = k - 2 by omega] at hna
      have hna' : ((N : ℝ) + 2) * η (k - 1) ω ^ 2 * a (k - 2) ω ≤ (n (k - 1) ω : ℝ) * β ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (by positivity : (0 : ℝ) < β ^ 3)).mp hna) (inv_pos.mpr hβ0).le
        rw [ha_eq (k - 2) (by omega) ω, aSeq_def]
        exact (le_of_eq (by field_simp [hβ0.ne'])).trans
          (hmul.trans_eq (by field_simp [hβ0.ne']))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hη_sq (ha_pos (k - 2) (by omega) ω).le) hN2.le
      nlinarith only [hprod, hna']
    rw [hsum_z, hsum_m] at htr; dsimp only [U, Δ] at htr hsum_n hsum_f ⊢
    linarith only [htr, hR14, hR23, hsum_n, hsum_f]
  · have hsplit : ∫ ω, U ω ∂μ = ∫ ω, U1 ω ∂μ + U2 + ∫ ω, U3 ω ∂μ + ∫ ω, U4 ω ∂μ +
        ∫ ω, U5 ω ∂μ + ∫ ω, U6 ω ∂μ + ∫ ω, U7 ω ∂μ := by
      dsimp only [U]
      rw [integral_add h123456 hU7i, integral_add h12345 hU6i, integral_add h1234 hU5i,
        integral_add h123 hU4i, integral_add h12 hU3i,
        integral_add hg1_orth.1 (integrable_const U2), integral_const, probReal_univ, one_smul]
    have hI3 : ∫ ω, U3 ω ∂μ ≤ 2 * β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN * a₀) := by
      dsimp only [U3]; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (by simpa only [Nat.sub_self] using (hmain_step 1 h1m).2)
        (by positivity)).trans_eq (by field_simp [hN2.ne', hcF.ne', ha₀.ne'])
    have hI4 : ∫ ω, U4 ω ∂μ = 0 := by
      dsimp only [U4]; rw [integral_finsetSum _ hmart_int]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
      have hkm : k ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simpa only [gammaProd_zero_gamma, add_zero, mul_one] using
        exp_martingale_inner_zero (γ := fun _ ↦ 0) (β := β) (k := k) (hη_meas k hkm)
          ((ha_meas (k - 1) (by omega)).mono (fStep1_le_fFull ℱ (k - 1)))
          ((hz_meas (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mono
            (fStep1_le_fFull ℱ (k - 1)))
          (hg_int k hkm) (hg_ce k hkm) (by
            simpa only [gammaProd_zero_gamma, add_zero, mul_one] using hmart_int k hk)
    have hdist_le : ∀ k ∈ Finset.Icc 2 (K + 1),
        ∫ ω, (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω +
          ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) ∂μ ≤ 8 * D0Sq / (β ^ 2 * a₀) := fun k hk ↦ by
      have hk2 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
      have hrev : ∀ ω, ‖xStar - x (k - 2) ω‖ = ‖x (k - 2) ω - xStar‖ := fun _ ↦ norm_sub_rev _ _
      rw [integral_add
        (by simpa only [show k - 1 - 1 = k - 2 by omega] using
          hz_int (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (by simpa only [hrev, show k - 2 - 1 = k - 3 by omega] using hx_int (k - 2) (by omega))]
      have hb1 : ∫ ω, ‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
        simpa only [show k - 1 - 1 = k - 2 by omega] using
          hzB (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hb2 : ∫ ω, ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
        simpa only [hrev, show k - 2 - 1 = k - 3 by omega] using hxB (k - 2) (by omega)
      linarith only [hb1, hb2,
        show 4 * D0Sq / (β ^ 2 * a₀) + 4 * D0Sq / (β ^ 2 * a₀) = 8 * D0Sq / (β ^ 2 * a₀) by ring]
    have hI6 : ∫ ω, U6 ω ∂μ ≤ D0Sq / (6 * a₀) := by
      have hnorm := hnorm_both.2
      simp only [gammaProd_zero_gamma, add_zero, mul_one, div_one, one_mul] at hnorm
      rw [integral_finsetSum _ fun k hk ↦ (hdist_i k hk).const_mul _] at hnorm
      have hsum_inv : ∑ k ∈ Finset.Icc 2 (K + 1), (((k - 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
        have heq : ∀ M : ℕ, ∑ k ∈ Finset.Icc 2 (M + 1), (((k - 1 : ℕ) : ℝ) ^ 2)⁻¹ =
            ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ 2)⁻¹ := fun M ↦ by
          induction M with
          | zero => simp
          | succ r ih =>
            rw [show r + 1 + 1 = (r + 1) + 1 from rfl,
              Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 2),
              Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), ih, Nat.add_sub_cancel]
        exact (heq K) ▸ sum_Icc_inv_sq_le_two K
      have hstep_le : ∑ k ∈ Finset.Icc 2 (K + 1),
            ∫ ω, (9 * β ^ 3 * 4 / (ctildeFixedN * (((k - 1 : ℕ) : ℝ) / 2) ^ 2)) *
              (‖z (k - 1) ω - xStar‖ ^ 2 / a (k - 2) ω +
                ‖xStar - x (k - 2) ω‖ ^ 2 / a (k - 3) ω) ∂μ ≤
          (1152 * β * D0Sq / (ctildeFixedN * a₀)) *
            ∑ k ∈ Finset.Icc 2 (K + 1), (((k - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [integral_const_mul]
        have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        exact (mul_le_mul_of_nonneg_left (hdist_le k hk) (by positivity)).trans_eq
          (by field_simp [hctF.ne', hβ0.ne', ha₀.ne', hk1_ne]; ring)
      refine hnorm.trans (hstep_le.trans
        ((mul_le_mul_of_nonneg_left hsum_inv (by positivity)).trans ?_))
      rw [ctildeFixedN_def]
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right
        (show 1152 * β * 2 / 1728 ≤ 1 / 6 by linarith only [hβ])
        (by positivity : 0 ≤ D0Sq / a₀)).trans_eq (by ring))
    have hI7 : ∫ ω, U7 ω ∂μ ≤ 2 / 9 * D0Sq / a₀ := by
      dsimp only [U7]; rw [integral_finsetSum _ fun k hk ↦ (hdist_i k hk).const_mul _]
      have hKN_le : (K : ℝ) / ((N : ℝ) + 2) ≤ 1 := (div_le_one hN2).mpr (by
        have : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
        linarith only [this])
      calc _ ≤ ∑ _k ∈ Finset.Icc 2 (K + 1),
              (β ^ 2 / (36 * ((N : ℝ) + 2))) * (8 * D0Sq / (β ^ 2 * a₀)) :=
            Finset.sum_le_sum fun k hk ↦ by
              rw [integral_const_mul]
              exact mul_le_mul_of_nonneg_left (hdist_le k hk) (by positivity)
        _ = ((K : ℝ) / ((N : ℝ) + 2)) * (2 / 9 * D0Sq / a₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show K + 1 + 1 - 2 = K by omega]
            field_simp [hβ0.ne', hN2.ne', ha₀.ne']; ring
        _ ≤ 2 / 9 * D0Sq / a₀ := by simpa using mul_le_mul_of_nonneg_right hKN_le (by positivity)
    have hnoise_all : 2 * β ^ 2 * tildeD ^ 2 / (((N : ℝ) + 2) * cFixedN * a₀) +
        144 * β ^ 3 * tildeD ^ 2 / (cFixedN * a₀) +
        (15 / 8) * β ^ 4 * tildeD ^ 2 / (cFixedN * a₀) ≤ tildeD ^ 2 / a₀ := by
      have h1 : 2 * β ^ 2 / (((N : ℝ) + 2) * cFixedN) ≤ β ^ 2 / cFixedN := by
        rw [div_le_div_iff₀ (by positivity) hcF]
        linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (show (2 : ℝ) ≤ (N : ℝ) + 2 by linarith only [Nat.cast_nonneg (α := ℝ) N])
          (sq_nonneg β)) hcF.le]
      have h2 : β ^ 2 / cFixedN + 144 * β ^ 3 / cFixedN + (15 / 8) * β ^ 4 / cFixedN ≤ 1 := by
        rw [← add_div, ← add_div, div_le_one hcF, cFixedN_def]
        have hb2 : β ^ 2 ≤ 1 / 64 := by nlinarith only [hβ0, hβ]
        have hb3 : β ^ 3 ≤ 1 / 512 := by nlinarith only [hβ0, hβ, hb2]
        have hb4 : β ^ 4 ≤ 1 / 4096 := by nlinarith only [hβ0, hβ, hb3]
        linarith only [hb2, hb3, hb4]
      exact (le_of_eq (by field_simp [hN2.ne', hcF.ne', ha₀.ne'])).trans
        ((mul_le_mul_of_nonneg_right (show 2 * β ^ 2 / (((N : ℝ) + 2) * cFixedN) +
          144 * β ^ 3 / cFixedN + (15 / 8) * β ^ 4 / cFixedN ≤ 1 by linarith only [h1, h2])
          (by positivity : 0 ≤ tildeD ^ 2 / a₀)).trans_eq (one_mul _))
    have hU2_n : U2 + tildeD ^ 2 / a₀ = D0Sq / (18 * a₀) := by
      dsimp only [U2]; rw [hD0_def]; field_simp [ha₀.ne']; ring
    have h49 : D0Sq / (18 * a₀) + D0Sq / (6 * a₀) + 2 / 9 * D0Sq / a₀ ≤ D0Sq / (2 * a₀) := by
      linarith only [(by positivity : 0 ≤ D0Sq / a₀), show D0Sq / (18 * a₀) + D0Sq / (6 * a₀) +
        2 / 9 * D0Sq / a₀ = (4 / 9) * (D0Sq / a₀) by ring,
        show D0Sq / (2 * a₀) = (1 / 2) * (D0Sq / a₀) by ring]
    linarith only [hsplit, hg1_orth.2, hI3, hI4, hnoise.2, hI6, hI7, hnoise_all, hU2_n, h49]


end FixedNConvergence

end Papers.arxiv_2604_06525
