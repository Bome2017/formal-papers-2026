module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.UnitModeRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Finite Sampling Period Convergence Rate for General Bernstein Measures

This module formalizes Appendix C (`\label{app:remainders}`) and Theorem 2 (`\label{thm:rate}`)
for general completely monotone autocovariances `C(τ) = ∫ e^{-γ τ} dμ(γ)` represented by a finite
Bernstein measure `μ : Measure ℝ≥0` in Idil Gözel, *"Learning Suffers More Than the Policy Class
Under Partial Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`), under standard Lean
axioms. Single-mode regularity, global/uniform quadratic moment remainders, and local monotonicity
of `Φ_h` are factored into `Papers.«arxiv-2608.07228».UnitModeRegularity` and re-exported publicly.
The finite-first-moment counterexample refuting Appendix C's `O(h²)` remainder bound when
`∫ γ² dμ = ∞` lives in `Papers.«arxiv-2608.07228».BernsteinCounterexample`.

## Main declarations

* `Papers.«arxiv-2608.07228».bernsteinPhi_sub_limit_eq`: exact algebraic decomposition of
  `bernsteinEquilibriumPhi ρ q r μ s_e h κ - limitEquilibriumPhi (μ.real Set.univ) s_e κ`.
* `Papers.«arxiv-2608.07228».HasFirstOrderBernsteinEquilibrium`,
  `HasQuadraticBernsteinEquilibrium`: transparent predicates for local uniqueness, quantitative
  `O(h²)` remainder, and first-order slope limit `(κ_eq h - χ(σ)) / h → rateCoeffC1 σ ρ γ̄`.
* `Papers.«arxiv-2608.07228».exists_bernsteinEquilibrium_firstOrder`: root existence, local
  uniqueness, and first-order slope limit `(κ_eq h - χ(σ)) / h → rateCoeffC1 σ ρ γ̄` under finite
  first moment `∫ γ dμ < ∞`.
* `Papers.«arxiv-2608.07228».exists_unique_bernsteinEquilibrium_expansion`: root existence, local
  uniqueness, quantitative `O(h²)` expansion, and slope limit under finite second moment.
* `Papers.«arxiv-2608.07228».exists_bernsteinEquilibrium_firstOrder_of_completelyMonotone`,
  `exists_unique_bernsteinEquilibrium_expansion_of_completelyMonotone`: corollaries for
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi` via `TauCeti.bernsteinMeasure`.
* `Papers.«arxiv-2608.07228».exists_bernsteinEquilibrium_firstOrder_of_representsLaplace`,
  `exists_unique_bernsteinEquilibrium_expansion_of_representsLaplace`,
  `exists_unique_bernsteinEquilibrium_expansion_of_powerLaw`: corollaries for explicit
  `TauCeti.RepresentsLaplace` measures and Gamma-represented power-law kernels
  `C(τ) = C₀ (1 + τ / b)^{-a}` (including the `a = 3/2, b = 1` power-law kernel of Section 6.2).
* `Papers.«arxiv-2608.07228».nonvacuity_bernsteinEquilibrium_infiniteSupport`,
  `nonvacuity_bernsteinEquilibrium_completelyMonotone`: unconditional non-vacuity witnesses.

## Source correspondence

* `\eqref{eq:Phih}`, `\label{thm:rate}`, `\label{app:remainders}` (`report.tex:1388–1460`):
  `exists_bernsteinEquilibrium_firstOrder`, `exists_unique_bernsteinEquilibrium_expansion`,
  `exists_bernsteinEquilibrium_firstOrder_of_completelyMonotone`,
  `exists_unique_bernsteinEquilibrium_expansion_of_completelyMonotone`,
  `exists_bernsteinEquilibrium_firstOrder_of_representsLaplace`,
  `exists_unique_bernsteinEquilibrium_expansion_of_representsLaplace`,
  `exists_unique_bernsteinEquilibrium_expansion_of_powerLaw` (with the finite-first-moment
  counterexample in `Papers.«arxiv-2608.07228».BernsteinCounterexample`).
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory Set Topology
open scoped BigOperators NNReal ENNReal

/-! ### First-Order Theorem 2 Under Finite First Moment -/

/-- Exact algebraic decomposition of
`bernsteinEquilibriumPhi ρ q r μ s_e h κ - limitEquilibriumPhi (μ.real Set.univ) s_e κ`. -/
theorem bernsteinPhi_sub_limit_eq (ρ q r s_e h κ : ℝ) (μ : Measure ℝ≥0) :
    let C₀ := μ.real Set.univ
    let M0 := scalingMomentM C₀ s_e κ; let X0 := scalingMomentX C₀ s_e κ
    let Mh := bernsteinMhat μ s_e κ h; let Xh := bernsteinXhat μ s_e κ h
    let β := Real.exp (-ρ * h)
    bernsteinEquilibriumPhi ρ q r μ s_e h κ - limitEquilibriumPhi C₀ s_e κ =
      (κ * (Mh + M0) - β * κ ^ 2 * Xh) * (Mh - M0) +
      (-κ * β * (Xh + X0) - β * κ ^ 2 * M0) * (Xh - X0) +
      (κ * X0 ^ 2 + κ ^ 2 * M0 * X0) * (1 - β) -
      β * (q * h ^ 2 / r) * Mh * Xh := by
  intro C₀ M0 X0 Mh Xh β
  rw [bernsteinEquilibriumPhi_def, exactEquilibriumPhi_def, limitEquilibriumPhi_def]; ring

private lemma tendsto_integral_unitMode_div (μ : Measure ℝ≥0)
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) {κ₁ κ₂ χ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2)
    {u : ℝ → ℝ → ℝ → ℝ} {du : ℝ → ℝ}
    (hcont : ∀ κ ∈ Set.Ioo (0 : ℝ) 2, ∀ h ≥ 0, Continuous (fun γ : ℝ≥0 ↦ u (γ : ℝ) κ h))
    (hslope : ∃ S > 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ≥ 0, ∀ γ : ℝ≥0,
      |u (γ : ℝ) κ h - 1 / κ ^ 2| ≤ S * (γ : ℝ) * h)
    (hrem : ∀ γ : ℝ, ∃ h₀ > 0, ∃ C ≥ 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h : ℝ, |h| ≤ h₀ →
      |u (γ : ℝ) κ h - (1 / κ ^ 2 + γ * h * du κ)| ≤ C * h ^ 2)
    (hdu : ContinuousAt du χ) {κ_eq : ℝ → ℝ} (hκ_lim : Tendsto κ_eq (𝓝[>] 0) (𝓝 χ))
    (hκ_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), κ_eq h ∈ Set.Icc κ₁ κ₂) :
    Tendsto (fun h ↦ (∫ γ : ℝ≥0, (u (γ : ℝ) (κ_eq h) h - 1 / (κ_eq h) ^ 2) ∂μ) / h)
      (𝓝[>] 0) (𝓝 ((∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * du χ)) := by
  have hsub : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦
    ⟨hκ₁.trans_le hκ.1, hκ.2.trans_lt hκ₂⟩
  obtain ⟨S, _, hS_bound⟩ := hslope
  rw [show (fun h ↦ (∫ γ : ℝ≥0, (u (γ : ℝ) (κ_eq h) h - 1 / (κ_eq h) ^ 2) ∂μ) / h) =
      fun h ↦ ∫ γ : ℝ≥0, (u (γ : ℝ) (κ_eq h) h - 1 / (κ_eq h) ^ 2) / h ∂μ from
    funext fun h ↦ (integral_div h _).symm, ← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun γ : ℝ≥0 ↦ S * (γ : ℝ))
    ?_ ?_ (hL.const_mul S) (Filter.Eventually.of_forall fun γ ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin, hκ_mem] with h hh hκ
    exact ((hcont (κ_eq h) (hsub hκ) h hh.le).sub continuous_const).div_const h
      |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hκ_mem] with h hh hκ
    refine Filter.Eventually.of_forall fun γ ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right (hS_bound (κ_eq h) hκ h hh.le γ) hh.le).trans_eq
      (by field_simp [hh.ne'])
  · obtain ⟨h₀, hh₀, C, _, hC_rem⟩ := hrem (γ : ℝ)
    have hdiff : Tendsto (fun h ↦
        (u (γ : ℝ) (κ_eq h) h - 1 / (κ_eq h) ^ 2) / h - (γ : ℝ) * du (κ_eq h))
        (𝓝[>] 0) (𝓝 0) := by
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' ?_ (by simpa using ((tendsto_const_nhds (x := C)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun h : ℝ ↦ C * h) (𝓝[>] 0) (𝓝 (C * 0))))
      filter_upwards [Ioo_mem_nhdsGT hh₀, hκ_mem] with h hh hκ
      have habs : |h| ≤ h₀ := by rw [abs_of_pos hh.1]; exact hh.2.le
      rw [sub_zero, Real.norm_eq_abs,
        show (u (γ : ℝ) (κ_eq h) h - 1 / (κ_eq h) ^ 2) / h - (γ : ℝ) * du (κ_eq h) =
          (u (γ : ℝ) (κ_eq h) h - (1 / (κ_eq h) ^ 2 + (γ : ℝ) * h * du (κ_eq h))) / h by
          field_simp [hh.1.ne']; ring, abs_div, abs_of_pos hh.1]
      exact (div_le_div_of_nonneg_right (hC_rem (κ_eq h) hκ h habs) hh.1.le).trans_eq
        (by field_simp [hh.1.ne'])
    simpa using hdiff.add ((tendsto_const_nhds (x := (γ : ℝ))).mul (hdu.tendsto.comp hκ_lim))

private lemma bernsteinEquilibriumPhi_sub_limit_bound {ρ q r s_e : ℝ}
    (μ : Measure ℝ≥0) (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r)
    {κ₁ κ₂ DM DX : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2)
    (hsub₀ : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2) (hDM : 0 < DM)
    (hDM_bound : ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ≥ 0,
      |bernsteinMhat μ s_e κ h - scalingMomentM (μ.real Set.univ) s_e κ| ≤
        (h * ∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * DM)
    (hDX : 0 < DX)
    (hDX_bound : ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ≥ 0,
      |bernsteinXhat μ s_e κ h - scalingMomentX (μ.real Set.univ) s_e κ| ≤
        (h * ∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * DX) :
    ∃ C_Φ > 0, ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ h ∈ Set.Icc (0 : ℝ) 1,
      |bernsteinEquilibriumPhi ρ q r μ s_e h κ -
        limitEquilibriumPhi (μ.real Set.univ) s_e κ| ≤ C_Φ * h := by
  let C₀ : ℝ := μ.real Set.univ; have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
  let L : ℝ := ∫ γ : ℝ≥0, (γ : ℝ) ∂μ; have hL_nn : 0 ≤ L := integral_nonneg fun γ ↦ γ.2
  have h2κ₂ : 0 < 2 - κ₂ := sub_pos.mpr hκ₂
  let B : ℝ := C₀ / κ₁ ^ 2 + s_e / (κ₁ * (2 - κ₂)) + C₀ / κ₁ + L * DM + L * DX + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let C_Φ : ℝ := 8 * B * (L * DM) + 8 * B * (L * DX) + 6 * B ^ 2 * ρ + (|q| / r) * B ^ 2 + 1
  refine ⟨C_Φ, by dsimp [C_Φ]; positivity, fun κ hκ h hh ↦ ?_⟩
  have hκ_Ioo := hsub₀ hκ; have h2κ : 0 < 2 - κ := sub_pos.mpr hκ_Ioo.2
  have hκ_le : |κ| ≤ 2 := by rw [abs_of_pos hκ_Ioo.1]; exact hκ_Ioo.2.le
  set M0 := scalingMomentM C₀ s_e κ; set X0 := scalingMomentX C₀ s_e κ
  set Mh := bernsteinMhat μ s_e κ h; set Xh := bernsteinXhat μ s_e κ h
  have hM0_le : |M0| ≤ C₀ / κ₁ ^ 2 + s_e / (κ₁ * (2 - κ₂)) := by
    rw [show M0 = C₀ / κ ^ 2 + s_e / (κ * (2 - κ)) from scalingMomentM_def _ _ _,
      abs_of_nonneg (add_nonneg (div_nonneg hC₀_nn (sq_nonneg _))
        (div_nonneg hse.le (mul_nonneg hκ_Ioo.1.le h2κ.le)))]
    exact add_le_add (div_le_div_of_nonneg_left hC₀_nn (sq_pos_of_pos hκ₁)
        (pow_le_pow_left₀ hκ₁.le hκ.1 2))
      (div_le_div_of_nonneg_left hse.le (by positivity)
        (mul_le_mul hκ.1 (by linarith [hκ.2]) h2κ₂.le hκ_Ioo.1.le))
  have hX0_le : |X0| ≤ C₀ / κ₁ ^ 2 + s_e / (κ₁ * (2 - κ₂)) + C₀ / κ₁ := by
    rw [show X0 = (1 - κ) * M0 + C₀ / κ from scalingMomentX_def _ _ _]
    have ha1 : |1 - κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ_Ioo.2], by linarith [hκ_Ioo.1]⟩
    have h1 := (abs_add_le ((1 - κ) * M0) (C₀ / κ)).trans_eq (by rw [abs_mul])
    have h2 := mul_le_mul ha1 hM0_le (abs_nonneg _) zero_le_one
    have h3 : |C₀ / κ| ≤ C₀ / κ₁ := by
      rw [abs_of_nonneg (div_nonneg hC₀_nn hκ_Ioo.1.le)]
      exact div_le_div_of_nonneg_left hC₀_nn hκ₁ hκ.1
    linarith
  have hdM : |Mh - M0| ≤ h * L * DM := hDM_bound κ hκ h hh.1
  have hdX : |Xh - X0| ≤ h * L * DX := hDX_bound κ hκ h hh.1
  have hM0_B : |M0| ≤ B := by
    have : 0 ≤ C₀ / κ₁ + L * DM + L * DX + 1 := by positivity
    dsimp [B]; linarith
  have hX0_B : |X0| ≤ B := by
    have : 0 ≤ L * DM + L * DX + 1 := by positivity
    dsimp [B]; linarith
  have hMh_le : |Mh| ≤ B := by
    have h1 : h * L * DM ≤ L * DM :=
      (mul_assoc h L DM).symm ▸ mul_le_of_le_one_left (mul_nonneg hL_nn hDM.le) hh.2
    have h2 : |Mh| ≤ |Mh - M0| + |M0| := by
      simpa [sub_add_cancel] using abs_add_le (Mh - M0) M0
    have : 0 ≤ C₀ / κ₁ + L * DX + 1 := by positivity
    dsimp [B]; linarith
  have hXh_le : |Xh| ≤ B := by
    have h1 : h * L * DX ≤ L * DX :=
      (mul_assoc h L DX).symm ▸ mul_le_of_le_one_left (mul_nonneg hL_nn hDX.le) hh.2
    have h2 : |Xh| ≤ |Xh - X0| + |X0| := by
      simpa [sub_add_cancel] using abs_add_le (Xh - X0) X0
    have : 0 ≤ L * DM + 1 := by positivity
    dsimp [B]; linarith
  set β := Real.exp (-ρ * h); have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_le : β ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hρ, hh.1])
  have h1mβ : |1 - β| ≤ ρ * h := by
    rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp (-ρ * h)]
  have hh_sq : |h| ^ 2 ≤ h := by
    rw [sq_abs]; simpa [sq] using mul_le_mul_of_nonneg_left hh.2 hh.1
  rw [bernsteinPhi_sub_limit_eq]
  have hMsum : |Mh + M0| ≤ B + B := (abs_add_le Mh M0).trans (add_le_add hMh_le hM0_B)
  have hXsum : |Xh + X0| ≤ B + B := (abs_add_le Xh X0).trans (add_le_add hXh_le hX0_B)
  have hc1 : |κ * (Mh + M0) - β * κ ^ 2 * Xh| ≤ 8 * B := by
    have h1 := abs_sub (κ * (Mh + M0)) (β * κ ^ 2 * Xh)
    simp only [abs_mul, abs_pow, abs_of_pos hβ_pos] at h1
    calc _ ≤ |κ| * |Mh + M0| + β * |κ| ^ 2 * |Xh| := h1
      _ ≤ 2 * (B + B) + 1 * 2 ^ 2 * B := by gcongr
      _ = 8 * B := by ring
  have hc2 : |-κ * β * (Xh + X0) - β * κ ^ 2 * M0| ≤ 8 * B := by
    have h1 := abs_sub (-κ * β * (Xh + X0)) (β * κ ^ 2 * M0)
    simp only [abs_mul, abs_neg, abs_pow, abs_of_pos hβ_pos] at h1
    calc _ ≤ |κ| * β * |Xh + X0| + β * |κ| ^ 2 * |M0| := h1
      _ ≤ 2 * 1 * (B + B) + 1 * 2 ^ 2 * B := by gcongr
      _ = 8 * B := by ring
  have hc3 : |κ * X0 ^ 2 + κ ^ 2 * M0 * X0| ≤ 6 * B ^ 2 := by
    have h1 := abs_add_le (κ * X0 ^ 2) (κ ^ 2 * M0 * X0); simp only [abs_mul, abs_pow] at h1
    calc _ ≤ |κ| * |X0| ^ 2 + |κ| ^ 2 * |M0| * |X0| := h1
      _ ≤ 2 * B ^ 2 + 2 ^ 2 * B * B := by gcongr
      _ = 6 * B ^ 2 := by ring
  have ht1 : |(κ * (Mh + M0) - β * κ ^ 2 * Xh) * (Mh - M0)| ≤ 8 * B * (L * DM) * h := by
    rw [abs_mul]; exact (mul_le_mul hc1 hdM (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2 : |(-κ * β * (Xh + X0) - β * κ ^ 2 * M0) * (Xh - X0)| ≤ 8 * B * (L * DX) * h := by
    rw [abs_mul]; exact (mul_le_mul hc2 hdX (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht3 : |(κ * X0 ^ 2 + κ ^ 2 * M0 * X0) * (1 - β)| ≤ 6 * B ^ 2 * ρ * h := by
    rw [abs_mul]; exact (mul_le_mul hc3 h1mβ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |β * (q * h ^ 2 / r) * Mh * Xh| ≤ (|q| / r) * B ^ 2 * h := by
    have : 0 ≤ |q| * h / r := div_nonneg (mul_nonneg (abs_nonneg q) hh.1) hr.le
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos hβ_pos, abs_of_pos hr]
    calc β * (|q| * |h| ^ 2 / r) * |Mh| * |Xh| ≤ 1 * (|q| * h / r) * B * B := by gcongr
      _ = (|q| / r) * B ^ 2 * h := by ring
  have htri : ∀ x y z w : ℝ, |x + y + z - w| ≤ |x| + |y| + |z| + |w| := fun x y z w ↦ by
    linarith [abs_sub (x + y + z) w, abs_add_le (x + y) z, abs_add_le x y]
  have hCΦ_eq : C_Φ * h = 8 * B * (L * DM) * h + 8 * B * (L * DX) * h +
      6 * B ^ 2 * ρ * h + (|q| / r) * B ^ 2 * h + 1 * h := by dsimp [C_Φ]; ring
  exact (htri _ _ _ _).trans (by linarith [hh.1])

private lemma tendsto_bernsteinMhat_sub_div (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) (s_e : ℝ)
    {χ κ₁ κ₂ : ℝ} (hχ : χ ∈ Set.Ioo (0 : ℝ) 2) (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2)
    (hsub₀ : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2)
    {κ_eq : ℝ → ℝ} (hκ_lim : Tendsto κ_eq (𝓝[>] 0) (𝓝 χ))
    (hκ_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), κ_eq h ∈ Set.Icc κ₁ κ₂) :
    Tendsto (fun h ↦
        (bernsteinMhat μ s_e (κ_eq h) h - scalingMomentM (μ.real Set.univ) s_e (κ_eq h)) / h)
      (𝓝[>] 0) (𝓝 ((∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeMDeriv χ)) := by
  have heq : (fun h ↦
      (bernsteinMhat μ s_e (κ_eq h) h - scalingMomentM (μ.real Set.univ) s_e (κ_eq h)) / h)
      =ᶠ[𝓝[>] 0]
      fun h ↦ (∫ γ : ℝ≥0, (unitModeM (γ : ℝ) (κ_eq h) h - 1 / (κ_eq h) ^ 2) ∂μ) / h := by
    filter_upwards [self_mem_nhdsWithin, hκ_mem] with h hh hκ
    rw [bernsteinMhat_def, scalingMomentM_def,
      integral_sub (integrable_unitMode_nnreal μ (hsub₀ hκ) hh.le).1 (integrable_const _),
      integral_const, smul_eq_mul]; ring
  refine (tendsto_integral_unitMode_div μ hL hκ₁ hκ₂
    (fun κ hκ h hh ↦ (continuous_unitMode_nnreal_of_mem hκ hh).1)
    ⟨max (sSup (lemmaRSlopeM '' Set.Icc κ₁ κ₂)) 1, by positivity, fun κ hκ h hh γ ↦
      ((abs_unitModeM_sub_le γ.2 (hsub₀ hκ) hh).trans (min_le_left _ _)).trans
        ((mul_le_mul_of_nonneg_right
          ((le_csSup (isCompact_Icc.bddAbove_image (continuousOn_lemmaRSlopeM.mono hsub₀))
            ⟨κ, hκ, rfl⟩).trans (le_max_left _ _)) (mul_nonneg γ.2 hh)).trans_eq
          (mul_assoc _ _ _).symm)⟩
    (fun γ ↦ by
      obtain ⟨h₀, hh₀, C, hC, hrem⟩ := exists_uniform_unitMode_quadratic_rem γ hκ₁ hκ₂
      exact ⟨h₀, hh₀, C, hC, fun κ hκ h hh ↦ (hrem κ hκ h hh).1⟩)
    (continuousOn_unitModeDeriv_Ioo.1.continuousAt (isOpen_Ioo.mem_nhds hχ))
    hκ_lim hκ_mem).congr' heq.symm

private lemma tendsto_bernsteinXhat_sub_div (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ) (s_e : ℝ)
    {χ κ₁ κ₂ : ℝ} (hχ : χ ∈ Set.Ioo (0 : ℝ) 2) (hκ₁ : 0 < κ₁) (hκ₂ : κ₂ < 2)
    (hsub₀ : Set.Icc κ₁ κ₂ ⊆ Set.Ioo (0 : ℝ) 2)
    {κ_eq : ℝ → ℝ} (hκ_lim : Tendsto κ_eq (𝓝[>] 0) (𝓝 χ))
    (hκ_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), κ_eq h ∈ Set.Icc κ₁ κ₂) :
    Tendsto (fun h ↦
        (bernsteinXhat μ s_e (κ_eq h) h - scalingMomentX (μ.real Set.univ) s_e (κ_eq h)) / h)
      (𝓝[>] 0) (𝓝 ((∫ γ : ℝ≥0, (γ : ℝ) ∂μ) * unitModeXDeriv χ)) := by
  have heq : (fun h ↦
      (bernsteinXhat μ s_e (κ_eq h) h - scalingMomentX (μ.real Set.univ) s_e (κ_eq h)) / h)
      =ᶠ[𝓝[>] 0]
      fun h ↦ (∫ γ : ℝ≥0, (unitModeX (γ : ℝ) (κ_eq h) h - 1 / (κ_eq h) ^ 2) ∂μ) / h := by
    filter_upwards [self_mem_nhdsWithin, hκ_mem] with h hh hκ
    rw [bernsteinXhat_def, scalingMomentX_def, scalingMomentM_def,
      integral_sub (integrable_unitMode_nnreal μ (hsub₀ hκ) hh.le).2 (integrable_const _),
      integral_const, smul_eq_mul]
    field_simp [(hsub₀ hκ).1.ne', (sub_pos.mpr (hsub₀ hκ).2).ne', hh.ne']; ring
  refine (tendsto_integral_unitMode_div μ hL hκ₁ hκ₂
    (fun κ hκ h hh ↦ (continuous_unitMode_nnreal_of_mem hκ hh).2)
    ⟨max (sSup (lemmaRSlopeX '' Set.Icc κ₁ κ₂)) 1, by positivity, fun κ hκ h hh γ ↦
      ((abs_unitModeX_sub_le γ.2 (hsub₀ hκ) hh).trans (min_le_left _ _)).trans
        ((mul_le_mul_of_nonneg_right
          ((le_csSup (isCompact_Icc.bddAbove_image (continuousOn_lemmaRSlopeX.mono hsub₀))
            ⟨κ, hκ, rfl⟩).trans (le_max_left _ _)) (mul_nonneg γ.2 hh)).trans_eq
          (mul_assoc _ _ _).symm)⟩
    (fun γ ↦ by
      obtain ⟨h₀, hh₀, C, hC, hrem⟩ := exists_uniform_unitMode_quadratic_rem γ hκ₁ hκ₂
      exact ⟨h₀, hh₀, C, hC, fun κ hκ h hh ↦ (hrem κ hκ h hh).2⟩)
    (continuousOn_unitModeDeriv_Ioo.2.continuousAt (isOpen_Ioo.mem_nhds hχ))
    hκ_lim hκ_mem).congr' heq.symm

/-- First-order equilibrium property: existence of a neighborhood `[χ(σ) - δ, χ(σ) + δ] ⊂ (0, 2)`
and a root curve `κ_eq : ℝ → ℝ` that is eventually the unique root of
`bernsteinEquilibriumPhi ρ q r μ s_e h` in `[χ(σ) - δ, χ(σ) + δ]` with first-order slope limit
`(κ_eq h - χ(σ)) / h → rateCoeffC1 σ ρ γ_bar` as `h → 0⁺`. -/
abbrev HasFirstOrderBernsteinEquilibrium (ρ q r s_e : ℝ) (μ : Measure ℝ≥0)
    (σ γ_bar : ℝ) : Prop :=
  ∃ δ > 0, Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ⊆ Set.Ioo (0 : ℝ) 2 ∧
    ∃ κ_eq : ℝ → ℝ,
      (∀ᶠ h in 𝓝[>] (0 : ℝ),
        κ_eq h ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ∧
        bernsteinEquilibriumPhi ρ q r μ s_e h (κ_eq h) = 0 ∧
        (∀ κ' ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ),
          bernsteinEquilibriumPhi ρ q r μ s_e h κ' = 0 → κ' = κ_eq h)) ∧
      Tendsto (fun h ↦ (κ_eq h - chiOfSigma σ) / h) (𝓝[>] 0)
        (𝓝 (rateCoeffC1 σ ρ γ_bar))

/-- **Theorem 2 for general Bernstein measures (`\label{thm:rate}`, Appendix C)**: for any
completely monotone autocovariance `C(τ) = ∫ e^{-γ τ} dμ(γ)` represented by a finite measure
`μ : Measure ℝ≥0` with `C₀ = μ.real univ > 0` and finite first moment `L = ∫ γ dμ(γ) < ∞`,
let `σ = s_e / C₀` and `γ̄ = L / C₀`. Then there exist a neighborhood
`[χ(σ) - δ, χ(σ) + δ] ⊂ (0, 2)` and a root curve `κ_eq : ℝ → ℝ` such that eventually as `h → 0⁺`,
`κ_eq h` is the unique root of `bernsteinEquilibriumPhi ρ q r μ s_e h` in `[χ(σ) - δ, χ(σ) + δ]`
with first-order convergence rate `(κ_eq h - χ(σ)) / h → rateCoeffC1 σ ρ γ̄`. -/
theorem exists_bernsteinEquilibrium_firstOrder
    {ρ q r s_e : ℝ} {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hC₀ : 0 < μ.real Set.univ) (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ)
    (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let C₀ := μ.real Set.univ
    let σ := s_e / C₀
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C₀
    HasFirstOrderBernsteinEquilibrium ρ q r s_e μ σ γ_bar := by
  intro C₀ σ γ_bar
  have hσ : 0 < σ := div_pos hse hC₀
  set χ := chiOfSigma σ; have hχ : χ ∈ Set.Ioo (0 : ℝ) 2 := chiOfSigma_mem_Ioo hσ
  set L : ℝ := ∫ γ : ℝ≥0, (γ : ℝ) ∂μ
  have hL_eq : L = C₀ * γ_bar := (mul_div_cancel₀ _ hC₀.ne').symm
  obtain ⟨δ₀, hδ₀, hsub₀, hev_mono⟩ :=
    strictMonoOn_bernsteinEquilibriumPhi_eventually (ρ := ρ) (q := q) (r := r) hC₀ hse
  set κ₁ : ℝ := χ - δ₀; set κ₂ : ℝ := χ + δ₀
  have hκ₁ : 0 < κ₁ := (hsub₀ ⟨le_rfl, by linarith⟩).1
  have hκ₂ : κ₂ < 2 := (hsub₀ ⟨by linarith, le_rfl⟩).2
  obtain ⟨DM, hDM, hDM_bound⟩ := exists_uniform_bernsteinMhat_bound μ hL s_e hκ₁ hκ₂
  obtain ⟨DX, hDX, hDX_bound⟩ := exists_uniform_bernsteinXhat_bound μ hL s_e hκ₁ hκ₂
  obtain ⟨C_rem, hC_rem, hPhi_quad⟩ := normLimitPhi_quadratic_rem hσ hκ₁ hκ₂
  obtain ⟨C_Φ, hC_Φ, hPhi_unif⟩ := bernsteinEquilibriumPhi_sub_limit_bound μ hse hρ hr
    hκ₁ hκ₂ hsub₀ hDM hDM_bound hDX hDX_bound
  set d₀ : ℝ := normPhiDerivKappa σ χ; have hd₀ : 0 < d₀ := normPhiDerivKappa_chiOfSigma_pos hσ
  let ε₀ : ℝ := min δ₀ (d₀ / (2 * C_rem + 1))
  have hε₀ : 0 < ε₀ := lt_min hδ₀ (div_pos hd₀ (by positivity))
  let c_slope : ℝ := C₀ ^ 2 * d₀ / 2; have hc_slope : 0 < c_slope := by positivity
  let h_max : ℝ := min 1 (min (ε₀ ^ 2) ((c_slope / (C_Φ + 1)) ^ 2))
  have hh_max : 0 < h_max :=
    lt_min one_pos (lt_min (sq_pos_of_pos hε₀) (sq_pos_of_pos (div_pos hc_slope (by positivity))))
  have hexists_root : ∀ h ∈ Set.Ioo (0 : ℝ) h_max,
      ∃ κ ∈ Set.Icc (χ - Real.sqrt h) (χ + Real.sqrt h),
        bernsteinEquilibriumPhi ρ q r μ s_e h κ = 0 := by
    intro h hh; set ε : ℝ := Real.sqrt h; have hε_pos : 0 < ε := Real.sqrt_pos.mpr hh.1
    have hε_sq : ε ^ 2 = h := Real.sq_sqrt hh.1.le
    have hε_le_ε₀ : ε ≤ ε₀ := by
      rw [← Real.sqrt_sq hε₀.le]
      exact Real.sqrt_le_sqrt (hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε_le_δ₀ : ε ≤ δ₀ := hε_le_ε₀.trans (min_le_left _ _)
    have hCΦ_lt : C_Φ * h < c_slope * ε := by
      have hlt : ε < c_slope / (C_Φ + 1) := by
        rw [← Real.sqrt_sq (div_pos hc_slope (by positivity : (0 : ℝ) < C_Φ + 1)).le]
        exact Real.sqrt_lt_sqrt hh.1.le
          (hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have h1 : ε * (C_Φ + 1) < c_slope := (lt_div_iff₀ (by positivity)).mp hlt
      calc C_Φ * h = (C_Φ * ε) * ε := by rw [← hε_sq]; ring
        _ < c_slope * ε := mul_lt_mul_of_pos_right (by linarith [hε_pos]) hε_pos
    have hlo_mem : χ - ε ∈ Set.Icc κ₁ κ₂ := ⟨sub_le_sub_left hε_le_δ₀ χ, by linarith [hε_pos, hδ₀]⟩
    have hhi_mem : χ + ε ∈ Set.Icc κ₁ κ₂ := ⟨by linarith [hε_pos, hδ₀], add_le_add_right hε_le_δ₀ χ⟩
    have hCre_le : C_rem * ε ^ 2 ≤ (d₀ / 2) * ε := by
      have h1 : ε * (2 * C_rem + 1) ≤ d₀ :=
        (le_div_iff₀ (by positivity)).mp (hε_le_ε₀.trans (min_le_right _ _))
      calc C_rem * ε ^ 2 = ((2 * C_rem * ε) / 2) * ε := by ring
        _ ≤ (d₀ / 2) * ε := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith [hε_pos]) zero_le_two) hε_pos.le
    have hPhi0_lo : limitEquilibriumPhi C₀ s_e (χ - ε) ≤ -(c_slope * ε) := by
      have hq := hPhi_quad (χ - ε) hlo_mem; rw [show χ - ε - χ = -ε by ring, neg_sq] at hq
      rw [limitEquilibriumPhi_eq_sq_mul_normLimitPhi hC₀.ne']
      have h1 : normLimitPhi σ (χ - ε) ≤ -(d₀ / 2) * ε := by linarith [(abs_le.mp hq).2]
      exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by dsimp [c_slope]; ring)
    have hPhi0_hi : c_slope * ε ≤ limitEquilibriumPhi C₀ s_e (χ + ε) := by
      have hq := hPhi_quad (χ + ε) hhi_mem; rw [show χ + ε - χ = ε by ring] at hq
      rw [limitEquilibriumPhi_eq_sq_mul_normLimitPhi hC₀.ne']
      have h1 : (d₀ / 2) * ε ≤ normLimitPhi σ (χ + ε) := by linarith [(abs_le.mp hq).1]
      exact (by dsimp [c_slope]; ring : c_slope * ε = C₀ ^ 2 * ((d₀ / 2) * ε)).trans_le
        (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    have hh01 : h ∈ Set.Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.le.trans (min_le_left _ _)⟩
    have hlo_neg : bernsteinEquilibriumPhi ρ q r μ s_e h (χ - ε) < 0 := by
      linarith [(abs_le.mp (hPhi_unif (χ - ε) hlo_mem h hh01)).2, hPhi0_lo, hCΦ_lt]
    have hhi_pos : 0 < bernsteinEquilibriumPhi ρ q r μ s_e h (χ + ε) := by
      linarith [(abs_le.mp (hPhi_unif (χ + ε) hhi_mem h hh01)).1, hPhi0_hi, hCΦ_lt]
    exact intermediate_value_Icc (by linarith)
      ((continuousOn_bernsteinEquilibriumPhi ρ q r s_e h μ hh.1.le hκ₁ hκ₂).mono
        (Set.Icc_subset_Icc (by linarith) (by linarith))) ⟨hlo_neg.le, hhi_pos.le⟩
  classical
  let κ_eq : ℝ → ℝ := fun h ↦
    if hh : h ∈ Set.Ioo (0 : ℝ) h_max then (hexists_root h hh).choose else χ
  have hev_main : ∀ᶠ h in 𝓝[>] (0 : ℝ), κ_eq h ∈ Set.Icc κ₁ κ₂ ∧
      bernsteinEquilibriumPhi ρ q r μ s_e h (κ_eq h) = 0 ∧
      (∀ κ' ∈ Set.Icc κ₁ κ₂, bernsteinEquilibriumPhi ρ q r μ s_e h κ' = 0 → κ' = κ_eq h) ∧
      |κ_eq h - χ| ≤ Real.sqrt h := by
    filter_upwards [Ioo_mem_nhdsGT hh_max, hev_mono] with h hh hmono
    have hspec := (hexists_root h hh).choose_spec
    have hε_le : Real.sqrt h ≤ δ₀ := by
      rw [← Real.sqrt_sq hδ₀.le]
      exact Real.sqrt_le_sqrt (hh.2.le.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (pow_le_pow_left₀ hε₀.le (min_le_left _ _) 2))))
    rw [show κ_eq h = (hexists_root h hh).choose by dsimp only [κ_eq]; exact dite_eq_left hh]
    have hmem : (hexists_root h hh).choose ∈ Set.Icc κ₁ κ₂ :=
      ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩
    exact ⟨hmem, hspec.2,
      fun κ' hκ' h0 ↦ hmono.injOn hκ' hmem (h0.trans hspec.2.symm),
      abs_le.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩⟩
  refine ⟨δ₀, hδ₀, hsub₀, κ_eq, hev_main.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
  have hκ_lim : Tendsto κ_eq (𝓝[>] 0) (𝓝 χ) := by
    rw [← tendsto_sub_nhds_zero_iff]; refine squeeze_zero_norm' ?_
      (by simpa using ((Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds))
    filter_upwards [hev_main] with h hh; rw [Real.norm_eq_abs]; exact hh.2.2.2
  have hκ_mem := hev_main.mono fun _ h ↦ h.1
  have hlim_dM := tendsto_bernsteinMhat_sub_div μ hL s_e hχ hκ₁ hκ₂ hsub₀ hκ_lim hκ_mem
  have hlim_dX := tendsto_bernsteinXhat_sub_div μ hL s_e hχ hκ₁ hκ₂ hsub₀ hκ_lim hκ_mem
  have hM0_lim : Tendsto (fun h ↦ scalingMomentM C₀ s_e (κ_eq h))
      (𝓝[>] 0) (𝓝 (C₀ * normMomentM σ χ)) := by
    have hc : ContinuousAt (fun κ ↦ C₀ * normMomentM σ κ) χ :=
      continuousAt_const.mul (hasDerivAt_normMomentM (σ := σ) hχ).continuousAt
    exact (hc.tendsto.comp hκ_lim).congr fun h ↦ (scalingMomentM_eq_mul_normMomentM hC₀.ne').symm
  have hX0_lim : Tendsto (fun h ↦ scalingMomentX C₀ s_e (κ_eq h))
      (𝓝[>] 0) (𝓝 (C₀ * normMomentX σ χ)) := by
    have hc : ContinuousAt (fun κ ↦ C₀ * normMomentX σ κ) χ :=
      continuousAt_const.mul (hasDerivAt_normMomentX (σ := σ) hχ).continuousAt
    exact (hc.tendsto.comp hκ_lim).congr fun h ↦ (scalingMomentX_eq_mul_normMomentX hC₀.ne').symm
  have hMh_lim : Tendsto (fun h ↦ bernsteinMhat μ s_e (κ_eq h) h)
      (𝓝[>] 0) (𝓝 (C₀ * normMomentM σ χ)) := by
    have h1 := hM0_lim.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hlim_dM)
    rw [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh; dsimp; field_simp [hh.ne']; ring
  have hXh_lim : Tendsto (fun h ↦ bernsteinXhat μ s_e (κ_eq h) h)
      (𝓝[>] 0) (𝓝 (C₀ * normMomentX σ χ)) := by
    have h1 := hX0_lim.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hlim_dX)
    rw [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh; dsimp; field_simp [hh.ne']; ring
  have hβ_lim : Tendsto (fun h : ℝ ↦ Real.exp (-ρ * h)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun h : ℝ ↦ Real.exp (-ρ * h)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h1mβ_lim : Tendsto (fun h : ℝ ↦ (1 - Real.exp (-ρ * h)) / h) (𝓝[>] 0) (𝓝 ρ) := by
    have hder : HasDerivAt (fun t : ℝ ↦ Real.exp (-ρ * t)) (-ρ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-ρ)).exp
    refine (by simpa using ((hasDerivAt_iff_tendsto_slope_zero.mp hder).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ h ↦ (Set.mem_Ioi.mp h).ne')).neg :
      Tendsto (fun x : ℝ ↦ -(x⁻¹ • (Real.exp (-ρ * (0 + x)) - Real.exp (-ρ * 0))))
        (𝓝[>] 0) (𝓝 ρ)).congr fun h ↦ by
      simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero]; ring
  have hPhi0_div_lim : Tendsto (fun h ↦ limitEquilibriumPhi C₀ s_e (κ_eq h) / h)
      (𝓝[>] 0) (𝓝 (C₀ ^ 2 * d₀ * rateCoeffC1 σ ρ γ_bar)) := by
    set M := normMomentM σ χ; set X := normMomentX σ χ
    have hsum_lim :=
      (((((hκ_lim.mul (hMh_lim.add hM0_lim)).sub
          ((hβ_lim.mul (hκ_lim.pow 2)).mul hXh_lim)).mul hlim_dM).add
        ((((hκ_lim.neg.mul hβ_lim).mul (hXh_lim.add hX0_lim)).sub
          ((hβ_lim.mul (hκ_lim.pow 2)).mul hM0_lim)).mul hlim_dX)).add
        (((hκ_lim.mul (hX0_lim.pow 2)).add
          (((hκ_lim.pow 2).mul hM0_lim).mul hX0_lim)).mul h1mβ_lim)).sub
        (((hβ_lim.mul (((tendsto_const_nhds (x := q)).mul
          (tendsto_id.mono_left nhdsWithin_le_nhds)).div_const r)).mul hMh_lim).mul hXh_lim)
    rw [show ((χ * (C₀ * M + C₀ * M) - 1 * χ ^ 2 * (C₀ * X)) * (L * unitModeMDeriv χ)) +
        ((-χ * 1 * (C₀ * X + C₀ * X) - 1 * χ ^ 2 * (C₀ * M)) * (L * unitModeXDeriv χ)) +
        ((χ * (C₀ * X) ^ 2 + χ ^ 2 * (C₀ * M) * (C₀ * X)) * ρ) -
        (1 * (q * 0 / r) * (C₀ * M) * (C₀ * X)) = -(C₀ ^ 2 * d₀ * rateCoeffC1 σ ρ γ_bar) by
      have hd := hd₀.ne'; dsimp only [M, X, d₀, χ] at hd ⊢
      rw [rateCoeffC1_def, rateCoeffRhoFactor_def, rateCoeffGammaFactor_def, hL_eq]
      field_simp [hd]; ring] at hsum_lim
    have hsum_neg := hsum_lim.neg; rw [neg_neg] at hsum_neg
    refine hsum_neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_main] with h hh hmain
    have hd := bernsteinPhi_sub_limit_eq ρ q r s_e h (κ_eq h) μ
    dsimp only at hd; rw [hmain.2.1, zero_sub] at hd
    have hd' := congrArg (fun x ↦ x / h) hd
    dsimp only [id, C₀] at hd' ⊢; field_simp [hh.ne'] at hd' ⊢; linarith
  let g : ℝ → ℝ := fun κ ↦ if κ = χ then d₀ else (normLimitPhi σ κ - normLimitPhi σ χ) / (κ - χ)
  have hg_cont : ContinuousAt g χ := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_normLimitPhi (σ := σ) hχ)
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope; rw [ContinuousAt, Metric.tendsto_nhds_nhds]
    intro ε hε; obtain ⟨δ', hδ', hball⟩ := hslope ε hε; refine ⟨δ', hδ', fun {κ} hκ ↦ ?_⟩
    by_cases hκχ : κ = χ
    · subst hκχ; simp [g, hε]
    · simpa [g, hκχ, slope_def_field] using hball hκχ hκ
  have hPhi0_χ : normLimitPhi σ χ = 0 := (normLimitPhi_eq_zero_iff hσ hχ).mpr rfl
  have hg_lim : Tendsto (fun h ↦ C₀ ^ 2 * g (κ_eq h)) (𝓝[>] 0) (𝓝 (C₀ ^ 2 * d₀)) := by
    simpa [g] using tendsto_const_nhds.mul (hg_cont.tendsto.comp hκ_lim)
  have hdiv := hPhi0_div_lim.div hg_lim (mul_ne_zero (pow_ne_zero 2 hC₀.ne') hd₀.ne')
  rw [mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero 2 hC₀.ne') hd₀.ne')] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_main] with h hh hmain
  dsimp only [Pi.div_apply, C₀]; rw [limitEquilibriumPhi_eq_sq_mul_normLimitPhi hC₀.ne']
  change (μ.real Set.univ ^ 2 * normLimitPhi σ (κ_eq h) / h) /
      (μ.real Set.univ ^ 2 * g (κ_eq h)) = (κ_eq h - χ) / h
  dsimp only [g]; split_ifs with hκχ
  · simp [hκχ, hPhi0_χ]
  · have hphi_ne : normLimitPhi σ (κ_eq h) ≠ 0 := fun h0 ↦
      hκχ ((normLimitPhi_eq_zero_iff hσ (hsub₀ hmain.1)).mp h0)
    rw [hPhi0_χ, sub_zero]; field_simp [hC₀.ne', hh.ne', sub_ne_zero.mpr hκχ, hphi_ne]

/-! ### Quantitative `O(h²)` Expansion Under Finite Second Moment -/

private lemma lipschitz_bernsteinFirstOrderPhiCoeff {σ ρ γ_bar a b : ℝ}
    (ha : 0 < a) (hb : b < 2) :
    ∃ L ≥ 0, ∀ κ ∈ Set.Icc a b, ∀ χ ∈ Set.Icc a b,
      |bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ - bernsteinFirstOrderPhiCoeff σ ρ γ_bar χ| ≤
        L * |κ - χ| := by
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 2 := fun κ hκ ↦ ⟨ha.trans_le hκ.1, hκ.2.trans_lt hb⟩
  have hC1_M1d : ContDiffOn ℝ 1 unitModeMDeriv (Set.Ioo (0 : ℝ) 2) := by
    rw [show unitModeMDeriv = fun κ ↦ -(1 / (3 * κ * (2 - κ)) + 2 * (1 - κ) / (κ ^ 3 * (2 - κ)))
      from funext unitModeMDeriv_def]
    exact ((contDiffOn_const.div
        ((contDiffOn_const.mul contDiffOn_id).mul (contDiffOn_const.sub contDiffOn_id))
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦
          mul_ne_zero (mul_ne_zero three_ne_zero hκ.1.ne') (sub_pos.mpr hκ.2).ne').add
      ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
        ((contDiffOn_id.pow 3).mul (contDiffOn_const.sub contDiffOn_id))
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦
          mul_ne_zero (pow_ne_zero 3 hκ.1.ne') (sub_pos.mpr hκ.2).ne')).neg
  have hC1_X1d : ContDiffOn ℝ 1 unitModeXDeriv (Set.Ioo (0 : ℝ) 2) := by
    rw [show unitModeXDeriv = fun κ ↦ (1 - κ) * unitModeMDeriv κ - 1 / κ ^ 2
      from funext unitModeXDeriv_def]
    exact ((contDiffOn_const.sub contDiffOn_id).mul hC1_M1d).sub
      (contDiffOn_const.div (contDiffOn_id.pow 2)
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦ pow_ne_zero 2 hκ.1.ne')
  have hC1_M : ContDiffOn ℝ 1 (normMomentM σ) (Set.Ioo (0 : ℝ) 2) := by
    rw [show normMomentM σ = fun κ ↦ 1 / κ ^ 2 + σ / (κ * (2 - κ))
      from funext (normMomentM_def σ)]
    exact (contDiffOn_const.div (contDiffOn_id.pow 2)
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦ pow_ne_zero 2 hκ.1.ne').add
      (contDiffOn_const.div (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id))
        fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦ mul_ne_zero hκ.1.ne' (sub_pos.mpr hκ.2).ne')
  have hC1_X : ContDiffOn ℝ 1 (normMomentX σ) (Set.Ioo (0 : ℝ) 2) := by
    rw [show normMomentX σ = fun κ ↦ (1 - κ) * normMomentM σ κ + 1 / κ
      from funext (normMomentX_def σ)]
    exact ((contDiffOn_const.sub contDiffOn_id).mul hC1_M).add
      (contDiffOn_const.div contDiffOn_id fun κ (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) ↦ hκ.1.ne')
  have hC1 : ContDiffOn ℝ 1 (bernsteinFirstOrderPhiCoeff σ ρ γ_bar) (Set.Ioo (0 : ℝ) 2) := by
    rw [show bernsteinFirstOrderPhiCoeff σ ρ γ_bar = fun κ ↦
      ρ * (κ * (normMomentX σ κ) ^ 2 + κ ^ 2 * normMomentM σ κ * normMomentX σ κ) +
      γ_bar * (2 * κ * normMomentM σ κ * unitModeMDeriv κ -
        2 * κ * normMomentX σ κ * unitModeXDeriv κ -
        κ ^ 2 * (unitModeMDeriv κ * normMomentX σ κ + normMomentM σ κ * unitModeXDeriv κ)) from
      funext (bernsteinFirstOrderPhiCoeff_def σ ρ γ_bar)]
    exact (contDiffOn_const.mul ((contDiffOn_id.mul (hC1_X.pow 2)).add
      (((contDiffOn_id.pow 2).mul hC1_M).mul hC1_X))).add (contDiffOn_const.mul
        (((((contDiffOn_const.mul contDiffOn_id).mul hC1_M).mul hC1_M1d).sub
          (((contDiffOn_const.mul contDiffOn_id).mul hC1_X).mul hC1_X1d)).sub
          ((contDiffOn_id.pow 2).mul ((hC1_M1d.mul hC1_X).add (hC1_M.mul hC1_X1d)))))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hC1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub)
  refine ⟨max B 0, le_max_right B 0, fun κ hκ χ hχ ↦ ?_⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hC1.differentiableOn one_ne_zero t (hsub ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub ht)))
    (fun t ht ↦ (hB t ht).trans (le_max_left B 0)) (convex_Icc a b) hχ hκ

/-- Quantitative `O(h²)` equilibrium property: existence of `[χ(σ) - δ, χ(σ) + δ] ⊂ (0, 2)`,
a root curve `κ_eq : ℝ → ℝ`, and `C_rem ≥ 0` such that eventually as `h → 0⁺`, `κ_eq h` is the
unique root of `bernsteinEquilibriumPhi ρ q r μ s_e h` in `[χ(σ) - δ, χ(σ) + δ]` with
`|κ_eq h - (χ(σ) + rateCoeffC1 σ ρ γ_bar * h)| ≤ C_rem * h²` and slope limit
`(κ_eq h - χ(σ)) / h → rateCoeffC1 σ ρ γ_bar`. -/
abbrev HasQuadraticBernsteinEquilibrium (ρ q r s_e : ℝ) (μ : Measure ℝ≥0)
    (σ γ_bar : ℝ) : Prop :=
  ∃ δ > 0, Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ⊆ Set.Ioo (0 : ℝ) 2 ∧
    ∃ κ_eq : ℝ → ℝ, ∃ C_rem ≥ 0,
      (∀ᶠ h in 𝓝[>] (0 : ℝ),
        κ_eq h ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ) ∧
        bernsteinEquilibriumPhi ρ q r μ s_e h (κ_eq h) = 0 ∧
        (∀ κ' ∈ Set.Icc (chiOfSigma σ - δ) (chiOfSigma σ + δ),
          bernsteinEquilibriumPhi ρ q r μ s_e h κ' = 0 → κ' = κ_eq h) ∧
        |κ_eq h - (chiOfSigma σ + rateCoeffC1 σ ρ γ_bar * h)| ≤ C_rem * h ^ 2) ∧
      Tendsto (fun h ↦ (κ_eq h - chiOfSigma σ) / h) (𝓝[>] 0)
        (𝓝 (rateCoeffC1 σ ρ γ_bar))

/-- **Repaired Theorem 2 for general Bernstein measures under finite second moment**
(`\label{thm:rate}`, Appendix C): for any finite measure `μ : Measure ℝ≥0` with
`C₀ = μ.real univ > 0` and finite second moment `∫ γ² dμ(γ) < ∞`, let `σ = s_e / C₀` and
`γ̄ = (∫ γ dμ) / C₀`. Then there exist a neighborhood `[χ(σ) - δ, χ(σ) + δ] ⊂ (0, 2)`, a root curve
`κ_eq : ℝ → ℝ`, and `C_rem ≥ 0` such that eventually as `h → 0⁺`:
1. `κ_eq h` is the unique root of `bernsteinEquilibriumPhi ρ q r μ s_e h` in `[χ(σ) - δ, χ(σ) + δ]`,
2. `|κ_eq h - (chiOfSigma σ + rateCoeffC1 σ ρ γ̄ * h)| ≤ C_rem * h²`,
3. `(κ_eq h - chiOfSigma σ) / h → rateCoeffC1 σ ρ γ̄` as `h → 0⁺`. -/
theorem exists_unique_bernsteinEquilibrium_expansion
    {ρ q r s_e : ℝ} {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hC₀ : 0 < μ.real Set.univ) (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ)
    (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let C₀ := μ.real Set.univ
    let σ := s_e / C₀
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C₀
    HasQuadraticBernsteinEquilibrium ρ q r s_e μ σ γ_bar := by
  intro C₀ σ γ_bar
  have hσ : 0 < σ := div_pos hse hC₀
  set χ := chiOfSigma σ; set c₁ := rateCoeffC1 σ ρ γ_bar
  set d₀ := normPhiDerivKappa σ χ; have hd₀ : 0 < d₀ := normPhiDerivKappa_chiOfSigma_pos hσ
  obtain ⟨δ, hδ, hsub, hev_mono⟩ :=
    strictMonoOn_bernsteinEquilibriumPhi_eventually (ρ := ρ) (q := q) (r := r) hC₀ hse
  set a := χ - δ; set b := χ + δ
  have ha : 0 < a := (hsub ⟨le_rfl, by linarith⟩).1
  have hb : b < 2 := (hsub ⟨by linarith, le_rfl⟩).2
  have hχ_mem : χ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨C_Φ, hC_Φ, hPhi_quad⟩ := normLimitPhi_quadratic_rem hσ ha hb
  obtain ⟨L_A, hL_A, hA_lip⟩ :=
    lipschitz_bernsteinFirstOrderPhiCoeff (σ := σ) (ρ := ρ) (γ_bar := γ_bar) ha hb
  obtain ⟨h₀, hh₀, C_Δ, hC_Δ, hDelta_quad⟩ :=
    exists_bernsteinPhi_quadratic_rem (q := q) (s_e := s_e) hC₀ hM₂ hρ hr ha hb
  have hAχ : bernsteinFirstOrderPhiCoeff σ ρ γ_bar χ = -(d₀ * c₁) := by
    have hd := hd₀.ne'; dsimp only [d₀, c₁, χ] at hd ⊢
    rw [bernsteinFirstOrderPhiCoeff_def, rateCoeffC1_def, rateCoeffRhoFactor_def,
      rateCoeffGammaFactor_def]
    field_simp [hd]; ring
  have hkey : ∀ κ ∈ Set.Icc a b, ∀ h ∈ Set.Icc (0 : ℝ) h₀,
      |bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 - d₀ * (κ - χ - c₁ * h)| ≤
        C_Φ * (κ - χ) ^ 2 + L_A * h * |κ - χ| + C_Δ * h ^ 2 := fun κ hκ h hh ↦ by
    rw [show bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 - d₀ * (κ - χ - c₁ * h) =
        (bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 -
          (normLimitPhi σ κ + h * bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ)) +
        (normLimitPhi σ κ - d₀ * (κ - χ)) +
        h * (bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ - bernsteinFirstOrderPhiCoeff σ ρ γ_bar χ) by
      rw [hAχ]; ring]
    have hmul : |h * (bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ -
        bernsteinFirstOrderPhiCoeff σ ρ γ_bar χ)| ≤ L_A * h * |κ - χ| := by
      rw [abs_mul, abs_of_nonneg hh.1]
      exact (mul_le_mul_of_nonneg_left (hA_lip κ hκ χ hχ_mem) hh.1).trans_eq (by ring)
    have htri1 := abs_add_le
      ((bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 -
        (normLimitPhi σ κ + h * bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ)) +
        (normLimitPhi σ κ - d₀ * (κ - χ)))
      (h * (bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ - bernsteinFirstOrderPhiCoeff σ ρ γ_bar χ))
    have htri2 := abs_add_le
      (bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 -
        (normLimitPhi σ κ + h * bernsteinFirstOrderPhiCoeff σ ρ γ_bar κ))
      (normLimitPhi σ κ - d₀ * (κ - χ))
    linarith [hPhi_quad κ hκ, hDelta_quad κ hκ h hh]
  let K : ℝ := (C_Φ * (|c₁| + 1) ^ 2 + L_A * (|c₁| + 1) + C_Δ) / d₀ + 1
  have hK_rem : 0 < K := by dsimp [K]; positivity
  let h_small : ℝ := min h₀ (min (1 / K) (δ / (|c₁| + 1)))
  have hh_small : 0 < h_small :=
    lt_min hh₀ (lt_min (div_pos one_pos hK_rem) (div_pos hδ (by positivity)))
  have hexists_root : ∀ h ∈ Set.Ioo (0 : ℝ) h_small,
      ∃ κ ∈ Set.Icc (χ + c₁ * h - K * h ^ 2) (χ + c₁ * h + K * h ^ 2),
        bernsteinEquilibriumPhi ρ q r μ s_e h κ = 0 := by
    intro h hh
    have hh_h0 : h ∈ Set.Icc (0 : ℝ) h₀ := ⟨hh.1.le, hh.2.le.trans (min_le_left _ _)⟩
    have hKh : K * h ≤ 1 := by
      have : h ≤ 1 / K := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [le_div_iff₀ hK_rem, mul_comm] at this
    have hc1h : (|c₁| + 1) * h ≤ δ := by
      have : h ≤ δ / (|c₁| + 1) := hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < |c₁| + 1), mul_comm] at this
    set κ_lo := χ + c₁ * h - K * h ^ 2; set κ_hi := χ + c₁ * h + K * h ^ 2
    have hdist_bnd : ∀ sgn : ℝ, |sgn| = 1 →
        |c₁ * h + sgn * (K * h ^ 2)| ≤ (|c₁| + 1) * h := fun sgn hs ↦ by
      have h1 := (abs_add_le (c₁ * h) (sgn * (K * h ^ 2))).trans_eq (by
        rw [abs_mul, abs_mul, hs, one_mul, abs_mul, abs_of_pos hh.1, abs_of_pos hK_rem,
          abs_of_nonneg (sq_nonneg h)])
      have h2 : K * h ^ 2 ≤ h :=
        (show K * h ^ 2 = (K * h) * h by ring).trans_le
          ((mul_le_mul_of_nonneg_right hKh hh.1.le).trans_eq (one_mul h))
      linarith
    have hlo_dist : |κ_lo - χ| ≤ (|c₁| + 1) * h := by
      rw [show κ_lo - χ = c₁ * h + (-1) * (K * h ^ 2) by dsimp [κ_lo]; ring]
      exact hdist_bnd (-1) (by norm_num)
    have hhi_dist : |κ_hi - χ| ≤ (|c₁| + 1) * h := by
      rw [show κ_hi - χ = c₁ * h + 1 * (K * h ^ 2) by dsimp [κ_hi]; ring]
      exact hdist_bnd 1 (by norm_num)
    have hlo_mem : κ_lo ∈ Set.Icc a b :=
      let h1 := abs_le.mp (hlo_dist.trans hc1h); ⟨by linarith, by linarith⟩
    have hhi_mem : κ_hi ∈ Set.Icc a b :=
      let h1 := abs_le.mp (hhi_dist.trans hc1h); ⟨by linarith, by linarith⟩
    have herr : ∀ κ ∈ Set.Icc a b, |κ - χ| ≤ (|c₁| + 1) * h →
        |bernsteinEquilibriumPhi ρ q r μ s_e h κ / C₀ ^ 2 - d₀ * (κ - χ - c₁ * h)| <
          d₀ * (K * h ^ 2) := fun κ hκ hdist ↦ by
      have h1 : C_Φ * (κ - χ) ^ 2 ≤ C_Φ * (|c₁| + 1) ^ 2 * h ^ 2 := by
        simpa [mul_pow, sq_abs, mul_assoc] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdist 2) hC_Φ
      have h2 : L_A * h * |κ - χ| ≤ L_A * (|c₁| + 1) * h ^ 2 :=
        (mul_le_mul_of_nonneg_left hdist (mul_nonneg hL_A hh.1.le)).trans_eq (by ring)
      have hK_eq : d₀ * K = C_Φ * (|c₁| + 1) ^ 2 + L_A * (|c₁| + 1) + C_Δ + d₀ := by
        dsimp [K]; field_simp [hd₀.ne']
      have hpos : 0 < d₀ * h ^ 2 := mul_pos hd₀ (sq_pos_of_pos hh.1)
      have hmul_eq : d₀ * (K * h ^ 2) =
          (C_Φ * (|c₁| + 1) ^ 2 + L_A * (|c₁| + 1) + C_Δ) * h ^ 2 + d₀ * h ^ 2 := by
        rw [← mul_assoc, hK_eq]; ring
      linarith [hkey κ hκ h hh_h0]
    have hlo_neg : bernsteinEquilibriumPhi ρ q r μ s_e h κ_lo < 0 := by
      have hb := herr κ_lo hlo_mem hlo_dist
      rw [show d₀ * (κ_lo - χ - c₁ * h) = -(d₀ * (K * h ^ 2)) by dsimp [κ_lo]; ring] at hb
      have hdiv : bernsteinEquilibriumPhi ρ q r μ s_e h κ_lo / C₀ ^ 2 < 0 := by
        linarith [(abs_lt.mp hb).2]
      exact ((div_neg_iff.mp hdiv).resolve_left
        (fun h1 ↦ absurd h1.2 (sq_pos_of_pos hC₀).not_gt)).1
    have hhi_pos : 0 < bernsteinEquilibriumPhi ρ q r μ s_e h κ_hi := by
      have hb := herr κ_hi hhi_mem hhi_dist
      rw [show d₀ * (κ_hi - χ - c₁ * h) = d₀ * (K * h ^ 2) by dsimp [κ_hi]; ring] at hb
      have hdiv : 0 < bernsteinEquilibriumPhi ρ q r μ s_e h κ_hi / C₀ ^ 2 := by
        linarith [(abs_lt.mp hb).1]
      exact ((div_pos_iff.mp hdiv).resolve_right
        (fun h1 ↦ absurd h1.2 (sq_pos_of_pos hC₀).not_gt)).1
    exact intermediate_value_Icc
      (by dsimp [κ_lo, κ_hi]; linarith [mul_nonneg hK_rem.le (sq_nonneg h)])
      ((continuousOn_bernsteinEquilibriumPhi ρ q r s_e h μ hh.1.le ha hb).mono
        (Set.Icc_subset_Icc hlo_mem.1 hhi_mem.2)) ⟨hlo_neg.le, hhi_pos.le⟩
  classical
  let κ_eq : ℝ → ℝ := fun h ↦
    if hh : h ∈ Set.Ioo (0 : ℝ) h_small then (hexists_root h hh).choose else χ
  have hev_main : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      κ_eq h ∈ Set.Icc a b ∧ bernsteinEquilibriumPhi ρ q r μ s_e h (κ_eq h) = 0 ∧
      (∀ κ' ∈ Set.Icc a b, bernsteinEquilibriumPhi ρ q r μ s_e h κ' = 0 → κ' = κ_eq h) ∧
      |κ_eq h - (χ + c₁ * h)| ≤ K * h ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hh_small, hev_mono] with h hh hmono
    have hspec := (hexists_root h hh).choose_spec
    have hval : κ_eq h = (hexists_root h hh).choose := by dsimp only [κ_eq]; exact dite_eq_left hh
    have hKh : K * h ≤ 1 := by
      have : h ≤ 1 / K := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      rwa [le_div_iff₀ hK_rem, mul_comm] at this
    have hc1h : (|c₁| + 1) * h ≤ δ := by
      have : h ≤ δ / (|c₁| + 1) := hh.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < |c₁| + 1), mul_comm] at this
    have hrem : |κ_eq h - (χ + c₁ * h)| ≤ K * h ^ 2 := by
      rw [hval]; exact abs_le.mpr ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩
    have hmem : κ_eq h ∈ Set.Icc a b := by
      have hKh2 : K * h ^ 2 ≤ h :=
        (show K * h ^ 2 = (K * h) * h by ring).trans_le
          ((mul_le_mul_of_nonneg_right hKh hh.1.le).trans_eq (one_mul h))
      have hdist : |κ_eq h - χ| ≤ δ := by
        calc |κ_eq h - χ| = |(κ_eq h - (χ + c₁ * h)) + c₁ * h| := by ring_nf
          _ ≤ |κ_eq h - (χ + c₁ * h)| + |c₁| * h := by
              have := abs_add_le (κ_eq h - (χ + c₁ * h)) (c₁ * h)
              rwa [abs_mul, abs_of_pos hh.1] at this
          _ ≤ δ := by linarith
      have := abs_le.mp hdist; exact ⟨by linarith, by linarith⟩
    have hzero : bernsteinEquilibriumPhi ρ q r μ s_e h (κ_eq h) = 0 := by rw [hval]; exact hspec.2
    exact ⟨hmem, hzero, fun κ' hκ' h0 ↦ hmono.injOn hκ' hmem (h0.trans hzero.symm), hrem⟩
  refine ⟨δ, hδ, hsub, κ_eq, K, hK_rem.le, hev_main, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (by simpa using ((tendsto_const_nhds (x := K)).mul
    (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun h : ℝ ↦ K * h) (𝓝[>] 0) (𝓝 (K * 0))))
  filter_upwards [self_mem_nhdsWithin, hev_main] with h hh hmain
  rw [Real.norm_eq_abs,
    show (κ_eq h - χ) / h - c₁ = (κ_eq h - (χ + c₁ * h)) / h by field_simp [hh.ne']; ring,
    abs_div, abs_of_pos hh]
  exact (div_le_div_of_nonneg_right hmain.2.2.2 hh.le).trans_eq (by field_simp [hh.ne'])

/-! ### Corollaries for Completely Monotone, `RepresentsLaplace`, and Power-Law Kernels -/

/-- First-order Theorem 2 corollary for a completely monotone autocovariance `C : ℝ → ℝ`
(`TauCeti.IsContinuousCompletelyMonotoneOnIoi C`) with `C 0 > 0` and finite first moment,
including local uniqueness on `[χ(σ) - δ, χ(σ) + δ]`. -/
theorem exists_bernsteinEquilibrium_firstOrder_of_completelyMonotone
    {ρ q r s_e : ℝ} {C : ℝ → ℝ}
    (hC : TauCeti.IsContinuousCompletelyMonotoneOnIoi C) (hC₀ : 0 < C 0)
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) (TauCeti.bernsteinMeasure C))
    (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let μ := TauCeti.bernsteinMeasure C; let σ := s_e / C 0
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C 0
    HasFirstOrderBernsteinEquilibrium ρ q r s_e μ σ γ_bar := by
  intro μ σ γ_bar; have hreal : μ.real Set.univ = C 0 := TauCeti.bernsteinMeasure_real_univ hC
  simpa only [hreal] using exists_bernsteinEquilibrium_firstOrder (ρ := ρ) (q := q) (r := r)
    (s_e := s_e) (μ := μ) (by rwa [hreal]) hL hse hρ hr

/-- Quantitative `O(h²)` and local uniqueness Theorem 2 corollary for a completely monotone
autocovariance `C : ℝ → ℝ` (`TauCeti.IsContinuousCompletelyMonotoneOnIoi C`) with `C 0 > 0` and
finite second moment under `TauCeti.bernsteinMeasure C`. -/
theorem exists_unique_bernsteinEquilibrium_expansion_of_completelyMonotone
    {ρ q r s_e : ℝ} {C : ℝ → ℝ}
    (hC : TauCeti.IsContinuousCompletelyMonotoneOnIoi C) (hC₀ : 0 < C 0)
    (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) (TauCeti.bernsteinMeasure C))
    (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let μ := TauCeti.bernsteinMeasure C; let σ := s_e / C 0
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C 0
    HasQuadraticBernsteinEquilibrium ρ q r s_e μ σ γ_bar := by
  intro μ σ γ_bar; have hreal : μ.real Set.univ = C 0 := TauCeti.bernsteinMeasure_real_univ hC
  simpa only [hreal] using exists_unique_bernsteinEquilibrium_expansion (ρ := ρ) (q := q) (r := r)
    (s_e := s_e) (μ := μ) (by rwa [hreal]) hM₂ hse hρ hr

/-- First-order convergence-rate and local uniqueness corollary for an explicit Laplace
representation `TauCeti.RepresentsLaplace μ C` with `C 0 > 0` and finite first moment
`∫ γ dμ < ∞`. -/
theorem exists_bernsteinEquilibrium_firstOrder_of_representsLaplace
    {ρ q r s_e : ℝ} {μ : Measure ℝ≥0} {C : ℝ → ℝ}
    (hrep : TauCeti.RepresentsLaplace μ C) (hC₀ : 0 < C 0)
    (hL : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ)) μ)
    (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let σ := s_e / C 0
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C 0
    TauCeti.IsContinuousCompletelyMonotoneOnIoi C ∧
    TauCeti.bernsteinMeasure C = μ ∧
    HasFirstOrderBernsteinEquilibrium ρ q r s_e μ σ γ_bar := by
  intro σ γ_bar
  have hC : TauCeti.IsContinuousCompletelyMonotoneOnIoi C :=
    (TauCeti.hausdorff_bernstein_widder C).mpr ⟨μ, hrep⟩
  have hμ : TauCeti.bernsteinMeasure C = μ := (TauCeti.eq_bernsteinMeasure μ hrep).symm
  refine ⟨hC, hμ, ?_⟩
  have hres := exists_bernsteinEquilibrium_firstOrder_of_completelyMonotone
    (ρ := ρ) (q := q) (r := r) (s_e := s_e) hC hC₀ (by rwa [hμ]) hse hρ hr
  simpa only [hμ] using hres

/-- Quantitative `O(h²)` expansion and local uniqueness corollary for an explicit Laplace
representation `TauCeti.RepresentsLaplace μ C` with `C 0 > 0` and finite second moment
`∫ γ² dμ < ∞`. -/
theorem exists_unique_bernsteinEquilibrium_expansion_of_representsLaplace
    {ρ q r s_e : ℝ} {μ : Measure ℝ≥0} {C : ℝ → ℝ}
    (hrep : TauCeti.RepresentsLaplace μ C) (hC₀ : 0 < C 0)
    (hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ)
    (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let σ := s_e / C 0
    let γ_bar := (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C 0
    TauCeti.IsContinuousCompletelyMonotoneOnIoi C ∧ TauCeti.bernsteinMeasure C = μ ∧
    HasQuadraticBernsteinEquilibrium ρ q r s_e μ σ γ_bar := by
  intro σ γ_bar
  have hC : TauCeti.IsContinuousCompletelyMonotoneOnIoi C :=
    (TauCeti.hausdorff_bernstein_widder C).mpr ⟨μ, hrep⟩
  have hμ : TauCeti.bernsteinMeasure C = μ := (TauCeti.eq_bernsteinMeasure μ hrep).symm
  refine ⟨hC, hμ, ?_⟩
  have hres := exists_unique_bernsteinEquilibrium_expansion_of_completelyMonotone
    (ρ := ρ) (q := q) (r := r) (s_e := s_e) hC hC₀ (by rwa [hμ]) hse hρ hr
  simpa only [hμ] using hres

/-- Quantitative `O(h²)` convergence-rate theorem for any power-law autocovariance agreeing on
`[0, ∞)` with `C₀ (1 + τ / b)^{-a}` (`C₀, a, b > 0`), represented via the pushforward of
`Gamma(a, b)` onto `ℝ≥0`. In particular, `C` is completely monotone with finite second spectral
moment, exact mean decay rate `γ̄ = a / b`, and unique local finite-`h` equilibrium satisfying the
quantitative `O(h²)` expansion around `χ(s_e / C₀) + rateCoeffC1 (s_e / C₀) ρ (a / b) * h`. -/
theorem exists_unique_bernsteinEquilibrium_expansion_of_powerLaw
    {ρ q r s_e C₀ a b : ℝ} {C : ℝ → ℝ}
    (hC₀ : 0 < C₀) (ha : 0 < a) (hb : 0 < b)
    (hC_eq : ∀ τ ≥ 0, C τ = C₀ * (1 + τ / b) ^ (-a))
    (hse : 0 < s_e) (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let σ := s_e / C₀
    let γ_bar := a / b
    TauCeti.IsContinuousCompletelyMonotoneOnIoi C ∧
    Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) (TauCeti.bernsteinMeasure C) ∧
    (∫ γ : ℝ≥0, (γ : ℝ) ∂TauCeti.bernsteinMeasure C) / C₀ = γ_bar ∧
    HasQuadraticBernsteinEquilibrium ρ q r s_e (TauCeti.bernsteinMeasure C) σ γ_bar := by
  intro σ γ_bar
  let ν₀ : Measure ℝ := ProbabilityTheory.gammaMeasure a b
  have : IsProbabilityMeasure ν₀ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hb
  let ν : Measure ℝ≥0 := ν₀.map Real.toNNReal
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let μ : Measure ℝ≥0 := ENNReal.ofReal C₀ • ν
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hrep : TauCeti.RepresentsLaplace μ C := by
    rw [TauCeti.representsLaplace_iff]
    refine ⟨hfin, fun τ hτ ↦ ?_⟩
    rw [hC_eq τ hτ, TauCeti.laplaceTransform_apply]
    have hsmul : (∫ γ : ℝ≥0, Real.exp (-(τ * (γ : ℝ))) ∂μ) =
        C₀ * ∫ γ : ℝ≥0, Real.exp (-(τ * (γ : ℝ))) ∂ν := by
      simp only [μ, integral_smul_measure, ENNReal.toReal_ofReal hC₀.le, smul_eq_mul]
    rw [hsmul]
    have hmap : (∫ γ : ℝ≥0, Real.exp (-(τ * (γ : ℝ))) ∂ν) =
        ∫ x : ℝ, Real.exp (-(τ * ((Real.toNNReal x : ℝ≥0) : ℝ))) ∂ν₀ := by
      exact integral_map measurable_real_toNNReal.aemeasurable
        ((Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe).neg).aestronglyMeasurable)
    rw [hmap]
    have hcongr : (∫ x : ℝ, Real.exp (-(τ * ((Real.toNNReal x : ℝ≥0) : ℝ))) ∂ν₀) =
        ∫ x : ℝ, Real.exp ((-τ) * x) ∂ν₀ := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a b] with x hx
      rw [Real.coe_toNNReal x hx.le, neg_mul]
    rw [hcongr]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hb (t := -τ) (by linarith)
    rw [ProbabilityTheory.mgf] at hmgf
    simp only [id_eq] at hmgf
    rw [hmgf, neg_div, sub_neg_eq_add]
  have hC_zero : C 0 = C₀ := by
    simpa using hC_eq 0 le_rfl
  have hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ := by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    dsimp only [ν]
    rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
    refine (TauCeti.Probability.integrable_pow_gammaMeasure ha hb 2).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a b] with x hx
    simp [Real.coe_toNNReal x hx.le]
  have hmean : (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / C₀ = γ_bar := by
    have hsmul : (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) = C₀ * ∫ γ : ℝ≥0, (γ : ℝ) ∂ν := by
      simp only [μ, integral_smul_measure, ENNReal.toReal_ofReal hC₀.le, smul_eq_mul]
    have hmap : (∫ γ : ℝ≥0, (γ : ℝ) ∂ν) = ∫ x : ℝ, ((Real.toNNReal x : ℝ≥0) : ℝ) ∂ν₀ :=
      integral_map measurable_real_toNNReal.aemeasurable NNReal.continuous_coe.aestronglyMeasurable
    have hcongr : (∫ x : ℝ, ((Real.toNNReal x : ℝ≥0) : ℝ) ∂ν₀) = ∫ x : ℝ, x ∂ν₀ := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a b] with x hx
      exact Real.coe_toNNReal x hx.le
    rw [hsmul, hmap, hcongr, TauCeti.Probability.integral_id_gammaMeasure ha hb,
      mul_div_cancel_left₀ _ hC₀.ne']
  obtain ⟨hC, hμ, hexp⟩ := exists_unique_bernsteinEquilibrium_expansion_of_representsLaplace
    (ρ := ρ) (q := q) (r := r) (s_e := s_e) hrep (by rwa [hC_zero]) hM₂ hse hρ hr
  refine ⟨hC, by rwa [hμ], by rwa [hμ], ?_⟩
  simpa only [hC_zero, hmean, hμ] using hexp

/-! ### Unconditional Non-Vacuity Witnesses -/

private noncomputable def geomBernsteinMeasure : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((n + 1 : ℕ) : ℝ≥0)

private lemma geomBernsteinMeasure_univ : geomBernsteinMeasure Set.univ = 1 := by
  rw [geomBernsteinMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, pow_succ', ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  have hi : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add hi
      (by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  rw [h1, ENNReal.mul_inv_cancel (by norm_num) hi]

private lemma integrable_sq_geomBernsteinMeasure :
    Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) geomBernsteinMeasure := by
  refine ⟨(NNReal.continuous_coe.pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, geomBernsteinMeasure, lintegral_sum_measure]
  have hterm : ∀ n : ℕ, ∫⁻ γ : ℝ≥0, ‖(γ : ℝ) ^ 2‖ₑ ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) •
      Measure.dirac ((n + 1 : ℕ) : ℝ≥0)) ≤ 4 * ((3 / 4 : ℝ≥0∞) ^ n) := fun n ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul,
      Real.eNorm_eq_ofReal (sq_nonneg _), NNReal.coe_natCast]
    have hpoly : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * (3 / 2 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ k ih =>
        by_cases hk : k < 4
        · interval_cases k <;> norm_num
        · push Not at hk; have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hs : ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith
          exact (hs.trans (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq
            (by rw [pow_succ]; ring)
    have hreal : ((2 : ℝ)⁻¹ ^ (n + 1)) * (((n + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * (3 / 4 : ℝ) ^ n := by
      calc _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * (8 * (3 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = 4 * ((2 : ℝ)⁻¹ * (3 / 2 : ℝ)) ^ n := by rw [pow_succ', mul_pow]; ring
        _ = 4 * (3 / 4 : ℝ) ^ n := by norm_num
    have hlhs : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hrhs : 4 * (3 / 4 : ℝ≥0∞) ^ n = ENNReal.ofReal (4 * (3 / 4 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [hlhs, hrhs]; exact ENNReal.ofReal_le_ofReal hreal
  refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr ?_))
  rw [← ENNReal.ofReal_one, show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- Unconditional non-vacuity witness for `exists_unique_bernsteinEquilibrium_expansion` and
`exists_bernsteinEquilibrium_firstOrder` on the genuine infinite-support finite Bernstein measure
`μ = ∑_{n=0}^∞ 2^{-(n+1)} δ_{n+1}` with `s_e = 3/10`, `ρ = 1/20`, `q = 1`, `r = 1`. -/
theorem nonvacuity_bernsteinEquilibrium_infiniteSupport :
    let μ : Measure ℝ≥0 :=
      Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((n + 1 : ℕ) : ℝ≥0)
    let γ_bar : ℝ := ∫ γ : ℝ≥0, (γ : ℝ) ∂μ
    IsFiniteMeasure μ ∧ μ.real Set.univ = 1 ∧ (∀ n : ℕ, 0 < μ {((n + 1 : ℕ) : ℝ≥0)}) ∧
    Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ ∧
    HasQuadraticBernsteinEquilibrium (1 / 20) 1 1 (3 / 10) μ (3 / 10) γ_bar ∧
    HasFirstOrderBernsteinEquilibrium (1 / 20) 1 1 (3 / 10) μ (3 / 10) γ_bar := by
  intro μ γ_bar
  have hμ_univ : μ Set.univ = 1 := geomBernsteinMeasure_univ
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have hreal : μ.real Set.univ = 1 := by rw [Measure.real, hμ_univ, ENNReal.toReal_one]
  have hsupp : ∀ n : ℕ, 0 < μ {((n + 1 : ℕ) : ℝ≥0)} := fun n ↦
    lt_of_lt_of_le (by
      rw [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one]
      exact ENNReal.pow_pos (by norm_num) _) (Measure.le_sum _ n _)
  have hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) μ := integrable_sq_geomBernsteinMeasure
  have hσ : (3 / 10 : ℝ) / μ.real Set.univ = 3 / 10 := by rw [hreal, div_one]
  have hγ : (∫ γ : ℝ≥0, (γ : ℝ) ∂μ) / μ.real Set.univ = γ_bar := by rw [hreal, div_one]
  refine ⟨hfin, hreal, hsupp, hM₂, ?_, ?_⟩
  · simpa only [hσ, hγ] using exists_unique_bernsteinEquilibrium_expansion (ρ := 1 / 20) (q := 1)
      (r := 1) (s_e := 3 / 10) (μ := μ) (by rw [hreal]; exact zero_lt_one) hM₂ (by norm_num)
      (by norm_num) (by norm_num)
  · simpa only [hσ, hγ] using exists_bernsteinEquilibrium_firstOrder (ρ := 1 / 20) (q := 1) (r := 1)
      (s_e := 3 / 10) (μ := μ) (by rw [hreal]; exact zero_lt_one) (integrable_coe_of_sq hM₂)
      (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional non-vacuity witness for
`exists_unique_bernsteinEquilibrium_expansion_of_completelyMonotone` and
`exists_bernsteinEquilibrium_firstOrder_of_completelyMonotone` on the completely monotone
autocovariance `C(τ) = ∫ e^{-γ τ} dμ(γ)` of `μ = ∑_{n=0}^∞ 2^{-(n+1)} δ_{n+1}`. -/
theorem nonvacuity_bernsteinEquilibrium_completelyMonotone :
    let μ : Measure ℝ≥0 :=
      Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((n + 1 : ℕ) : ℝ≥0)
    let C : ℝ → ℝ := TauCeti.laplaceTransform μ
    let γ_bar : ℝ := ∫ γ : ℝ≥0, (γ : ℝ) ∂(TauCeti.bernsteinMeasure C)
    TauCeti.IsContinuousCompletelyMonotoneOnIoi C ∧ C 0 = 1 ∧ TauCeti.bernsteinMeasure C = μ ∧
    HasQuadraticBernsteinEquilibrium (1 / 20) 1 1 (3 / 10)
      (TauCeti.bernsteinMeasure C) (3 / 10) γ_bar ∧
    HasFirstOrderBernsteinEquilibrium (1 / 20) 1 1 (3 / 10)
      (TauCeti.bernsteinMeasure C) (3 / 10) γ_bar := by
  intro μ C γ_bar
  have hμ_univ : μ Set.univ = 1 := geomBernsteinMeasure_univ
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have hC : TauCeti.IsContinuousCompletelyMonotoneOnIoi C :=
    TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform μ
  have hμ_eq : TauCeti.bernsteinMeasure C = μ :=
    (TauCeti.eq_bernsteinMeasure μ (TauCeti.representsLaplace_iff.mpr ⟨hfin, fun _ _ ↦ rfl⟩)).symm
  have hC₀ : C 0 = 1 := by
    rw [show C 0 = μ.real Set.univ from TauCeti.laplaceTransform_zero μ, Measure.real,
      hμ_univ, ENNReal.toReal_one]
  have hM₂ : Integrable (fun γ : ℝ≥0 ↦ (γ : ℝ) ^ 2) (TauCeti.bernsteinMeasure C) := by
    rw [hμ_eq]; exact integrable_sq_geomBernsteinMeasure
  have hσ : (3 / 10 : ℝ) / C 0 = 3 / 10 := by rw [hC₀, div_one]
  have hγ : (∫ γ : ℝ≥0, (γ : ℝ) ∂(TauCeti.bernsteinMeasure C)) / C 0 = γ_bar := by
    rw [hC₀, div_one]
  refine ⟨hC, hC₀, hμ_eq, ?_, ?_⟩
  · simpa only [hσ, hγ] using exists_unique_bernsteinEquilibrium_expansion_of_completelyMonotone
      (ρ := 1 / 20) (q := 1) (r := 1) (s_e := 3 / 10) hC (by rw [hC₀]; exact zero_lt_one) hM₂
      (by norm_num) (by norm_num) (by norm_num)
  · simpa only [hσ, hγ] using exists_bernsteinEquilibrium_firstOrder_of_completelyMonotone
      (ρ := 1 / 20) (q := 1) (r := 1) (s_e := 3 / 10) hC (by rw [hC₀]; exact zero_lt_one)
      (integrable_coe_of_sq hM₂) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2608_07228

end
