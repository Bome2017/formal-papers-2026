module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Zhang, Shunchang Su, Xue Ren, "Traveling waves for SIR model on two-dimensional lattice",
arXiv:2602.16172 (v1), https://arxiv.org/abs/2602.16172. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_16172.WaveSpeed

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Positivity of Wave Speed and Nonexistence of Subcritical Traveling Waves

This module formalizes Section 4 (`ll. 1027–1166`) of Ran Zhang, Shunchang Su, and Xue Ren,
*Traveling waves for SIR model on two-dimensional lattice* (`arXiv:2602.16172v1`):

- **Strict positivity and bounds of traveling wave profiles**: for `1 < ℜ₀`, any nonnegative
  traveling wave `(S, I)` connecting `(S₀, 0)` at `-∞` to `(S*, I*)` at `+∞` satisfies `0 < I(ξ)`,
  `I(ξ) ≤ I_max`, `0 < S(ξ)`, and `S(ξ) < S₀` for all `ξ ∈ ℝ`.
- **Positivity of wave speed (Lemma 4.1)**: `travelingWave_speed_pos` proves
  that `1 < ℜ₀` and `IsTravelingWave P θ c S I` imply `0 < c` by integrating the infected profile
  inequality twice from `-∞` to `ξ ≤ ξ* < 0`.
- **Exponential decay as `ξ → -∞` and two-sided Laplace identity**:
  `exists_exp_decay_atBot` establishes uniform exponential decay of `I(ξ)` and `S₀ - S(ξ)` as
  `ξ → -∞`, and `charFunc_mul_laplace_eq` derives the two-sided Laplace transform identity
  `Δ_c(λ) ℒ(λ) = ∫_{-∞}^∞ e^{-λ ξ} (β S₀ I(ξ) - sirIncidence P (S(ξ)) (I(ξ))) dξ`.
- **Nonexistence of subcritical traveling waves (Theorem 4.1, `ll. 1062–1166`)**:
  `no_travelingWave_of_lt_critWaveSpeed` proves that when `1 < ℜ₀` and `c < critWaveSpeed P θ`,
  no traveling wave `IsTravelingWave P θ c S I` exists, via complex analytic continuation of the
  two-sided Laplace transform past its maximal exponential decay abscissa.

## Main declarations

- `IsTravelingWave.I_pos`, `IsTravelingWave.exists_I_bound`,
  `IsTravelingWave.S_pos`, `IsTravelingWave.S_lt_s0`.
- `travelingWave_speed_pos` (Lemma 4.1).
- `exists_exp_decay_atBot`, `charFunc_mul_laplace_eq`.
- `no_travelingWave_of_lt_critWaveSpeed` (Theorem 4.1, `ll. 1062–1166`).

## Source correspondence

Structured against `ZhangSuRen_Arxiv.tex` (`ll. 1027–1166`):
- `\label{lemma5.1}` (`ll. 1030–1058`): `travelingWave_speed_pos`.
- `\label{eq:5.9}` (`ll. 1126–1152`): `charFunc_mul_laplace_eq`.
- Theorem 4.1 (`ll. 1062–1166`): `no_travelingWave_of_lt_critWaveSpeed`.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2602_16172

/-! ### 1. Strict positivity and global bounds of traveling wave profiles -/

private lemma max_abs_sin_cos_pos (θ : ℝ) : 0 < max |Real.sin θ| |Real.cos θ| := by
  by_contra hle; push Not at hle
  have hs : Real.sin θ = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
  have hc : Real.cos θ = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hle)
  have h1 := Real.sin_sq_add_cos_sq θ; rw [hs, hc] at h1; norm_num at h1

private lemma eq_zero_of_max_abs_sin_cos_eq_zero {θ : ℝ} {φ : ℝ → ℝ}
    (hnonneg : ∀ η : ℝ, 0 ≤ φ η) {x : ℝ}
    (hsum : φ (x + Real.sin θ) + φ (x - Real.sin θ) +
      φ (x + Real.cos θ) + φ (x - Real.cos θ) = 0) :
    φ (x + max |Real.sin θ| |Real.cos θ|) = 0 := by
  have h1 := hnonneg (x + Real.sin θ); have h2 := hnonneg (x - Real.sin θ)
  have h3 := hnonneg (x + Real.cos θ); have h4 := hnonneg (x - Real.cos θ)
  have hz1 : φ (x + Real.sin θ) = 0 := by linarith
  have hz2 : φ (x - Real.sin θ) = 0 := by linarith
  have hz3 : φ (x + Real.cos θ) = 0 := by linarith
  have hz4 : φ (x - Real.cos θ) = 0 := by linarith
  rcases le_total |Real.sin θ| |Real.cos θ| with hsc | hcs
  · rw [max_eq_right hsc]; rcases le_total 0 (Real.cos θ) with hc | hc
    · rwa [abs_of_nonneg hc]
    · rw [abs_of_nonpos hc, ← sub_eq_add_neg]; exact hz4
  · rw [max_eq_left hcs]; rcases le_total 0 (Real.sin θ) with hs | hs
    · rwa [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, ← sub_eq_add_neg]; exact hz2

/-- Strict positivity `0 < I(ξ)` everywhere on `ℝ` for any traveling wave in the supercritical
regime `1 < ℜ₀`. -/
theorem IsTravelingWave.I_pos {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) (ξ : ℝ) : 0 < I ξ := by
  by_contra hle; push Not at hle
  have hI0 : I ξ = 0 := le_antisymm hle (htw.2.2.1 ξ)
  let δ := max |Real.sin θ| |Real.cos θ|; have hδ : 0 < δ := max_abs_sin_cos_pos θ
  have hstep : ∀ x : ℝ, I x = 0 → I (x + δ) = 0 := fun x hx ↦ by
    have hcd : c * deriv I x = 0 := by
      rcases eq_or_ne c 0 with rfl | _
      · simp
      · rw [IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ hx.symm ▸ htw.2.2.1 y),
          mul_zero]
    have hode := htw.1.2.2.2 x
    rw [hcd, hx, sirIncidence_zero_right, mul_zero, sub_zero, add_zero] at hode
    have hw : waveShiftOp θ I x = 0 := (mul_eq_zero.mp hode.symm).resolve_left P.hd₂.ne'
    rw [waveShiftOp_apply, hx, mul_zero, sub_zero] at hw
    exact eq_zero_of_max_abs_sin_cos_eq_zero htw.2.2.1 hw
  have hseq : ∀ n : ℕ, I (ξ + (n : ℝ) * δ) = 0 := fun n ↦ by
    induction n with
    | zero => simpa using hI0
    | succ n ih =>
      have heq : ξ + ((n + 1 : ℕ) : ℝ) * δ = (ξ + (n : ℝ) * δ) + δ := by push_cast; ring
      rw [heq]; exact hstep _ ih
  have htend_arg : Tendsto (fun n : ℕ ↦ ξ + (n : ℝ) * δ) atTop atTop :=
    tendsto_atTop_add_const_left atTop ξ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨N, hN⟩ := (htend_arg.eventually
    (htw.tendsto_I_atTop.eventually (lt_mem_nhds (P.iStar_pos hR)))).exists
  linarith [hseq N]

/-- Global upper bound on the infected profile `I(ξ)` for any traveling wave in the supercritical
regime `1 < ℜ₀`. -/
theorem IsTravelingWave.exists_I_bound {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) :
    ∃ I_max > 0, ∀ ξ : ℝ, I ξ ≤ I_max := by
  have hiStar : 0 < P.iStar := P.iStar_pos hR
  obtain ⟨A, hA⟩ :=
    eventually_atBot.mp (htw.tendsto_I_atBot.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (htw.tendsto_I_atTop.eventually (gt_mem_nhds (by linarith : P.iStar < P.iStar + 1)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := min A B) (b := max A B)).exists_bound_of_continuousOn
    htw.1.continuous_I.continuousOn
  refine ⟨max (P.iStar + 1) M, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun ξ ↦ ?_⟩
  rcases le_total ξ (min A B) with hxa | hax
  · exact (hA ξ (hxa.trans (min_le_left _ _))).le.trans
      ((by linarith : (1 : ℝ) ≤ P.iStar + 1).trans (le_max_left _ _))
  · rcases le_total (max A B) ξ with hbx | hxb
    · exact (hB ξ ((le_max_right _ _).trans hbx)).le.trans (le_max_left _ _)
    · exact ((le_abs_self (I ξ)).trans (hM ξ ⟨hax, hxb⟩)).trans (le_max_right _ _)

/-- Strict positivity `0 < S(ξ)` everywhere on `ℝ` for any traveling wave. -/
theorem IsTravelingWave.S_pos {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (ξ : ℝ) : 0 < S ξ := by
  by_contra hle; push Not at hle
  have hS0 : S ξ = 0 := le_antisymm hle (htw.2.1 ξ)
  have hcd : c * deriv S ξ = 0 := by
    rcases eq_or_ne c 0 with rfl | _
    · simp
    · rw [IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ hS0.symm ▸ htw.2.1 y),
        mul_zero]
  have hode := htw.1.2.2.1 ξ
  rw [hcd, hS0, sirIncidence_zero_left, mul_zero, sub_zero, sub_zero] at hode
  have hw : 0 ≤ waveShiftOp θ S ξ := waveShiftOp_nonneg_of_forall_ge fun η ↦ hS0.symm ▸ htw.2.1 η
  linarith [add_pos_of_nonneg_of_pos (mul_nonneg P.hd₁.le hw) P.hΛ]

/-- Strict upper bound `S(ξ) < S₀` everywhere on `ℝ` for any traveling wave with `1 < ℜ₀`. -/
theorem IsTravelingWave.S_lt_s0 {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) (ξ : ℝ) : S ξ < P.s0 := by
  let U : ℝ → ℝ := fun x ↦ P.s0 - S x
  have hU_cont : Continuous U := continuous_const.sub htw.1.continuous_S
  have hU_ode : ∀ x : ℝ, c * deriv U x =
      P.d₁ * waveShiftOp θ U x - P.μ₁ * U x + sirIncidence P (S x) (I x) := fun x ↦ by
    have hd : deriv U x = -deriv S x := by
      have h1 : HasDerivAt U (-deriv S x) x := by
        convert (hasDerivAt_const x P.s0).sub (htw.1.1 x).hasDerivAt using 1; ring
      exact h1.deriv
    have hw : waveShiftOp θ U x = -waveShiftOp θ S x := by
      dsimp only [U]; rw [waveShiftOp_sub, waveShiftOp_const, zero_sub]
    have hΛ : P.Λ = P.μ₁ * P.s0 := P.μ₁_mul_s0.symm
    have hode := htw.1.2.2.1 x; rw [hd, hw]; dsimp only [U]; linear_combination -hode - hΛ
  have hno_min : ∀ x₀ : ℝ, U x₀ ≤ 0 → (∀ y : ℝ, U x₀ ≤ U y) → False := fun x₀ hx₀ hmin ↦ by
    have hode := hU_ode x₀
    rw [IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hmin), mul_zero] at hode
    have h1 := mul_nonneg P.hd₁.le (waveShiftOp_nonneg_of_forall_ge (θ := θ) hmin)
    have h2 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr P.hμ₁.le) hx₀
    linarith [sirIncidence_pos P (htw.S_pos x₀) (htw.I_pos hR x₀)]
  have h_not_lt_zero : ∀ ξ₀ : ℝ, U ξ₀ < 0 → False := fun ξ₀ hUξ₀ ↦ by
    obtain ⟨A, hA⟩ := eventually_atBot.mp
      (((tendsto_const_nhds (x := P.s0)).sub htw.tendsto_S_atBot).eventually
        (lt_mem_nhds (sub_self P.s0 ▸ hUξ₀)))
    obtain ⟨B, hB⟩ := eventually_atTop.mp
      (((tendsto_const_nhds (x := P.s0)).sub htw.tendsto_S_atTop).eventually
        (lt_mem_nhds (hUξ₀.trans (sub_pos.mpr (P.sStar_lt_s0 hR)))))
    let a := min ξ₀ (min A B); let b := max ξ₀ (max A B)
    obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
      (Set.nonempty_Icc.mpr ((min_le_left _ _).trans (le_max_left _ _))) hU_cont.continuousOn
    have hx₀_le : U x₀ ≤ U ξ₀ := hx₀_min ⟨min_le_left _ _, le_max_left _ _⟩
    refine hno_min x₀ (hx₀_le.trans hUξ₀.le) fun y ↦ ?_
    rcases le_total y a with hya | hay
    · exact hx₀_le.trans (hA y (hya.trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    · rcases le_total b y with hby | hyb
      · exact hx₀_le.trans (hB y (((le_max_right _ _).trans (le_max_right _ _)).trans hby)).le
      · exact hx₀_min ⟨hay, hyb⟩
  by_contra hle; push Not at hle; have hUξ : U ξ ≤ 0 := sub_nonpos.mpr hle
  rcases eq_or_lt_of_le hUξ with hU0 | hUneg
  · by_cases hglob : ∀ y : ℝ, U ξ ≤ U y
    · exact hno_min ξ hUξ hglob
    · push Not at hglob; obtain ⟨ξ₀, hξ₀⟩ := hglob; exact h_not_lt_zero ξ₀ (hU0 ▸ hξ₀)
  · exact h_not_lt_zero ξ hUneg

/-! ### 2. Cumulative integrals at `-∞` and positivity of wave speed (Lemma 4.1) -/

private noncomputable def shiftBoundary (φ : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  (∫ y in x..(x + Real.sin θ), φ y) - (∫ y in (x - Real.sin θ)..x, φ y) +
    (∫ y in x..(x + Real.cos θ), φ y) - (∫ y in (x - Real.cos θ)..x, φ y)

private lemma intervalIntegral_shift_add_sub {φ : ℝ → ℝ} (hφ : Continuous φ) (A ξ s : ℝ) :
    (∫ y in A..ξ, φ (y + s)) - (∫ y in A..ξ, φ y) =
      (∫ y in ξ..(ξ + s), φ y) - (∫ y in A..(A + s), φ y) := by
  have hcomp : (∫ y in A..ξ, φ (y + s)) = ∫ y in (A + s)..(ξ + s), φ y :=
    intervalIntegral.integral_comp_add_right φ s
  have hadj₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hφ.intervalIntegrable A (A + s)) (hφ.intervalIntegrable (A + s) (ξ + s))
  have hadj₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hφ.intervalIntegrable A ξ) (hφ.intervalIntegrable ξ (ξ + s))
  linarith

private lemma intervalIntegral_shift_sub_sub {φ : ℝ → ℝ} (hφ : Continuous φ) (A ξ s : ℝ) :
    (∫ y in A..ξ, φ (y - s)) - (∫ y in A..ξ, φ y) =
      (∫ y in (A - s)..A, φ y) - (∫ y in (ξ - s)..ξ, φ y) := by
  have h1 := intervalIntegral_shift_add_sub hφ A ξ (-s)
  simp only [← sub_eq_add_neg, intervalIntegral.integral_symm (ξ - s) ξ,
    intervalIntegral.integral_symm (A - s) A] at h1
  linarith

private lemma intervalIntegral_waveShiftOp (θ : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (A ξ : ℝ) :
    (∫ y in A..ξ, waveShiftOp θ φ y) = shiftBoundary φ θ ξ - shiftBoundary φ θ A := by
  have hi₁ : IntervalIntegrable (fun y ↦ φ (y + Real.sin θ)) volume A ξ :=
    (hφ.comp (continuous_id.add continuous_const)).intervalIntegrable A ξ
  have hi₂ : IntervalIntegrable (fun y ↦ φ (y - Real.sin θ)) volume A ξ :=
    (hφ.comp (continuous_id.sub continuous_const)).intervalIntegrable A ξ
  have hi₃ : IntervalIntegrable (fun y ↦ φ (y + Real.cos θ)) volume A ξ :=
    (hφ.comp (continuous_id.add continuous_const)).intervalIntegrable A ξ
  have hi₄ : IntervalIntegrable (fun y ↦ φ (y - Real.cos θ)) volume A ξ :=
    (hφ.comp (continuous_id.sub continuous_const)).intervalIntegrable A ξ
  have hi₀ : IntervalIntegrable φ volume A ξ := hφ.intervalIntegrable A ξ
  have hsplit : (∫ y in A..ξ, waveShiftOp θ φ y) =
      (∫ y in A..ξ, φ (y + Real.sin θ)) + (∫ y in A..ξ, φ (y - Real.sin θ)) +
        (∫ y in A..ξ, φ (y + Real.cos θ)) + (∫ y in A..ξ, φ (y - Real.cos θ)) -
        4 * (∫ y in A..ξ, φ y) := by
    simp only [waveShiftOp_def]
    rw [intervalIntegral.integral_sub (((hi₁.add hi₂).add hi₃).add hi₄) (hi₀.const_mul 4),
      intervalIntegral.integral_add ((hi₁.add hi₂).add hi₃) hi₄,
      intervalIntegral.integral_add (hi₁.add hi₂) hi₃,
      intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul]
  have h1 := intervalIntegral_shift_add_sub hφ A ξ (Real.sin θ)
  have h2 := intervalIntegral_shift_sub_sub hφ A ξ (Real.sin θ)
  have h3 := intervalIntegral_shift_add_sub hφ A ξ (Real.cos θ)
  have h4 := intervalIntegral_shift_sub_sub hφ A ξ (Real.cos θ)
  dsimp only [shiftBoundary]; linarith

private lemma tendsto_intervalIntegral_add_atBot {φ : ℝ → ℝ}
    (hbot : Tendsto φ atBot (𝓝 0)) (s : ℝ) :
    Tendsto (fun A : ℝ ↦ ∫ y in A..(A + s), φ y) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atBot.mp
    (hbot.eventually (Metric.ball_mem_nhds 0 (div_pos hε (by positivity : (0 : ℝ) < |s| + 1))))
  filter_upwards [eventually_le_atBot (M - |s|)] with A hA
  rw [Real.dist_eq, sub_zero]
  have hint : ‖∫ y in A..(A + s), φ y‖ ≤ ε / (|s| + 1) * |A + s - A| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      have hle : y ≤ M := by
        rcases Set.mem_uIoc.mp hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · linarith [le_abs_self s]
        · have := abs_nonneg s; linarith
      have hd := hM y hle; rw [Real.dist_eq, sub_zero] at hd; exact hd.le
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hint
  have hmul : ε / (|s| + 1) * |s| < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg s]
  exact hint.trans_lt hmul

private lemma tendsto_intervalIntegral_sub_atBot {φ : ℝ → ℝ}
    (hbot : Tendsto φ atBot (𝓝 0)) (s : ℝ) :
    Tendsto (fun A : ℝ ↦ ∫ y in (A - s)..A, φ y) atBot (𝓝 0) := by
  have heq : (fun A : ℝ ↦ ∫ y in (A - s)..A, φ y) = fun A : ℝ ↦ -(∫ y in A..(A + -s), φ y) := by
    ext A; rw [← sub_eq_add_neg, intervalIntegral.integral_symm]
  rw [heq]; simpa using (tendsto_intervalIntegral_add_atBot hbot (-s)).neg

private lemma tendsto_shiftBoundary_atBot {φ : ℝ → ℝ}
    (hbot : Tendsto φ atBot (𝓝 0)) (θ : ℝ) :
    Tendsto (shiftBoundary φ θ) atBot (𝓝 0) := by
  unfold shiftBoundary
  simpa using (((tendsto_intervalIntegral_add_atBot hbot (Real.sin θ)).sub
    (tendsto_intervalIntegral_sub_atBot hbot (Real.sin θ))).add
    (tendsto_intervalIntegral_add_atBot hbot (Real.cos θ))).sub
    (tendsto_intervalIntegral_sub_atBot hbot (Real.cos θ))

private noncomputable def cumulI (φ : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ y in Set.Iic ξ, φ y

private lemma cumulI_sub_eq_intervalIntegral {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hint : ∀ x : ℝ, IntegrableOn φ (Set.Iic x)) {a b : ℝ} (hab : a ≤ b) :
    cumulI φ b - cumulI φ a = ∫ y in a..b, φ y := by
  have hadd : cumulI φ b = cumulI φ a + ∫ y in Set.Ioc a b, φ y := by
    dsimp only [cumulI]
    rw [← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (hint a) (hφ.integrableOn_Ioc)]
  rw [intervalIntegral.integral_of_le hab]; linarith

private lemma strictMono_cumulI {φ : ℝ → ℝ} (hφ : Continuous φ) (hpos : ∀ x : ℝ, 0 < φ x)
    (hint : ∀ x : ℝ, IntegrableOn φ (Set.Iic x)) : StrictMono (cumulI φ) := fun a b hab ↦ by
  linarith [cumulI_sub_eq_intervalIntegral hφ hint hab.le, intervalIntegral.integral_pos hab
    hφ.continuousOn (fun x _ ↦ (hpos x).le) ⟨b, ⟨hab.le, le_rfl⟩, hpos b⟩]

private lemma cumulI_pos {φ : ℝ → ℝ} (hφ : Continuous φ) (hpos : ∀ x : ℝ, 0 < φ x)
    (hint : ∀ x : ℝ, IntegrableOn φ (Set.Iic x)) (ξ : ℝ) : 0 < cumulI φ ξ := by
  have hnonneg : 0 ≤ cumulI φ (ξ - 1) := setIntegral_nonneg measurableSet_Iic fun x _ ↦ (hpos x).le
  linarith [strictMono_cumulI hφ hpos hint (by linarith : ξ - 1 < ξ)]

private lemma hasDerivAt_cumulI {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hint : ∀ x : ℝ, IntegrableOn φ (Set.Iic x)) (ξ : ℝ) :
    HasDerivAt (cumulI φ) (φ ξ) ξ := by
  have heq : cumulI φ = fun x : ℝ ↦ cumulI φ 0 + ∫ y in (0 : ℝ)..x, φ y := by
    ext x; rcases le_total 0 x with hx | hx
    · linarith [cumulI_sub_eq_intervalIntegral hφ hint hx]
    · have h1 := cumulI_sub_eq_intervalIntegral hφ hint hx
      rw [intervalIntegral.integral_symm] at h1; linarith
  rw [heq]
  convert (hasDerivAt_const ξ (cumulI φ 0)).add (intervalIntegral.integral_hasDerivAt_right
    (hφ.intervalIntegrable 0 ξ) (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt) using 1
  ring

private lemma tendsto_cumulI_atBot {φ : ℝ → ℝ}
    (hint : ∀ x : ℝ, IntegrableOn φ (Set.Iic x)) (b : ℝ) :
    Tendsto (cumulI φ) atBot (𝓝 0) := by
  have ht := intervalIntegral_tendsto_integral_Iic (μ := volume) (a := fun x : ℝ ↦ x)
    (b := b) (hint b) tendsto_id
  have hev : ∀ᶠ x in atBot, cumulI φ x = cumulI φ b - ∫ y in x..b, φ y := by
    filter_upwards [eventually_le_atBot b] with x hxb
    have hadd : cumulI φ b = cumulI φ x + ∫ y in Set.Ioc x b, φ y := by
      dsimp only [cumulI]
      rw [← Set.Iic_union_Ioc_eq_Iic hxb, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (hint x) ((hint b).mono_set Set.Ioc_subset_Iic_self)]
    rw [intervalIntegral.integral_of_le hxb]; linarith
  have ht2 : Tendsto (fun x : ℝ ↦ cumulI φ b - ∫ y in x..b, φ y)
      atBot (𝓝 (cumulI φ b - cumulI φ b)) := tendsto_const_nhds.sub ht
  rw [sub_self] at ht2; exact ht2.congr' (hev.mono fun _ h ↦ h.symm)

private lemma waveShiftOp_cumulI_eq {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hint : ∀ x : ℝ, IntegrableOn φ (Set.Iic x)) (θ ξ : ℝ) :
    waveShiftOp θ (cumulI φ) ξ = shiftBoundary φ θ ξ := by
  have heq : ∀ s : ℝ, cumulI φ (ξ + s) - cumulI φ ξ = ∫ y in ξ..(ξ + s), φ y := fun s ↦ by
    rcases le_total 0 s with hs | hs
    · exact cumulI_sub_eq_intervalIntegral hφ hint (by linarith)
    · have h1 := cumulI_sub_eq_intervalIntegral hφ hint (a := ξ + s) (b := ξ) (by linarith)
      rw [intervalIntegral.integral_symm] at h1; linarith
  have hsub : ∀ s : ℝ, cumulI φ ξ - cumulI φ (ξ - s) = ∫ y in (ξ - s)..ξ, φ y := fun s ↦ by
    have h1 := heq (-s); simp only [← sub_eq_add_neg] at h1
    rw [intervalIntegral.integral_symm] at h1; linarith
  rw [waveShiftOp_apply]; dsimp only [shiftBoundary]
  linarith [heq (Real.sin θ), hsub (Real.sin θ), heq (Real.cos θ), hsub (Real.cos θ)]

private lemma waveShiftOp_cumulI_nonneg_of_strictMono {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hmono : StrictMono φ) (hint : ∀ x : ℝ, IntegrableOn φ (Set.Iic x)) (θ ξ : ℝ) :
    0 ≤ waveShiftOp θ (cumulI φ) ξ := by
  have hpair_pos : ∀ s > (0 : ℝ), 0 ≤ (∫ y in ξ..(ξ + s), φ y) - (∫ y in (ξ - s)..ξ, φ y) := by
    intro s hs
    have h1 : (∫ y in ξ..(ξ + s), φ y) = ∫ u in (0 : ℝ)..s, φ (ξ + u) := by
      simp [intervalIntegral.integral_comp_add_left]
    have h2 : (∫ y in (ξ - s)..ξ, φ y) = ∫ u in (0 : ℝ)..s, φ (ξ - s + u) := by
      simp [intervalIntegral.integral_comp_add_left, sub_add_cancel]
    have hm := intervalIntegral.integral_mono_on (μ := volume) hs.le
      ((hφ.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) 0 s)
      ((hφ.comp (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) 0 s)
      fun u _ ↦ (hmono (by linarith : ξ - s + u < ξ + u)).le
    dsimp only [Function.comp_apply, Pi.add_apply, id_eq] at hm; linarith
  have hpair : ∀ s : ℝ, 0 ≤ (∫ y in ξ..(ξ + s), φ y) - (∫ y in (ξ - s)..ξ, φ y) := fun s ↦ by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have h1 : (∫ y in ξ..(ξ + s), φ y) = -(∫ y in (ξ - (-s))..ξ, φ y) := by
        rw [show ξ + s = ξ - (-s) by ring, intervalIntegral.integral_symm]
      have h2 : (∫ y in (ξ - s)..ξ, φ y) = -(∫ y in ξ..(ξ + (-s)), φ y) := by
        rw [show ξ - s = ξ + (-s) by ring, intervalIntegral.integral_symm]
      rw [h1, h2]; linarith [hpair_pos (-s) (neg_pos.mpr hs)]
    · simp
    · exact hpair_pos s hs
  rw [waveShiftOp_cumulI_eq hφ hint]; dsimp only [shiftBoundary]
  linarith [hpair (Real.sin θ), hpair (Real.cos θ)]

private lemma integrate_linear_ineq_atBot {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hdiff : Differentiable ℝ φ) (hpos : ∀ x : ℝ, 0 < φ x)
    (hbot : Tendsto φ atBot (𝓝 0)) {θ c d₂ ϑ ξStar : ℝ}
    (hd₂ : 0 < d₂) (hϑ : 0 < ϑ) (hcont_rhs : Continuous (fun y ↦ c * deriv φ y))
    (hineq : ∀ y ≤ ξStar, d₂ * waveShiftOp θ φ y + ϑ * φ y ≤ c * deriv φ y) :
    (∀ ξ : ℝ, IntegrableOn φ (Set.Iic ξ)) ∧
      (∀ ξ ≤ ξStar, d₂ * waveShiftOp θ (cumulI φ) ξ + ϑ * cumulI φ ξ ≤ c * φ ξ) := by
  have hint_step : ∀ (A ξ : ℝ), A ≤ ξ → ξ ≤ ξStar →
      d₂ * (∫ y in A..ξ, waveShiftOp θ φ y) + ϑ * (∫ y in A..ξ, φ y) ≤ c * φ ξ - c * φ A := by
    intro A ξ hAξ hξ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hdiff y).hasDerivAt.const_mul c) (hcont_rhs.intervalIntegrable (μ := volume) A ξ)
    have h1 := ((continuous_waveShiftOp θ hφ).const_mul d₂).intervalIntegrable (μ := volume) A ξ
    have h2 := (hφ.const_mul ϑ).intervalIntegrable (μ := volume) A ξ
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hAξ (h1.add h2)
      (hcont_rhs.intervalIntegrable (μ := volume) A ξ) fun y hy ↦ hineq y (hy.2.trans hξ)
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hftc] at hmono
    exact hmono
  have hBnd_bot := tendsto_shiftBoundary_atBot hbot θ
  have hint_ξStar : IntegrableOn φ (Set.Iic ξStar) := by
    let M : ℝ := (|c * φ ξStar| + 1 + d₂ * (|shiftBoundary φ θ ξStar| + 1)) / ϑ
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded M ξStar
      (fun _ ↦ hφ.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_le_atBot ξStar,
      hbot.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / (|c| + 1))),
      hBnd_bot.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with A hA hφA hBA
    rw [Real.dist_eq, sub_zero] at hφA hBA
    have hle := hint_step A ξStar hA le_rfl
    rw [intervalIntegral_waveShiftOp θ hφ A ξStar] at hle
    have hnorm : (∫ y in A..ξStar, ‖φ y‖) = ∫ y in A..ξStar, φ y :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [Real.norm_eq_abs, abs_of_pos (hpos y)]
    simp only [id_eq]; rw [hnorm, le_div_iff₀ hϑ, mul_comm]
    have hcA : |c * φ A| ≤ 1 := by
      rw [abs_mul]; have h1 := mul_le_mul_of_nonneg_left hφA.le (abs_nonneg c)
      have h2 : |c| * (1 / (|c| + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith
      linarith
    have := neg_abs_le (shiftBoundary φ θ ξStar)
    have := (le_abs_self (shiftBoundary φ θ A)).trans hBA.le
    have := le_abs_self (c * φ ξStar); have := neg_abs_le (c * φ A); nlinarith
  have hint_all : ∀ ξ : ℝ, IntegrableOn φ (Set.Iic ξ) := fun ξ ↦ by
    rcases le_total ξ ξStar with hle | hge
    · exact hint_ξStar.mono_set (Set.Iic_subset_Iic.mpr hle)
    · rw [← Set.Iic_union_Ioc_eq_Iic hge]; exact hint_ξStar.union hφ.integrableOn_Ioc
  refine ⟨hint_all, fun ξ hξ ↦ ?_⟩
  have ht_int := intervalIntegral_tendsto_integral_Iic (μ := volume) (a := fun x : ℝ ↦ x)
    (b := ξ) (hint_all ξ) tendsto_id
  have ht_lhs : Tendsto
      (fun A : ℝ ↦ d₂ * (∫ y in A..ξ, waveShiftOp θ φ y) + ϑ * (∫ y in A..ξ, φ y))
      atBot (𝓝 (d₂ * (shiftBoundary φ θ ξ - 0) + ϑ * cumulI φ ξ)) := by
    simp_rw [intervalIntegral_waveShiftOp θ hφ _ ξ]
    exact ((tendsto_const_nhds.sub hBnd_bot).const_mul d₂).add (ht_int.const_mul ϑ)
  have ht_rhs : Tendsto (fun A : ℝ ↦ c * φ ξ - c * φ A) atBot (𝓝 (c * φ ξ - c * 0)) :=
    tendsto_const_nhds.sub (hbot.const_mul c)
  have hlim := le_of_tendsto_of_tendsto ht_lhs ht_rhs
    ((eventually_le_atBot ξ).mono fun A hA ↦ hint_step A ξ hA hξ)
  rw [sub_zero, mul_zero, sub_zero, ← waveShiftOp_cumulI_eq hφ hint_all θ ξ] at hlim; exact hlim

private lemma exists_infected_linear_ineq_atBot {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) :
    ∃ ξStar < 0, ∀ ξ ≤ ξStar,
      P.d₂ * waveShiftOp θ I ξ + ((P.β * P.s0 - P.μ₂) / 2) * I ξ ≤ c * deriv I ξ := by
  let g : ℝ → ℝ := fun ξ ↦ P.β * S ξ / (1 + P.α * I ξ)
  have ht_g : Tendsto g atBot (𝓝 (P.β * P.s0)) := by
    convert (htw.tendsto_S_atBot.const_mul P.β).div
      (tendsto_const_nhds.add (htw.tendsto_I_atBot.const_mul P.α))
      (by norm_num : (1 : ℝ) + P.α * 0 ≠ 0) using 1; simp
  have hϑ : 0 < (P.β * P.s0 - P.μ₂) / 2 := half_pos (P.β_mul_s0_sub_μ₂_pos hR)
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp
    (ht_g.eventually (lt_mem_nhds (by linarith : (P.β * P.s0 + P.μ₂) / 2 < P.β * P.s0)))
  refine ⟨min ξ₀ (-1), lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun ξ hξ ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (hξ₀ ξ (hξ.trans (min_le_left _ _))).le (htw.2.2.1 ξ)
  have heq : g ξ * I ξ = sirIncidence P (S ξ) (I ξ) := by simp only [g, sirIncidence_apply]; ring
  linarith [htw.1.2.2.2 ξ]

private lemma continuous_c_mul_deriv_I {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) : Continuous (fun y ↦ c * deriv I y) := by
  have heq : (fun y ↦ c * deriv I y) = fun y ↦
      P.d₂ * waveShiftOp θ I y + sirIncidence P (S y) (I y) - P.μ₂ * I y := by
    ext y; exact htw.1.2.2.2 y
  rw [heq]
  exact (((continuous_waveShiftOp θ htw.1.continuous_I).const_mul P.d₂).add
    (continuous_sirIncidence P htw.1.continuous_S htw.1.continuous_I
      fun y ↦ (P.one_add_α_mul_pos (htw.2.2.1 y)).ne')).sub
    (htw.1.continuous_I.const_mul P.μ₂)

private lemma travelingWave_cumulI_estimates {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) :
    ∃ ξStar < 0,
      (∀ ξ : ℝ, IntegrableOn I (Set.Iic ξ)) ∧
      (∀ ξ : ℝ, IntegrableOn (cumulI I) (Set.Iic ξ)) ∧
      (∀ ξ ≤ ξStar,
        P.d₂ * waveShiftOp θ (cumulI I) ξ + ((P.β * P.s0 - P.μ₂) / 2) * cumulI I ξ ≤ c * I ξ) ∧
      (∀ ξ ≤ ξStar,
        P.d₂ * waveShiftOp θ (cumulI (cumulI I)) ξ +
          ((P.β * P.s0 - P.μ₂) / 2) * cumulI (cumulI I) ξ ≤ c * cumulI I ξ) := by
  obtain ⟨ξStar, hξStar, hineq₁⟩ := exists_infected_linear_ineq_atBot htw hR
  have hϑ : 0 < (P.β * P.s0 - P.μ₂) / 2 := half_pos (P.β_mul_s0_sub_μ₂_pos hR)
  obtain ⟨hint_I, hineq₂⟩ := integrate_linear_ineq_atBot htw.1.continuous_I htw.1.2.1
    (htw.I_pos hR) htw.tendsto_I_atBot P.hd₂ hϑ (continuous_c_mul_deriv_I htw) hineq₁
  let E := cumulI I
  have hE_diff : Differentiable ℝ E :=
    fun x ↦ (hasDerivAt_cumulI htw.1.continuous_I hint_I x).differentiableAt
  have hcont_cE : Continuous (fun y ↦ c * deriv E y) := by
    have heq : (fun y ↦ c * deriv E y) = fun y ↦ c * I y := by
      ext y; rw [(hasDerivAt_cumulI htw.1.continuous_I hint_I y).deriv]
    rw [heq]; exact htw.1.continuous_I.const_mul c
  obtain ⟨hint_E, hineq₃⟩ := integrate_linear_ineq_atBot hE_diff.continuous hE_diff
    (cumulI_pos htw.1.continuous_I (htw.I_pos hR) hint_I) (tendsto_cumulI_atBot hint_I ξStar)
    P.hd₂ hϑ hcont_cE (fun y hy ↦ by
      rw [(hasDerivAt_cumulI htw.1.continuous_I hint_I y).deriv]; exact hineq₂ y hy)
  exact ⟨ξStar, hξStar, hint_I, hint_E, hineq₂, hineq₃⟩

/-- **Lemma 4.1**: In the supercritical regime `1 < ℜ₀`, every traveling wave
solution connecting `(S₀, 0)` at `-∞` to `(S*, I*)` at `+∞` has strictly positive wave speed
`0 < c`. -/
theorem travelingWave_speed_pos {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hR : 1 < P.basicReprodNum) (htw : IsTravelingWave P θ c S I) : 0 < c := by
  by_contra hc_le; push Not at hc_le
  obtain ⟨ξStar, _, hint_I, hint_E, _, hineq₃⟩ := travelingWave_cumulI_estimates htw hR
  let E := cumulI I
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cumulI htw.1.continuous_I hint_I x).continuousAt
  have hE_pos := cumulI_pos htw.1.continuous_I (htw.I_pos hR) hint_I
  have hshift := waveShiftOp_cumulI_nonneg_of_strictMono hE_cont
    (strictMono_cumulI htw.1.continuous_I (htw.I_pos hR) hint_I) hint_E θ ξStar
  have h1 := mul_nonneg P.hd₂.le hshift
  have h2 := mul_pos (half_pos (P.β_mul_s0_sub_μ₂_pos hR)) (cumulI_pos hE_cont hE_pos hint_E ξStar)
  have h3 := mul_nonpos_of_nonpos_of_nonneg hc_le (hE_pos ξStar).le
  linarith [hineq₃ ξStar le_rfl]

/-! ### 3. Exponential decay as `ξ → -∞` and two-sided Laplace identity -/

private lemma travelingWave_c_mul_I_le_waveShiftOp_cumulI {P : SIRWaveParams} {θ c : ℝ}
    {S I : ℝ → ℝ} (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum)
    (hint_I : ∀ ξ : ℝ, IntegrableOn I (Set.Iic ξ)) (ξ : ℝ) :
    c * I ξ ≤ P.d₂ * waveShiftOp θ (cumulI I) ξ + (P.β * P.s0 - P.μ₂) * cumulI I ξ := by
  have hcont_cI := continuous_c_mul_deriv_I htw
  have hineq_y : ∀ y : ℝ, c * deriv I y ≤ P.d₂ * waveShiftOp θ I y + (P.β * P.s0 - P.μ₂) * I y :=
    fun y ↦ by
      have h1 := sirIncidence_le_mul P (htw.2.1 y) (htw.2.2.1 y)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (htw.S_lt_s0 hR y).le P.hβ.le) (htw.2.2.1 y)
      linarith [htw.1.2.2.2 y]
  have hint_step : ∀ A ≤ ξ, c * I ξ - c * I A ≤
      P.d₂ * (∫ y in A..ξ, waveShiftOp θ I y) + (P.β * P.s0 - P.μ₂) * (∫ y in A..ξ, I y) :=
    fun A hA ↦ by
      have h1 := ((continuous_waveShiftOp θ htw.1.continuous_I).const_mul P.d₂).intervalIntegrable
        (μ := volume) A ξ
      have h2 :=
        (htw.1.continuous_I.const_mul (P.β * P.s0 - P.μ₂)).intervalIntegrable (μ := volume) A ξ
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hA
        (hcont_cI.intervalIntegrable A ξ) (h1.add h2) fun y _ ↦ hineq_y y
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (htw.1.2.1 y).hasDerivAt.const_mul c) (hcont_cI.intervalIntegrable A ξ),
        intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono; exact hmono
  have ht_lhs : Tendsto (fun A : ℝ ↦ c * I ξ - c * I A) atBot (𝓝 (c * I ξ - c * 0)) :=
    tendsto_const_nhds.sub (htw.tendsto_I_atBot.const_mul c)
  have ht_rhs : Tendsto (fun A : ℝ ↦
      P.d₂ * (∫ y in A..ξ, waveShiftOp θ I y) + (P.β * P.s0 - P.μ₂) * (∫ y in A..ξ, I y))
      atBot (𝓝 (P.d₂ * (shiftBoundary I θ ξ - 0) + (P.β * P.s0 - P.μ₂) * cumulI I ξ)) := by
    simp_rw [intervalIntegral_waveShiftOp θ htw.1.continuous_I _ ξ]
    exact ((tendsto_const_nhds.sub (tendsto_shiftBoundary_atBot htw.tendsto_I_atBot θ)).const_mul
      P.d₂).add ((intervalIntegral_tendsto_integral_Iic (μ := volume) (a := fun x : ℝ ↦ x)
        (b := ξ) (hint_I ξ) tendsto_id).const_mul (P.β * P.s0 - P.μ₂))
  have hlim := le_of_tendsto_of_tendsto ht_lhs ht_rhs ((eventually_le_atBot ξ).mono hint_step)
  rwa [mul_zero, sub_zero, sub_zero, ← waveShiftOp_cumulI_eq htw.1.continuous_I hint_I θ ξ] at hlim

private lemma travelingWave_I_le_of_cumulI_exp_decay {P : SIRWaveParams} {θ c r M : ℝ}
    {S I : ℝ → ℝ} (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) (hc : 0 < c)
    (hint_I : ∀ ξ : ℝ, IntegrableOn I (Set.Iic ξ)) (hr : 0 < r) (hM : 0 < M)
    (hE : ∀ ξ ≤ (0 : ℝ), cumulI I ξ ≤ M * Real.exp (r * ξ)) :
    ∃ C > 0, ∀ ξ : ℝ, I ξ ≤ C * Real.exp (r * ξ) := by
  obtain ⟨I_max, hI_max, hI_le⟩ := htw.exists_I_bound hR
  let C₁ : ℝ := (4 * P.d₂ * M * Real.exp r + (P.β * P.s0 - P.μ₂) * M) / c
  have hC₁ : 0 < C₁ := div_pos (by positivity [P.hd₂, P.β_mul_s0_sub_μ₂_pos hR]) hc
  refine ⟨max C₁ (I_max * Real.exp r), lt_of_lt_of_le hC₁ (le_max_left _ _), fun ξ ↦ ?_⟩
  rcases le_total ξ (-1) with hξ | hξ
  · have hle := travelingWave_c_mul_I_le_waveShiftOp_cumulI htw hR hint_I ξ
    rw [waveShiftOp_apply] at hle
    have hb_shift : ∀ s ≤ (1 : ℝ), cumulI I (ξ + s) ≤ M * Real.exp r * Real.exp (r * ξ) :=
      fun s hs ↦ by
      have hexp : Real.exp (r * (ξ + s)) ≤ Real.exp r * Real.exp (r * ξ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      nlinarith [hE (ξ + s) (by linarith), Real.exp_pos (r * (ξ + s))]
    have h1 := hb_shift (Real.sin θ) (Real.sin_le_one θ)
    have h2 : cumulI I (ξ - Real.sin θ) ≤ M * Real.exp r * Real.exp (r * ξ) := by
      simpa [sub_eq_add_neg] using hb_shift (-Real.sin θ) (by linarith [Real.neg_one_le_sin θ])
    have h3 := hb_shift (Real.cos θ) (Real.cos_le_one θ)
    have h4 : cumulI I (ξ - Real.cos θ) ≤ M * Real.exp r * Real.exp (r * ξ) := by
      simpa [sub_eq_add_neg] using hb_shift (-Real.cos θ) (by linarith [Real.neg_one_le_cos θ])
    have h5 := hE ξ (by linarith)
    have hE_nonneg := (cumulI_pos htw.1.continuous_I (htw.I_pos hR) hint_I ξ).le
    have hpos_β := P.β_mul_s0_sub_μ₂_pos hR; have hd₂_nonneg := P.hd₂.le
    have hI_le₁ : I ξ ≤ C₁ * Real.exp (r * ξ) := by
      dsimp only [C₁]; rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]; nlinarith
    exact hI_le₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp_le : 1 ≤ Real.exp r * Real.exp (r * ξ) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    exact ((le_mul_of_one_le_right hI_max.le hexp_le).trans' (hI_le ξ)).trans
      ((by ring : I_max * (Real.exp r * Real.exp (r * ξ)) =
        I_max * Real.exp r * Real.exp (r * ξ)) ▸
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma exists_cumulI_and_I_exp_decay_atBot {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hR : 1 < P.basicReprodNum) (hc : 0 < c) (htw : IsTravelingWave P θ c S I) :
    ∃ σ_E > 0, ∃ C_E > 0, ∃ C_I > 0,
      (∀ ξ ≤ (0 : ℝ), cumulI I ξ ≤ C_E * Real.exp (σ_E * ξ)) ∧
      (∀ ξ : ℝ, I ξ ≤ C_I * Real.exp (σ_E * ξ)) := by
  obtain ⟨ξStar, _, hint_I, hint_E, _, hineq₃⟩ := travelingWave_cumulI_estimates htw hR
  let E := cumulI I
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cumulI htw.1.continuous_I hint_I x).continuousAt
  have hE_pos := cumulI_pos htw.1.continuous_I (htw.I_pos hR) hint_I
  have hE_mono := strictMono_cumulI htw.1.continuous_I (htw.I_pos hR) hint_I
  have hϑ : 0 < (P.β * P.s0 - P.μ₂) / 2 := half_pos (P.β_mul_s0_sub_μ₂_pos hR)
  let η : ℝ := 2 * c / ((P.β * P.s0 - P.μ₂) / 2); have hη : 0 < η := div_pos (by linarith) hϑ
  have hhalf : ∀ ξ ≤ ξStar, E (ξ - η) ≤ (1 / 2) * E ξ := fun ξ hξ ↦ by
    have h1 : ((P.β * P.s0 - P.μ₂) / 2) * cumulI E ξ ≤ c * E ξ := by
      have hshift := waveShiftOp_cumulI_nonneg_of_strictMono hE_cont hE_mono hint_E θ ξ
      nlinarith [hineq₃ ξ hξ, P.hd₂]
    have hsub_eq := cumulI_sub_eq_intervalIntegral hE_cont hint_E (by linarith : ξ - η ≤ ξ)
    have hlow : η * E (ξ - η) ≤ ∫ y in (ξ - η)..ξ, E y := by
      rw [show η * E (ξ - η) = ∫ _ in (ξ - η)..ξ, E (ξ - η) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hE_cont.intervalIntegrable _ _) fun y hy ↦ hE_mono.monotone hy.1
    have hEE_nonneg : 0 ≤ cumulI E (ξ - η) :=
      setIntegral_nonneg measurableSet_Iic fun y _ ↦ (hE_pos y).le
    have hϑη : ((P.β * P.s0 - P.μ₂) / 2) * η = 2 * c := by
      dsimp only [η]; rw [mul_div_cancel₀ _ hϑ.ne']
    have hmul_low := mul_le_mul_of_nonneg_left (by linarith : η * E (ξ - η) ≤ cumulI E ξ) hϑ.le
    have hprod : c * (2 * E (ξ - η)) ≤ c * E ξ := by
      linear_combination hmul_low + h1 - E (ξ - η) * hϑη
    linarith [le_of_mul_le_mul_left hprod hc]
  let σ_E : ℝ := Real.log 2 / η; have hσ_E : 0 < σ_E := div_pos (Real.log_pos (by norm_num)) hη
  have hexp_σ : Real.exp (σ_E * η) = 2 := by
    dsimp only [σ_E]; rw [div_mul_cancel₀ _ hη.ne', Real.exp_log (by norm_num)]
  have hstep_F : ∀ x ≤ ξStar,
      E (x - η) * Real.exp (-σ_E * (x - η)) ≤ E x * Real.exp (-σ_E * x) := fun x hx ↦ by
    rw [show Real.exp (-σ_E * (x - η)) = Real.exp (-σ_E * x) * Real.exp (σ_E * η) by
      rw [← Real.exp_add]; ring_nf, hexp_σ]
    nlinarith [hhalf x hx, Real.exp_pos (-σ_E * x)]
  have hiter_F : ∀ (n : ℕ) (x : ℝ), x ≤ ξStar →
      E (x - (n : ℝ) * η) * Real.exp (-σ_E * (x - (n : ℝ) * η)) ≤ E x * Real.exp (-σ_E * x) := by
    intro n; induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      rw [show x - ((n + 1 : ℕ) : ℝ) * η = (x - (n : ℝ) * η) - η by push_cast; ring]
      exact (hstep_F (x - (n : ℝ) * η)
        (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hη.le])).trans (ih x hx)
  let C_E₁ : ℝ := E ξStar * Real.exp (-σ_E * (ξStar - η))
  have hC_E₁ : 0 < C_E₁ := mul_pos (hE_pos ξStar) (Real.exp_pos _)
  have hE_left : ∀ ξ ≤ ξStar, E ξ ≤ C_E₁ * Real.exp (σ_E * ξ) := fun ξ hξ ↦ by
    let n : ℕ := Nat.floor ((ξStar - ξ) / η); let x : ℝ := ξ + (n : ℝ) * η
    have hx_le : x ≤ ξStar := by
      have hm := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hξ) hη.le))
      dsimp only [n, x] at *; linarith
    have hx_gt : ξStar - η < x := by
      have hm := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one ((ξStar - ξ) / η))
      dsimp only [n, x] at *; linarith
    have hF1 : E ξ * Real.exp (-σ_E * ξ) ≤ E x * Real.exp (-σ_E * x) := by
      have hξ_eq : ξ = x - (n : ℝ) * η := by dsimp only [x]; ring
      rw [hξ_eq]; exact hiter_F n x hx_le
    have hF2 : E x * Real.exp (-σ_E * x) ≤ C_E₁ :=
      mul_le_mul (hE_mono.monotone hx_le) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (hE_pos ξStar).le
    have hcancel : (E ξ * Real.exp (-σ_E * ξ)) * Real.exp (σ_E * ξ) = E ξ := by
      rw [mul_assoc, ← Real.exp_add]; simp
    exact hcancel ▸ mul_le_mul_of_nonneg_right (hF1.trans hF2) (Real.exp_pos (σ_E * ξ)).le
  let C_E : ℝ := max C_E₁ (E 0 * Real.exp (-σ_E * ξStar))
  have hC_E : 0 < C_E := lt_of_lt_of_le hC_E₁ (le_max_left _ _)
  have hE_all : ∀ ξ ≤ (0 : ℝ), cumulI I ξ ≤ C_E * Real.exp (σ_E * ξ) := fun ξ hξ0 ↦ by
    rcases le_total ξ ξStar with hξ | hξ
    · exact (hE_left ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hexp : 1 ≤ Real.exp (-σ_E * ξStar) * Real.exp (σ_E * ξ) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have h2 : E 0 ≤ E 0 * Real.exp (-σ_E * ξStar) * Real.exp (σ_E * ξ) :=
        (le_mul_of_one_le_right (hE_pos 0).le hexp).trans_eq (by ring)
      exact (hE_mono.monotone hξ0).trans
        (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  obtain ⟨C_I, hC_I, hI_all⟩ :=
    travelingWave_I_le_of_cumulI_exp_decay htw hR hc hint_I hσ_E hC_E hE_all
  exact ⟨σ_E, hσ_E, C_E, hC_E, C_I, hC_I, hE_all, hI_all⟩

private lemma exp_decay_s0_sub_S_of_I_decay {P : SIRWaveParams} {θ c r C_I : ℝ}
    {S I : ℝ → ℝ} (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) (hr : 0 < r)
    (hchar_S : 0 < c * r - P.d₁ * dispersionKernel θ r + P.μ₁)
    (hI_dec : ∀ ξ : ℝ, I ξ ≤ C_I * Real.exp (r * ξ)) :
    ∃ C_S > 0, ∀ ξ : ℝ, P.s0 - S ξ ≤ C_S * Real.exp (r * ξ) := by
  let κ := c * r - P.d₁ * dispersionKernel θ r + P.μ₁
  let M_U : ℝ := max (P.s0 + 1) ((P.β * P.s0 * max C_I 1 + 1) / κ)
  have hM_U : 0 < M_U := lt_of_lt_of_le (by linarith [P.s0_pos]) (le_max_left _ _)
  let D : ℝ → ℝ := fun x ↦ M_U * Real.exp (r * x) - (P.s0 - S x)
  have hD_cont : Continuous D :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.sub htw.1.continuous_S)
  have hD_pos_nonneg : ∀ x : ℝ, 0 ≤ x → 0 < D x := fun x hx ↦ by
    have hexp := Real.one_le_exp (mul_nonneg hr.le hx)
    have hM1 : P.s0 + 1 ≤ M_U := le_max_left _ _; have hS := htw.2.1 x; dsimp only [D]; nlinarith
  have hD_bot : Tendsto D atBot (𝓝 0) := by
    simpa [D] using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr)).const_mul
      M_U).sub ((tendsto_const_nhds (x := P.s0)).sub htw.tendsto_S_atBot)
  have hD_ode : ∀ x : ℝ, P.d₁ * waveShiftOp θ D x - P.μ₁ * D x < c * deriv D x := fun x ↦ by
    have hdD : deriv D x = M_U * (r * Real.exp (r * x)) + deriv S x := by
      have h := (by convert ((hasDerivAt_id' x).const_mul r).exp.const_mul M_U using 1; ring :
        HasDerivAt (fun y : ℝ ↦ M_U * Real.exp (r * y)) (M_U * (r * Real.exp (r * x))) x).sub
        (by convert (hasDerivAt_const x P.s0).sub (htw.1.1 x).hasDerivAt using 1; ring :
        HasDerivAt (fun y : ℝ ↦ P.s0 - S y) (-deriv S x) x)
      change HasDerivAt D (M_U * (r * Real.exp (r * x)) - -deriv S x) x at h; rw [h.deriv]; ring
    have hwD : waveShiftOp θ D x =
        M_U * dispersionKernel θ r * Real.exp (r * x) + waveShiftOp θ S x := by
      dsimp only [D]; rw [waveShiftOp_sub, waveShiftOp_const_mul, waveShiftOp_exp_mul,
        waveShiftOp_sub, waveShiftOp_const, zero_sub]; ring
    have hinc : sirIncidence P (S x) (I x) <
        (P.β * P.s0 * max C_I 1 + 1) * Real.exp (r * x) := by
      have hβSI := mul_le_mul (mul_le_mul_of_nonneg_left (htw.S_lt_s0 hR x).le P.hβ.le)
        ((hI_dec x).trans
          (mul_le_mul_of_nonneg_right (le_max_left C_I (1 : ℝ)) (Real.exp_pos _).le))
        (htw.2.2.1 x) (mul_nonneg P.hβ.le P.s0_pos.le)
      linarith [sirIncidence_le_mul P (htw.2.1 x) (htw.2.2.1 x), Real.exp_pos (r * x)]
    have hM2 : P.β * P.s0 * max C_I 1 + 1 ≤ κ * M_U := mul_comm M_U κ ▸
      (div_le_iff₀ hchar_S).mp (le_max_right (P.s0 + 1) ((P.β * P.s0 * max C_I 1 + 1) / κ))
    have hode := htw.1.2.2.1 x; have hΛ := P.μ₁_mul_s0.symm
    rw [hdD, hwD]; dsimp only [D, κ] at *
    nlinarith [mul_le_mul_of_nonneg_right hM2 (Real.exp_pos (r * x)).le, Real.exp_pos (r * x)]
  refine ⟨M_U, hM_U, fun ξ ↦ ?_⟩
  suffices hnonneg : 0 ≤ D ξ by dsimp only [D] at hnonneg; linarith
  by_contra hneg; push Not at hneg
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hD_bot.eventually (lt_mem_nhds hneg))
  let a := min ξ A; let b := max ξ 0
  obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    (Set.nonempty_Icc.mpr ((min_le_left _ _).trans (le_max_left _ _))) hD_cont.continuousOn
  have hx₀_le : D x₀ ≤ D ξ := hx₀_min ⟨min_le_left _ _, le_max_left _ _⟩
  have hglob : ∀ y : ℝ, D x₀ ≤ D y := fun y ↦ by
    rcases le_total y a with hya | hay
    · exact hx₀_le.trans (hA y (hya.trans (min_le_right _ _))).le
    · rcases le_total 0 y with hy0 | hy0
      · exact hx₀_le.trans (hneg.le.trans (hD_pos_nonneg y hy0).le)
      · exact hx₀_min ⟨hay, hy0.trans (le_max_right _ _)⟩
  have hlt := hD_ode x₀
  rw [IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hglob), mul_zero] at hlt
  linarith [mul_nonneg P.hd₁.le (waveShiftOp_nonneg_of_forall_ge (θ := θ) hglob),
    mul_pos_of_neg_of_neg (neg_neg_of_pos P.hμ₁) (hx₀_le.trans_lt hneg)]

private lemma exists_charS_pos_lt (P : SIRWaveParams) (θ c b : ℝ) (hb : 0 < b) :
    ∃ r > 0, r < b ∧ 0 < c * r - P.d₁ * dispersionKernel θ r + P.μ₁ := by
  let gS : ℝ → ℝ := fun r ↦ c * r - P.d₁ * dispersionKernel θ r + P.μ₁
  have hgS_cont : Continuous gS :=
    ((continuous_const.mul continuous_id).sub
      ((continuous_dispersionKernel θ).const_mul P.d₁)).add continuous_const
  have hgS_0 : gS 0 = P.μ₁ := by
    simp only [gS, dispersionKernel_apply, zero_mul, neg_zero, Real.exp_zero]; ring
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hgS_cont.continuousAt.eventually (by rw [hgS_0]; exact lt_mem_nhds P.hμ₁))
  refine ⟨min (b / 2) (δ / 2), lt_min (half_pos hb) (half_pos hδ),
    (min_le_left _ _).trans_lt (half_lt_self hb), hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hb) (half_pos hδ))]
  exact (min_le_right _ _).trans_lt (half_lt_self hδ)

/-- Exponential decay of both `I(ξ)` and `S₀ - S(ξ)` as `ξ → -∞` for any supercritical traveling
wave (`1 < ℜ₀`, `0 < c`). -/
theorem exists_exp_decay_atBot {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (hR : 1 < P.basicReprodNum) (hc : 0 < c) (htw : IsTravelingWave P θ c S I) :
    ∃ σ₀ > 0, ∃ C_I > 0, ∃ C_S > 0,
      ∀ ξ : ℝ, I ξ ≤ C_I * Real.exp (σ₀ * ξ) ∧ P.s0 - S ξ ≤ C_S * Real.exp (σ₀ * ξ) := by
  obtain ⟨σ_E, hσ_E, _, _, C_I₁, hC_I₁, hI_dec₁⟩ := exists_cumulI_and_I_exp_decay_atBot hR hc htw
  obtain ⟨σ₀, hσ₀, hσ₀_lt, hchar_S⟩ := exists_charS_pos_lt P θ c σ_E hσ_E
  obtain ⟨I_max, hI_max, hI_bound⟩ := htw.exists_I_bound hR
  let C_I : ℝ := max C_I₁ I_max
  have hI_dec : ∀ ξ : ℝ, I ξ ≤ C_I * Real.exp (σ₀ * ξ) := fun ξ ↦ by
    rcases le_total ξ 0 with hξ | hξ
    · exact (hI_dec₁.2 ξ).trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hσ₀_lt.le hξ)) hC_I₁.le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · exact (hI_bound ξ).trans ((le_mul_of_one_le_right hI_max.le
        (Real.one_le_exp (mul_nonneg hσ₀.le hξ))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  obtain ⟨C_S, hC_S, hS_dec⟩ := exp_decay_s0_sub_S_of_I_decay htw hR hσ₀ hchar_S hI_dec
  exact ⟨σ₀, hσ₀, C_I, lt_of_lt_of_le hC_I₁ (le_max_left _ _), C_S, hC_S,
    fun ξ ↦ ⟨hI_dec ξ, hS_dec ξ⟩⟩

private lemma integrable_exp_neg_mul_shift {I : ℝ → ℝ} {lam : ℝ}
    (hInt : Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I ξ)) (s : ℝ) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I (ξ + s)) ∧
      (∫ ξ : ℝ, Real.exp (-lam * ξ) * I (ξ + s)) =
        Real.exp (lam * s) * ∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ := by
  have heq : (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I (ξ + s)) =
      fun ξ : ℝ ↦ Real.exp (lam * s) * (Real.exp (-lam * (ξ + s)) * I (ξ + s)) := by
    ext ξ; rw [show Real.exp (-lam * ξ) = Real.exp (lam * s) * Real.exp (-lam * (ξ + s)) by
      rw [← Real.exp_add]; ring_nf, mul_assoc]
  rw [heq]; refine ⟨(hInt.comp_add_right s).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-lam * x) * I x) s]

private noncomputable def excessIncidence (P : SIRWaveParams) (S I : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  P.β * P.s0 * I ξ - sirIncidence P (S ξ) (I ξ)

private lemma continuous_excessIncidence {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) : Continuous (excessIncidence P S I) :=
  (htw.1.continuous_I.const_mul (P.β * P.s0)).sub
    (continuous_sirIncidence P htw.1.continuous_S htw.1.continuous_I
      fun y ↦ (P.one_add_α_mul_pos (htw.2.2.1 y)).ne')

private lemma excessIncidence_nonneg {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum) (ξ : ℝ) :
    0 ≤ excessIncidence P S I ξ := by
  dsimp only [excessIncidence]; rw [sub_sirIncidence_eq P (S ξ) (I ξ) (htw.2.2.1 ξ)]
  have h1 := sub_nonneg.mpr (htw.S_lt_s0 hR ξ).le; have h2 := htw.2.2.1 ξ
  have h3 := P.one_add_α_mul_pos h2; have hβ := P.hβ; have hα := P.hα; have hs0 := P.s0_pos
  positivity

private lemma excessIncidence_le {P : SIRWaveParams} {θ c : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (ξ : ℝ) :
    excessIncidence P S I ξ ≤ P.β * P.s0 * I ξ := by
  dsimp only [excessIncidence]; linarith [sirIncidence_nonneg P (htw.2.1 ξ) (htw.2.2.1 ξ)]

private lemma integrable_exp_neg_mul_excessIncidence {P : SIRWaveParams} {θ c lam : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum)
    (hInt : Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I ξ)) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * excessIncidence P S I ξ) := by
  refine (hInt.const_mul (P.β * P.s0)).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_excessIncidence htw)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (excessIncidence_nonneg htw hR ξ))]
  linarith [mul_le_mul_of_nonneg_left (excessIncidence_le htw ξ) (Real.exp_pos (-lam * ξ)).le]

private lemma integral_exp_neg_mul_I_pos {P : SIRWaveParams} {θ c lam : ℝ} {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) (hR : 1 < P.basicReprodNum)
    (hInt : Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I ξ)) :
    0 < ∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ := by
  rw [integral_pos_iff_support_of_nonneg
    (fun ξ ↦ mul_nonneg (Real.exp_pos _).le (htw.2.2.1 ξ)) hInt,
    show Function.support (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I ξ) = Set.univ from
      Set.eq_univ_of_forall fun ξ ↦ mul_ne_zero (Real.exp_pos _).ne' (htw.I_pos hR ξ).ne']
  simp

/-- **Two-sided Laplace identity**: whenever `lam > 0` and
`ξ ↦ e^{-lam ξ} I(ξ)` is integrable on `ℝ`, the characteristic function `Δ_c(lam)` satisfies
`Δ_c(lam) ∫_{-∞}^∞ e^{-lam ξ} I(ξ) dξ =`
`∫_{-∞}^∞ e^{-lam ξ} (β S₀ I(ξ) - sirIncidence P (S(ξ)) (I(ξ))) dξ`. -/
theorem charFunc_mul_laplace_eq {P : SIRWaveParams} {θ c lam : ℝ} {S I : ℝ → ℝ}
    (hR : 1 < P.basicReprodNum) (hc : 0 < c) (htw : IsTravelingWave P θ c S I)
    (hlam : 0 < lam) (hInt : Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I ξ)) :
    charFunc P θ c lam * (∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ) =
      ∫ ξ : ℝ, Real.exp (-lam * ξ) * (P.β * P.s0 * I ξ - sirIncidence P (S ξ) (I ξ)) := by
  obtain ⟨hs₁_int, hs₁_eq⟩ := integrable_exp_neg_mul_shift hInt (Real.sin θ)
  obtain ⟨hs₂_int, hs₂_eq⟩ := integrable_exp_neg_mul_shift hInt (-Real.sin θ)
  obtain ⟨hc₁_int, hc₁_eq⟩ := integrable_exp_neg_mul_shift hInt (Real.cos θ)
  obtain ⟨hc₂_int, hc₂_eq⟩ := integrable_exp_neg_mul_shift hInt (-Real.cos θ)
  have hshift_decomp : (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * waveShiftOp θ I ξ) = fun ξ ↦
      Real.exp (-lam * ξ) * I (ξ + Real.sin θ) + Real.exp (-lam * ξ) * I (ξ - Real.sin θ) +
      Real.exp (-lam * ξ) * I (ξ + Real.cos θ) + Real.exp (-lam * ξ) * I (ξ - Real.cos θ) -
      4 * (Real.exp (-lam * ξ) * I ξ) := by
    ext ξ; simp only [waveShiftOp_apply]; ring
  have hshift_int : Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * waveShiftOp θ I ξ) := by
    rw [hshift_decomp]; simp only [sub_eq_add_neg] at hs₂_int hc₂_int ⊢
    exact (((hs₁_int.add hs₂_int).add hc₁_int).add hc₂_int).sub (hInt.const_mul 4)
  have hshift_eq : (∫ ξ : ℝ, Real.exp (-lam * ξ) * waveShiftOp θ I ξ) =
      dispersionKernel θ lam * ∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ := by
    rw [hshift_decomp]
    have hsub := integral_sub (((hs₁_int.add hs₂_int).add hc₁_int).add hc₂_int) (hInt.const_mul 4)
    have hadd₁ := integral_add ((hs₁_int.add hs₂_int).add hc₁_int) hc₂_int
    have hadd₂ := integral_add (hs₁_int.add hs₂_int) hc₁_int
    have hadd₃ := integral_add hs₁_int hs₂_int
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd₁ hadd₂ hadd₃
    simp only [sub_eq_add_neg] at hs₂_int hc₂_int hs₂_eq hc₂_eq ⊢ hsub
    rw [hsub, hadd₁, hadd₂, hadd₃, integral_const_mul,
      hs₁_eq, hs₂_eq, hc₁_eq, hc₂_eq, dispersionKernel_apply]
    simp only [mul_neg, neg_mul]; ring
  let R := excessIncidence P S I
  have hR_int : Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * R ξ) :=
    integrable_exp_neg_mul_excessIncidence htw hR hInt
  have hcderiv_eq : (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * (c * deriv I ξ)) = fun ξ ↦
      P.d₂ * (Real.exp (-lam * ξ) * waveShiftOp θ I ξ) +
        (P.β * P.s0 - P.μ₂) * (Real.exp (-lam * ξ) * I ξ) - Real.exp (-lam * ξ) * R ξ := by
    ext ξ; dsimp only [R, excessIncidence]; linear_combination Real.exp (-lam * ξ) * htw.1.2.2.2 ξ
  have hcderiv_int : Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * (c * deriv I ξ)) := by
    rw [hcderiv_eq]
    exact ((hshift_int.const_mul P.d₂).add (hInt.const_mul (P.β * P.s0 - P.μ₂))).sub hR_int
  let F : ℝ → ℝ := fun ξ ↦ Real.exp (-lam * ξ) * (c * I ξ)
  let F' : ℝ → ℝ := fun ξ ↦
    (-c * lam) * (Real.exp (-lam * ξ) * I ξ) + Real.exp (-lam * ξ) * (c * deriv I ξ)
  have hF_deriv : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ := fun ξ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-lam * x)) (-lam * Real.exp (-lam * ξ)) ξ := by
      convert ((hasDerivAt_id' ξ).const_mul (-lam)).exp using 1; ring
    convert h1.mul ((htw.1.2.1 ξ).hasDerivAt.const_mul c) using 1; dsimp only [F']; ring
  have hF'_int : Integrable F' := (hInt.const_mul (-c * lam)).add hcderiv_int
  have hF'_cont : Continuous F' := by
    have heq : F' = fun ξ ↦ (-c * lam) * (Real.exp (-lam * ξ) * I ξ) +
        (P.d₂ * (Real.exp (-lam * ξ) * waveShiftOp θ I ξ) +
          (P.β * P.s0 - P.μ₂) * (Real.exp (-lam * ξ) * I ξ) - Real.exp (-lam * ξ) * R ξ) := by
      ext ξ; dsimp only [F']; rw [congr_fun hcderiv_eq ξ]
    rw [heq]
    have hexp_c : Continuous (fun ξ : ℝ ↦ Real.exp (-lam * ξ)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((hexp_c.mul htw.1.continuous_I).const_mul (-c * lam)).add
      ((((hexp_c.mul (continuous_waveShiftOp θ htw.1.continuous_I)).const_mul P.d₂).add
        ((hexp_c.mul htw.1.continuous_I).const_mul (P.β * P.s0 - P.μ₂))).sub
        (hexp_c.mul (continuous_excessIncidence htw)))
  obtain ⟨I_max, _, hI_bound⟩ := htw.exists_I_bound hR
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun ξ : ℝ ↦ c * I_max * Real.exp (-lam * ξ)) ?_
      (fun ξ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg hc.le (htw.2.2.1 ξ)))
      (fun ξ ↦ by
        dsimp only [F]; have h1 := mul_le_mul_of_nonneg_left (hI_bound ξ) hc.le
        nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * ξ)).le])
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).const_mul (c * I_max)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have ht_int := intervalIntegral_tendsto_integral_Iic (μ := volume) (a := fun x : ℝ ↦ x)
      (b := 0) hF'_int.integrableOn tendsto_id
    let L := F 0 - ∫ y in Set.Iic (0 : ℝ), F' y
    have ht_L : Tendsto F atBot (𝓝 L) :=
      (tendsto_const_nhds.sub ht_int).congr fun A ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ hF_deriv y) (hF'_cont.intervalIntegrable A 0)
        linarith
    have hL0 : L = 0 := by
      by_contra hne
      have hL_pos : 0 < L := lt_of_le_of_ne (ge_of_tendsto ht_L (Filter.Eventually.of_forall fun ξ ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg hc.le (htw.2.2.1 ξ)))) (Ne.symm hne)
      obtain ⟨A₀, hA₀⟩ :=
        eventually_atBot.mp (ht_L.eventually (lt_mem_nhds (half_lt_self hL_pos)))
      have hlow : IntegrableOn (fun _ : ℝ ↦ L / (2 * c)) (Set.Iic A₀) := by
        refine hInt.integrableOn.mono' aestronglyMeasurable_const
          ((ae_restrict_mem measurableSet_Iic).mono fun ξ hξ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (div_pos hL_pos (by linarith)), div_le_iff₀ (by linarith)]
        have hFξ : L / 2 ≤ F ξ := (hA₀ ξ hξ).le; dsimp only [F] at hFξ; nlinarith
      rcases (integrableOn_const_iff (C := L / (2 * c))).mp hlow with hzero | hfin
      · simp only [eNorm_eq_zero] at hzero; exact (div_pos hL_pos (by linarith)).ne' hzero
      · exact absurd hfin (by simp)
    rwa [hL0] at ht_L
  have hF'_zero : (∫ ξ : ℝ, F' ξ) = 0 := by
    have ht_all := intervalIntegral_tendsto_integral (μ := volume)
      (a := fun x : ℝ ↦ x) (b := fun x : ℝ ↦ -x) hF'_int tendsto_id tendsto_neg_atBot_atTop
    rw [show (fun x : ℝ ↦ ∫ y in x..(-x), F' y) = fun x : ℝ ↦ F (-x) - F x from funext fun x ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ hF_deriv y) (hF'_cont.intervalIntegrable x (-x))] at ht_all
    exact tendsto_nhds_unique ht_all
      (by simpa using (hF_top.comp tendsto_neg_atBot_atTop).sub hF_bot)
  have hcderiv_val : (∫ ξ : ℝ, Real.exp (-lam * ξ) * (c * deriv I ξ)) =
      c * lam * ∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ := by
    have hsplit : (∫ ξ : ℝ, F' ξ) = (-c * lam) * (∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ) +
        ∫ ξ : ℝ, Real.exp (-lam * ξ) * (c * deriv I ξ) := by
      dsimp only [F']; rw [integral_add (hInt.const_mul (-c * lam)) hcderiv_int, integral_const_mul]
    linarith
  have hode_int : (∫ ξ : ℝ, Real.exp (-lam * ξ) * (c * deriv I ξ)) =
      P.d₂ * (∫ ξ : ℝ, Real.exp (-lam * ξ) * waveShiftOp θ I ξ) +
        (P.β * P.s0 - P.μ₂) * (∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ) -
        ∫ ξ : ℝ, Real.exp (-lam * ξ) * R ξ := by
    have hsub := integral_sub
      ((hshift_int.const_mul P.d₂).add (hInt.const_mul (P.β * P.s0 - P.μ₂))) hR_int
    have hadd := integral_add (hshift_int.const_mul P.d₂) (hInt.const_mul (P.β * P.s0 - P.μ₂))
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [hcderiv_eq, hsub, hadd, integral_const_mul, integral_const_mul]
  rw [hshift_eq, hcderiv_val] at hode_int; dsimp only [R, excessIncidence] at hode_int
  rw [charFunc_apply]; linear_combination -hode_int

/-! ### 4. Nonexistence of subcritical traveling waves (Theorem 4.1) -/

private lemma integrableOn_exp_mul_Iic {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ξ : ℝ ↦ Real.exp (a * ξ)) (Set.Iic 0) := by
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (a * y)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (1 / a) 0
    (fun _ ↦ hcont.integrableOn_Ioc) tendsto_id ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with A _
  have hnorm : (∫ y in A..(0 : ℝ), ‖Real.exp (a * y)‖) = ∫ y in A..(0 : ℝ), Real.exp (a * y) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ Real.exp (a * y) / a) (f' := fun y : ℝ ↦ Real.exp (a * y))
    (fun y _ ↦ by convert ((hasDerivAt_id' y).const_mul a).exp.div_const a using 1; field_simp)
    (hcont.intervalIntegrable A 0)
  simp only [id_eq]; rw [hnorm, hftc, mul_zero, Real.exp_zero]
  linarith [div_nonneg (Real.exp_pos (a * A)).le ha.le]

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ξ : ℝ ↦ Real.exp (-a * ξ)) (Set.Ioi 0) := by
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-a * y)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / a) 0
    (fun _ ↦ hcont.integrableOn_Ioc) tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B _
  have hnorm : (∫ y in (0 : ℝ)..B, ‖Real.exp (-a * y)‖) = ∫ y in (0 : ℝ)..B, Real.exp (-a * y) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ -(Real.exp (-a * y) / a)) (f' := fun y : ℝ ↦ Real.exp (-a * y))
    (fun y _ ↦ by
      convert (((hasDerivAt_id' y).const_mul (-a)).exp.div_const a).neg using 1; field_simp)
    (hcont.intervalIntegrable 0 B)
  simp only [id_eq]; rw [hnorm, hftc, mul_zero, Real.exp_zero]
  linarith [div_nonneg (Real.exp_pos (-a * B)).le ha.le]

private lemma integrableOn_neg_pow_mul_exp_Iic (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ξ : ℝ ↦ (-ξ) ^ k * Real.exp (a * ξ)) (Set.Iic 0) := by
  let b : ℝ := a / 2; have hb : 0 < b := half_pos ha; let C : ℝ := (k.factorial : ℝ) / b ^ k
  have hcont : Continuous (fun ξ : ℝ ↦ (-ξ) ^ k * Real.exp (a * ξ)) :=
    (continuous_id.neg.pow k).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ((integrableOn_exp_mul_Iic hb).const_mul C).mono' hcont.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Iic).mono fun ξ hξ ↦ ?_)
  have hu : 0 ≤ b * (-ξ) := mul_nonneg hb.le (neg_nonneg.mpr hξ)
  have hterm : (b * (-ξ)) ^ k / (k.factorial : ℝ) ≤ Real.exp (b * (-ξ)) :=
    (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (Real.sum_le_exp_of_nonneg hu (k + 1))
  have hpow : (-ξ) ^ k ≤ C * Real.exp (-b * ξ) := by
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hterm
    dsimp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb k)]
    have hexp : Real.exp (b * (-ξ)) = Real.exp (-b * ξ) := by congr 1; ring
    rw [← hexp]; nlinarith [Real.exp_pos (b * (-ξ))]
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (pow_nonneg (neg_nonneg.mpr hξ) k) (Real.exp_pos _).le)]
  have hexp_split : Real.exp (-b * ξ) * Real.exp (a * ξ) = Real.exp (b * ξ) := by
    rw [← Real.exp_add]; congr 1; dsimp only [b]; ring
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, hexp_split])

private lemma integrableOn_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ξ : ℝ ↦ ξ * Real.exp (-a * ξ)) (Set.Ioi 0) := by
  let b : ℝ := a / 2; have hb : 0 < b := half_pos ha
  have hcont : Continuous (fun ξ : ℝ ↦ ξ * Real.exp (-a * ξ)) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ((integrableOn_exp_neg_mul_Ioi hb).const_mul (1 / b)).mono' hcont.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ ↦ ?_)
  have hlin : ξ ≤ (1 / b) * Real.exp (b * ξ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hb]; nlinarith [Real.add_one_le_exp (b * ξ)]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hξ.le (Real.exp_pos _).le)]
  have hexp_split : Real.exp (b * ξ) * Real.exp (-a * ξ) = Real.exp (-b * ξ) := by
    rw [← Real.exp_add]; congr 1; dsimp only [b]; ring
  exact (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, hexp_split])

private noncomputable def charFuncComplex (P : SIRWaveParams) (θ c : ℝ) (z : ℂ) : ℂ :=
  P.d₂ * (Complex.exp (z * Real.sin θ) + Complex.exp (-z * Real.sin θ) +
    Complex.exp (z * Real.cos θ) + Complex.exp (-z * Real.cos θ) - 4) -
    c * z + P.β * P.s0 - P.μ₂

private lemma charFuncComplex_ofReal (P : SIRWaveParams) (θ c x : ℝ) :
    charFuncComplex P θ c (x : ℂ) = (charFunc P θ c x : ℂ) := by
  simp only [charFuncComplex, charFunc_apply, dispersionKernel_apply]; push_cast; ring

private lemma differentiable_charFuncComplex (P : SIRWaveParams) (θ c : ℝ) :
    Differentiable ℂ (charFuncComplex P θ c) := by
  unfold charFuncComplex
  exact (((((Complex.differentiable_exp.comp (differentiable_id.mul_const _)).add
    (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _))).add
    (Complex.differentiable_exp.comp (differentiable_id.mul_const _))).add
    (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _))).sub
    (differentiable_const _)).const_mul _ |>.sub (differentiable_id.const_mul _)
    |>.add (differentiable_const _) |>.sub (differentiable_const _)

private lemma abs_re_sub_lt_of_mem_ball {z z₀ : ℂ} {r : ℝ} (hz : z ∈ Metric.ball z₀ r) :
    |z.re - z₀.re| < r := by
  simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z - z₀)).trans_lt
    (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz)

private lemma hasDerivAt_laplace_Iic_pow {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {r_I C_I : ℝ} (hC_I : 0 < C_I) (hφ_dec : ∀ ξ ≤ (0 : ℝ), |φ ξ| ≤ C_I * Real.exp (r_I * ξ))
    (n : ℕ) {z₀ : ℂ} (hz₀ : z₀.re < r_I) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ ξ in Set.Iic (0 : ℝ), ((-ξ : ℝ) : ℂ) ^ n * Complex.exp (-z * ξ) * (φ ξ : ℂ))
      (∫ ξ in Set.Iic (0 : ℝ), ((-ξ : ℝ) : ℂ) ^ (n + 1) * Complex.exp (-z₀ * ξ) * (φ ξ : ℂ))
      z₀ := by
  let r : ℝ := (r_I - z₀.re) / 2; have hr : 0 < r := half_pos (sub_pos.mpr hz₀)
  let μ := volume.restrict (Set.Iic (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun z ξ ↦ ((-ξ : ℝ) : ℂ) ^ n * Complex.exp (-z * ξ) * (φ ξ : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z ξ ↦ ((-ξ : ℝ) : ℂ) ^ (n + 1) * Complex.exp (-z * ξ) * (φ ξ : ℂ)
  let bound : ℝ → ℝ := fun ξ ↦ C_I * (-ξ) ^ (n + 1) * Real.exp (r * ξ)
  have hmeas_k : ∀ (k : ℕ) (z : ℂ), AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((-ξ : ℝ) : ℂ) ^ k * Complex.exp (-z * ξ) * (φ ξ : ℂ)) μ := fun k z ↦
    ((((Complex.continuous_ofReal.comp continuous_id.neg).pow k).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp hφ_cont)).aestronglyMeasurable
  have hpt : ∀ {x ξ : ℝ}, ξ ≤ 0 → x < r_I - r →
      Real.exp (-x * ξ) * |φ ξ| ≤ C_I * Real.exp (r * ξ) := fun {x ξ} hξ hx ↦ by
    have hexp2 : Real.exp (-x * ξ) * Real.exp (r_I * ξ) ≤ Real.exp (r * ξ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left (hφ_dec ξ hξ) (Real.exp_pos (-x * ξ)).le,
      Real.exp_pos (-x * ξ)]
  have hb_int : Integrable bound μ := ((integrableOn_neg_pow_mul_exp_Iic (n + 1) hr).const_mul
    C_I).congr (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [bound]; ring)
  have hbound_ball : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖F' z ξ‖ ≤ bound ξ := by
    refine (ae_restrict_mem measurableSet_Iic).mono fun ξ hξ z hz ↦ ?_
    have hz_re : z.re < r_I - r := by
      have hd := abs_re_sub_lt_of_mem_ball hz; dsimp only [r] at hd ⊢; linarith [(abs_lt.mp hd).2]
    have hnorm : ‖F' z ξ‖ = (-ξ) ^ (n + 1) * Real.exp (-z.re * ξ) * |φ ξ| := by
      dsimp only [F']; rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp,
        Complex.norm_real, Real.norm_of_nonneg (neg_nonneg.mpr hξ), Real.norm_eq_abs]; simp
    rw [hnorm]; dsimp only [bound]
    linarith [mul_le_mul_of_nonneg_left (hpt hξ hz_re) (pow_nonneg (neg_nonneg.mpr hξ) (n + 1))]
  have hF0_int : Integrable (F z₀) μ := by
    refine (((integrableOn_neg_pow_mul_exp_Iic n hr).const_mul C_I).congr
      (g := fun ξ ↦ C_I * (-ξ) ^ n * Real.exp (r * ξ))
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; ring)).mono' (hmeas_k n z₀)
      ((ae_restrict_mem measurableSet_Iic).mono fun ξ hξ ↦ ?_)
    have hnorm : ‖F z₀ ξ‖ = (-ξ) ^ n * Real.exp (-z₀.re * ξ) * |φ ξ| := by
      dsimp only [F]; rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp,
        Complex.norm_real, Real.norm_of_nonneg (neg_nonneg.mpr hξ), Real.norm_eq_abs]; simp
    rw [hnorm]; linarith [mul_le_mul_of_nonneg_left
      (hpt hξ (by dsimp only [r]; linarith : z₀.re < r_I - r)) (pow_nonneg (neg_nonneg.mpr hξ) n)]
  have hdiff : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · ξ) (F' z ξ) z :=
    Filter.Eventually.of_forall fun ξ z _ ↦ by
      dsimp only [F, F']
      have hlin : HasDerivAt (fun w : ℂ ↦ -w * (ξ : ℂ)) (-(ξ : ℂ)) z := by
        simpa using ((hasDerivAt_id' z).neg.mul_const (ξ : ℂ))
      convert (hlin.cexp.const_mul (((-ξ : ℝ) : ℂ) ^ n)).mul_const (φ ξ : ℂ) using 1
      push_cast [pow_succ]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (Filter.Eventually.of_forall (hmeas_k n)) hF0_int (hmeas_k (n + 1) z₀)
    hbound_ball hb_int hdiff).2

private lemma differentiableOn_laplace_Ioi {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bound : ∀ ξ : ℝ, |φ ξ| ≤ M) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-z * ξ) * (φ ξ : ℂ))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀; let r : ℝ := z₀.re / 2; have hr : 0 < r := half_pos hz₀
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun z ξ ↦ Complex.exp (-z * ξ) * (φ ξ : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z ξ ↦ (-ξ : ℂ) * Complex.exp (-z * ξ) * (φ ξ : ℂ)
  let bound : ℝ → ℝ := fun ξ ↦ M * (ξ * Real.exp (-r * ξ))
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hφ_cont)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' z₀) μ :=
    (((Complex.continuous_ofReal.neg).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp hφ_cont)).aestronglyMeasurable
  have hpt : ∀ {x ξ : ℝ}, 0 < ξ → r < x → Real.exp (-x * ξ) * |φ ξ| ≤ M * Real.exp (-r * ξ) :=
    fun {x ξ} _ hx ↦ by
      have hexp := Real.exp_le_exp.mpr (by nlinarith : -x * ξ ≤ -r * ξ)
      linarith [mul_le_mul hexp (hφ_bound ξ) (abs_nonneg _) (Real.exp_pos _).le]
  have hbound_ball : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖F' z ξ‖ ≤ bound ξ := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ z hz ↦ ?_
    have hz_re : r < z.re := by
      have hd := abs_re_sub_lt_of_mem_ball hz; dsimp only [r] at hd ⊢; linarith [(abs_lt.mp hd).1]
    have hnorm : ‖F' z ξ‖ = ξ * (Real.exp (-z.re * ξ) * |φ ξ|) := by
      dsimp only [F']; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_exp,
        Complex.norm_real, Real.norm_of_nonneg hξ.le, Real.norm_eq_abs]; simp [mul_assoc]
    rw [hnorm]; dsimp only [bound]; linarith [mul_le_mul_of_nonneg_left (hpt hξ hz_re) hξ.le]
  have hF0_int : Integrable (F z₀) μ := by
    refine ((integrableOn_exp_neg_mul_Ioi hr).const_mul M).mono' (hmeas z₀)
      ((ae_restrict_mem measurableSet_Ioi).mono fun ξ hξ ↦ ?_)
    have hnorm : ‖F z₀ ξ‖ = Real.exp (-z₀.re * ξ) * |φ ξ| := by
      dsimp only [F]; rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]; simp
    rw [hnorm]; exact hpt hξ (half_lt_self hz₀)
  have hdiff : ∀ᵐ ξ ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · ξ) (F' z ξ) z :=
    Filter.Eventually.of_forall fun ξ z _ ↦ by
      dsimp only [F, F']
      convert ((by simpa using ((hasDerivAt_id' z).neg.mul_const (ξ : ℂ)) :
        HasDerivAt (fun w : ℂ ↦ -w * (ξ : ℂ)) (-(ξ : ℂ)) z).cexp.mul_const (φ ξ : ℂ)) using 1
      ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (Filter.Eventually.of_forall hmeas) hF0_int hmeas' hbound_ball
    ((integrableOn_mul_exp_neg_Ioi hr).const_mul M) hdiff).2.differentiableAt.differentiableWithinAt

private lemma laplace_Iic_add_Ioi_ofReal {f : ℝ → ℝ} {x : ℝ}
    (hint : Integrable (fun ξ : ℝ ↦ Real.exp (-x * ξ) * f ξ)) :
    (∫ ξ in Set.Iic (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * (f ξ : ℂ)) +
      (∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * (f ξ : ℂ)) =
      ((∫ ξ : ℝ, Real.exp (-x * ξ) * f ξ : ℝ) : ℂ) := by
  have hcast : ∀ s : Set ℝ, (∫ ξ in s, Complex.exp (-(x : ℂ) * ξ) * (f ξ : ℂ)) =
      ((∫ ξ in s, Real.exp (-x * ξ) * f ξ : ℝ) : ℂ) := fun s ↦ by
    rw [show (fun ξ : ℝ ↦ Complex.exp (-(x : ℂ) * ξ) * (f ξ : ℂ)) =
        fun ξ ↦ ((Real.exp (-x * ξ) * f ξ : ℝ) : ℂ) from funext fun ξ ↦ by
      simp [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp]]
    exact integral_ofReal
  rw [hcast, hcast, ← Complex.ofReal_add, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]

private lemma integrableOn_exp_neg_mul_Ioi_of_nonneg_le {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hnonneg : ∀ ξ : ℝ, 0 ≤ φ ξ) {M lam : ℝ} (hlam : 0 < lam) (hbound : ∀ ξ : ℝ, φ ξ ≤ M) :
    IntegrableOn (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * φ ξ) (Set.Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_Ioi hlam).const_mul M).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hφ).aestronglyMeasurable.restrict)
    ((ae_restrict_mem measurableSet_Ioi).mono fun ξ _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg ξ))]
  linarith [mul_le_mul_of_nonneg_left (hbound ξ) (Real.exp_pos (-lam * ξ)).le]

/-- **Theorem 4.1 (`ll. 1062–1166`)**: In the supercritical regime `1 < ℜ₀`, no traveling wave
solution connecting `(S₀, 0)` at `-∞` to `(S*, I*)` at `+∞` exists at any subcritical wave speed
`c < critWaveSpeed P θ`. -/
theorem no_travelingWave_of_lt_critWaveSpeed {P : SIRWaveParams} {θ c : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : c < critWaveSpeed P θ) {S I : ℝ → ℝ}
    (htw : IsTravelingWave P θ c S I) : False := by
  have hc_pos : 0 < c := travelingWave_speed_pos hR htw
  obtain ⟨σ₀, hσ₀, C_I₀, hC_I₀, _, _, hdec₀⟩ := exists_exp_decay_atBot hR hc_pos htw
  obtain ⟨I_max, hI_max, hI_bound⟩ := htw.exists_I_bound hR
  let DecaySet : Set ℝ := {r : ℝ | 0 < r ∧ ∃ C > 0, ∀ ξ : ℝ, I ξ ≤ C * Real.exp (r * ξ)}
  have hmem₀ : σ₀ ∈ DecaySet := ⟨hσ₀, C_I₀, hC_I₀, fun ξ ↦ (hdec₀ ξ).1⟩
  have hdown : ∀ {r r' : ℝ}, r ∈ DecaySet → 0 < r' → r' ≤ r → r' ∈ DecaySet := by
    rintro r r' ⟨_, C, hC, hdec⟩ hr' hle
    refine ⟨hr', max C I_max, lt_of_lt_of_le hC (le_max_left _ _), fun ξ ↦ ?_⟩
    rcases le_total ξ 0 with hξ | hξ
    · exact (hdec ξ).trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hle hξ)) hC.le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · exact (hI_bound ξ).trans ((le_mul_of_one_le_right hI_max.le
        (Real.one_le_exp (mul_nonneg hr'.le hξ))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  have hint_of_mem : ∀ {r lam : ℝ}, r ∈ DecaySet → 0 < lam → lam < r →
      Integrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I ξ) := by
    rintro r lam ⟨_, C, _, hdec⟩ hlam hlt
    have hIic : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-lam * ξ) * I ξ) (Set.Iic 0) := by
      refine ((integrableOn_exp_mul_Iic (sub_pos.mpr hlt)).const_mul C).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          htw.1.continuous_I).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Iic).mono fun ξ _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (htw.2.2.1 ξ))]
      have hexp : Real.exp (-lam * ξ) * Real.exp (r * ξ) = Real.exp ((r - lam) * ξ) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [mul_le_mul_of_nonneg_left (hdec ξ) (Real.exp_pos (-lam * ξ)).le,
        Real.exp_pos (-lam * ξ)]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union
      (integrableOn_exp_neg_mul_Ioi_of_nonneg_le htw.1.continuous_I htw.2.2.1 hlam hI_bound)
  have hBdd : BddAbove DecaySet := by
    refine ⟨2 * max 1 ((c + P.μ₂ + 1) / P.d₂), fun r hr ↦ ?_⟩
    by_contra hgt; push Not at hgt
    let lam : ℝ := r / 2; have hlam : 0 < lam := half_pos hr.1
    have hInt := hint_of_mem hr hlam (half_lt_self hr.1)
    have hlap := charFunc_mul_laplace_eq hR hc_pos htw hlam hInt
    have hL_pos := integral_exp_neg_mul_I_pos htw hR hInt
    have hR_le : (∫ ξ : ℝ, Real.exp (-lam * ξ) * excessIncidence P S I ξ) ≤
        P.β * P.s0 * ∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ := by
      rw [← integral_const_mul]
      refine integral_mono (integrable_exp_neg_mul_excessIncidence htw hR hInt)
        (hInt.const_mul (P.β * P.s0)) fun ξ ↦ ?_
      linarith [mul_le_mul_of_nonneg_left (excessIncidence_le htw ξ) (Real.exp_pos (-lam * ξ)).le]
    have hchar_le := le_of_mul_le_mul_right (by dsimp only [excessIncidence] at hR_le; linarith :
      charFunc P θ c lam * (∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ) ≤
        P.β * P.s0 * (∫ ξ : ℝ, Real.exp (-lam * ξ) * I ξ)) hL_pos
    have hlam_gt : max 1 ((c + P.μ₂ + 1) / P.d₂) < lam := by dsimp only [lam] at *; linarith
    have h1_le : 1 ≤ lam := (le_max_left _ _).trans hlam_gt.le
    have hmul_d₂ : (c + P.μ₂ + 1) * lam < P.d₂ * lam ^ 2 := by
      have h1 := (div_lt_iff₀ P.hd₂).mp ((le_max_right _ _).trans_lt hlam_gt); nlinarith
    have hdisp := mul_le_mul_of_nonneg_left (sq_le_dispersionKernel θ lam) P.hd₂.le
    rw [charFunc_apply] at hchar_le; nlinarith [P.hμ₂]
  let Λ_max : ℝ := sSup DecaySet
  have hΛ_max_pos : 0 < Λ_max := hσ₀.trans_le (le_csSup hBdd hmem₀)
  have hmem_of_lt : ∀ {r : ℝ}, 0 < r → r < Λ_max → r ∈ DecaySet := fun hr hlt ↦ by
    obtain ⟨r', hr', hrr'⟩ := exists_lt_of_lt_csSup ⟨σ₀, hmem₀⟩ hlt; exact hdown hr' hr hrr'.le
  obtain ⟨r_S, hr_S, hr_S_lt_Λ, hgS_pos⟩ := exists_charS_pos_lt P θ c Λ_max hΛ_max_pos
  obtain ⟨_, C_IS, _, hI_dec_S⟩ := hmem_of_lt hr_S hr_S_lt_Λ
  obtain ⟨C_S, _, hS_dec⟩ := exp_decay_s0_sub_S_of_I_decay htw hR hr_S hgS_pos hI_dec_S
  let ε_gap : ℝ := r_S / 2; have hε_gap : 0 < ε_gap := half_pos hr_S
  have hcharC_ne : charFuncComplex P θ c (Λ_max : ℂ) ≠ 0 := by
    rw [charFuncComplex_ofReal]
    exact Complex.ofReal_ne_zero.mpr (charFunc_pos_of_lt_critWaveSpeed hR hc hΛ_max_pos).ne'
  obtain ⟨δ₁, hδ₁, hball_char⟩ := Metric.eventually_nhds_iff.mp
    ((differentiable_charFuncComplex P θ c).continuous.continuousAt.eventually_ne hcharC_ne)
  let δ₀ : ℝ := min (Λ_max / 4) (min (ε_gap / 2) (δ₁ / 4))
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (lt_min (half_pos hε_gap) (by linarith))
  have hδ_Λ : δ₀ ≤ Λ_max / 4 := min_le_left _ _
  have hδ_ε : δ₀ ≤ ε_gap / 2 := (min_le_right _ _).trans (min_le_left _ _)
  let ρ : ℝ := Λ_max - δ₀; let r_I : ℝ := Λ_max - δ₀ / 4
  obtain ⟨_, C_II, hC_II, hI_dec_I⟩ := hmem_of_lt (r := r_I) (by dsimp only [r_I]; linarith)
    (by dsimp only [r_I]; linarith)
  let R := excessIncidence P S I
  let C_R : ℝ := P.β * C_S * C_II + P.α * P.β * P.s0 * C_II ^ 2
  have hC_R : 0 < C_R := by have hβ := P.hβ; have hα := P.hα; have hs0 := P.s0_pos; positivity
  have hr_sum : Λ_max + ε_gap ≤ r_S + r_I := by dsimp only [r_I, ε_gap] at hδ_ε ⊢; linarith
  have hr_sum2 : Λ_max + ε_gap ≤ r_I + r_I := by dsimp only [r_I, ε_gap] at hδ_ε ⊢; linarith
  have hR_dec : ∀ ξ ≤ (0 : ℝ), |R ξ| ≤ C_R * Real.exp ((Λ_max + ε_gap) * ξ) := fun ξ hξ ↦ by
    change |R ξ| ≤ (P.β * C_S * C_II + P.α * P.β * P.s0 * C_II ^ 2) *
      Real.exp ((Λ_max + ε_gap) * ξ)
    rw [abs_of_nonneg (excessIncidence_nonneg htw hR ξ)]; dsimp only [R, excessIncidence]
    rw [sub_sirIncidence_eq P (S ξ) (I ξ) (htw.2.2.1 ξ)]
    have hnum_nonneg : 0 ≤ P.β * (P.s0 - S ξ) * I ξ + P.α * P.β * P.s0 * I ξ ^ 2 := by
      have h1 := sub_nonneg.mpr (htw.S_lt_s0 hR ξ).le; have h2 := htw.2.2.1 ξ
      have hβ := P.hβ; have hα := P.hα; have hs0 := P.s0_pos; positivity
    have hdiv := div_le_self hnum_nonneg
      (by linarith [mul_nonneg P.hα.le (htw.2.2.1 ξ)] : 1 ≤ 1 + P.α * I ξ)
    have h1 : P.β * (P.s0 - S ξ) * I ξ ≤ P.β * C_S * C_II * Real.exp ((Λ_max + ε_gap) * ξ) := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hS_dec ξ) P.hβ.le) (hI_dec_I ξ)
        (htw.2.2.1 ξ) (by positivity [P.hβ])
      have hexp : Real.exp (r_S * ξ) * Real.exp (r_I * ξ) ≤ Real.exp ((Λ_max + ε_gap) * ξ) := by
        rw [← Real.exp_add, ← add_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hr_sum hξ)
      have hmul := mul_le_mul_of_nonneg_left hexp (by positivity [P.hβ] : 0 ≤ P.β * C_S * C_II)
      linarith [show P.β * (C_S * Real.exp (r_S * ξ)) * (C_II * Real.exp (r_I * ξ)) =
        P.β * C_S * C_II * (Real.exp (r_S * ξ) * Real.exp (r_I * ξ)) by ring]
    have h2 : P.α * P.β * P.s0 * I ξ ^ 2 ≤
        P.α * P.β * P.s0 * C_II ^ 2 * Real.exp ((Λ_max + ε_gap) * ξ) := by
      have hexp : (C_II * Real.exp (r_I * ξ)) ^ 2 ≤ C_II ^ 2 * Real.exp ((Λ_max + ε_gap) * ξ) := by
        rw [mul_pow, sq (Real.exp (r_I * ξ)), ← Real.exp_add, ← add_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hr_sum2 hξ)) (sq_nonneg C_II)
      linarith [mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (htw.2.2.1 ξ) (hI_dec_I ξ) 2).trans hexp)
        (by positivity [P.hα, P.hβ, P.s0_pos] : 0 ≤ P.α * P.β * P.s0)]
    linarith
  let L_pos : ℂ → ℂ := fun z ↦ ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-z * ξ) * (I ξ : ℂ)
  let L_neg : ℂ → ℂ := fun z ↦ ∫ ξ in Set.Iic (0 : ℝ), Complex.exp (-z * ξ) * (I ξ : ℂ)
  let R_pos : ℂ → ℂ := fun z ↦ ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-z * ξ) * (R ξ : ℂ)
  let R_neg : ℂ → ℂ := fun z ↦ ∫ ξ in Set.Iic (0 : ℝ), Complex.exp (-z * ξ) * (R ξ : ℂ)
  let G : ℂ → ℂ := fun z ↦ (R_neg z + R_pos z) / charFuncComplex P θ c z - L_pos z
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (ρ : ℂ) (2 * δ₀)) := fun z hz ↦ by
    have habs : |z.re - ρ| < 2 * δ₀ := by simpa using abs_re_sub_lt_of_mem_ball hz
    have hz_re_pos : 0 < z.re := by dsimp only [ρ] at habs; linarith [(abs_lt.mp habs).1]
    have hz_re_lt : z.re < Λ_max + ε_gap := by dsimp only [ρ] at habs; linarith [(abs_lt.mp habs).2]
    have hchar_z : charFuncComplex P θ c z ≠ 0 := by
      apply hball_char; rw [Complex.dist_eq]
      have hz_d : ‖z - (ρ : ℂ)‖ < 2 * δ₀ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have hδ_1 : δ₀ ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hnorm_δ : ‖(δ₀ : ℂ)‖ = δ₀ := by simp [abs_of_pos hδ₀]
      rw [show z - (Λ_max : ℂ) = (z - (ρ : ℂ)) - (δ₀ : ℂ) by dsimp only [ρ]; push_cast; ring]
      linarith [norm_sub_le (z - (ρ : ℂ)) (δ₀ : ℂ)]
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hRneg_at : DifferentiableAt ℂ R_neg z := by
      simpa [R_neg] using (hasDerivAt_laplace_Iic_pow (continuous_excessIncidence htw)
        hC_R hR_dec 0 hz_re_lt).differentiableAt
    have hRpos_at : DifferentiableAt ℂ R_pos z :=
      (differentiableOn_laplace_Ioi (continuous_excessIncidence htw) (M := P.β * P.s0 * I_max)
        fun ξ ↦ by
          rw [abs_of_nonneg (excessIncidence_nonneg htw hR ξ)]
          exact (excessIncidence_le htw ξ).trans
            (mul_le_mul_of_nonneg_left (hI_bound ξ) (mul_nonneg P.hβ.le P.s0_pos.le)))
        |>.differentiableAt (hopen.mem_nhds hz_re_pos)
    have hLpos_at : DifferentiableAt ℂ L_pos z :=
      (differentiableOn_laplace_Ioi htw.1.continuous_I
        fun ξ ↦ by rw [abs_of_nonneg (htw.2.2.1 ξ)]; exact hI_bound ξ).differentiableAt
        (hopen.mem_nhds hz_re_pos)
    exact (((hRneg_at.add hRpos_at).div
      (differentiable_charFuncComplex P θ c z) hchar_z).sub hLpos_at).differentiableWithinAt
  have hLneg_diff : DifferentiableOn ℂ L_neg (Metric.ball (ρ : ℂ) (δ₀ / 2)) := fun z hz ↦ by
    have habs : |z.re - ρ| < δ₀ / 2 := by simpa using abs_re_sub_lt_of_mem_ball hz
    have hz_re_lt : z.re < r_I := by dsimp only [ρ, r_I] at habs ⊢; linarith [(abs_lt.mp habs).2]
    simpa [L_neg] using (hasDerivAt_laplace_Iic_pow htw.1.continuous_I hC_II
      (fun ξ _ ↦ by rw [abs_of_nonneg (htw.2.2.1 ξ)]; exact hI_dec_I ξ)
      0 hz_re_lt).differentiableAt.differentiableWithinAt
  have hagree_real : ∀ x ∈ Set.Ioo (ρ - δ₀ / 2) (ρ + δ₀ / 2), L_neg (x : ℂ) = G (x : ℂ) := by
    rintro x ⟨hx_lo, hx_hi⟩
    have hx_pos : 0 < x := by dsimp only [ρ] at hx_lo; linarith
    have hx_lt : x < Λ_max := by dsimp only [ρ] at hx_hi; linarith
    have hInt_x2 := hint_of_mem (hmem_of_lt (by linarith) (by linarith : (x + Λ_max) / 2 < Λ_max))
      hx_pos (by linarith)
    have hchar_x : charFuncComplex P θ c (x : ℂ) ≠ 0 := by
      rw [charFuncComplex_ofReal]
      exact Complex.ofReal_ne_zero.mpr (charFunc_pos_of_lt_critWaveSpeed hR hc hx_pos).ne'
    dsimp only [G]
    rw [eq_sub_iff_add_eq, eq_div_iff hchar_x, mul_comm, laplace_Iic_add_Ioi_ofReal hInt_x2,
      laplace_Iic_add_Ioi_ofReal (integrable_exp_neg_mul_excessIncidence htw hR hInt_x2),
      charFuncComplex_ofReal, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (charFunc_mul_laplace_eq hR hc_pos htw hx_pos hInt_x2)
  have hEqOn : Set.EqOn L_neg G (Metric.ball (ρ : ℂ) (δ₀ / 2)) := by
    let u : ℕ → ℂ := fun n ↦ ((ρ + (δ₀ / 2) / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hu_tend : Tendsto u atTop (𝓝[≠] (ρ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n h ↦ by
          have := Complex.ofReal_injective h
          have : 0 < (δ₀ / 2) / ((n : ℝ) + 2) := div_pos (half_pos hδ₀) (by positivity); linarith)
      have h0 : Tendsto (fun n : ℕ ↦ ρ + (δ₀ / 2) / ((n : ℝ) + 2)) atTop (𝓝 (ρ + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h0; exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    exact (hLneg_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      ((hG_diff.mono (Metric.ball_subset_ball (by linarith))).analyticOnNhd Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self (half_pos hδ₀))
      (hu_tend.frequently (Filter.Eventually.of_forall fun n ↦ by
        have hpos : 0 < (δ₀ / 2) / ((n : ℝ) + 2) := div_pos (half_pos hδ₀) (by positivity)
        have hlt1 : (δ₀ / 2) / ((n : ℝ) + 2) < δ₀ / 2 := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact hagree_real _ ⟨by linarith, by linarith⟩).frequently)
  have hiter_L : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (ρ : ℂ) (δ₀ / 2) →
      iteratedDeriv n L_neg z =
        ∫ ξ in Set.Iic (0 : ℝ), ((-ξ : ℝ) : ℂ) ^ n * Complex.exp (-z * ξ) * (I ξ : ℂ) := fun n ↦ by
    induction n with
    | zero => intro z _; simp [L_neg]
    | succ n ih =>
      intro z hz; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n L_neg =ᶠ[𝓝 z] fun w : ℂ ↦
          ∫ ξ in Set.Iic (0 : ℝ), ((-ξ : ℝ) : ℂ) ^ n * Complex.exp (-w * ξ) * (I ξ : ℂ) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ ih w hw
      rw [hev.deriv_eq]
      have hz_re_lt : z.re < r_I := by
        have habs : |z.re - ρ| < δ₀ / 2 := by simpa using abs_re_sub_lt_of_mem_ball hz
        dsimp only [ρ, r_I] at habs ⊢; linarith [(abs_lt.mp habs).2]
      exact (hasDerivAt_laplace_Iic_pow htw.1.continuous_I hC_II
        (fun ξ _ ↦ by rw [abs_of_nonneg (htw.2.2.1 ξ)]; exact hI_dec_I ξ) n hz_re_lt).deriv
  let h : ℝ := (3 / 2) * δ₀; have hh_pos : 0 < h := by dsimp only [h]; linarith
  let z_ext : ℂ := ((ρ + h : ℝ) : ℂ)
  have hz_ext_mem : z_ext ∈ Metric.ball (ρ : ℂ) (2 * δ₀) := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hdiff : z_ext - (ρ : ℂ) = (h : ℂ) := by dsimp only [z_ext]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]; dsimp only [h]; linarith
  have hterm_eq : ∀ n : ℕ,
      (((n.factorial : ℂ)⁻¹ • (z_ext - (ρ : ℂ)) ^ n • iteratedDeriv n G (ρ : ℂ))).re =
        ((n.factorial : ℝ)⁻¹ * h ^ n) *
          (∫ ξ in Set.Iic (0 : ℝ), (-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ) := fun n ↦ by
    have hev_ρ : L_neg =ᶠ[𝓝 (ρ : ℂ)] G :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds _ (half_pos hδ₀)) fun _ hw ↦ hEqOn hw
    have hid_eq : iteratedDeriv n G (ρ : ℂ) =
        ((∫ ξ in Set.Iic (0 : ℝ), (-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ : ℝ) : ℂ) := by
      rw [← hev_ρ.iteratedDeriv_eq n, hiter_L n (ρ : ℂ) (Metric.mem_ball_self (half_pos hδ₀))]
      have hcast_i :
          (∫ ξ in Set.Iic (0 : ℝ), ((-ξ : ℝ) : ℂ) ^ n * Complex.exp (-(ρ : ℂ) * ξ) * (I ξ : ℂ)) =
            ∫ ξ in Set.Iic (0 : ℝ), (((-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ : ℝ) : ℂ) := by
        congr 1; ext ξ; simp [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_exp]
      rw [hcast_i]; exact integral_ofReal
    have hdiff : z_ext - (ρ : ℂ) = (h : ℂ) := by dsimp only [z_ext]; push_cast; ring
    have hcast : (n.factorial : ℂ)⁻¹ * (h : ℂ) ^ n *
        ((∫ ξ in Set.Iic (0 : ℝ), (-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ : ℝ) : ℂ) =
        ((((n.factorial : ℝ)⁻¹ * h ^ n) *
          (∫ ξ in Set.Iic (0 : ℝ), (-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hid_eq, hdiff, smul_eq_mul, smul_eq_mul, ← mul_assoc, hcast, Complex.ofReal_re]
  have hSummable_real : Summable (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * h ^ n) *
      (∫ ξ in Set.Iic (0 : ℝ), (-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ)) := by
    have hre := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball hG_diff hz_ext_mem)
    simp_rw [hterm_eq] at hre; exact hre.summable
  let f_term : ℕ → ℝ → ℝ := fun n ξ ↦
    ((n.factorial : ℝ)⁻¹ * h ^ n) * ((-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ)
  have hf_cont : ∀ n : ℕ, Continuous (f_term n) := fun n ↦
    Continuous.mul (f := fun _ : ℝ ↦ (n.factorial : ℝ)⁻¹ * h ^ n)
      (g := fun ξ : ℝ ↦ (-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ)
      continuous_const
      (Continuous.mul (f := fun ξ : ℝ ↦ (-ξ) ^ n * Real.exp (-ρ * ξ)) (g := I)
        (Continuous.mul (f := fun ξ : ℝ ↦ (-ξ) ^ n) (g := fun ξ : ℝ ↦ Real.exp (-ρ * ξ))
          (continuous_id.neg.pow n)
          (Real.continuous_exp.comp (Continuous.mul (f := fun _ : ℝ ↦ -ρ) (g := id)
            continuous_const continuous_id)))
        htw.1.continuous_I)
  have hf_nonneg : ∀ (n : ℕ) {ξ : ℝ}, ξ ≤ 0 → 0 ≤ f_term n ξ := fun n ξ hξ0 ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hh_pos.le n))
      (mul_nonneg (mul_nonneg (pow_nonneg (neg_nonneg.mpr hξ0) n) (Real.exp_pos _).le)
        (htw.2.2.1 _))
  let g_term : ℕ → ℝ → ENNReal := fun n ξ ↦ ENNReal.ofReal (f_term n ξ)
  have htsum_pt : ∀ ξ ∈ Set.Iic (0 : ℝ),
      (∑' n : ℕ, g_term n ξ) = ENNReal.ofReal (Real.exp (-(ρ + h) * ξ) * I ξ) := fun ξ hξ ↦ by
    have hsum_exp : HasSum (fun n : ℕ ↦ f_term n ξ) (Real.exp (-(ρ + h) * ξ) * I ξ) := by
      have hexp0 : HasSum (fun n : ℕ ↦ (h * (-ξ)) ^ n / (n.factorial : ℝ))
          (Real.exp (h * (-ξ))) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (h * (-ξ))
      have hmul := hexp0.mul_right (Real.exp (-ρ * ξ) * I ξ)
      have hfn : (fun n : ℕ ↦ ((h * (-ξ)) ^ n / (n.factorial : ℝ)) * (Real.exp (-ρ * ξ) * I ξ)) =
          fun n : ℕ ↦ f_term n ξ := by
        ext n; dsimp only [f_term]; rw [div_eq_inv_mul, mul_pow]; ring
      have hval : Real.exp (h * (-ξ)) * (Real.exp (-ρ * ξ) * I ξ) =
          Real.exp (-(ρ + h) * ξ) * I ξ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rwa [hfn, hval] at hmul
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nonneg n hξ) hsum_exp.summable,
      hsum_exp.tsum_eq]
  have hterm_lint : ∀ n : ℕ, (∫⁻ ξ in Set.Iic (0 : ℝ), g_term n ξ) =
      ENNReal.ofReal (((n.factorial : ℝ)⁻¹ * h ^ n) *
        (∫ ξ in Set.Iic (0 : ℝ), (-ξ) ^ n * Real.exp (-ρ * ξ) * I ξ)) := fun n ↦ by
    have hint_n : IntegrableOn (f_term n) (Set.Iic 0) := by
      refine ((integrableOn_neg_pow_mul_exp_Iic n (a := r_I - ρ)
        (by dsimp only [r_I, ρ]; linarith)).const_mul
        ((n.factorial : ℝ)⁻¹ * h ^ n * C_II)).mono' (hf_cont n).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Iic).mono fun ξ hξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg n hξ)]; dsimp only [f_term]
      have hexp_eq : Real.exp (-ρ * ξ) * Real.exp (r_I * ξ) = Real.exp ((r_I - ρ) * ξ) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_left (hI_dec_I ξ)
        (mul_nonneg (pow_nonneg (neg_nonneg.mpr hξ) n) (Real.exp_pos (-ρ * ξ)).le)
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n.factorial)) (pow_nonneg hh_pos.le n))
      exact h2.trans_eq (by rw [← hexp_eq]; ring)
    dsimp only [g_term]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      ((ae_restrict_mem measurableSet_Iic).mono fun _ hξ ↦ hf_nonneg n hξ),
      integral_const_mul]
  have hlint_lt_top :
      (∫⁻ ξ in Set.Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-(ρ + h) * ξ) * I ξ)) < ⊤ := by
    rw [← setLIntegral_congr_fun measurableSet_Iic htsum_pt, lintegral_tsum (f := g_term) fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable (hf_cont n).aemeasurable]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hh_pos.le n))
      (setIntegral_nonneg measurableSet_Iic fun ξ hξ ↦ mul_nonneg (mul_nonneg
        (pow_nonneg (neg_nonneg.mpr hξ) n) (Real.exp_pos _).le) (htw.2.2.1 ξ))) hSummable_real]
    exact ENNReal.ofReal_lt_top
  let μ_ext : ℝ := ρ + h; have hμ_ext_pos : 0 < μ_ext := by dsimp only [μ_ext]; linarith
  have hInt_ext : Integrable (fun ξ : ℝ ↦ Real.exp (-μ_ext * ξ) * I ξ) := by
    have hIic : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-μ_ext * ξ) * I ξ) (Set.Iic 0) := by
      refine ⟨((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        htw.1.continuous_I).aestronglyMeasurable.restrict, ?_⟩
      change (∫⁻ ξ in Set.Iic (0 : ℝ), ‖Real.exp (-μ_ext * ξ) * I ξ‖ₑ) < ⊤
      rw [setLIntegral_congr_fun measurableSet_Iic fun ξ _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (htw.2.2.1 ξ))]]
      exact hlint_lt_top
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union (integrableOn_exp_neg_mul_Ioi_of_nonneg_le
      htw.1.continuous_I htw.2.2.1 hμ_ext_pos hI_bound)
  obtain ⟨_, _, hint_I, _, _, _⟩ := travelingWave_cumulI_estimates htw hR
  let M_L : ℝ := ∫ y : ℝ, Real.exp (-μ_ext * y) * I y
  have hE_ext : ∀ ξ ≤ (0 : ℝ), cumulI I ξ ≤ M_L * Real.exp (μ_ext * ξ) := fun ξ _ ↦ by
    have h1 : cumulI I ξ ≤
        Real.exp (μ_ext * ξ) * ∫ y in Set.Iic ξ, Real.exp (-μ_ext * y) * I y := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_I ξ)
        ((hInt_ext.const_mul (Real.exp (μ_ext * ξ))).integrableOn) measurableSet_Iic fun y hy ↦ ?_
      have hexp : 1 ≤ Real.exp (μ_ext * ξ) * Real.exp (-μ_ext * y) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [show y ≤ ξ from hy])
      exact (le_mul_of_one_le_left (htw.2.2.1 y) hexp).trans_eq (by ring)
    have h2 := setIntegral_le_integral (s := Set.Iic ξ) hInt_ext
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (Real.exp_pos _).le (htw.2.2.1 y))
    exact h1.trans
      ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos (μ_ext * ξ)).le).trans_eq (mul_comm _ _))
  obtain ⟨C_ext, hC_ext, hI_ext⟩ := travelingWave_I_le_of_cumulI_exp_decay htw hR hc_pos hint_I
    hμ_ext_pos (integral_exp_neg_mul_I_pos htw hR hInt_ext) hE_ext
  have hle_sup : μ_ext ≤ Λ_max := le_csSup hBdd ⟨hμ_ext_pos, C_ext, hC_ext, hI_ext⟩
  dsimp only [μ_ext, ρ, h] at hle_sup; linarith

end Papers.arxiv_2602_16172
