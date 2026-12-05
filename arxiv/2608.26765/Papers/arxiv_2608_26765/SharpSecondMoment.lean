module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26765.GlobalMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Global Second Moment via Coordinate Replacement

This module formalizes Appendix F (`appendix/F_sharp_second_moment.tex` Lemma `\label{lem:G5b}`)
of `arXiv:2608.26765v1` unconditionally under standard Lean axioms, establishing the sharp uniform
expansion $M_2 = \frac{\sigma^2}{2 a}\frac{\gamma}{N} +
O_H\bigl(\frac{\gamma^2}{N} + \gamma^3\bigr)$
that rules out any unresolved $N^0 \gamma^2$ term in the stationary global second moment.

## Main declarations

* `linSecondMoment`, `linSecondMoment_eq`, `abs_linSecondMoment_sub_le`: exact linearized
  stationary second moment $M_{2,\mathrm{lin}} = \frac{\gamma \sigma^2}{a N (2 - a\gamma)}$ and
  its first-order expansion.
* `one_sub_roundLinearFactor_sq_mul_stationaryMoment_two`: exact stationary global second-moment
  identity $(1 - \rho_\gamma^2) M_2 = \mathbb{E}[\eta^2] + 2 \rho_\gamma \mathbb{E}[x \Delta] +
  2 \mathbb{E}[\eta \Delta] + \mathbb{E}[\Delta^2]$.
* `incrLeadTerm`, `abs_integral_fst_mul_roundNonlinearIncr_le`: Taylor split
  $\Delta = \Delta_0 + R_1 + R_2$ and sharp signed-covariance bound
  $|\mathbb{E}[x \Delta]| \le C_H \gamma r_{\gamma,N}$.
* `abs_roundNonlinearIncr_sub_lead_update_le`,
  `abs_integral_roundLinearNoise_mul_roundNonlinearIncr_le`: coordinate-replacement path
  sensitivity $|R(z, \omega) - R(z, \omega^{(i_0,0)})| \le C_H \frac{\gamma^2}{N} |\omega_{i_0}|$
  and sharp noise covariance $|\mathbb{E}[\eta \Delta]| \le C_H \frac{\gamma^3}{N}$.
* `stationaryMoment_two_expansion`: final sharp global second-moment expansion.

## Source correspondence

* `appendix/F_sharp_second_moment.tex`: Lemma `\label{lem:G5b}` and Equations
  `\label{eq:M2lin-exact}`--`\label{eq:etaDelta-sharp}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section Helpers

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma roundLinearFactor_nonneg (obj : SmoothObjective) {H : ℕ} (hH : 1 ≤ H)
    {γ : ℝ} (hγ : γ ≤ gammaStationary obj H) :
    0 ≤ roundLinearFactor obj H γ := by
  rw [roundLinearFactor_def]
  exact pow_nonneg (linearFactor_nonneg obj hH hγ) H

private lemma roundLinearFactor_le_one (obj : SmoothObjective) (H : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hH : 1 ≤ H) (hγ : γ ≤ gammaStationary obj H) :
    roundLinearFactor obj H γ ≤ 1 := by
  rw [roundLinearFactor_def]
  exact pow_le_one₀ (linearFactor_nonneg obj hH hγ) (linearFactor_le_one obj hγ0)

private lemma one_sub_roundLinearFactor_sq_ge (obj : SmoothObjective) {H : ℕ}
    (hH : 1 ≤ H) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaStationary obj H) :
    obj.a * γ ≤ 1 - (roundLinearFactor obj H γ) ^ 2 := by
  rw [roundLinearFactor_def, ← pow_mul]
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj hH hγ
  have hH2 : 0 < H * 2 := Nat.mul_pos (by omega) (by decide)
  have h1 := one_le_geomSeriesSum hlam0 hH2
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg obj.a_pos.le hγ0)
  rw [mul_one] at h2
  refine h2.trans_eq ?_
  rw [show obj.a * γ = 1 - linearFactor obj γ by rw [linearFactor_def]; ring]
  exact one_sub_mul_geomSeriesSum _ _

private lemma integral_fst_mul_noise_eq (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (γ : ℝ) {g₁ : ZeroSumState N → ℝ} {g₂ : NoiseArray N H → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ∫ p, g₁ p.1 * g₂ p.2 ∂(stationaryRoundLaw obj noise N H γ) =
      (∫ z, g₁ z ∂(stationaryLaw obj noise N H γ)) *
        (∫ ω, g₂ ω ∂(noiseProductLaw N H noise)) := by
  have hcont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ g₁ p.1 * g₂ p.2) :=
    (hg₁.comp continuous_fst).mul (hg₂.comp continuous_snd)
  rw [integral_stationaryRoundLaw_fubini obj noise hcont]
  simp_rw [integral_const_mul, integral_mul_const]

private lemma roundLinearNoise_eq_linear (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (ω : NoiseArray N H) :
    roundLinearNoise obj γ ω =
      ∑ i : Fin N × Fin H, (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - i.2.1))) * ω i := by
  rw [roundLinearNoise_def]
  simp_rw [avgNoise_def, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

end Helpers

section LinearizedSecondMoment

/-- Linearized stationary global second moment
$M_{2,\mathrm{lin}} := \frac{\mathbb{E}[\eta^2]}{1 - \rho_\gamma^2}$
(`appendix/F_sharp_second_moment.tex` Step 1). -/
def linSecondMoment (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) : ℝ :=
  (∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ)) /
    (1 - (roundLinearFactor obj H γ) ^ 2)

/-- Unfolding equation for `linSecondMoment`. -/
theorem linSecondMoment_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    linSecondMoment obj noise N H γ =
      (∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ)) /
        (1 - (roundLinearFactor obj H γ) ^ 2) := by
  rfl

/-- Exact cancellation of the $H$-dependent geometric sum in the linearized second moment:
$M_{2,\mathrm{lin}} = \frac{\gamma \sigma^2}{a N (2 - a \gamma)}$. -/
theorem linSecondMoment_eq (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (hH : 1 ≤ H) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ gammaStationary obj H) :
    linSecondMoment obj noise N H γ =
      γ * noise.σ ^ 2 / (obj.a * (N : ℝ) * (2 - obj.a * γ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ha0 : obj.a ≠ 0 := obj.a_pos.ne'
  have haγ_le : obj.a * γ ≤ 1 / 4 := a_mul_gamma_le_quarter obj hH hγ
  have h2m_pos : 0 < 2 - obj.a * γ := by linarith
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj hH hγ
  let S : ℝ := ∑ k : Fin H, (linearFactor obj γ) ^ (2 * k.1)
  have hS_eq : S = geomSeriesSum ((linearFactor obj γ) ^ 2) H := by
    rw [geomSeriesSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hS_pos : 0 < S := by
    rw [hS_eq]
    exact lt_of_lt_of_le zero_lt_one (one_le_geomSeriesSum (sq_nonneg _) (by omega))
  have hden_eq : 1 - (roundLinearFactor obj H γ) ^ 2 = obj.a * γ * (2 - obj.a * γ) * S := by
    rw [roundLinearFactor_def, ← pow_mul, mul_comm H 2, pow_mul, hS_eq,
      ← one_sub_mul_geomSeriesSum]
    have h1m : 1 - (linearFactor obj γ) ^ 2 = obj.a * γ * (2 - obj.a * γ) := by
      rw [linearFactor_def]
      ring
    rw [h1m]
  rw [linSecondMoment_def, integral_sq_roundLinearNoise obj noise hN H γ, hden_eq]
  change (γ ^ 2 * noise.σ ^ 2 / (N : ℝ) * S) / (obj.a * γ * (2 - obj.a * γ) * S) = _
  field_simp [hN0, ha0, h2m_pos.ne', hS_pos.ne', hγ0.ne']

/-- First-order expansion of the linearized stationary second moment:
$\left|M_{2,\mathrm{lin}} - \frac{\sigma^2}{2 a}\frac{\gamma}{N}\right| \le
\frac{2}{7} \sigma^2 \frac{\gamma^2}{N}$. -/
theorem abs_linSecondMoment_sub_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (hH : 1 ≤ H) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ gammaStationary obj H) :
    |linSecondMoment obj noise N H γ - noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))| ≤
      (2 / 7 : ℝ) * noise.σ ^ 2 * (γ ^ 2 / (N : ℝ)) := by
  have ha0 : obj.a ≠ 0 := obj.a_pos.ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have haγ_le : obj.a * γ ≤ 1 / 4 := a_mul_gamma_le_quarter obj hH hγ
  have h2m_ge : (7 / 4 : ℝ) ≤ 2 - obj.a * γ := by linarith
  have h2m_pos : 0 < 2 - obj.a * γ := by linarith
  have hid : linSecondMoment obj noise N H γ - noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ)) =
      noise.σ ^ 2 / (2 * (2 - obj.a * γ)) * (γ ^ 2 / (N : ℝ)) := by
    rw [linSecondMoment_eq obj noise hN hH hγ0 hγ]
    have h2m' : 2 - γ * obj.a ≠ 0 := by linarith
    field_simp [ha0, hN0, h2m_pos.ne', h2m']
    ring
  rw [hid, abs_of_nonneg (by positivity)]
  have hdiv : 1 / (2 * (2 - obj.a * γ)) ≤ (2 / 7 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc noise.σ ^ 2 / (2 * (2 - obj.a * γ)) * (γ ^ 2 / (N : ℝ))
      = noise.σ ^ 2 * (1 / (2 * (2 - obj.a * γ))) * (γ ^ 2 / (N : ℝ)) := by ring
    _ ≤ noise.σ ^ 2 * (2 / 7 : ℝ) * (γ ^ 2 / (N : ℝ)) := by gcongr
    _ = (2 / 7 : ℝ) * noise.σ ^ 2 * (γ ^ 2 / (N : ℝ)) := by ring

end LinearizedSecondMoment

section SharpCovariances

/-- Exact stationary global second-moment balance equation
$(1 - \rho_\gamma^2) M_2 = \mathbb{E}[\eta^2] + 2 \rho_\gamma \mathbb{E}[x \Delta] +
2 \mathbb{E}[\eta \Delta] + \mathbb{E}[\Delta^2]$. -/
theorem one_sub_roundLinearFactor_sq_mul_stationaryMoment_two (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ gammaStationary obj H) :
    (1 - (roundLinearFactor obj H γ) ^ 2) * stationaryMoment obj noise N H γ 2 =
      ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) +
        2 * roundLinearFactor obj H γ *
          ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂(stationaryRoundLaw obj noise N H γ) +
        2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2
          ∂(stationaryRoundLaw obj noise N H γ) +
        ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) := by
  have hN_pos : 0 < N := by omega
  let ν := stationaryRoundLaw obj noise N H γ
  let ρ : ℝ := roundLinearFactor obj H γ
  let η : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ roundLinearNoise obj γ p.2
  let D : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ roundNonlinearIncr obj γ p.1 p.2
  have hx_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hη_cont : Continuous η := (continuous_roundLinearNoise obj γ).comp continuous_snd
  have hD_cont : Continuous D := continuous_roundNonlinearIncr obj γ
  have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ
    (φ := fun z : ZeroSumState N ↦ z.1 ^ 2) (continuous_fst.pow 2)
  simp only [nextState_fst] at hinv
  have hnext_eq : (fun p : ZeroSumState N × NoiseArray N H ↦ (nextGlobal obj γ p.1 p.2) ^ 2) =
      fun p ↦ ρ ^ 2 * p.1.1 ^ 2 + η p ^ 2 + D p ^ 2 + 2 * ρ * (p.1.1 * η p) +
        2 * ρ * (p.1.1 * D p) + 2 * (η p * D p) := by
    ext p
    dsimp only [ρ, η, D]
    rw [nextGlobal_eq_linear_add_noise_add_incr obj hN_pos γ p.1 p.2]
    ring
  have hi0 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ ρ ^ 2 * p.1.1 ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      (continuous_const.mul (hx_cont.pow 2))
  have hi1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ η p ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hη_cont.pow 2)
  have hi2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ D p ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hD_cont.pow 2)
  have hi3 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      2 * ρ * (p.1.1 * η p)) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      (continuous_const.mul (hx_cont.mul hη_cont))
  have hi4 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      2 * ρ * (p.1.1 * D p)) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      (continuous_const.mul (hx_cont.mul hD_cont))
  have hi5 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      2 * (η p * D p)) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      (continuous_const.mul (hη_cont.mul hD_cont))
  have hi01 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      ρ ^ 2 * p.1.1 ^ 2 + η p ^ 2) ν := hi0.add hi1
  have hi012 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      ρ ^ 2 * p.1.1 ^ 2 + η p ^ 2 + D p ^ 2) ν := hi01.add hi2
  have hi0123 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      ρ ^ 2 * p.1.1 ^ 2 + η p ^ 2 + D p ^ 2 + 2 * ρ * (p.1.1 * η p)) ν := hi012.add hi3
  have hi01234 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      ρ ^ 2 * p.1.1 ^ 2 + η p ^ 2 + D p ^ 2 + 2 * ρ * (p.1.1 * η p) +
        2 * ρ * (p.1.1 * D p)) ν := hi0123.add hi4
  have hxη : ∫ p, p.1.1 * η p ∂ν = 0 := by
    dsimp only [η]
    rw [integral_fst_mul_noise_eq obj noise γ continuous_fst (continuous_roundLinearNoise obj γ),
      integral_roundLinearNoise_noiseProductLaw, mul_zero]
  have hM2_eq : stationaryMoment obj noise N H γ 2 =
      ρ ^ 2 * stationaryMoment obj noise N H γ 2 +
        ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν +
        ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν +
        2 * ρ * ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
        2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν := by
    calc stationaryMoment obj noise N H γ 2
        = ∫ z, z.1 ^ 2 ∂(stationaryLaw obj noise N H γ) := stationaryMoment_def _ _ _ _ _ _
      _ = ∫ p, (nextGlobal obj γ p.1 p.2) ^ 2 ∂ν := hinv.symm
      _ = ρ ^ 2 * stationaryMoment obj noise N H γ 2 +
            ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν +
            ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν +
            2 * ρ * ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
            2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν := by
          rw [hnext_eq, integral_add hi01234 hi5, integral_add hi0123 hi4, integral_add hi012 hi3,
            integral_add hi01 hi2, integral_add hi0 hi1,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 2)
              (continuous_fst.pow 2),
            ← stationaryMoment_def, hxη, mul_zero, add_zero]
  change (1 - ρ ^ 2) * stationaryMoment obj noise N H γ 2 =
    ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν +
      2 * ρ * ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
      2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
      ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν
  linarith [hM2_eq]

/-- Round-start leading nonlinear increment
$\Delta_0(x) := -\gamma A_H(\lambda_\gamma) q(x)$ depending only on the round-start server state
$x$. -/
def incrLeadTerm (obj : SmoothObjective) (H : ℕ) (γ x : ℝ) : ℝ :=
  -γ * geomSeriesSum (linearFactor obj γ) H * obj.q x

/-- Unfolding equation for `incrLeadTerm`. -/
theorem incrLeadTerm_def (obj : SmoothObjective) (H : ℕ) (γ x : ℝ) :
    incrLeadTerm obj H γ x = -γ * geomSeriesSum (linearFactor obj γ) H * obj.q x := by
  rfl

/-- Continuity of `incrLeadTerm obj H γ`. -/
theorem continuous_incrLeadTerm (obj : SmoothObjective) (H : ℕ) (γ : ℝ) :
    Continuous (incrLeadTerm obj H γ) := by
  unfold incrLeadTerm
  exact continuous_const.mul obj.continuous_q

private lemma roundNonlinearIncr_eq_split (obj : SmoothObjective) {N H : ℕ} (hN : 0 < N)
    (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H) :
    roundNonlinearIncr obj γ z ω =
      incrLeadTerm obj H γ z.1 +
        (-γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
          (deriv obj.q z.1 * avgLocalDiff obj γ z ω h.1)) +
        (-γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
          ((N : ℝ)⁻¹ * ∑ c : Fin N,
            (obj.q (localIter obj γ z ω c h.1) - obj.q z.1 -
              deriv obj.q z.1 * (localIter obj γ z ω c h.1 - z.1)))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have havg : ∀ h : ℕ, avgNonlinearGrad obj γ z ω h =
      obj.q z.1 + deriv obj.q z.1 * avgLocalDiff obj γ z ω h +
        (N : ℝ)⁻¹ * ∑ c : Fin N,
          (obj.q (localIter obj γ z ω c h) - obj.q z.1 -
            deriv obj.q z.1 * (localIter obj γ z ω c h - z.1)) := fun h ↦ by
    rw [avgNonlinearGrad_def, avgLocalDiff_def]
    have hsplit : ∑ c : Fin N, obj.q (localIter obj γ z ω c h) =
        ∑ c : Fin N, obj.q z.1 +
        deriv obj.q z.1 * ∑ c : Fin N, (localIter obj γ z ω c h - z.1) +
        ∑ c : Fin N, (obj.q (localIter obj γ z ω c h) - obj.q z.1 -
          deriv obj.q z.1 * (localIter obj γ z ω c h - z.1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add, mul_add,
      inv_mul_cancel_left₀ hN0]
    ring
  rw [roundNonlinearIncr_def, incrLeadTerm_def]
  simp_rw [havg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_rev_pow_eq_geomSeriesSum]
  ring

/-- Sharp signed-covariance bound
$|\mathbb{E}[x \Delta]| \le C_H \gamma r_{\gamma,N}$. -/
theorem abs_integral_fst_mul_roundNonlinearIncr_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂(stationaryRoundLaw obj noise N H γ)| ≤
        C * (γ * remScale γ N) := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := abs_stationaryMoment_three_le_remScale obj noise hH
  obtain ⟨C₄, hC₄0, hC₄⟩ := stationaryMoment_four_le_fourthScale obj noise hH
  obtain ⟨C_δ, hCδ0, hCδ⟩ := integral_fst_sq_mul_abs_avgLocalDiff_le obj noise hH
  obtain ⟨C_xD, hCxD0, hCxD⟩ := avg_integral_abs_fst_mul_sq_localDiff_le obj noise hH
  have hK₃0 : 0 ≤ obj.K₃ := obj.K₃_nonneg
  have hK₄0 : 0 ≤ obj.K₄ := obj.K₄_nonneg
  let C₀ : ℝ := (H : ℝ) * ((|obj.τ| / 2) * C₃ + (obj.K₄ / 6) * C₄)
  let C₁ : ℝ := (H : ℝ) * obj.K₃ * C_δ
  let C₂ : ℝ := (H : ℝ) * (obj.K₃ / 2) * C_xD
  refine ⟨C₀ + C₁ + C₂, by dsimp only [C₀, C₁, C₂]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0.le
  let ν := stationaryRoundLaw obj noise N H γ
  let π := stationaryLaw obj noise N H γ
  let T₀ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ p.1.1 * incrLeadTerm obj H γ p.1.1
  let T₁ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦
    p.1.1 * (-γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
      (deriv obj.q p.1.1 * avgLocalDiff obj γ p.1 p.2 h.1))
  let T₂ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦
    p.1.1 * (-γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
      ((N : ℝ)⁻¹ * ∑ c : Fin N,
        (obj.q (localIter obj γ p.1 p.2 c h.1) - obj.q p.1.1 -
          deriv obj.q p.1.1 * (localIter obj γ p.1 p.2 c h.1 - p.1.1))))
  have hx_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have hT₀_cont : Continuous T₀ :=
    hx_cont.mul ((continuous_incrLeadTerm obj H γ).comp hx_cont)
  have hq'_cont : Continuous (fun z : ZeroSumState N ↦ deriv obj.q z.1) := by
    have heq : (fun z : ZeroSumState N ↦ deriv obj.q z.1) =
        fun z ↦ iteratedDeriv 2 obj.f z.1 - obj.a := by
      ext z; exact congr_fun obj.deriv_q_eq z.1
    rw [heq]
    exact (((obj.contDiff.continuous_iteratedDeriv 2 (by norm_num)).comp continuous_fst).sub
      continuous_const)
  have hT₁_cont : Continuous T₁ := hx_cont.mul (continuous_const.mul
    (continuous_sum_finset Finset.univ fun h _ ↦ continuous_const.mul
      ((hq'_cont.comp continuous_fst).mul (continuous_avgLocalDiff obj γ h.1))))
  have hT₂_cont : Continuous T₂ := hx_cont.mul (continuous_const.mul
    (continuous_sum_finset Finset.univ fun h _ ↦ continuous_const.mul
      (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
        ((obj.continuous_q.comp (continuous_localIter obj γ c h.1)).sub
          (obj.continuous_q.comp hx_cont)).sub
          ((hq'_cont.comp continuous_fst).mul
            ((continuous_localIter obj γ c h.1).sub hx_cont))))))
  have hsplit : (fun p : ZeroSumState N × NoiseArray N H ↦
        p.1.1 * roundNonlinearIncr obj γ p.1 p.2) = fun p ↦ T₀ p + T₁ p + T₂ p := by
    ext p
    dsimp only [T₀, T₁, T₂]
    rw [roundNonlinearIncr_eq_split obj hN_pos γ p.1 p.2]
    ring
  have hi₀ : Integrable T₀ ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hT₀_cont
  have hi₁ : Integrable T₁ ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hT₁_cont
  have hi₂ : Integrable T₂ ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hT₂_cont
  have hI₀ : |∫ p, T₀ p ∂ν| ≤ C₀ * (γ * remScale γ N) := by
    have hT₀_eq : ∫ p, T₀ p ∂ν =
        (-γ * geomSeriesSum (linearFactor obj γ) H) * ∫ z, z.1 * obj.q z.1 ∂π := by
      have hid : T₀ = fun p ↦ ((-γ * geomSeriesSum (linearFactor obj γ) H) *
          (p.1.1 * obj.q p.1.1)) := by
        ext p; dsimp only [T₀]; rw [incrLeadTerm_def]; ring
      rw [hid, integral_const_mul,
        integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 * obj.q z.1)
          (continuous_fst.mul (obj.continuous_q.comp continuous_fst))]
    have hz_q : ∫ z, z.1 * obj.q z.1 ∂π =
        (obj.τ / 2) * stationaryMoment obj noise N H γ 3 +
          ∫ z, z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) ∂π := by
      have hid : (fun z : ZeroSumState N ↦ z.1 * obj.q z.1) =
          fun z ↦ (obj.τ / 2) * z.1 ^ 3 + z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) := by
        ext z; ring
      have ha1 : Integrable (fun z : ZeroSumState N ↦ (obj.τ / 2) * z.1 ^ 3) π :=
        integrable_stationaryLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul (continuous_fst.pow 3))
      have ha2 : Integrable (fun z : ZeroSumState N ↦
          z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2)) π :=
        integrable_stationaryLaw_of_continuous obj noise (γ := γ)
          (continuous_fst.mul ((obj.continuous_q.comp continuous_fst).sub
            (continuous_const.mul (continuous_fst.pow 2))))
      rw [hid, integral_add ha1 ha2, integral_const_mul, ← stationaryMoment_def]
    have hrem_abs : |∫ z, z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) ∂π| ≤
        (obj.K₄ / 6) * stationaryMoment obj noise N H γ 4 := by
      have hnorm : |∫ z, z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) ∂π| ≤
          ∫ z, |z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2)| ∂π := by
        have h := norm_integral_le_integral_norm (μ := π)
          (fun z : ZeroSumState N ↦ z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2))
        simpa [Real.norm_eq_abs] using h
      have ha2 : Integrable (fun z : ZeroSumState N ↦
          z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2)) π :=
        integrable_stationaryLaw_of_continuous obj noise (γ := γ)
          (continuous_fst.mul ((obj.continuous_q.comp continuous_fst).sub
            (continuous_const.mul (continuous_fst.pow 2))))
      have ha4 : Integrable (fun z : ZeroSumState N ↦ (obj.K₄ / 6) * z.1 ^ 4) π :=
        integrable_stationaryLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul (continuous_fst.pow 4))
      have hmono := hnorm.trans (integral_mono ha2.norm ha4 fun z ↦ by
        rw [abs_mul]
        calc |z.1| * |obj.q z.1 - (obj.τ / 2) * z.1 ^ 2|
            ≤ |z.1| * ((obj.K₄ / 6) * |z.1| ^ 3) :=
              mul_le_mul_of_nonneg_left (obj.abs_q_sub_quad_le z.1) (abs_nonneg _)
          _ = (obj.K₄ / 6) * |z.1| ^ 4 := by ring
          _ = (obj.K₄ / 6) * z.1 ^ 4 := by rw [(by decide : Even 4).pow_abs])
      rw [integral_const_mul, ← stationaryMoment_def] at hmono
      exact hmono
    have hA_abs : |(-γ * geomSeriesSum (linearFactor obj γ) H)| ≤ γ * (H : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_pos hγ0, geomSeriesSum_def]
      have hA_nn : 0 ≤ ∑ k : Fin H, (linearFactor obj γ) ^ k.1 :=
        Finset.sum_nonneg fun k _ ↦ pow_nonneg hlam0 k.1
      rw [abs_of_nonneg hA_nn]
      have hle : ∑ k : Fin H, (linearFactor obj γ) ^ k.1 ≤ (H : ℝ) :=
        (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hlam0 hlam1).trans_eq (by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one])
      exact mul_le_mul_of_nonneg_left hle hγ0.le
    have hM3 := hC₃ hN hγ0 hγ
    have hM4 : stationaryMoment obj noise N H γ 4 ≤ C₄ * remScale γ N :=
      (hC₄ hN hγ0 hγ).trans (mul_le_mul_of_nonneg_left (fourthScale_le_remScale γ (by omega)) hC₄0)
    have hrem_rem : |∫ z, z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) ∂π| ≤
        (obj.K₄ / 6) * (C₄ * remScale γ N) :=
      hrem_abs.trans (mul_le_mul_of_nonneg_left hM4 (by positivity))
    have hzq_abs : |∫ z, z.1 * obj.q z.1 ∂π| ≤
        ((|obj.τ| / 2) * C₃ + (obj.K₄ / 6) * C₄) * remScale γ N := by
      rw [hz_q]
      calc |(obj.τ / 2) * stationaryMoment obj noise N H γ 3 +
              ∫ z, z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) ∂π|
          ≤ |(obj.τ / 2) * stationaryMoment obj noise N H γ 3| +
              |∫ z, z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) ∂π| := abs_add_le _ _
        _ = (|obj.τ| / 2) * |stationaryMoment obj noise N H γ 3| +
              |∫ z, z.1 * (obj.q z.1 - (obj.τ / 2) * z.1 ^ 2) ∂π| := by
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (|obj.τ| / 2) * (C₃ * remScale γ N) + (obj.K₄ / 6) * (C₄ * remScale γ N) := by
            gcongr
        _ = _ := by ring
    rw [hT₀_eq, abs_mul]
    calc |(-γ * geomSeriesSum (linearFactor obj γ) H)| * |∫ z, z.1 * obj.q z.1 ∂π|
        ≤ (γ * (H : ℝ)) * (((|obj.τ| / 2) * C₃ + (obj.K₄ / 6) * C₄) * remScale γ N) :=
          mul_le_mul hA_abs hzq_abs (abs_nonneg _) (by positivity)
      _ = C₀ * (γ * remScale γ N) := by dsimp only [C₀]; ring
  have hI₁ : |∫ p, T₁ p ∂ν| ≤ C₁ * (γ * remScale γ N) := by
    have hT₁_eq : ∫ p, T₁ p ∂ν = -γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
        ∫ p, (p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1 ∂ν := by
      have hid : T₁ = fun p ↦ -γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
          ((p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1) := by
        ext p; dsimp only [T₁]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
        ring
      have hint_h : ∀ h : Fin H, Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          (linearFactor obj γ) ^ (H - 1 - h.1) *
            ((p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1)) ν := fun h ↦
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (continuous_const.mul
          ((hx_cont.mul (hq'_cont.comp continuous_fst)).mul (continuous_avgLocalDiff obj γ h.1)))
      rw [hid, integral_const_mul, integral_finsetSum Finset.univ fun h _ ↦ hint_h h]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [integral_const_mul]
    have hterm : ∀ h : Fin H,
        |∫ p, (p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1 ∂ν| ≤
          obj.K₃ * C_δ * remScale γ N := fun h ↦ by
      have hnorm : |∫ p, (p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1 ∂ν| ≤
          ∫ p, |(p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν)
          (fun p : ZeroSumState N × NoiseArray N H ↦
            (p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1)
      have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          (p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          ((hx_cont.mul (hq'_cont.comp continuous_fst)).mul (continuous_avgLocalDiff obj γ h.1))
      have hiR : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          obj.K₃ * (p.1.1 ^ 2 * |avgLocalDiff obj γ p.1 p.2 h.1|)) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul ((hx_cont.pow 2).mul (continuous_avgLocalDiff obj γ h.1).abs))
      have hmono := hnorm.trans (integral_mono hiL.norm hiR fun p ↦ by
        rw [abs_mul, abs_mul]
        calc |p.1.1| * |deriv obj.q p.1.1| * |avgLocalDiff obj γ p.1 p.2 h.1|
            ≤ |p.1.1| * (obj.K₃ * |p.1.1|) * |avgLocalDiff obj γ p.1 p.2 h.1| := by
              gcongr; exact obj.abs_deriv_q_le p.1.1
          _ = obj.K₃ * (p.1.1 ^ 2 * |avgLocalDiff obj γ p.1 p.2 h.1|) := by
              rw [mul_left_comm (|p.1.1|) obj.K₃, mul_assoc, ← sq, sq_abs])
      rw [integral_const_mul] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left (hCδ hN hγ0 hγ h.2.le) hK₃0).trans_eq
        (by ring))
    rw [hT₁_eq, abs_mul, abs_neg, abs_of_pos hγ0]
    calc γ * |∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
            ∫ p, (p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1 ∂ν|
        ≤ γ * ∑ h : Fin H, |(linearFactor obj γ) ^ (H - 1 - h.1) *
            ∫ p, (p.1.1 * deriv obj.q p.1.1) * avgLocalDiff obj γ p.1 p.2 h.1 ∂ν| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ0.le
      _ ≤ γ * ∑ _h : Fin H, (obj.K₃ * C_δ * remScale γ N) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) hγ0.le
          rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hlam0 hlam1)).trans (hterm h)
      _ = C₁ * (γ * remScale γ N) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [C₁]; ring
  have hI₂ : |∫ p, T₂ p ∂ν| ≤ C₂ * (γ * remScale γ N) := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        |T₂ p| ≤ γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2 := fun p ↦ by
      dsimp only [T₂]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ0]
      have hsum : |∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
            ((N : ℝ)⁻¹ * ∑ c : Fin N,
              (obj.q (localIter obj γ p.1 p.2 c h.1) - obj.q p.1.1 -
                deriv obj.q p.1.1 * (localIter obj γ p.1 p.2 c h.1 - p.1.1)))| ≤
          (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
            (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2 := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hlam0 hlam1)).trans ?_
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN0), mul_left_comm (obj.K₃ / 2) (N : ℝ)⁻¹]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (inv_nonneg.mpr hN0.le)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have ht := obj.abs_q_taylor_le p.1.1 (localIter obj γ p.1 p.2 c h.1 - p.1.1)
        rwa [add_sub_cancel] at ht
      calc |p.1.1| * (γ * |∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
              ((N : ℝ)⁻¹ * ∑ c : Fin N,
                (obj.q (localIter obj γ p.1 p.2 c h.1) - obj.q p.1.1 -
                  deriv obj.q p.1.1 * (localIter obj γ p.1 p.2 c h.1 - p.1.1)))|)
          ≤ |p.1.1| * (γ * ((obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
              (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hγ0.le) (abs_nonneg _)
        _ = γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
              |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2 := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have hrhs_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
        γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2) :=
      continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
        continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
          hx_cont.abs.mul (((continuous_localIter obj γ c h.1).sub hx_cont).pow 2)))
    have hnorm : |∫ p, T₂ p ∂ν| ≤ ∫ p, |T₂ p| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm T₂
    have hmono := hnorm.trans (integral_mono hi₂.norm
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hrhs_cont) hpt)
    have hrhs_eq : ∫ p, (γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2) ∂ν =
        γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2 ∂ν := by
      have hint_h : ∀ h : Fin H, Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          (N : ℝ)⁻¹ * ∑ c : Fin N, |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2) ν :=
        fun h ↦ integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (continuous_const.mul
          (continuous_sum_finset Finset.univ fun c _ ↦
            hx_cont.abs.mul (((continuous_localIter obj γ c h.1).sub hx_cont).pow 2)))
      have hint_c : ∀ h : Fin H, ∀ c ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
            |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2) ν := fun h c _ ↦
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (hx_cont.abs.mul (((continuous_localIter obj γ c h.1).sub hx_cont).pow 2))
      rw [integral_const_mul, integral_finsetSum Finset.univ fun h _ ↦ hint_h h]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ (hint_c h)]
    rw [hrhs_eq] at hmono
    have hsum_le : ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, |p.1.1| * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 2 ∂ν ≤
        (H : ℝ) * (C_xD * remScale γ N) := by
      refine (Finset.sum_le_sum fun h _ ↦ hCxD hN hγ0 hγ h.2.le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact hmono.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by
      dsimp only [C₂]; ring))
  have hi₀₁ : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ T₀ p + T₁ p) ν := hi₀.add hi₁
  rw [hsplit, integral_add hi₀₁ hi₂, integral_add hi₀ hi₁]
  calc |∫ p, T₀ p ∂ν + ∫ p, T₁ p ∂ν + ∫ p, T₂ p ∂ν|
      ≤ |∫ p, T₀ p ∂ν| + |∫ p, T₁ p ∂ν| + |∫ p, T₂ p ∂ν| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- Deterministic coordinate-replacement path sensitivity of $R := \Delta - \Delta_0$: replacing
fresh noise coordinate $i_0$ by $0$ perturbs
$R(z, \omega)$ by at most $H (L + a) \frac{\gamma^2}{N} |\omega_{i_0}|$ when $0 \le \gamma$,
$\gamma L \le 1$, and $\gamma \le \gamma_{\mathrm{stat}}(H)$. -/
theorem abs_roundNonlinearIncr_sub_lead_update_le (obj : SmoothObjective) {N H : ℕ}
    (hN : 0 < N) (hH : 1 ≤ H) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1)
    (hγ : γ ≤ gammaStationary obj H) (z : ZeroSumState N) (ω : NoiseArray N H)
    (i₀ : Fin N × Fin H) :
    |(roundNonlinearIncr obj γ z ω - incrLeadTerm obj H γ z.1) -
        (roundNonlinearIncr obj γ z (Function.update ω i₀ 0) - incrLeadTerm obj H γ z.1)| ≤
      (H : ℝ) * (obj.L + obj.a) * (γ ^ 2 / (N : ℝ)) * |ω i₀| := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL : 0 < obj.L := obj.L_pos
  have ha : 0 < obj.a := obj.a_pos
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj hH hγ
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0
  obtain ⟨hother, hself⟩ := localIter_coord_update obj hγ0 hγL z ω i₀
  have hcancel :
      (roundNonlinearIncr obj γ z ω - incrLeadTerm obj H γ z.1) -
          (roundNonlinearIncr obj γ z (Function.update ω i₀ 0) - incrLeadTerm obj H γ z.1) =
        -γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
          (avgNonlinearGrad obj γ z ω h.1 -
            avgNonlinearGrad obj γ z (Function.update ω i₀ 0) h.1) := by
    rw [roundNonlinearIncr_def, roundNonlinearIncr_def, sub_sub_sub_cancel_right, ← mul_sub,
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
  have havg_le : ∀ h : Fin H,
      |avgNonlinearGrad obj γ z ω h.1 -
          avgNonlinearGrad obj γ z (Function.update ω i₀ 0) h.1| ≤
        (obj.L + obj.a) * (γ / (N : ℝ)) * |ω i₀| := fun h ↦ by
    rw [avgNonlinearGrad_def, avgNonlinearGrad_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hN0)]
    have hsingle : ∑ c : Fin N,
          (obj.q (localIter obj γ z ω c h.1) -
            obj.q (localIter obj γ z (Function.update ω i₀ 0) c h.1)) =
        obj.q (localIter obj γ z ω i₀.1 h.1) -
          obj.q (localIter obj γ z (Function.update ω i₀ 0) i₀.1 h.1) := by
      refine Finset.sum_eq_single i₀.1 (fun c _ hc ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ _) hi)
      rw [hother c hc h.1 h.2.le, sub_self]
    rw [hsingle]
    calc (N : ℝ)⁻¹ * |obj.q (localIter obj γ z ω i₀.1 h.1) -
            obj.q (localIter obj γ z (Function.update ω i₀ 0) i₀.1 h.1)|
        ≤ (N : ℝ)⁻¹ * ((obj.L + obj.a) *
            |localIter obj γ z ω i₀.1 h.1 -
              localIter obj γ z (Function.update ω i₀ 0) i₀.1 h.1|) :=
          mul_le_mul_of_nonneg_left (obj.abs_q_sub_le _ _) (inv_nonneg.mpr hN0.le)
      _ ≤ (N : ℝ)⁻¹ * ((obj.L + obj.a) * (γ * |ω i₀|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hself h.1 h.2.le) (by positivity))
            (inv_nonneg.mpr hN0.le)
      _ = (obj.L + obj.a) * (γ / (N : ℝ)) * |ω i₀| := by ring
  rw [hcancel, abs_mul, abs_neg, abs_of_nonneg hγ0]
  calc γ * |∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
          (avgNonlinearGrad obj γ z ω h.1 -
            avgNonlinearGrad obj γ z (Function.update ω i₀ 0) h.1)|
      ≤ γ * ∑ h : Fin H, |(linearFactor obj γ) ^ (H - 1 - h.1) *
          (avgNonlinearGrad obj γ z ω h.1 -
            avgNonlinearGrad obj γ z (Function.update ω i₀ 0) h.1)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ0
    _ ≤ γ * ∑ _h : Fin H, ((obj.L + obj.a) * (γ / (N : ℝ)) * |ω i₀|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) hγ0
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hlam0 hlam1)).trans (havg_le h)
    _ = (H : ℝ) * (obj.L + obj.a) * (γ ^ 2 / (N : ℝ)) * |ω i₀| := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Sharp fresh-noise covariance bound
$|\mathbb{E}[\eta \Delta]| \le C_H \frac{\gamma^3}{N}$ via coordinate replacement. -/
theorem abs_integral_roundLinearNoise_mul_roundNonlinearIncr_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2
          ∂(stationaryRoundLaw obj noise N H γ)| ≤
        C * (γ ^ 3 / (N : ℝ)) := by
  have hL : 0 < obj.L := obj.L_pos
  have ha : 0 < obj.a := obj.a_pos
  refine ⟨(H : ℝ) ^ 2 * (obj.L + obj.a) * noise.σ ^ 2,
    by have := noise.σ_nonneg; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγL : γ * obj.L ≤ 1 := gamma_mul_L_le_one obj (by omega) hγ0.le hγ_stat
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0.le
  let ν := stationaryRoundLaw obj noise N H γ
  let π := stationaryLaw obj noise N H γ
  let R : ZeroSumState N → NoiseArray N H → ℝ :=
    fun z ω ↦ roundNonlinearIncr obj γ z ω - incrLeadTerm obj H γ z.1
  have hR_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ R p.1 p.2) :=
    (continuous_roundNonlinearIncr obj γ).sub
      ((continuous_incrLeadTerm obj H γ).comp (continuous_fst.comp continuous_fst))
  have hR_cont_z : ∀ z : ZeroSumState N, Continuous (R z) := fun z ↦
    hR_cont.comp (continuous_const.prodMk continuous_id)
  have hΔ₀_orth : ∫ p, roundLinearNoise obj γ p.2 * incrLeadTerm obj H γ p.1.1 ∂ν = 0 := by
    have heq : (fun p : ZeroSumState N × NoiseArray N H ↦
          roundLinearNoise obj γ p.2 * incrLeadTerm obj H γ p.1.1) =
        fun p ↦ incrLeadTerm obj H γ p.1.1 * roundLinearNoise obj γ p.2 := by
      ext p; ring
    rw [heq, integral_fst_mul_noise_eq obj noise γ
      (g₁ := fun z : ZeroSumState N ↦ incrLeadTerm obj H γ z.1)
      ((continuous_incrLeadTerm obj H γ).comp continuous_fst)
      (continuous_roundLinearNoise obj γ),
      integral_roundLinearNoise_noiseProductLaw, mul_zero]
  have hswap : ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν =
      ∫ p, roundLinearNoise obj γ p.2 * R p.1 p.2 ∂ν := by
    have hid : (fun p : ZeroSumState N × NoiseArray N H ↦
          roundLinearNoise obj γ p.2 * R p.1 p.2) =
        fun p ↦ roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 -
          roundLinearNoise obj γ p.2 * incrLeadTerm obj H γ p.1.1 := by
      ext p; dsimp only [R]; ring
    have hi1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (((continuous_roundLinearNoise obj γ).comp continuous_snd).mul
          (continuous_roundNonlinearIncr obj γ))
    have hi2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        roundLinearNoise obj γ p.2 * incrLeadTerm obj H γ p.1.1) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (((continuous_roundLinearNoise obj γ).comp continuous_snd).mul
          ((continuous_incrLeadTerm obj H γ).comp (continuous_fst.comp continuous_fst)))
    rw [hid, integral_sub hi1 hi2, hΔ₀_orth, sub_zero]
  have hz_bound : ∀ z : ZeroSumState N,
      |∫ ω, roundLinearNoise obj γ ω * R z ω ∂(noiseProductLaw N H noise)| ≤
        (H : ℝ) ^ 2 * (obj.L + obj.a) * noise.σ ^ 2 * (γ ^ 3 / (N : ℝ)) := fun z ↦ by
    let α : Fin N × Fin H → ℝ :=
      fun i ↦ -(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - i.2.1))
    have hη_lin : (fun ω : NoiseArray N H ↦ roundLinearNoise obj γ ω * R z ω) =
        fun ω ↦ ∑ i : Fin N × Fin H, α i * (ω i * R z ω) := by
      ext ω
      rw [roundLinearNoise_eq_linear, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [α]; ring
    have hi_int : ∀ i : Fin N × Fin H, Integrable
        (fun ω : NoiseArray N H ↦ α i * (ω i * R z ω)) (noiseProductLaw N H noise) := fun i ↦
      integrable_noiseProductLaw_of_continuous noise
        (continuous_const.mul ((continuous_apply i).mul (hR_cont_z z)))
    have hcoord : ∀ i : Fin N × Fin H,
        |∫ ω, ω i * R z ω ∂(noiseProductLaw N H noise)| ≤
          (H : ℝ) * (obj.L + obj.a) * (γ ^ 2 / (N : ℝ)) * noise.σ ^ 2 := fun i ↦
      abs_integral_coord_mul_le_of_update noise i (hR_cont_z z) fun ω ↦
        abs_roundNonlinearIncr_sub_lead_update_le obj hN_pos (by omega) hγ0.le hγL hγ_stat z ω i
    have hα_le : ∀ i : Fin N × Fin H, |α i| ≤ γ / (N : ℝ) := fun i ↦ by
      dsimp only [α]
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos hγ0, abs_of_pos (inv_pos.mpr hN0),
        abs_of_nonneg (pow_nonneg hlam0 _)]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hlam0 hlam1)).trans_eq
        (by ring)
    rw [hη_lin, integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    calc |∑ i : Fin N × Fin H, ∫ ω, α i * (ω i * R z ω) ∂(noiseProductLaw N H noise)|
        ≤ ∑ i : Fin N × Fin H,
            |∫ ω, α i * (ω i * R z ω) ∂(noiseProductLaw N H noise)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N × Fin H,
            |α i| * |∫ ω, ω i * R z ω ∂(noiseProductLaw N H noise)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_const_mul, abs_mul]
      _ ≤ ∑ _i : Fin N × Fin H, (γ / (N : ℝ)) *
            ((H : ℝ) * (obj.L + obj.a) * (γ ^ 2 / (N : ℝ)) * noise.σ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (hα_le i) (hcoord i)
            (abs_nonneg _) (by positivity)
      _ = ((N : ℝ) * (H : ℝ)) * ((γ / (N : ℝ)) *
            ((H : ℝ) * (obj.L + obj.a) * (γ ^ 2 / (N : ℝ)) * noise.σ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      _ = (H : ℝ) ^ 2 * (obj.L + obj.a) * noise.σ ^ 2 * (γ ^ 3 / (N : ℝ)) := by
          field_simp [hN0.ne']
  have hprod_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
      roundLinearNoise obj γ p.2 * R p.1 p.2) :=
    ((continuous_roundLinearNoise obj γ).comp continuous_snd).mul hR_cont
  rw [hswap, integral_stationaryRoundLaw_fubini obj noise hprod_cont]
  have hnorm : |∫ z, (∫ ω, roundLinearNoise obj γ ω * R z ω ∂(noiseProductLaw N H noise)) ∂π| ≤
      ∫ z, |∫ ω, roundLinearNoise obj γ ω * R z ω ∂(noiseProductLaw N H noise)| ∂π := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun z ↦ ∫ ω, roundLinearNoise obj γ ω * R z ω ∂(noiseProductLaw N H noise))
  have hprod_int : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      roundLinearNoise obj γ p.2 * R p.1 p.2)
      ((stationaryLaw obj noise N H γ).prod (noiseProductLaw N H noise)) :=
    stationaryRoundLaw_def obj noise N H γ ▸
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hprod_cont
  have hint_z : Integrable
      (fun z ↦ ∫ ω, roundLinearNoise obj γ ω * R z ω ∂(noiseProductLaw N H noise)) π :=
    hprod_int.integral_prod_left
  refine hnorm.trans ((integral_mono_ae hint_z.norm (integrable_const _)
    (.of_forall hz_bound)).trans_eq (by simp))

end SharpCovariances

section SharpSecondMomentExpansion

/-- Sharp stationary global second-moment expansion:
there exists $C_H \ge 0$ independent of $N$ and $\gamma$ such that
$\left|M_2 - \frac{\sigma^2}{2 a}\frac{\gamma}{N}\right| \le C_H r_{\gamma,N}$
for all $N \ge 2$ and $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$. -/
theorem stationaryMoment_two_expansion (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |stationaryMoment obj noise N H γ 2 - noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))| ≤
        C * remScale γ N := by
  obtain ⟨C_xΔ, hCxΔ0, hCxΔ⟩ := abs_integral_fst_mul_roundNonlinearIncr_le obj noise hH
  obtain ⟨C_ηΔ, hCηΔ0, hCηΔ⟩ := abs_integral_roundLinearNoise_mul_roundNonlinearIncr_le obj noise hH
  obtain ⟨C_Δ2, hCΔ20, hCΔ2⟩ := roundNonlinearIncr_sq_moment_le obj noise hH
  have ha : 0 < obj.a := obj.a_pos
  let C_nl : ℝ := (2 * C_xΔ + 2 * C_ηΔ + C_Δ2) / obj.a
  refine ⟨C_nl + (2 / 7 : ℝ) * noise.σ ^ 2,
    by dsimp only [C_nl]; have := noise.σ_nonneg; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hρ0 : 0 ≤ roundLinearFactor obj H γ := roundLinearFactor_nonneg obj (by omega) hγ_stat
  have hρ1 : roundLinearFactor obj H γ ≤ 1 :=
    roundLinearFactor_le_one obj H hγ0.le (by omega) hγ_stat
  let ν := stationaryRoundLaw obj noise N H γ
  have hden_ge : obj.a * γ ≤ 1 - (roundLinearFactor obj H γ) ^ 2 :=
    one_sub_roundLinearFactor_sq_ge obj (by omega) hγ0.le hγ_stat
  have hden_pos : 0 < 1 - (roundLinearFactor obj H γ) ^ 2 := by
    have : 0 < obj.a * γ := mul_pos ha hγ0
    linarith
  have hbal := one_sub_roundLinearFactor_sq_mul_stationaryMoment_two obj noise hN hH hγ0 hγ_stat
  have hdiff_eq : (1 - (roundLinearFactor obj H γ) ^ 2) *
        (stationaryMoment obj noise N H γ 2 - linSecondMoment obj noise N H γ) =
      2 * roundLinearFactor obj H γ * ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
        2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
        ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν := by
    rw [linSecondMoment_def, mul_sub, mul_div_cancel₀ _ hden_pos.ne']
    linarith
  have h1 : |2 * roundLinearFactor obj H γ *
        ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν| ≤
      2 * C_xΔ * (γ * remScale γ N) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hρ0]
    have h2ρ : 2 * roundLinearFactor obj H γ ≤ 2 := by linarith
    calc 2 * roundLinearFactor obj H γ * |∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν|
        ≤ 2 * (C_xΔ * (γ * remScale γ N)) :=
          mul_le_mul h2ρ (hCxΔ hN hγ0 hγ) (abs_nonneg _) (by norm_num)
      _ = 2 * C_xΔ * (γ * remScale γ N) := by ring
  have h2 : |2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν| ≤
      2 * C_ηΔ * (γ * remScale γ N) := by
    have hγ3 : γ ^ 3 / (N : ℝ) ≤ γ * remScale γ N := by
      rw [remScale_def]
      have hmul : γ * (γ ^ 2 / (N : ℝ) + γ ^ 3) = γ ^ 3 / (N : ℝ) + γ ^ 4 := by ring
      linarith [pow_nonneg hγ0.le 4]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle := (hCηΔ hN hγ0 hγ).trans (mul_le_mul_of_nonneg_left hγ3 hCηΔ0)
    linarith
  have h3 : |∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν| ≤
      C_Δ2 * (γ * remScale γ N) := by
    have hnn : 0 ≤ ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν :=
      integral_nonneg fun p ↦ sq_nonneg _
    have hγ4 : γ ^ 4 ≤ γ * remScale γ N := by
      rw [remScale_def]
      have hmul : γ * (γ ^ 2 / (N : ℝ) + γ ^ 3) = γ ^ 3 / (N : ℝ) + γ ^ 4 := by ring
      linarith [show 0 ≤ γ ^ 3 / (N : ℝ) by positivity]
    rw [abs_of_nonneg hnn]
    exact (hCΔ2 hN hγ0 hγ).trans (mul_le_mul_of_nonneg_left hγ4 hCΔ20)
  have hrhs : (1 - (roundLinearFactor obj H γ) ^ 2) *
        |stationaryMoment obj noise N H γ 2 - linSecondMoment obj noise N H γ| ≤
      (2 * C_xΔ + 2 * C_ηΔ + C_Δ2) * (γ * remScale γ N) := by
    rw [← abs_of_pos hden_pos, ← abs_mul, hdiff_eq]
    calc |2 * roundLinearFactor obj H γ *
              ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
            2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν +
            ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν|
        ≤ |2 * roundLinearFactor obj H γ *
              ∫ p, p.1.1 * roundNonlinearIncr obj γ p.1 p.2 ∂ν| +
            |2 * ∫ p, roundLinearNoise obj γ p.2 * roundNonlinearIncr obj γ p.1 p.2 ∂ν| +
            |∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂ν| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have hM2_lin : |stationaryMoment obj noise N H γ 2 - linSecondMoment obj noise N H γ| ≤
      C_nl * remScale γ N := by
    have hleft : obj.a * γ * |stationaryMoment obj noise N H γ 2 -
          linSecondMoment obj noise N H γ| ≤
        (2 * C_xΔ + 2 * C_ηΔ + C_Δ2) * (γ * remScale γ N) :=
      (mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)).trans hrhs
    refine le_of_mul_le_mul_left (hleft.trans_eq ?_) (mul_pos ha hγ0)
    dsimp only [C_nl]
    field_simp [ha.ne']
  have hlin_err : |linSecondMoment obj noise N H γ -
        noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))| ≤
      (2 / 7 : ℝ) * noise.σ ^ 2 * remScale γ N := by
    have hγ2N : γ ^ 2 / (N : ℝ) ≤ remScale γ N := by
      rw [remScale_def]
      linarith [pow_nonneg hγ0.le 3]
    exact (abs_linSecondMoment_sub_le obj noise hN_pos (by omega) hγ0 hγ_stat).trans
      (mul_le_mul_of_nonneg_left hγ2N (by have := noise.σ_nonneg; positivity))
  calc |stationaryMoment obj noise N H γ 2 - noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))|
      ≤ |stationaryMoment obj noise N H γ 2 - linSecondMoment obj noise N H γ| +
          |linSecondMoment obj noise N H γ - noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))| :=
        abs_sub_le _ _ _
    _ ≤ C_nl * remScale γ N + (2 / 7 : ℝ) * noise.σ ^ 2 * remScale γ N :=
        add_le_add hM2_lin hlin_err
    _ = _ := by ring

end SharpSecondMomentExpansion

end Papers.arxiv_2608_26765
