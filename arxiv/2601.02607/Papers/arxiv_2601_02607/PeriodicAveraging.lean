module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.PeriodicStability
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Closed-Loop Split-Filter Averaging Theorem and Ultimate Bounds (Theorem 1)

Formalization under standard Lean axioms of Section 4 (Theorem 1, repaired
`\eqref{vasco}` and `\eqref{eq:output1}`–`\eqref{eq:output3}`) and the Section 5 parameter
instantiation of Muchave, Coutinho, Oliveira, and Krstić (`arXiv:2601.02607v1`), *Extremum
Seeking Control for Wave-PDE Actuation with Distributed Effects*.

## Main declarations

- `Papers.arxiv_2601_02607.exists_nonResonantFreq_gt`:
  arbitrarily large non-resonant probing frequencies (`\eqref{eq:probing_frequencies}`).
- `Papers.arxiv_2601_02607.nonResonantFreqFilter_neBot`:
  non-botness of the non-resonant high-frequency filter `atTop ⊓ 𝓟 {ω | IsNonResonantFreq D ω}`.
- `Papers.arxiv_2601_02607.theorem1_splitFilter_local_exp_stable_and_ultimate_bounds`:
  for any cutoff `4 * (-D * (K * H)) < c`, constructs $\bar{\omega} > 0$, $r_{\mathrm{init}} > 0$,
  $\kappa > 0$, and $\rho > 0$ such that every non-resonant $\omega > \bar{\omega}$ admits a
  unique unit-ball $\Pi$-periodic global orbit of `IsGlobalClosedLoopSplitESC` satisfying the
  $O(1/\omega)$ bounds (`\eqref{vasco}`, `\eqref{eq:output8}`), and every closed-loop solution of
  `IsClosedLoopSplitESC` initialized within `r_init` converges exponentially to that periodic orbit
  and satisfies explicit guarded `Filter.limsup` ultimate bounds for
  $\hat{\theta}(t) - \Theta^\ast/D$, $\theta(t) - \Theta^\ast/D$, $\Theta(t) - \Theta^\ast$, and
  $y(t) - y^\ast$ (`\eqref{eq:output1}`–`\eqref{eq:output3}`).
- `Papers.arxiv_2601_02607.theorem1_splitFilter_exists_cutoff`:
  existential cutoff version (`∃ c > 0, ...`) matching Theorem 1's statement.
- `Papers.arxiv_2601_02607.splitFilter_fixedAmplitude_invFreq_isBigO`:
  `Asymptotics.IsBigO` ultimate-bound orders along `atTop ⊓ 𝓟 {ω | IsNonResonantFreq D ω}`.
- `Papers.arxiv_2601_02607.section5_splitFilter_closedLoop_witness`:
  instantiation on the Section 5 parameters ($D=1, K=0.1, H=-2, c=10, c_0=0.5, a=0.1$).

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 4 (`\label{teor}`, `\eqref{vasco}`, `\eqref{eq:output1}`–`\eqref{eq:output8}`) and
  Section 5 (`\ref{sec:results}`).

## Formalization Notes

- Incorporates the split-filter boundary damping repair, the $L^2$ periodic-orbit norm
  (`\eqref{vasco}`), and the equilibrium boundary offset $\Theta^\ast / D$ (`\eqref{eq:output1}`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-- Existence of arbitrarily large non-resonant probing frequencies satisfying
`IsNonResonantFreq D ω` (`\eqref{eq:probing_frequencies}`) whenever $D > 0$. -/
theorem exists_nonResonantFreq_gt {D : ℝ} (hD : 0 < D) (ω₀ : ℝ) :
    ∃ ω > ω₀, IsNonResonantFreq D ω := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (ω₀ * D / Real.pi))
  have hn0 : ω₀ * D / Real.pi < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hωPos : 0 < ((n : ℝ) + 1 / 2) * Real.pi / D := by positivity
  have hωGt : ω₀ < ((n : ℝ) + 1 / 2) * Real.pi / D := by
    rw [lt_div_iff₀ hD]
    have hm := (div_lt_iff₀ Real.pi_pos).mp hn0
    linarith [Real.pi_pos]
  have hMul : (((n : ℝ) + 1 / 2) * Real.pi / D) * D = Real.pi / 2 + (n : ℝ) * Real.pi := by
    field_simp [hD.ne']; ring
  have hcos : Real.cos ((((n : ℝ) + 1 / 2) * Real.pi / D) * D) = 0 := by
    rw [hMul, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]; ring
  have hsin : Real.sin ((((n : ℝ) + 1 / 2) * Real.pi / D) * D) ≠ 0 := by
    intro h0
    have h1 := Real.sin_sq_add_cos_sq ((((n : ℝ) + 1 / 2) * Real.pi / D) * D)
    rw [h0, hcos] at h1
    norm_num at h1
  exact ⟨((n : ℝ) + 1 / 2) * Real.pi / D, hωGt,
    (isNonResonantFreq_iff_sin_ne_zero hD hωPos).mpr hsin⟩

/-- For $D > 0$, the non-resonant high-frequency filter
`atTop ⊓ 𝓟 {ω : ℝ | IsNonResonantFreq D ω}` is non-bot. -/
theorem nonResonantFreqFilter_neBot {D : ℝ} (hD : 0 < D) :
    (atTop ⊓ 𝓟 {ω : ℝ | IsNonResonantFreq D ω}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨M, hM⟩ := mem_atTop_sets.mp hs
  obtain ⟨ω, hωGt, hFreq⟩ := exists_nonResonantFreq_gt hD M
  exact ⟨ω, hM ω hωGt.le, hFreq⟩

private lemma tendsto_abs_zero_of_exp_decay {f : ℝ → ℝ} {C ρ : ℝ} (hρ : 0 < ρ)
    (hBound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (-ρ * t)) :
    Tendsto f atTop (𝓝 0) := by
  have hNeg : Tendsto (fun t : ℝ ↦ -ρ * t) atTop atBot :=
    Filter.tendsto_atBot.mpr fun B ↦ Filter.eventually_atTop.mpr
      ⟨-B / ρ, fun t ht ↦ by have := (div_le_iff₀ hρ).mp ht; linarith⟩
  have hRhs : Tendsto (fun t ↦ C * Real.exp (-ρ * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hNeg).const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hBound t ht)
    hRhs)

/-- **Theorem 1 for the repaired split-filter closed-loop ESC system**:
for $D > 0$, $a \ne 0$, $c_0 > 0$, $K > 0$, $H < 0$, and filter cutoff $c > 4 (-D K H)$,
there exist $\bar{\omega} > 0$, perturbation radius $r_{\mathrm{init}} > 0$, $\kappa > 0$, and
decay rate $\rho > 0$ such that for every non-resonant $\omega > \bar{\omega}$:
1. There exists a $\Pi$-periodic global solution $(\alpha^\Pi, \theta^\Pi, \Theta^\Pi, \xi^\Pi)$
   of `IsGlobalClosedLoopSplitESC` (unique in the closed unit ball of $(Z, \xi)$) satisfying
   the $O(1/\omega)$ state norm bound (`\eqref{vasco}`) and boundary estimate offset bound
   $|\hat{\theta}^\Pi(t) - \Theta^\ast / D| \le M_{\mathrm{orb}} / \omega$ (`\eqref{eq:output8}`).
2. Every closed-loop split-filter solution $(\alpha, \theta, \Theta, \xi)$ initialized within
   `splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 ≤ r_init` converges exponentially to the
   periodic orbit and satisfies the guarded `Filter.limsup` ultimate bounds
   (`\eqref{eq:output1}`–`\eqref{eq:output3}`, `\eqref{eq:output8}`). -/
theorem theorem1_splitFilter_local_exp_stable_and_ultimate_bounds
    {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hcCutoff : 4 * (-D * (K * H)) < c) :
    let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hcCutoff
    ∃ ωBar > 0, ∃ r_init > 0, ∃ κ > 0, ∃ ρ > 0,
      ∀ {ω : ℝ}, ωBar < ω → IsNonResonantFreq D ω →
        ∃ (αPi : ℝ → ℝ → ℝ) (θPi ΘPi ξPi : ℝ → ℝ),
          IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi ∧
          (∀ x, Function.Periodic (αPi x) (ODE.ditherPeriod ω)) ∧
          Function.Periodic θPi (ODE.ditherPeriod ω) ∧
          Function.Periodic ΘPi (ODE.ditherPeriod ω) ∧
          Function.Periodic ξPi (ODE.ditherPeriod ω) ∧
          (∀ t, (vartheta a ω thetaStar ΘPi t ^ 2 +
            (∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2) +
            ξPi t ^ 2) ^ (1 / 2 : ℝ) ≤ P.M_orb / ω) ∧
          (∀ t, |thetaHat D a ω θPi t - thetaStar / D| ≤ P.M_orb / ω) ∧
          (∀ (α' : ℝ → ℝ → ℝ) (θ' Θ' ξ' : ℝ → ℝ),
            IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α' θ' Θ' ξ' →
            (∀ x, Function.Periodic (α' x) (ODE.ditherPeriod ω)) →
            Function.Periodic θ' (ODE.ditherPeriod ω) →
            Function.Periodic Θ' (ODE.ditherPeriod ω) →
            Function.Periodic ξ' (ODE.ditherPeriod ω) →
            (∀ t, |backsteppingZ D c₀ (vartheta a ω thetaStar Θ')
                (fun x s ↦ deriv (alphaBar D a ω α' x) s) t| ≤ 1 ∧ |ξ' t| ≤ 1) →
            (∀ t, ξ' t = ξPi t) ∧ (∀ t, Θ' t = ΘPi t) ∧ (∀ t, θ' t = θPi t) ∧
              (∀ x ∈ Icc (0 : ℝ) D, ∀ t, α' x t = αPi x t)) ∧
          (∀ {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ},
            IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ →
            splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 ≤ r_init →
            (∀ t ≥ 0, splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t ≤
              κ * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 * Real.exp (-ρ * t)) ∧
            (∀ t ≥ 0, |Θ t - ΘPi t| ≤
              Real.sqrt (κ * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0) *
                Real.exp (-(ρ / 2) * t)) ∧
            (∀ t ≥ 0, |θ t - θPi t| ≤
              (1 / D + Real.sqrt D) *
                Real.sqrt (κ * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0) *
                Real.exp (-(ρ / 2) * t)) ∧
            Tendsto (fun t ↦ vartheta a ω thetaStar Θ t - vartheta a ω thetaStar ΘPi t)
              atTop (𝓝 0) ∧
            Tendsto (fun t ↦ θ t - θPi t) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ thetaHat D a ω θ t - thetaHat D a ω θPi t) atTop (𝓝 0) ∧
            ODE.HasGuardedLimsupAbsLe (fun t ↦ thetaHat D a ω θ t - thetaStar / D)
              (P.M_orb / ω) ∧
            ODE.HasGuardedLimsupAbsLe (fun t ↦ θ t - thetaStar / D)
              (|a| * ω * |Real.cot (ω * D)| + P.M_orb / ω) ∧
            ODE.HasGuardedLimsupAbsLe (fun t ↦ Θ t - thetaStar) (P.M_orb / ω + |a|) ∧
            ODE.HasGuardedLimsupAbsLe (fun t ↦ staticMap yStar thetaStar H (Θ t) - yStar)
              ((|H| / 2) * (P.M_orb / ω + |a|) ^ 2) ∧
            ODE.HasGuardedLimsupAbsLe (fun t ↦ staticMap yStar thetaStar H (Θ t) - yStar)
              (|H| * ((P.M_orb / ω) ^ 2 + a ^ 2))) := by
  intro P
  have hKH : 0 < -K * H := (mul_pos (neg_pos.mpr hH) hK).trans_eq (by ring)
  have hcPos : 0 < c := lt_trans (by nlinarith only [hD, hKH]) hcCutoff
  obtain ⟨ωBar_stab, hωStabPos, r_init, hrInitPos, κ, hκPos, ρ, hρPos, hStab⟩ :=
    local_exp_stable_closedLoopSplitESC
      (yStar := yStar) (thetaStar := thetaStar) hD ha hc₀ hcPos hK hH
  let M_ζ := ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹
  let C_pi := max 1 (2 * D ^ 2 * (c₀ + 1) * M_ζ + D + 2 * D * M_ζ)
  let ωBar := max P.ωBar_orb (max ωBar_stab (C_pi * P.M_orb))
  have hωBarPos : 0 < ωBar := lt_of_lt_of_le P.hω_pos (le_max_left _ _)
  refine ⟨ωBar, hωBarPos, r_init, hrInitPos, κ, hκPos, ρ, hρPos, ?_⟩
  intro ω hωGt hFreq
  have hωOrb : P.ωBar_orb < ω := (le_max_left _ _).trans_lt hωGt
  have hωStabLt : ωBar_stab < ω := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hωGt
  have hωCpi : C_pi * P.M_orb < ω := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hωGt
  have hωPos : 0 < ω := P.hω_pos.trans hωOrb
  obtain ⟨αPi, θPi, ΘPi, ξPi, hGlPi, hαPer, hθPer, hΘPer, hξPer, hL2Bnd, hθHatBnd, hUniq⟩ :=
    exists_periodic_closedLoopSplitESC hD ha hc₀ hK hH hcCutoff hωOrb hFreq
  have hIntNn (t : ℝ) : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2 :=
    intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
  have hϑPiLe (t : ℝ) : |vartheta a ω thetaStar ΘPi t| ≤ P.M_orb / ω := by
    have hSq : vartheta a ω thetaStar ΘPi t ^ 2 ≤
        vartheta a ω thetaStar ΘPi t ^ 2 +
          (∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2) + ξPi t ^ 2 := by
      linarith only [hIntNn t, sq_nonneg (ξPi t)]
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    refine (Real.sqrt_le_sqrt hSq).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact hL2Bnd t
  have hξPiLe (t : ℝ) : |ξPi t| ≤ P.M_orb / ω := by
    have hSq : ξPi t ^ 2 ≤
        vartheta a ω thetaStar ΘPi t ^ 2 +
          (∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t ^ 2) + ξPi t ^ 2 := by
      linarith only [hIntNn t, sq_nonneg (vartheta a ω thetaStar ΘPi t)]
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    refine (Real.sqrt_le_sqrt hSq).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact hL2Bnd t
  have hCpiLe : C_pi * (P.M_orb / ω) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hωPos]
    exact hωCpi.le
  have hStatePi := periodicOrbit_state_bounds_of_bounded hD hc₀ hωPos
    (div_nonneg P.hM_pos.le hωPos.le) hGlPi hαPer hξPer hξPiLe hϑPiLe
  have hPiBdd : ∀ t ≥ 0, |vartheta a ω thetaStar ΘPi t| ≤ 1 ∧
      |backsteppingZ D c₀ (vartheta a ω thetaStar ΘPi)
          (fun x s ↦ deriv (alphaBar D a ω αPi x) s) t - vartheta a ω thetaStar ΘPi t| ≤ 1 ∧
      |∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t| ≤ 1 ∧
      |D * ξPi t - ∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t| ≤ 1 := fun t _ ↦
    ⟨(hStatePi t).1.trans hCpiLe, (hStatePi t).2.1.trans hCpiLe,
      (hStatePi t).2.2.1.trans hCpiLe, (hStatePi t).2.2.2.trans hCpiLe⟩
  refine ⟨αPi, θPi, ΘPi, ξPi, hGlPi, hαPer, hθPer, hΘPer, hξPer, hL2Bnd, hθHatBnd, hUniq, ?_⟩
  intro α θ Θ ξ hCls hInit0
  have hExp := hStab hωStabLt hFreq hGlPi hPiBdd hCls hInit0
  set E0 := splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0
  have hE0nn : 0 ≤ E0 := splitPerturbationEnergy_nonneg hD.le α αPi Θ ΘPi ξ ξPi 0
  have hExpSqrt {t : ℝ} (ht : 0 ≤ t) :
      Real.sqrt (splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t) ≤
        Real.sqrt (κ * E0) * Real.exp (-(ρ / 2) * t) := by
    have hSq : κ * E0 * Real.exp (-ρ * t) =
        (Real.sqrt (κ * E0) * Real.exp (-(ρ / 2) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hκPos.le hE0nn), sq (Real.exp _), ← Real.exp_add,
        show -(ρ / 2) * t + -(ρ / 2) * t = -ρ * t by ring]
    exact (Real.sqrt_le_sqrt (hExp t ht)).trans_eq
      (hSq ▸ Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
  have hΘDecay {t : ℝ} (ht : 0 ≤ t) :
      |Θ t - ΘPi t| ≤ Real.sqrt (κ * E0) * Real.exp (-(ρ / 2) * t) := by
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun z ↦ α z t - αPi z t) y ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ y in (0 : ℝ)..D, deriv (fun s ↦ α y s - αPi y s) t ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hLe : (Θ t - ΘPi t) ^ 2 ≤ splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t := by
      rw [splitPerturbationEnergy_apply]
      linarith only [h1, h2, sq_nonneg (ξ t - ξPi t)]
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact (Real.sqrt_le_sqrt hLe).trans (hExpSqrt ht)
  have hθDecay {t : ℝ} (ht : 0 ≤ t) :
      |θ t - θPi t| ≤ (1 / D + Real.sqrt D) * Real.sqrt (κ * E0) * Real.exp (-(ρ / 2) * t) := by
    have hb := abs_theta_sub_thetaPi_le_const_mul_sqrt hD hFreq hCls hGlPi ht
    have hcNn : 0 ≤ 1 / D + Real.sqrt D :=
      add_nonneg (div_nonneg zero_le_one hD.le) (Real.sqrt_nonneg _)
    exact (hb.trans (mul_le_mul_of_nonneg_left (hExpSqrt ht) hcNn)).trans_eq (by ring)
  have hϑLim :
      Tendsto (fun t ↦ vartheta a ω thetaStar Θ t - vartheta a ω thetaStar ΘPi t) atTop (𝓝 0) := by
    have heq : (fun t ↦ vartheta a ω thetaStar Θ t - vartheta a ω thetaStar ΘPi t) =
        fun t ↦ Θ t - ΘPi t := funext fun t ↦ by simp only [vartheta_apply, capThetaHat_apply]; ring
    rw [heq]
    exact tendsto_abs_zero_of_exp_decay (half_pos hρPos) fun t ht ↦ hΘDecay ht
  have hθLim : Tendsto (fun t ↦ θ t - θPi t) atTop (𝓝 0) :=
    tendsto_abs_zero_of_exp_decay (half_pos hρPos) fun t ht ↦ hθDecay ht
  have hθHatLim : Tendsto (fun t ↦ thetaHat D a ω θ t - thetaHat D a ω θPi t) atTop (𝓝 0) := by
    have heq : (fun t ↦ thetaHat D a ω θ t - thetaHat D a ω θPi t) = fun t ↦ θ t - θPi t :=
      funext fun t ↦ by simp only [thetaHat_apply]; ring
    rw [heq]
    exact hθLim
  have hLimθHat : ODE.HasGuardedLimsupAbsLe (fun t ↦ thetaHat D a ω θ t - thetaStar / D)
      (P.M_orb / ω) :=
    ODE.hasGuardedLimsupAbsLe_of_tendsto_sub_zero
      (by simpa only [sub_sub_sub_cancel_right] using hθHatLim)
      (ODE.hasGuardedLimsupAbsLe_of_eventually_le (Eventually.of_forall hθHatBnd))
  have hPiθBnd (t : ℝ) : |θPi t - thetaStar / D| ≤ |a| * ω * |Real.cot (ω * D)| + P.M_orb / ω := by
    rw [show θPi t - thetaStar / D = (thetaHat D a ω θPi t - thetaStar / D) +
        perturbationSignal D a ω t by simp only [thetaHat_apply]; ring]
    exact (abs_add_le _ _).trans
      ((add_le_add (hθHatBnd t) (abs_perturbationSignal_le hωPos a t)).trans_eq (by ring))
  have hLimθ : ODE.HasGuardedLimsupAbsLe (fun t ↦ θ t - thetaStar / D)
      (|a| * ω * |Real.cot (ω * D)| + P.M_orb / ω) :=
    ODE.hasGuardedLimsupAbsLe_of_tendsto_sub_zero
      (by simpa only [sub_sub_sub_cancel_right] using hθLim)
      (ODE.hasGuardedLimsupAbsLe_of_eventually_le (Eventually.of_forall hPiθBnd))
  have hLimΘ : ODE.HasGuardedLimsupAbsLe (fun t ↦ Θ t - thetaStar) (P.M_orb / ω + |a|) := by
    have heq : (fun t ↦ Θ t - thetaStar) =
        fun t ↦ vartheta a ω thetaStar Θ t + ODE.sinusoidalDither a ω t :=
      funext fun t ↦ (vartheta_add_dither_eq a ω thetaStar Θ t).symm
    rw [heq]
    exact ODE.hasGuardedLimsupAbsLe_add_sinusoidalDither hϑLim
      (ODE.hasGuardedLimsupAbsLe_of_eventually_le (Eventually.of_forall hϑPiLe))
  have hLimQ1 : ODE.HasGuardedLimsupAbsLe (fun t ↦ staticMap yStar thetaStar H (Θ t) - yStar)
      ((|H| / 2) * (P.M_orb / ω + |a|) ^ 2) := by
    have heq : (fun t ↦ staticMap yStar thetaStar H (Θ t) - yStar) =
        fun t ↦ ODE.ditheredQuadraticOutput yStar H (vartheta a ω thetaStar Θ t) a ω t - yStar :=
      funext fun t ↦
        congrArg (· - yStar) (staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t)
    rw [heq]
    exact ODE.hasGuardedLimsupAbsLe_quadratic_dithered hϑLim
      (ODE.hasGuardedLimsupAbsLe_of_eventually_le (Eventually.of_forall hϑPiLe))
  have hLimQ2 : ODE.HasGuardedLimsupAbsLe (fun t ↦ staticMap yStar thetaStar H (Θ t) - yStar)
      (|H| * ((P.M_orb / ω) ^ 2 + a ^ 2)) := by
    have heq : (fun t ↦ staticMap yStar thetaStar H (Θ t) - yStar) =
        fun t ↦ ODE.ditheredQuadraticOutput yStar H (vartheta a ω thetaStar Θ t) a ω t - yStar :=
      funext fun t ↦
        congrArg (· - yStar) (staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t)
    rw [heq]
    exact ODE.hasGuardedLimsupAbsLe_quadratic_dithered_sq_sum hϑLim
      (ODE.hasGuardedLimsupAbsLe_of_eventually_le (Eventually.of_forall hϑPiLe))
  exact ⟨hExp, fun t ht ↦ hΘDecay ht, fun t ht ↦ hθDecay ht, hϑLim, hθLim, hθHatLim,
    hLimθHat, hLimθ, hLimΘ, hLimQ1, hLimQ2⟩

/-- Existential cutoff formulation of **Theorem 1**: for $D > 0$, $a \ne 0$,
$c_0 > 0$, $K > 0$, and $H < 0$, there exists $c > 0$ (explicitly $4(-DKH) + 1$) satisfying all
periodic-orbit existence, local uniqueness, local exponential stability, and ultimate-bound
conclusions of `theorem1_splitFilter_local_exp_stable_and_ultimate_bounds`. -/
theorem theorem1_splitFilter_exists_cutoff
    {D a c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0) :
    ∃ c > 0, ∃ ωBar > 0, ∃ r_init > 0, ∃ κ > 0, ∃ ρ > 0,
      ∀ {ω : ℝ}, ωBar < ω → IsNonResonantFreq D ω →
        ∃ (αPi : ℝ → ℝ → ℝ) (θPi ΘPi ξPi : ℝ → ℝ),
          IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi ∧
          (∀ x, Function.Periodic (αPi x) (ODE.ditherPeriod ω)) ∧
          Function.Periodic θPi (ODE.ditherPeriod ω) ∧
          Function.Periodic ΘPi (ODE.ditherPeriod ω) ∧
          Function.Periodic ξPi (ODE.ditherPeriod ω) ∧
          (∀ {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ},
            IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ →
            splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 ≤ r_init →
            (∀ t ≥ 0, splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t ≤
              κ * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 * Real.exp (-ρ * t)) ∧
            Tendsto (fun t ↦ vartheta a ω thetaStar Θ t - vartheta a ω thetaStar ΘPi t)
              atTop (𝓝 0) ∧
            Tendsto (fun t ↦ θ t - θPi t) atTop (𝓝 0)) := by
  let c : ℝ := 4 * (-D * (K * H)) + 1
  have hKH : 0 < -K * H := (mul_pos (neg_pos.mpr hH) hK).trans_eq (by ring)
  have hcPos : 0 < c := by dsimp only [c]; nlinarith only [hD, hKH]
  have hcCut : 4 * (-D * (K * H)) < c := by dsimp only [c]; linarith
  obtain ⟨ωBar, hω, r_init, hr, κ, hκ, ρ, hρ, hThm⟩ :=
    theorem1_splitFilter_local_exp_stable_and_ultimate_bounds
      (yStar := yStar) (thetaStar := thetaStar) hD ha hc₀ hK hH hcCut
  refine ⟨c, hcPos, ωBar, hω, r_init, hr, κ, hκ, ρ, hρ, fun hωGt hFreq ↦ ?_⟩
  obtain ⟨αPi, θPi, ΘPi, ξPi, hGlPi, hαPer, hθPer, hΘPer, hξPer, _, _, _, hClsFn⟩ :=
    hThm hωGt hFreq
  exact ⟨αPi, θPi, ΘPi, ξPi, hGlPi, hαPer, hθPer, hΘPer, hξPer, fun hCls hInit ↦
    ⟨(hClsFn hCls hInit).1, (hClsFn hCls hInit).2.2.2.1, (hClsFn hCls hInit).2.2.2.2.1⟩⟩

/-- Asymptotic `Asymptotics.IsBigO` ultimate-bound orders along the non-resonant high-frequency
filter `atTop ⊓ 𝓟 {ω | IsNonResonantFreq D ω}` (`\eqref{eq:output1}`–`\eqref{eq:output3}`,
`\eqref{eq:output8}`). -/
theorem splitFilter_fixedAmplitude_invFreq_isBigO
    {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hK : 0 < K) (hH : H < 0)
    (hcCutoff : 4 * (-D * (K * H)) < c) :
    let l : Filter ℝ := atTop ⊓ 𝓟 {ω : ℝ | IsNonResonantFreq D ω}
    ∃ ωBar > 0, ∃ r_init > 0,
      ∀ {α : ℝ → ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ → ℝ},
        (∀ {ω : ℝ}, ωBar < ω → IsNonResonantFreq D ω →
          IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H (α ω) (θ ω) (Θ ω) (ξ ω) ∧
          ∃ (αPi : ℝ → ℝ → ℝ) (θPi ΘPi ξPi : ℝ → ℝ),
            IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi ∧
            (∀ x, Function.Periodic (αPi x) (ODE.ditherPeriod ω)) ∧
            Function.Periodic θPi (ODE.ditherPeriod ω) ∧
            Function.Periodic ΘPi (ODE.ditherPeriod ω) ∧
            Function.Periodic ξPi (ODE.ditherPeriod ω) ∧
            (∀ t, |backsteppingZ D c₀ (vartheta a ω thetaStar ΘPi)
                (fun x s ↦ deriv (alphaBar D a ω αPi x) s) t| ≤ 1 ∧ |ξPi t| ≤ 1) ∧
            splitPerturbationEnergy D (α ω) αPi (Θ ω) ΘPi (ξ ω) ξPi 0 ≤ r_init) →
        Asymptotics.IsBigO l
          (fun ω ↦ limsup (fun t ↦ |thetaHat D a ω (θ ω) t - thetaStar / D|) atTop)
          (fun ω ↦ 1 / ω) ∧
        Asymptotics.IsBigO l
          (fun ω ↦ limsup (fun t ↦ |θ ω t - thetaStar / D|) atTop)
          (fun ω ↦ |a| * ω * |Real.cot (ω * D)| + 1 / ω) ∧
        Asymptotics.IsBigO l
          (fun ω ↦ limsup (fun t ↦ |Θ ω t - thetaStar|) atTop)
          (fun ω ↦ |a| + 1 / ω) ∧
        Asymptotics.IsBigO l
          (fun ω ↦ limsup (fun t ↦ |staticMap yStar thetaStar H (Θ ω t) - yStar|) atTop)
          (fun ω ↦ a ^ 2 + 1 / ω ^ 2) := by
  intro l
  let P := mkPeriodicOrbitConstants D a c c₀ K yStar thetaStar H hD ha hc₀ hK hH hcCutoff
  obtain ⟨ωBar, hωPos, r_init, hrPos, _, _, _, _, hThm⟩ :=
    theorem1_splitFilter_local_exp_stable_and_ultimate_bounds
      (yStar := yStar) (thetaStar := thetaStar) hD ha hc₀ hK hH hcCutoff
  refine ⟨ωBar, hωPos, r_init, hrPos, ?_⟩
  intro α θ Θ ξ hFam
  have hEv : ∀ᶠ ω in l,
      ODE.HasGuardedLimsupAbsLe (fun t ↦ thetaHat D a ω (θ ω) t - thetaStar / D) (P.M_orb / ω) ∧
      ODE.HasGuardedLimsupAbsLe (fun t ↦ θ ω t - thetaStar / D)
        (|a| * ω * |Real.cot (ω * D)| + P.M_orb / ω) ∧
      ODE.HasGuardedLimsupAbsLe (fun t ↦ Θ ω t - thetaStar) (P.M_orb / ω + |a|) ∧
      ODE.HasGuardedLimsupAbsLe (fun t ↦ staticMap yStar thetaStar H (Θ ω t) - yStar)
        (|H| * ((P.M_orb / ω) ^ 2 + a ^ 2)) ∧
      0 < ω := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_gt_atTop ωBar] with ω hωGt hFreq
    obtain ⟨hCls, αPi', θPi', ΘPi', ξPi', hGl', hα', hθ', hΘ', hξ', hBall', hInit'⟩ :=
      hFam hωGt hFreq
    obtain ⟨αPi, θPi, ΘPi, ξPi, _, _, _, _, _, _, _, hUniq, hClsFn⟩ := hThm hωGt hFreq
    obtain ⟨hξEq, hΘEq, hθEq, hαEq⟩ := hUniq αPi' θPi' ΘPi' ξPi' hGl' hα' hθ' hΘ' hξ' hBall'
    have hE0Eq : splitPerturbationEnergy D (α ω) αPi (Θ ω) ΘPi (ξ ω) ξPi 0 =
        splitPerturbationEnergy D (α ω) αPi' (Θ ω) ΘPi' (ξ ω) ξPi' 0 := by
      have hxEq : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ α ω z 0 - αPi z 0) y ^ 2) =
          ∫ y in (0 : ℝ)..D, deriv (fun z ↦ α ω z 0 - αPi' z 0) y ^ 2 := by
        rw [intervalIntegral.integral_of_le hD.le, intervalIntegral.integral_of_le hD.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hev : (fun z ↦ α ω z 0 - αPi z 0) =ᶠ[𝓝 y] fun z ↦ α ω z 0 - αPi' z 0 :=
          Filter.Eventually.mono (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ by
            dsimp only
            rw [← hαEq z ⟨hz.1.le, hz.2.le⟩ 0]
        rw [hev.deriv_eq]
      have htEq : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ α ω y s - αPi y s) 0 ^ 2) =
          ∫ y in (0 : ℝ)..D, deriv (fun s ↦ α ω y s - αPi' y s) 0 ^ 2 :=
        intervalIntegral.integral_congr fun y hy ↦ by
          have heq : (fun s ↦ α ω y s - αPi y s) = fun s ↦ α ω y s - αPi' y s :=
            funext fun s ↦ by rw [← hαEq y (uIcc_of_le hD.le ▸ hy) s]
          rw [heq]
      simp only [splitPerturbationEnergy_apply, hΘEq 0, hξEq 0, hxEq, htEq]
    have hRes := hClsFn hCls (hE0Eq ▸ hInit')
    exact ⟨hRes.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2, hωPos.trans hωGt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨P.M_orb, hEv.mono fun ω ⟨h1, _, _, _, hω⟩ ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h1.limsup_nonneg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 / ω), mul_one_div]
    exact h1.limsup_le
  · rw [Asymptotics.isBigO_iff]
    refine ⟨max 1 P.M_orb, hEv.mono fun ω ⟨_, h2, _, _, hω⟩ ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h2.limsup_nonneg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |a| * ω * |Real.cot (ω * D)| + 1 / ω)]
    refine h2.limsup_le.trans ?_
    have h1 : 1 ≤ max 1 P.M_orb := le_max_left _ _
    have h2' : P.M_orb ≤ max 1 P.M_orb := le_max_right _ _
    have hm1 : |a| * ω * |Real.cot (ω * D)| ≤ max 1 P.M_orb * (|a| * ω * |Real.cot (ω * D)|) :=
      le_mul_of_one_le_left (by positivity) h1
    have hm2 : P.M_orb / ω ≤ max 1 P.M_orb * (1 / ω) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right h2' hω.le
    linarith [mul_add (max 1 P.M_orb) (|a| * ω * |Real.cot (ω * D)|) (1 / ω)]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨max 1 P.M_orb, hEv.mono fun ω ⟨_, _, h3, _, hω⟩ ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h3.limsup_nonneg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |a| + 1 / ω)]
    refine h3.limsup_le.trans ?_
    have h1 : 1 ≤ max 1 P.M_orb := le_max_left _ _
    have h2' : P.M_orb ≤ max 1 P.M_orb := le_max_right _ _
    have hm1 : |a| ≤ max 1 P.M_orb * |a| := le_mul_of_one_le_left (abs_nonneg _) h1
    have hm2 : P.M_orb / ω ≤ max 1 P.M_orb * (1 / ω) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right h2' hω.le
    linarith [mul_add (max 1 P.M_orb) |a| (1 / ω)]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨|H| * max (P.M_orb ^ 2) 1, hEv.mono fun ω ⟨_, _, _, h4, hω⟩ ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h4.limsup_nonneg, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + 1 / ω ^ 2), mul_assoc]
    refine h4.limsup_le.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg H))
    have h1 : 1 ≤ max (P.M_orb ^ 2) 1 := le_max_right _ _
    have h2' : P.M_orb ^ 2 ≤ max (P.M_orb ^ 2) 1 := le_max_left _ _
    have hm1 : a ^ 2 ≤ max (P.M_orb ^ 2) 1 * a ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h1
    have hm2 : (P.M_orb / ω) ^ 2 ≤ max (P.M_orb ^ 2) 1 * (1 / ω ^ 2) := by
      rw [div_pow, mul_one_div]; exact div_le_div_of_nonneg_right h2' (sq_nonneg ω)
    linarith [mul_add (max (P.M_orb ^ 2) 1) (a ^ 2) (1 / ω ^ 2)]

/-- Instantiation of Theorem 1 and Section 5 simulation parameters
(`\ref{sec:results}`): for $H = -2$, $\Theta^\ast = 2$, $y^\ast = 5$, $D = 1$, $K = 0.1$, $c = 10$,
$a = 0.1$, and $c_0 = 0.5$, the cutoff $4(-DKH) = 0.8 < 10$ holds, Section 5's probing frequency
$\omega = 7.5$ is non-resonant, and `theorem1_splitFilter_local_exp_stable_and_ultimate_bounds`
applies for all non-resonant $\omega > \bar{\omega}$. -/
theorem section5_splitFilter_closedLoop_witness :
    let H : ℝ := -2; let thetaStar : ℝ := 2; let yStar : ℝ := 5
    let D : ℝ := 1; let K : ℝ := 0.1; let c : ℝ := 10
    let a : ℝ := 0.1; let c₀ : ℝ := 0.5
    4 * (-D * (K * H)) < c ∧
      IsNonResonantFreq D 7.5 ∧
      (∀ ω₀ : ℝ, ∃ ω > ω₀, IsNonResonantFreq D ω) ∧
      ∃ ωBar > 0, ∃ r_init > 0, ∃ κ > 0, ∃ ρ > 0,
        ∀ {ω : ℝ}, ωBar < ω → IsNonResonantFreq D ω →
          ∃ (αPi : ℝ → ℝ → ℝ) (θPi ΘPi ξPi : ℝ → ℝ),
            IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi ∧
            (∀ x, Function.Periodic (αPi x) (ODE.ditherPeriod ω)) ∧
            Function.Periodic ξPi (ODE.ditherPeriod ω) ∧
            (∀ {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ},
              IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ →
              splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 ≤ r_init →
              ∀ t ≥ 0, splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t ≤
                κ * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 * Real.exp (-ρ * t)) := by
  dsimp only
  have hS := section5_simulation_params_valid
  have hCut : (4 : ℝ) * (-1 * (0.1 * -2)) < 10 := by norm_num
  obtain ⟨ωBar, hω, r_init, hr, κ, hκ, ρ, hρ, hThm⟩ :=
    theorem1_splitFilter_local_exp_stable_and_ultimate_bounds (D := 1) (a := 0.1) (c := 10)
      (c₀ := 0.5) (K := 0.1) (yStar := 5) (thetaStar := 2) (H := -2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hCut
  refine ⟨hCut, hS.2.2.2.2.2.2.2.2.2.1, fun ω₀ ↦ exists_nonResonantFreq_gt (by norm_num) ω₀,
    ωBar, hω, r_init, hr, κ, hκ, ρ, hρ, fun hωGt hFreq ↦ ?_⟩
  obtain ⟨αPi, θPi, ΘPi, ξPi, hGlPi, hαPer, _, _, hξPer, _, _, _, hClsFn⟩ := hThm hωGt hFreq
  exact ⟨αPi, θPi, ΘPi, ξPi, hGlPi, hαPer, hξPer, fun hCls hInit ↦ (hClsFn hCls hInit).1⟩

end

end Papers.arxiv_2601_02607
