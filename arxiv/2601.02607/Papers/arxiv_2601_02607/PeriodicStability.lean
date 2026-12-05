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

public import Papers.arxiv_2601_02607.PeriodicEnergy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Local Exponential Stability of the Split-Filter Periodic Orbit

Formalization under standard Lean axioms of local exponential stability of the $\Pi$-periodic
split-filter closed-loop orbit (`Papers.arxiv_2601_02607.exists_periodic_closedLoopSplitESC`)
for Section 4 (Theorem 1) of Muchave, Coutinho, Oliveira, and Krstić
(`arXiv:2601.02607v1`), *Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects*.

## Main declarations

- `Papers.arxiv_2601_02607.local_exp_stable_closedLoopSplitESC`: explicit frequency threshold and
  perturbation ball proving exponential convergence to the $\Pi$-periodic orbit via the positive
  spatial-weight wave Lyapunov functional and oscillatory averaging coordinate shift defined in
  `Papers.arxiv_2601_02607.PeriodicEnergy`.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 4 (`\label{teor}`, `\eqref{eq:output6}`–`\eqref{eq:output8}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

private structure SplitStabilityConsts where
  δ_w : ℝ
  C_ξ : ℝ
  M_w : ℝ
  m_ode : ℝ
  M_ode : ℝ
  d2 : ℝ
  d3 : ℝ
  ρ₀ : ℝ
  C_Lsq : ℝ
  C_L : ℝ
  C_Z : ℝ
  C_η : ℝ
  C_ϑ : ℝ
  C_dϑ : ℝ
  L₀ : ℝ
  L₁ : ℝ
  C_rξ : ℝ
  C_dL : ℝ
  r_max : ℝ
  r_V : ℝ
  ε_ode : ℝ
  G_ode : ℝ
  C_state : ℝ
  C_rZ : ℝ
  C_rη : ℝ
  C_rem : ℝ
  ωBar_stab : ℝ
  C_init_L : ℝ
  C_init_V : ℝ
  r_init : ℝ
  C_lo_E : ℝ
  κ : ℝ

private structure SplitStabilitySpecs (D a c c₀ K yStar thetaStar H : ℝ)
    (S : SplitStabilityConsts) : Prop where
  hδw_pos : 0 < S.δ_w
  hδw1 : S.δ_w ≤ 1 / (4 * D)
  hδw2 : S.δ_w ≤ c₀ / (D * (1 + c₀ ^ 2))
  hCξ_pos : 0 < S.C_ξ
  hMw_pos : 0 < S.M_w
  hmOde_pos : 0 < S.m_ode
  hMode_pos : 0 < S.M_ode
  hd2 : 0 < S.d2
  hd3 : 0 < S.d3
  hρ₀ : 0 < S.ρ₀
  hCLsq : 0 ≤ S.C_Lsq
  hCϑ_pos : 0 < S.C_ϑ
  hrmax_pos : 0 < S.r_max
  hrV_pos : 0 < S.r_V
  hGode_nn : 0 ≤ S.G_ode
  hωBar_pos : 0 < S.ωBar_stab
  hCinitL_pos : 0 < S.C_init_L
  hCinitV_pos : 0 < S.C_init_V
  hrinit_pos : 0 < S.r_init
  hCloE_pos : 0 < S.C_lo_E
  hκ_pos : 0 < S.κ
  hδw_def : S.δ_w = min (1 / (4 * D)) (c₀ / (D * (1 + c₀ ^ 2)))
  hCξ_def : S.C_ξ = 1 / (2 * c₀) + S.δ_w * D / 2
  hMw_def : S.M_w = (8 * S.C_ξ + 2) / D
  hmOde_def : S.m_ode = min (-K * H / 2) (D / (2 * c))
  hMode_def : S.M_ode = max (-K * H / 2) (D / (2 * c)) +
    (c ^ 2 / (D * (-D * K * H))) * max 1 ((D / c) ^ 2)
  hd2_def : S.d2 = S.M_w * (c ^ 2 / (2 * D))
  hd3_def : S.d3 = 2 * S.C_ξ + 1
  hρ₀_def : S.ρ₀ = min ((2 / 3) * S.δ_w) (min S.d2 S.d3 / (S.M_w * S.M_ode))
  hCLsq_def : S.C_Lsq = 2 * D ^ 3 * (c₀ ^ 2 + 1)
  hCL_def : S.C_L = Real.sqrt (4 * S.C_Lsq)
  hCZ_def : S.C_Z = 1 / Real.sqrt (S.M_w * S.m_ode)
  hCη_def : S.C_η = 1 / Real.sqrt (S.M_w * S.m_ode)
  hCϑ_def : S.C_ϑ = S.C_Z + S.C_L
  hCdϑ_def : S.C_dϑ = Real.sqrt (4 * D)
  hL₀_def : S.L₀ = oscLipBound a K yStar H 2
  hL₁_def : S.L₁ = oscDerivLipBound a K yStar H 2
  hL0nn : 0 ≤ S.L₀
  hL1nn : 0 ≤ S.L₁
  hCrξ_def : S.C_rξ = 4 * c * S.L₀ * S.C_ϑ
  hCdL_def : S.C_dL = D * S.C_η + D * S.C_rξ + S.C_dϑ
  hrmax_def : S.r_max = max (max S.C_ϑ S.C_L) (max S.C_dϑ S.C_dL)
  hrV_def : S.r_V = (1 / 2) * (1 / S.r_max) ^ 2
  hε_def : S.ε_ode = c ^ 2 / (D * (-D * K * H))
  hGode_def : S.G_ode = max (-K * H + S.ε_ode) (S.ε_ode * (D / c)) +
    max (S.ε_ode * (D / c)) (D / c + S.ε_ode * (D / c) ^ 2)
  hCstate_def : S.C_state = S.C_Z + S.C_η + S.C_L + S.C_dϑ + S.C_dL
  hCrZ_def : S.C_rZ = 4 * D * c * S.L₀ * S.C_ϑ
  hCrη_def : S.C_rη = (4 * c ^ 2 * S.L₀ + 4 * c * S.L₁) * S.C_state
  hCrem_def :
    S.C_rem = 2 * S.C_ξ * S.C_rξ ^ 2 + S.M_w * S.G_ode * (S.C_Z + S.C_η) * (S.C_rZ + S.C_rη)
  hωBar_def : S.ωBar_stab = max 1 (2 * S.C_rem / S.ρ₀ + 1)
  hCinitL_def : S.C_init_L = 1 + Real.sqrt S.C_Lsq
  hCinitV_def : S.C_init_V =
    3 / 4 + S.M_w * S.M_ode * (S.C_init_L ^ 2 + 2 * (1 + (4 * c * S.L₀ * S.C_init_L) ^ 2))
  hrinit_def : S.r_init = min ((1 / S.C_init_L) ^ 2) (S.r_V / S.C_init_V)
  hCloE_def : S.C_lo_E = 2 * S.C_Z ^ 2 + 2 * S.C_L ^ 2 + 4 + 2 * S.C_η ^ 2 + 2 * S.C_rξ ^ 2
  hκ_def : S.κ = S.C_lo_E * S.C_init_V

private def mkSplitStabilityConsts (D a c c₀ K yStar _thetaStar H : ℝ) :
    SplitStabilityConsts :=
  let δ_w := min (1 / (4 * D)) (c₀ / (D * (1 + c₀ ^ 2)))
  let C_ξ := 1 / (2 * c₀) + δ_w * D / 2
  let M_w := (8 * C_ξ + 2) / D
  let m_ode := min (-K * H / 2) (D / (2 * c))
  let M_ode := max (-K * H / 2) (D / (2 * c)) +
    (c ^ 2 / (D * (-D * K * H))) * max 1 ((D / c) ^ 2)
  let d2 := M_w * (c ^ 2 / (2 * D))
  let d3 := 2 * C_ξ + 1
  let ρ₀ := min ((2 / 3) * δ_w) (min d2 d3 / (M_w * M_ode))
  let C_Lsq := 2 * D ^ 3 * (c₀ ^ 2 + 1)
  let C_L := Real.sqrt (4 * C_Lsq)
  let C_Z := 1 / Real.sqrt (M_w * m_ode)
  let C_η := 1 / Real.sqrt (M_w * m_ode)
  let C_ϑ := C_Z + C_L
  let C_dϑ := Real.sqrt (4 * D)
  let L₀ := oscLipBound a K yStar H 2
  let L₁ := oscDerivLipBound a K yStar H 2
  let C_rξ := 4 * c * L₀ * C_ϑ
  let C_dL := D * C_η + D * C_rξ + C_dϑ
  let r_max := max (max C_ϑ C_L) (max C_dϑ C_dL)
  let r_V := (1 / 2) * (1 / r_max) ^ 2
  let ε_ode := c ^ 2 / (D * (-D * K * H))
  let G_ode := max (-K * H + ε_ode) (ε_ode * (D / c)) +
    max (ε_ode * (D / c)) (D / c + ε_ode * (D / c) ^ 2)
  let C_state := C_Z + C_η + C_L + C_dϑ + C_dL
  let C_rZ := 4 * D * c * L₀ * C_ϑ
  let C_rη := (4 * c ^ 2 * L₀ + 4 * c * L₁) * C_state
  let C_rem := 2 * C_ξ * C_rξ ^ 2 + M_w * G_ode * (C_Z + C_η) * (C_rZ + C_rη)
  let ωBar_stab := max 1 (2 * C_rem / ρ₀ + 1)
  let C_init_L := 1 + Real.sqrt C_Lsq
  let C_init_V := 3 / 4 + M_w * M_ode * (C_init_L ^ 2 + 2 * (1 + (4 * c * L₀ * C_init_L) ^ 2))
  let r_init := min ((1 / C_init_L) ^ 2) (r_V / C_init_V)
  let C_lo_E := 2 * C_Z ^ 2 + 2 * C_L ^ 2 + 4 + 2 * C_η ^ 2 + 2 * C_rξ ^ 2
  let κ := C_lo_E * C_init_V
  ⟨δ_w, C_ξ, M_w, m_ode, M_ode, d2, d3, ρ₀, C_Lsq, C_L, C_Z, C_η, C_ϑ, C_dϑ, L₀, L₁,
    C_rξ, C_dL, r_max, r_V, ε_ode, G_ode, C_state, C_rZ, C_rη, C_rem, ωBar_stab, C_init_L,
    C_init_V, r_init, C_lo_E, κ⟩

private lemma mkSplitStabilitySpecs {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (hc₀ : 0 < c₀) (hc : 0 < c) (hK : 0 < K) (hH : H < 0) :
    SplitStabilitySpecs D a c c₀ K yStar thetaStar H
      (mkSplitStabilityConsts D a c c₀ K yStar thetaStar H) := by
  let δ_w := min (1 / (4 * D)) (c₀ / (D * (1 + c₀ ^ 2)))
  have hδw_pos : 0 < δ_w := lt_min (by positivity) (by positivity)
  let C_ξ := 1 / (2 * c₀) + δ_w * D / 2
  have hCξ_pos : 0 < C_ξ := by positivity
  let M_w := (8 * C_ξ + 2) / D
  have hMw_pos : 0 < M_w := by positivity
  let m_ode := min (-K * H / 2) (D / (2 * c))
  let M_ode := max (-K * H / 2) (D / (2 * c)) +
    (c ^ 2 / (D * (-D * K * H))) * max 1 ((D / c) ^ 2)
  have hKH_pos : 0 < -K * H := mul_pos (neg_pos.mpr hH) hK |>.trans_eq (by ring)
  have hk1_pos : 0 < -D * K * H := by nlinarith only [hD, hKH_pos]
  have hmOde_pos : 0 < m_ode := lt_min (half_pos hKH_pos) (by positivity)
  have hMode_pos : 0 < M_ode := by
    have h1 : 0 < max (-K * H / 2) (D / (2 * c)) := lt_max_of_lt_right (by positivity)
    have h2 : 0 ≤ (c ^ 2 / (D * (-D * K * H))) * max 1 ((D / c) ^ 2) := by positivity
    linarith only [h1, h2]
  let d2 := M_w * (c ^ 2 / (2 * D))
  let d3 := 2 * C_ξ + 1
  have hd2 : 0 < d2 := by positivity
  have hd3 : 0 < d3 := by positivity
  let ρ₀ := min ((2 / 3) * δ_w) (min d2 d3 / (M_w * M_ode))
  have hρ₀ : 0 < ρ₀ :=
    lt_min (by positivity) (div_pos (lt_min hd2 hd3) (mul_pos hMw_pos hMode_pos))
  let C_Lsq := 2 * D ^ 3 * (c₀ ^ 2 + 1)
  have hCLsq : 0 ≤ C_Lsq := by positivity
  let C_L := Real.sqrt (4 * C_Lsq)
  let C_Z := 1 / Real.sqrt (M_w * m_ode)
  let C_η := 1 / Real.sqrt (M_w * m_ode)
  let C_ϑ := C_Z + C_L
  let C_dϑ := Real.sqrt (4 * D)
  let L₀ := oscLipBound a K yStar H 2
  let L₁ := oscDerivLipBound a K yStar H 2
  have hL0nn : 0 ≤ L₀ := (oscBounds_nonneg a K yStar H (by norm_num)).2.2.1
  have hL1nn : 0 ≤ L₁ := (oscBounds_nonneg a K yStar H (by norm_num)).2.2.2
  let C_rξ := 4 * c * L₀ * C_ϑ
  let C_dL := D * C_η + D * C_rξ + C_dϑ
  have hCϑ_pos : 0 < C_ϑ := by positivity
  let r_max := max (max C_ϑ C_L) (max C_dϑ C_dL)
  have hrmax_pos : 0 < r_max := lt_max_of_lt_left (lt_max_of_lt_left hCϑ_pos)
  let r_V := (1 / 2) * (1 / r_max) ^ 2
  have hrV_pos : 0 < r_V := by positivity
  let ε_ode := c ^ 2 / (D * (-D * K * H))
  let G_ode := max (-K * H + ε_ode) (ε_ode * (D / c)) +
    max (ε_ode * (D / c)) (D / c + ε_ode * (D / c) ^ 2)
  have hGode_nn : 0 ≤ G_ode := by positivity
  let C_state := C_Z + C_η + C_L + C_dϑ + C_dL
  let C_rZ := 4 * D * c * L₀ * C_ϑ
  let C_rη := (4 * c ^ 2 * L₀ + 4 * c * L₁) * C_state
  let C_rem := 2 * C_ξ * C_rξ ^ 2 + M_w * G_ode * (C_Z + C_η) * (C_rZ + C_rη)
  let ωBar_stab := max 1 (2 * C_rem / ρ₀ + 1)
  have hωBar_pos : 0 < ωBar_stab := by positivity
  let C_init_L := 1 + Real.sqrt C_Lsq
  have hCinitL_pos : 0 < C_init_L := by positivity
  let C_init_V := 3 / 4 + M_w * M_ode * (C_init_L ^ 2 + 2 * (1 + (4 * c * L₀ * C_init_L) ^ 2))
  have hCinitV_pos : 0 < C_init_V := by positivity
  let r_init := min ((1 / C_init_L) ^ 2) (r_V / C_init_V)
  have hrinit_pos : 0 < r_init := lt_min (by positivity) (div_pos hrV_pos hCinitV_pos)
  let C_lo_E := 2 * C_Z ^ 2 + 2 * C_L ^ 2 + 4 + 2 * C_η ^ 2 + 2 * C_rξ ^ 2
  have hCloE_pos : 0 < C_lo_E := by positivity
  let κ := C_lo_E * C_init_V
  have hκ_pos : 0 < κ := mul_pos hCloE_pos hCinitV_pos
  exact ⟨hδw_pos, min_le_left _ _, min_le_right _ _, hCξ_pos, hMw_pos,
    hmOde_pos, hMode_pos, hd2, hd3, hρ₀, hCLsq, hCϑ_pos, hrmax_pos, hrV_pos, hGode_nn, hωBar_pos,
    hCinitL_pos, hCinitV_pos, hrinit_pos, hCloE_pos, hκ_pos, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hL0nn, hL1nn, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma split_diff_system_props {D a ω c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (hFreq : IsNonResonantFreq D ω)
    {αPi : ℝ → ℝ → ℝ} {θPi ΘPi ξPi : ℝ → ℝ}
    (hGlPi : IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi)
    {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ}
    (hCls : IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ) :
    let Δ : ℝ → ℝ → ℝ := fun x s ↦ α x s - αPi x s
    let wx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ Δ z s) y
    let wt : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun r ↦ Δ y r) s
    let u : ℝ → ℝ → ℝ := fun x s ↦ deriv (alphaBar D a ω α x) s
    let uPi : ℝ → ℝ → ℝ := fun x s ↦ deriv (alphaBar D a ω αPi x) s
    let Z : ℝ → ℝ := backsteppingZ D c₀ (vartheta a ω thetaStar Θ) u
    let ZPi : ℝ → ℝ := backsteppingZ D c₀ (vartheta a ω thetaStar ΘPi) uPi
    let ΔL : ℝ → ℝ :=
      fun s ↦ (Z s - vartheta a ω thetaStar Θ s) - (ZPi s - vartheta a ω thetaStar ΘPi s)
    let Δξ : ℝ → ℝ := fun s ↦ ξ s - ξPi s
    ContDiff ℝ 3 (Function.uncurry Δ) ∧
      (∀ y s, u y s - uPi y s = wt y s) ∧
      (∀ x ∈ Icc (0 : ℝ) D, ∀ s ≥ 0,
        deriv (fun r ↦ deriv (fun q ↦ Δ x q) r) s = deriv (fun z ↦ deriv (fun w ↦ Δ w s) z) x) ∧
      (∀ s ≥ 0, deriv (fun z ↦ Δ z s) 0 = 0) ∧
      (∀ s ≥ 0, deriv (fun r ↦ Δ D r) s = Δξ s - c₀ * deriv (fun z ↦ Δ z s) D) ∧
      (∀ s ≥ 0, ΔL s = D * c₀ * (∫ y in (0 : ℝ)..D, wt y s) +
        ∫ y in (0 : ℝ)..D, y * wx y s) := by
  intro Δ wx wt u uPi Z ZPi ΔL Δξ
  have hΔCD3 : ContDiff ℝ 3 (Function.uncurry Δ) := hCls.smooth_alpha.sub hGlPi.smooth_alpha
  have hwxCD2 : ContDiff ℝ 2 (Function.uncurry wx) := contDiff_dx_of_contDiff (m := 2) hΔCD3
  have hErr := hCls.toIsDistributedErrorSystem hFreq
  have hGlCls := hGlPi.toIsClosedLoopSplitESC
  have hErrPi := hGlCls.toIsDistributedErrorSystem hFreq
  have huEqWt : ∀ y s, u y s - uPi y s = wt y s := fun y s ↦ by
    have dB := hasDerivAt_trajectoryBeta_t D a ω y s
    have d1 : HasDerivAt (fun r ↦ alphaBar D a ω α y r)
        (deriv (fun r ↦ α y r) s - deriv (fun r ↦ trajectoryBeta D a ω y r) s) s := by
      simpa only [alphaBar_apply, Pi.sub_def] using
        ((hasDerivAt_snd_c1 (m := 2) hCls.smooth_alpha y s).sub dB).congr_deriv (by rw [dB.deriv])
    have d2 : HasDerivAt (fun r ↦ alphaBar D a ω αPi y r)
        (deriv (fun r ↦ αPi y r) s - deriv (fun r ↦ trajectoryBeta D a ω y r) s) s := by
      simpa only [alphaBar_apply, Pi.sub_def] using
        ((hasDerivAt_snd_c1 (m := 2) hGlPi.smooth_alpha y s).sub dB).congr_deriv (by rw [dB.deriv])
    have d3 : HasDerivAt (fun r ↦ Δ y r)
        (deriv (fun r ↦ α y r) s - deriv (fun r ↦ αPi y r) s) s := by
      simpa only [Δ, Pi.sub_def] using
        (hasDerivAt_snd_c1 (m := 2) hCls.smooth_alpha y s).sub
          (hasDerivAt_snd_c1 (m := 2) hGlPi.smooth_alpha y s)
    dsimp only [u, uPi, wt]; rw [d1.deriv, d2.deriv, d3.deriv]; ring
  have hΔWave : ∀ x ∈ Icc (0 : ℝ) D, ∀ s ≥ 0,
      deriv (fun r ↦ deriv (fun q ↦ Δ x q) r) s = deriv (fun z ↦ deriv (fun w ↦ Δ w s) z) x := by
    intro x hx s hs
    have h1 : (fun r ↦ deriv (fun q ↦ Δ x q) r) =
        fun r ↦ deriv (fun q ↦ α x q) r - deriv (fun q ↦ αPi x q) r := funext fun r ↦ by
      have hd : HasDerivAt (fun q ↦ Δ x q)
          (deriv (fun q ↦ α x q) r - deriv (fun q ↦ αPi x q) r) r := by
        simpa only [Δ, Pi.sub_def] using
          (hasDerivAt_snd_c1 (m := 2) hCls.smooth_alpha x r).sub
            (hasDerivAt_snd_c1 (m := 2) hGlPi.smooth_alpha x r)
      exact hd.deriv
    have h2 : (fun z ↦ deriv (fun w ↦ Δ w s) z) =
        fun z ↦ deriv (fun w ↦ α w s) z - deriv (fun w ↦ αPi w s) z := funext fun z ↦ by
      have hd : HasDerivAt (fun w ↦ Δ w s)
          (deriv (fun w ↦ α w s) z - deriv (fun w ↦ αPi w s) z) z := by
        simpa only [Δ, Pi.sub_def] using
          (hasDerivAt_fst_c1 (m := 2) hCls.smooth_alpha z s).sub
            (hasDerivAt_fst_c1 (m := 2) hGlPi.smooth_alpha z s)
      exact hd.deriv
    have hd1 : deriv (fun r ↦ deriv (fun q ↦ α x q) r - deriv (fun q ↦ αPi x q) r) s =
        deriv (fun r ↦ deriv (fun q ↦ α x q) r) s -
          deriv (fun r ↦ deriv (fun q ↦ αPi x q) r) s := by
      have hd : HasDerivAt (fun r ↦ deriv (fun q ↦ α x q) r - deriv (fun q ↦ αPi x q) r)
          (deriv (fun r ↦ deriv (fun q ↦ α x q) r) s -
            deriv (fun r ↦ deriv (fun q ↦ αPi x q) r) s) s := by
        simpa only [Pi.sub_def] using
          (hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hCls.smooth_alpha) x s).sub
            (hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hGlPi.smooth_alpha) x s)
      exact hd.deriv
    have hd2 : deriv (fun z ↦ deriv (fun w ↦ α w s) z - deriv (fun w ↦ αPi w s) z) x =
        deriv (fun z ↦ deriv (fun w ↦ α w s) z) x -
          deriv (fun z ↦ deriv (fun w ↦ αPi w s) z) x := by
      have hd : HasDerivAt (fun z ↦ deriv (fun w ↦ α w s) z - deriv (fun w ↦ αPi w s) z)
          (deriv (fun z ↦ deriv (fun w ↦ α w s) z) x -
            deriv (fun z ↦ deriv (fun w ↦ αPi w s) z) x) x := by
        simpa only [Pi.sub_def] using
          (hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hCls.smooth_alpha) x s).sub
            (hasDerivAt_fst_c1 (m := 1) (contDiff_dx_of_contDiff (m := 2) hGlPi.smooth_alpha) x s)
      exact hd.deriv
    rw [h1, h2, hd1, hd2, hCls.actuation.wave_eq x hx s hs, hGlPi.wave_eq x hx s]
  have hΔNeu : ∀ s ≥ 0, deriv (fun z ↦ Δ z s) 0 = 0 := fun s hs ↦ by
    have hd : HasDerivAt (fun z ↦ Δ z s)
        (deriv (fun z ↦ α z s) 0 - deriv (fun z ↦ αPi z s) 0) 0 := by
      simpa only [Δ, Pi.sub_def] using
        (hasDerivAt_fst_c1 (m := 2) hCls.smooth_alpha 0 s).sub
          (hasDerivAt_fst_c1 (m := 2) hGlPi.smooth_alpha 0 s)
    rw [hd.deriv, hCls.actuation.neumann_zero s hs, hGlPi.neumann_zero s, sub_zero]
  have hBar3 := contDiff_alphaBar_of_smooth (D := D) (a := a) (ω := ω) hCls.smooth_alpha
  have hBarPi3 := contDiff_alphaBar_of_smooth (D := D) (a := a) (ω := ω) hGlPi.smooth_alpha
  have hWtWave : ∀ y ∈ Icc (0 : ℝ) D, ∀ s ≥ 0,
      deriv (fun r ↦ u y r) s - deriv (fun r ↦ uPi y r) s = deriv (fun z ↦ wx z s) y := by
    intro y hy s hs
    have hfn : (fun r ↦ wt y r) = fun r ↦ u y r - uPi y r := funext fun r ↦ (huEqWt y r).symm
    have hd : HasDerivAt (fun r ↦ u y r - uPi y r)
        (deriv (fun r ↦ u y r) s - deriv (fun r ↦ uPi y r) s) s := by
      simpa only [u, uPi, Pi.sub_def] using
        (hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hBar3) y s).sub
          (hasDerivAt_snd_c1 (m := 1) (contDiff_dt_of_contDiff (m := 2) hBarPi3) y s)
    rw [← hd.deriv, ← hfn]; exact hΔWave y hy s hs
  have hUIntDt : ∀ s ≥ 0, (∫ y in (0 : ℝ)..D, deriv (fun r ↦ u y r) s) -
      (∫ y in (0 : ℝ)..D, deriv (fun r ↦ uPi y r) s) = deriv (fun z ↦ Δ z s) D := fun s hs ↦ by
    rw [← intervalIntegral.integral_sub (hErr.integrable_dt s hs) (hErrPi.integrable_dt s hs)]
    have heqInt : (∫ y in (0 : ℝ)..D, deriv (fun r ↦ u y r) s - deriv (fun r ↦ uPi y r) s) =
        ∫ y in (0 : ℝ)..D, deriv (fun z ↦ wx z s) y :=
      intervalIntegral.integral_congr fun y hy ↦ hWtWave y (uIcc_of_le hD.le ▸ hy) s hs
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := D)
      (fun y _ ↦ hasDerivAt_fst_c1 (m := 1) hwxCD2 y s)
      ((contDiff_dx_of_contDiff (m := 1) hwxCD2).continuous.comp
        (continuous_id.prodMk continuous_const) |>.intervalIntegrable 0 D)
    rw [heqInt, hftc, show wx 0 s = 0 from hΔNeu s hs, sub_zero]
  have hΔBC : ∀ s ≥ 0, deriv (fun r ↦ Δ D r) s = Δξ s - c₀ * deriv (fun z ↦ Δ z s) D := by
    intro s hs
    have hDt : deriv (fun r ↦ Δ D r) s = u D s - uPi D s := (huEqWt D s).symm
    have hDirU := hErr.dirichlet_D s hs
    have hDirPi := hErrPi.dirichlet_D s hs
    rw [splitFilterBoundaryControl_apply] at hDirU hDirPi
    have hDirU' : u D s = ξ s - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun r ↦ u y r) s := hDirU
    have hDirPi' : uPi D s = ξPi s - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun r ↦ uPi y r) s := hDirPi
    have hDI := hUIntDt s hs
    rw [hDt, hDirU', hDirPi']; dsimp only [Δξ]; rw [← hDI]; ring
  have hΔLEq : ∀ s ≥ 0, ΔL s = D * c₀ * (∫ y in (0 : ℝ)..D, wt y s) +
      ∫ y in (0 : ℝ)..D, y * wx y s := fun s hs ↦ by
    have hUInt : (∫ y in (0 : ℝ)..D, u y s) - (∫ y in (0 : ℝ)..D, uPi y s) =
        ∫ y in (0 : ℝ)..D, wt y s := by
      rw [← intervalIntegral.integral_sub (hErr.integrable_space s hs)
        (hErrPi.integrable_space s hs)]
      exact intervalIntegral.integral_congr fun y _ ↦ huEqWt y s
    have hutC : Continuous fun y ↦ deriv (fun r ↦ u y r) s :=
      (contDiff_dt_of_contDiff (m := 1) (contDiff_dt_of_contDiff (m := 2) hBar3)).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hutPiC : Continuous fun y ↦ deriv (fun r ↦ uPi y r) s :=
      (contDiff_dt_of_contDiff (m := 1)
        (contDiff_dt_of_contDiff (m := 2) hBarPi3)).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hGC : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
    have hi1 : IntervalIntegrable (fun y ↦ backsteppingG D y * deriv (fun r ↦ u y r) s)
        volume 0 D := (hGC.mul hutC).intervalIntegrable 0 D
    have hi2 : IntervalIntegrable (fun y ↦ backsteppingG D y * deriv (fun r ↦ uPi y r) s)
        volume 0 D := (hGC.mul hutPiC).intervalIntegrable 0 D
    have hSubG : (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun r ↦ u y r) s) -
        (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun r ↦ uPi y r) s) =
        ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun z ↦ wx z s) y := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [← hWtWave y (uIcc_of_le hD.le ▸ hy) s hs]; ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := D)
      (fun y _ ↦ hasDerivAt_backsteppingG D y) (fun y _ ↦ hasDerivAt_fst_c1 (m := 1) hwxCD2 y s)
      ((continuous_neg : Continuous fun y : ℝ ↦ -y).intervalIntegrable 0 D)
      ((contDiff_dx_of_contDiff (m := 1) hwxCD2).continuous.comp
        (continuous_id.prodMk continuous_const) |>.intervalIntegrable 0 D)
    rw [backsteppingG_self, zero_mul, show wx 0 s = 0 from hΔNeu s hs, mul_zero, sub_self,
      zero_sub] at hibp
    have hGIbp : (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun z ↦ wx z s) y) =
        ∫ y in (0 : ℝ)..D, y * wx y s := by
      have hNeg : (∫ y in (0 : ℝ)..D, -y * wx y s) = -∫ y in (0 : ℝ)..D, y * wx y s := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun y _ ↦ neg_mul y (wx y s)
      linarith only [hibp, hNeg]
    have hU : D * c₀ * (∫ y in (0 : ℝ)..D, u y s) - D * c₀ * (∫ y in (0 : ℝ)..D, uPi y s) =
        D * c₀ * ∫ y in (0 : ℝ)..D, wt y s := by rw [← mul_sub, hUInt]
    dsimp only [ΔL, Z, ZPi]
    rw [backsteppingZ_apply, backsteppingZ_apply, deriv_backsteppingG_self]
    linarith only [hU, hSubG, hGIbp]
  exact ⟨hΔCD3, huEqWt, hΔWave, hΔNeu, hΔBC, hΔLEq⟩

/-- **Local exponential stability of the $\Pi$-periodic split-filter orbit** (Theorem 1): for $D
> 0$, $a \ne 0$, $c_0 > 0$, $c > 0$, $K > 0$, and $H < 0$, there exist
$\bar{\omega}_{\mathrm{stab}} > 0$, perturbation radius $r_{\mathrm{init}} > 0$, $\kappa > 0$, and
$\rho > 0$ such that for every non-resonant $\omega > \bar{\omega}_{\mathrm{stab}}$ and any
$\Pi$-periodic global split-filter orbit satisfying unit state bounds, every closed-loop
split-filter solution initialized within `splitPerturbationEnergy ... 0 ≤ r_init` converges
exponentially to the periodic orbit in $L^2$ energy. -/
theorem local_exp_stable_closedLoopSplitESC {D a c c₀ K yStar thetaStar H : ℝ}
    (hD : 0 < D) (ha : a ≠ 0) (hc₀ : 0 < c₀) (hc : 0 < c) (hK : 0 < K) (hH : H < 0) :
    ∃ ωBar_stab > 0, ∃ r_init > 0, ∃ κ > 0, ∃ ρ > 0,
      ∀ {ω : ℝ}, ωBar_stab < ω → IsNonResonantFreq D ω →
        ∀ {αPi : ℝ → ℝ → ℝ} {θPi ΘPi ξPi : ℝ → ℝ},
          IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H αPi θPi ΘPi ξPi →
          (∀ t ≥ 0, |vartheta a ω thetaStar ΘPi t| ≤ 1 ∧
            |backsteppingZ D c₀ (vartheta a ω thetaStar ΘPi)
                (fun x s ↦ deriv (alphaBar D a ω αPi x) s) t -
              vartheta a ω thetaStar ΘPi t| ≤ 1 ∧
            |∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t| ≤ 1 ∧
            |D * ξPi t - ∫ y in (0 : ℝ)..D, deriv (alphaBar D a ω αPi y) t| ≤ 1) →
          ∀ {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ},
            IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ →
            splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 ≤ r_init →
            ∀ t ≥ 0, splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t ≤
              κ * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 * Real.exp (-ρ * t) := by
  let S := mkSplitStabilityConsts D a c c₀ K yStar thetaStar H
  have hS : SplitStabilitySpecs D a c c₀ K yStar thetaStar H S :=
    mkSplitStabilitySpecs (a := a) (yStar := yStar) (thetaStar := thetaStar) hD hc₀ hc hK hH
  refine ⟨S.ωBar_stab, hS.hωBar_pos, S.r_init, hS.hrinit_pos, S.κ, hS.hκ_pos, S.ρ₀ / 2,
    half_pos hS.hρ₀, ?_⟩
  intro ω hωGt hFreq αPi θPi ΘPi ξPi hGlPi hPiBdd α θ Θ ξ hCls hInit0 t ht
  have hω1 : 1 < ω := by rw [hS.hωBar_def] at hωGt; exact (le_max_left _ _).trans_lt hωGt
  have hωPos : 0 < ω := zero_lt_one.trans hω1
  let Δ : ℝ → ℝ → ℝ := fun x s ↦ α x s - αPi x s
  let wx : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ Δ z s) y
  let wt : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun r ↦ Δ y r) s
  let u : ℝ → ℝ → ℝ := fun x s ↦ deriv (alphaBar D a ω α x) s
  let uPi : ℝ → ℝ → ℝ := fun x s ↦ deriv (alphaBar D a ω αPi x) s
  let ϑ : ℝ → ℝ := vartheta a ω thetaStar Θ
  let ϑPi : ℝ → ℝ := vartheta a ω thetaStar ΘPi
  let Z : ℝ → ℝ := backsteppingZ D c₀ ϑ u
  let ZPi : ℝ → ℝ := backsteppingZ D c₀ ϑPi uPi
  let L : ℝ → ℝ := fun s ↦ Z s - ϑ s
  let LPi : ℝ → ℝ := fun s ↦ ZPi s - ϑPi s
  let Δϑ : ℝ → ℝ := fun s ↦ ϑ s - ϑPi s
  let ΔZ : ℝ → ℝ := fun s ↦ Z s - ZPi s
  let ΔL : ℝ → ℝ := fun s ↦ L s - LPi s
  let Δξ : ℝ → ℝ := fun s ↦ ξ s - ξPi s
  let ΔA : Fin 4 → ℝ → ℝ := fun j s ↦
    oscCoeff a K yStar H j (ϑ s) (L s) - oscCoeff a K yStar H j (ϑPi s) (LPi s)
  let Δη : ℝ → ℝ := fun s ↦ Δξ s - c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s
  let E_α : ℝ → ℝ := fun s ↦
    (1 / 2) * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) + (∫ y in (0 : ℝ)..D, wt y s ^ 2)) +
      S.δ_w * ∫ y in (0 : ℝ)..D, y * wx y s * wt y s
  let V_full : ℝ → ℝ := fun s ↦ E_α s + S.M_w * hurwitzOdeV D c K H (ΔZ s) (Δη s)
  obtain ⟨hΔCD3, huEqWt, hΔWave, hΔNeu, hΔBC, hΔLEq⟩ :=
    split_diff_system_props hD hFreq hGlPi hCls
  have hwxCD2 : ContDiff ℝ 2 (Function.uncurry wx) := contDiff_dx_of_contDiff (m := 2) hΔCD3
  have hwtCD2 : ContDiff ℝ 2 (Function.uncurry wt) := contDiff_dt_of_contDiff (m := 2) hΔCD3
  have hErr := hCls.toIsDistributedErrorSystem hFreq
  have hGlCls := hGlPi.toIsClosedLoopSplitESC
  have hErrPi := hGlCls.toIsDistributedErrorSystem hFreq
  have hΔϑEq : ∀ s, Δϑ s = Θ s - ΘPi s := fun s ↦ by
    dsimp only [Δϑ, ϑ, ϑPi, vartheta_apply, capThetaHat_apply]; ring
  have hEα_bnds : ∀ s, (1 / 4) * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) +
        (∫ y in (0 : ℝ)..D, wt y s ^ 2)) ≤ E_α s ∧
      E_α s ≤ (3 / 4) * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) +
        (∫ y in (0 : ℝ)..D, wt y s ^ 2)) := fun s ↦
    wave_diff_energy_bounds hD hS.hδw_pos.le hS.hδw1 hwxCD2.continuous hwtCD2.continuous s
  have hV_Eα_le : ∀ s, E_α s ≤ V_full s := fun s ↦ by
    have hOde := (hurwitzOdeV_bounds hD hc hK hH (ΔZ s) (Δη s)).1
    rw [← hS.hmOde_def] at hOde
    have hnn : 0 ≤ S.M_w * hurwitzOdeV D c K H (ΔZ s) (Δη s) :=
      mul_nonneg hS.hMw_pos.le ((mul_nonneg hS.hmOde_pos.le (by positivity)).trans hOde)
    dsimp only [V_full]; linarith only [hnn]
  have hV_pos : ∀ s, 0 ≤ V_full s := fun s ↦ by
    have hX : 0 ≤ ∫ y in (0 : ℝ)..D, wx y s ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hT : 0 ≤ ∫ y in (0 : ℝ)..D, wt y s ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    exact (mul_nonneg (by norm_num) (add_nonneg hX hT)).trans ((hEα_bnds s).1.trans (hV_Eα_le s))
  have hΔL_sq_le : ∀ s ≥ 0, ΔL s ^ 2 ≤
      S.C_Lsq * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) + (∫ y in (0 : ℝ)..D, wt y s ^ 2)) :=
    fun s hs ↦ by
      have hwtC : Continuous fun y ↦ wt y s :=
        hwtCD2.continuous.comp (continuous_id.prodMk continuous_const)
      have hwxC : Continuous fun y ↦ wx y s :=
        hwxCD2.continuous.comp (continuous_id.prodMk continuous_const)
      have h1 : (∫ y in (0 : ℝ)..D, wt y s) ^ 2 ≤ D * ∫ y in (0 : ℝ)..D, wt y s ^ 2 := by
        simpa using sq_integral_le_mul_sq hD.le ((hwtC.pow 2).intervalIntegrable 0 D)
      have h2 : (∫ y in (0 : ℝ)..D, y * wx y s) ^ 2 ≤ D ^ 3 * ∫ y in (0 : ℝ)..D, wx y s ^ 2 := by
        have hi : IntervalIntegrable (fun y ↦ (y * wx y s) ^ 2) volume 0 D :=
          ((continuous_id.mul hwxC).pow 2).intervalIntegrable 0 D
        have hm := sq_integral_le_mul_sq hD.le hi
        have hpt : (∫ y in (0 : ℝ)..D, (y * wx y s) ^ 2) ≤
            D ^ 2 * ∫ y in (0 : ℝ)..D, wx y s ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hD.le hi
            ((hwxC.pow 2).const_mul (D ^ 2) |>.intervalIntegrable 0 D) fun y hy ↦ ?_
          have hy2 : y ^ 2 ≤ D ^ 2 := by nlinarith only [hy.1, hy.2]
          calc
            (y * wx y s) ^ 2 = y ^ 2 * wx y s ^ 2 := by ring
            _ ≤ D ^ 2 * wx y s ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg _)
        simpa [sub_zero, ← mul_assoc, show D * D ^ 2 = D ^ 3 by ring] using
          hm.trans (mul_le_mul_of_nonneg_left hpt (sub_nonneg.mpr hD.le))
      have hΔL_s := hΔLEq s hs; dsimp only at hΔL_s
      rw [show ΔL s = D * c₀ * (∫ y in (0 : ℝ)..D, wt y s) + ∫ y in (0 : ℝ)..D, y * wx y s
        from hΔL_s]
      have hSq : (D * c₀ * (∫ y in (0 : ℝ)..D, wt y s) + ∫ y in (0 : ℝ)..D, y * wx y s) ^ 2 ≤
          2 * (D * c₀ * (∫ y in (0 : ℝ)..D, wt y s)) ^ 2 +
            2 * (∫ y in (0 : ℝ)..D, y * wx y s) ^ 2 := by
        nlinarith only
          [sq_nonneg (D * c₀ * (∫ y in (0 : ℝ)..D, wt y s) - ∫ y in (0 : ℝ)..D, y * wx y s)]
      have hX : 0 ≤ ∫ y in (0 : ℝ)..D, wx y s ^ 2 :=
        intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
      have hT : 0 ≤ ∫ y in (0 : ℝ)..D, wt y s ^ 2 :=
        intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
      have hA : (D * c₀ * (∫ y in (0 : ℝ)..D, wt y s)) ^ 2 ≤
          D ^ 3 * c₀ ^ 2 * ∫ y in (0 : ℝ)..D, wt y s ^ 2 := by
        rw [mul_pow, mul_pow]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
      have hCL : S.C_Lsq = 2 * D ^ 3 * c₀ ^ 2 + 2 * D ^ 3 := by rw [hS.hCLsq_def]; ring
      nlinarith only [hSq, hA, h2, hX, hT, hCL, pow_nonneg hD.le 3, sq_nonneg c₀]
  have hNormSq_V : ∀ s, (∫ y in (0 : ℝ)..D, wx y s ^ 2) + (∫ y in (0 : ℝ)..D, wt y s ^ 2) ≤
      4 * V_full s := fun s ↦ by linarith only [(hEα_bnds s).1, hV_Eα_le s]
  have hZη_V : ∀ s, S.M_w * S.m_ode * (ΔZ s ^ 2 + Δη s ^ 2) ≤ V_full s := fun s ↦ by
    have hX : 0 ≤ ∫ y in (0 : ℝ)..D, wx y s ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hT : 0 ≤ ∫ y in (0 : ℝ)..D, wt y s ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hE : 0 ≤ E_α s := (mul_nonneg (by norm_num) (add_nonneg hX hT)).trans (hEα_bnds s).1
    have hO := (hurwitzOdeV_bounds hD hc hK hH (ΔZ s) (Δη s)).1
    rw [← hS.hmOde_def] at hO
    dsimp only [V_full]; nlinarith only [hS.hMw_pos, hE, hO]
  have hAbsZ_le : ∀ s, |ΔZ s| ≤ S.C_Z * Real.sqrt (V_full s) := fun s ↦ by
    have hsq : ΔZ s ^ 2 ≤ V_full s / (S.M_w * S.m_ode) := by
      rw [le_div_iff₀ (mul_pos hS.hMw_pos hS.hmOde_pos), mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (mul_pos hS.hMw_pos hS.hmOde_pos).le).trans (hZη_V s)
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hS.hCZ_def]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_div (hV_pos s), div_eq_mul_inv, mul_comm, one_div]
  have hAbsη_le : ∀ s, |Δη s| ≤ S.C_η * Real.sqrt (V_full s) := fun s ↦ by
    have hsq : Δη s ^ 2 ≤ V_full s / (S.M_w * S.m_ode) := by
      rw [le_div_iff₀ (mul_pos hS.hMw_pos hS.hmOde_pos), mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (mul_pos hS.hMw_pos hS.hmOde_pos).le).trans (hZη_V s)
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hS.hCη_def]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_div (hV_pos s), div_eq_mul_inv, mul_comm, one_div]
  have hAbsL_le : ∀ s ≥ 0, |ΔL s| ≤ S.C_L * Real.sqrt (V_full s) := fun s hs ↦ by
    have hsq : ΔL s ^ 2 ≤ (4 * S.C_Lsq) * V_full s :=
      (hΔL_sq_le s hs).trans ((mul_le_mul_of_nonneg_left (hNormSq_V s) hS.hCLsq).trans_eq (by ring))
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hS.hCL_def]
    refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg zero_le_four hS.hCLsq)]
  have hAbsϑ_le : ∀ s ≥ 0, |Δϑ s| ≤ S.C_ϑ * Real.sqrt (V_full s) := fun s hs ↦ by
    have heq : Δϑ s = ΔZ s - ΔL s := by dsimp only [Δϑ, ΔZ, ΔL, L, LPi]; ring
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add (hAbsZ_le s) (hAbsL_le s hs)).trans_eq
      (by rw [hS.hCϑ_def]; ring))
  have hAbsdϑ_le : ∀ s, |∫ y in (0 : ℝ)..D, wt y s| ≤ S.C_dϑ * Real.sqrt (V_full s) := fun s ↦ by
    have hwtC : Continuous fun y ↦ wt y s :=
      hwtCD2.continuous.comp (continuous_id.prodMk continuous_const)
    have h1 : (∫ y in (0 : ℝ)..D, wt y s) ^ 2 ≤ D * ∫ y in (0 : ℝ)..D, wt y s ^ 2 := by
      simpa only [sub_zero] using sq_integral_le_mul_sq hD.le ((hwtC.pow 2).intervalIntegrable 0 D)
    have hX : 0 ≤ ∫ y in (0 : ℝ)..D, wx y s ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hsq : (∫ y in (0 : ℝ)..D, wt y s) ^ 2 ≤ (4 * D) * V_full s := by
      have h2 := hNormSq_V s
      have h3 : (∫ y in (0 : ℝ)..D, wt y s ^ 2) ≤ 4 * V_full s := by linarith only [h2, hX]
      exact (h1.trans (mul_le_mul_of_nonneg_left h3 hD.le)).trans_eq (by ring)
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hS.hCdϑ_def]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul (mul_nonneg zero_le_four hD.le) _)
  have hV0_le : V_full 0 ≤ S.C_init_V * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 := by
    set E0 := splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0
    have hE0nn : 0 ≤ E0 := splitPerturbationEnergy_nonneg hD.le α αPi Θ ΘPi ξ ξPi 0
    have hX0nn : 0 ≤ ∫ y in (0 : ℝ)..D, wx y 0 ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hT0nn : 0 ≤ ∫ y in (0 : ℝ)..D, wt y 0 ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hSum0 : (∫ y in (0 : ℝ)..D, wx y 0 ^ 2) + (∫ y in (0 : ℝ)..D, wt y 0 ^ 2) ≤ E0 := by
      dsimp only [E0]; rw [splitPerturbationEnergy_apply]
      dsimp only [wx, wt]
      linarith only [sq_nonneg (Θ 0 - ΘPi 0), sq_nonneg (ξ 0 - ξPi 0)]
    have hϑ0 : |Δϑ 0| ≤ Real.sqrt E0 := by
      rw [hΔϑEq 0, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [E0]; rw [splitPerturbationEnergy_apply]
      linarith only [hX0nn, hT0nn, sq_nonneg (ξ 0 - ξPi 0)]
    have hL0 : |ΔL 0| ≤ Real.sqrt S.C_Lsq * Real.sqrt E0 := by
      have hsq : ΔL 0 ^ 2 ≤ S.C_Lsq * E0 :=
        (hΔL_sq_le 0 le_rfl).trans (mul_le_mul_of_nonneg_left hSum0 hS.hCLsq)
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hS.hCLsq _)
    have hZ0 : |ΔZ 0| ≤ S.C_init_L * Real.sqrt E0 := by
      have heq : ΔZ 0 = Δϑ 0 + ΔL 0 := by dsimp only [ΔZ, Δϑ, ΔL, L, LPi]; ring
      rw [heq]
      exact (abs_add_le _ _).trans ((add_le_add hϑ0 hL0).trans_eq (by rw [hS.hCinitL_def]; ring))
    have hCinitLE : S.C_init_L * Real.sqrt E0 ≤ 1 := by
      have h1 : E0 ≤ (1 / S.C_init_L) ^ 2 := by
        have hi := hInit0; rw [hS.hrinit_def] at hi; exact hi.trans (min_le_left _ _)
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (div_nonneg zero_le_one hS.hCinitL_pos.le)] at h2
      exact (mul_le_mul_of_nonneg_left h2 hS.hCinitL_pos.le).trans_eq
        (by field_simp [hS.hCinitL_pos.ne'])
    have h1CL : 1 ≤ S.C_init_L := by
      rw [hS.hCinitL_def]; linarith only [Real.sqrt_nonneg S.C_Lsq]
    have hSqCL : Real.sqrt S.C_Lsq ≤ S.C_init_L := by rw [hS.hCinitL_def]; linarith only
    have hϑ0_1 : |Δϑ 0| ≤ 1 :=
      hϑ0.trans (le_trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1CL) hCinitLE)
    have hL0_1 : |ΔL 0| ≤ 1 :=
      hL0.trans (le_trans (mul_le_mul_of_nonneg_right hSqCL (Real.sqrt_nonneg _)) hCinitLE)
    have hB_0 : |ϑ 0| ≤ 2 ∧ |L 0| ≤ 2 ∧ |ϑPi 0| ≤ 2 ∧ |LPi 0| ≤ 2 := by
      have hp := hPiBdd 0 le_rfl
      refine ⟨?_, ?_, hp.1.trans (by norm_num), hp.2.1.trans (by norm_num)⟩
      · rw [show ϑ 0 = ϑPi 0 + Δϑ 0 by dsimp only [Δϑ]; ring]
        exact (abs_add_le _ _).trans (by linarith only [hp.1, hϑ0_1])
      · rw [show L 0 = LPi 0 + ΔL 0 by dsimp only [ΔL]; ring]
        exact (abs_add_le _ _).trans (by linarith only [hp.2.1, hL0_1])
    have hΔA0 : ∀ j : Fin 4, |ΔA j 0| ≤ S.L₀ * (S.C_init_L * Real.sqrt E0) := fun j ↦ by
      have hMax : |ϑ 0 - ϑPi 0| ≤ S.C_init_L * Real.sqrt E0 ∧
          |L 0 - LPi 0| ≤ S.C_init_L * Real.sqrt E0 :=
        ⟨hϑ0.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1CL),
          hL0.trans (mul_le_mul_of_nonneg_right hSqCL (Real.sqrt_nonneg _))⟩
      rw [hS.hL₀_def]
      exact (oscCoeff_bounds a K yStar H j hB_0.1 hB_0.2.1 hB_0.1 hB_0.1
        hB_0.2.2.1 hB_0.2.2.2 hB_0.2.2.1 hB_0.2.2.1 hMax.1 hMax.2 hMax.1 hMax.1).2.2.1
    have hξ0 : |Δξ 0| ≤ Real.sqrt E0 := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [E0, Δξ]; rw [splitPerturbationEnergy_apply]
      linarith only [hX0nn, hT0nn, sq_nonneg (Θ 0 - ΘPi 0)]
    have hSumΔA0 : |c * ∑ j : Fin 4, ΔA j 0 * oscAntideriv ω j 0| ≤
        4 * c * S.L₀ * S.C_init_L * Real.sqrt E0 := by
      rw [abs_mul, abs_of_pos hc]
      have h4 : |∑ j : Fin 4, ΔA j 0 * oscAntideriv ω j 0| ≤
          4 * (S.L₀ * (S.C_init_L * Real.sqrt E0) / ω) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ j : Fin 4, |ΔA j 0 * oscAntideriv ω j 0|
              ≤ ∑ _j : Fin 4, (S.L₀ * (S.C_init_L * Real.sqrt E0) / ω) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact (mul_le_mul (hΔA0 j) (abs_oscAntideriv_le hωPos j 0) (abs_nonneg _)
                  (mul_nonneg hS.hL0nn (mul_nonneg hS.hCinitL_pos.le
                    (Real.sqrt_nonneg _)))).trans_eq (by ring)
          _ = 4 * (S.L₀ * (S.C_init_L * Real.sqrt E0) / ω) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      have hdiv : S.L₀ * (S.C_init_L * Real.sqrt E0) / ω ≤ S.L₀ * (S.C_init_L * Real.sqrt E0) :=
        div_le_self (mul_nonneg hS.hL0nn (mul_nonneg hS.hCinitL_pos.le (Real.sqrt_nonneg _))) hω1.le
      exact (mul_le_mul_of_nonneg_left
        (h4.trans (mul_le_mul_of_nonneg_left hdiv (by norm_num))) hc.le).trans_eq (by ring)
    have hη0 : |Δη 0| ≤ (1 + 4 * c * S.L₀ * S.C_init_L) * Real.sqrt E0 :=
      (abs_sub _ _).trans ((add_le_add hξ0 hSumΔA0).trans_eq (by ring))
    have hZ0sq : ΔZ 0 ^ 2 ≤ S.C_init_L ^ 2 * E0 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hZ0 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hE0nn] at hsq
    have hη0sq : Δη 0 ^ 2 ≤ (1 + 4 * c * S.L₀ * S.C_init_L) ^ 2 * E0 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hη0 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hE0nn] at hsq
    have hEα0 : E_α 0 ≤ (3 / 4) * E0 :=
      ((hEα_bnds 0).2).trans (mul_le_mul_of_nonneg_left hSum0 (by norm_num))
    have hOde0 : hurwitzOdeV D c K H (ΔZ 0) (Δη 0) ≤
        S.M_ode * (S.C_init_L ^ 2 + (1 + 4 * c * S.L₀ * S.C_init_L) ^ 2) * E0 := by
      have hb := (hurwitzOdeV_bounds hD hc hK hH (ΔZ 0) (Δη 0)).2
      rw [← hS.hMode_def] at hb
      exact hb.trans
        ((mul_le_mul_of_nonneg_left (add_le_add hZ0sq hη0sq) hS.hMode_pos.le).trans_eq (by ring))
    have h21 : (1 + 4 * c * S.L₀ * S.C_init_L) ^ 2 ≤
        2 * (1 + (4 * c * S.L₀ * S.C_init_L) ^ 2) := by
      nlinarith only [sq_nonneg (1 - 4 * c * S.L₀ * S.C_init_L)]
    have hOde1 : S.M_w * hurwitzOdeV D c K H (ΔZ 0) (Δη 0) ≤
        S.M_w * S.M_ode * (S.C_init_L ^ 2 + 2 * (1 + (4 * c * S.L₀ * S.C_init_L) ^ 2)) * E0 := by
      have h1 : S.C_init_L ^ 2 + (1 + 4 * c * S.L₀ * S.C_init_L) ^ 2 ≤
          S.C_init_L ^ 2 + 2 * (1 + (4 * c * S.L₀ * S.C_init_L) ^ 2) := add_le_add le_rfl h21
      have h2 := mul_le_mul_of_nonneg_left
        (hOde0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hS.hMode_pos.le) hE0nn)) hS.hMw_pos.le
      exact h2.trans_eq (by ring)
    dsimp only [V_full]; rw [hS.hCinitV_def]
    linarith only [hEα0, hOde1]
  have hV0 : V_full 0 ≤ S.r_V := by
    have hEr : splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 ≤ S.r_V / S.C_init_V := by
      have hi := hInit0; rw [hS.hrinit_def] at hi; exact hi.trans (min_le_right _ _)
    have hPr : S.C_init_V * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 ≤ S.r_V :=
      (le_div_iff₀ hS.hCinitV_pos).mp hEr |>.trans_eq' (mul_comm _ _)
    exact hV0_le.trans hPr
  have hϑDeriv : ∀ s ≥ 0, HasDerivAt ϑ (∫ y in (0 : ℝ)..D, u y s) s :=
    fun s hs ↦ hErr.dot_vartheta s hs
  have hϑPiDeriv : ∀ s ≥ 0, HasDerivAt ϑPi (∫ y in (0 : ℝ)..D, uPi y s) s :=
    fun s hs ↦ hErrPi.dot_vartheta s hs
  have hZDeriv : ∀ s ≥ 0, HasDerivAt Z (D * ξ s) s :=
    fun s hs ↦ hCls.hasDerivAt_backsteppingZ hD.le hFreq hs
  have hZPiDeriv : ∀ s ≥ 0, HasDerivAt ZPi (D * ξPi s) s :=
    fun s hs ↦ hGlCls.hasDerivAt_backsteppingZ hD.le hFreq hs
  have hξDeriv : ∀ s ≥ 0, HasDerivAt ξ (-c * ξ s + c * (K * H * Z s +
      ∑ j : Fin 4, oscCoeff a K yStar H j (ϑ s) (L s) * oscHarmonic ω j s)) s := fun s hs ↦ by
    have hd := (isSplitFilterController_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hCls.filter_ode s hs
    rw [hCls.demodulatedFilterTarget_eq_of_backsteppingZ hD.le hFreq hs,
      demodulated_eq_kh_add_osc ha K yStar H ω (ϑ s) (L s) s] at hd
    exact hd.congr_deriv (by dsimp only [L, Z, ϑ]; ring)
  have hξPiDeriv : ∀ s ≥ 0, HasDerivAt ξPi (-c * ξPi s + c * (K * H * ZPi s +
      ∑ j : Fin 4, oscCoeff a K yStar H j (ϑPi s) (LPi s) * oscHarmonic ω j s)) s :=
    fun s hs ↦ by
      have hd := hGlPi.filter_ode s
      rw [hGlCls.demodulatedFilterTarget_eq_of_backsteppingZ hD.le hFreq hs,
        demodulated_eq_kh_add_osc ha K yStar H ω (ϑPi s) (LPi s) s] at hd
      exact hd.congr_deriv (by dsimp only [LPi, ZPi, ϑPi]; ring)
  let dϑ : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..D, u y s
  let dϑPi : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..D, uPi y s
  let dL : ℝ → ℝ := fun s ↦ D * ξ s - dϑ s
  let dLPi : ℝ → ℝ := fun s ↦ D * ξPi s - dϑPi s
  let ΔdA : Fin 4 → ℝ → ℝ := fun j s ↦
    oscCoeffDeriv a K yStar H j (ϑ s) (L s) (dϑ s) (dL s) -
      oscCoeffDeriv a K yStar H j (ϑPi s) (LPi s) (dϑPi s) (dLPi s)
  have hL_deriv : ∀ s ≥ 0, HasDerivAt L (dL s) s :=
    fun s hs ↦ (hZDeriv s hs).sub (hϑDeriv s hs)
  have hLPi_deriv : ∀ s ≥ 0, HasDerivAt LPi (dLPi s) s :=
    fun s hs ↦ (hZPiDeriv s hs).sub (hϑPiDeriv s hs)
  have hΔZDeriv : ∀ s ≥ 0, HasDerivAt ΔZ
      (D * Δη s + D * c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s) s := fun s hs ↦
    ((hZDeriv s hs).sub (hZPiDeriv s hs)).congr_deriv (by dsimp only [Δη, Δξ]; ring)
  have hΔηDeriv : ∀ s ≥ 0, HasDerivAt Δη (c * K * H * ΔZ s - c * Δη s +
      (-c ^ 2 * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s -
        c * ∑ j : Fin 4, ΔdA j s * oscAntideriv ω j s)) s := fun s hs ↦ by
    have hOscTerm (j : Fin 4) : HasDerivAt (fun r ↦ ΔA j r * oscAntideriv ω j r)
        (ΔdA j s * oscAntideriv ω j s + ΔA j s * oscHarmonic ω j s) s := by
      have hdA : HasDerivAt (ΔA j) (ΔdA j s) s :=
        (hasDerivAt_oscCoeff a K yStar H j (hϑDeriv s hs) (hL_deriv s hs)).sub
          (hasDerivAt_oscCoeff a K yStar H j (hϑPiDeriv s hs) (hLPi_deriv s hs))
      exact hdA.mul (hasDerivAt_oscAntideriv hωPos.ne' j s)
    have hSumD : HasDerivAt (fun r ↦ ∑ j : Fin 4, ΔA j r * oscAntideriv ω j r)
        (∑ j : Fin 4, (ΔdA j s * oscAntideriv ω j s + ΔA j s * oscHarmonic ω j s)) s :=
      HasDerivAt.fun_sum fun j _ ↦ hOscTerm j
    refine (((hξDeriv s hs).sub (hξPiDeriv s hs)).sub (hSumD.const_mul c)).congr_deriv ?_
    dsimp only [Δη, Δξ, ΔZ, ΔA]
    simp only [Fin.sum_univ_four]
    ring
  have hEαDeriv :=
    wave_diff_energy_hasDerivAt_le hD hc₀ hS.hδw_pos.le hS.hδw2 hΔCD3 hΔWave hΔNeu Δξ hΔBC
  have hVDerivAll : ∀ s ≥ 0, HasDerivAt V_full (deriv V_full s) s := fun s hs ↦ by
    have hdE := (hEαDeriv s hs).1
    have hdO := hasDerivAt_hurwitzOdeV hD hc hK hH
      (rZ := fun r ↦ D * c * ∑ j : Fin 4, ΔA j r * oscAntideriv ω j r)
      (rη := fun r ↦ -c ^ 2 * ∑ j : Fin 4, ΔA j r * oscAntideriv ω j r -
        c * ∑ j : Fin 4, ΔdA j r * oscAntideriv ω j r)
      (hΔZDeriv s hs) (hΔηDeriv s hs)
    exact (hdE.add (hdO.const_mul S.M_w)).deriv ▸ (hdE.add (hdO.const_mul S.M_w))
  have hVCont : ContinuousOn V_full (Ici (0 : ℝ)) := fun s hs ↦
    (hVDerivAll s hs).continuousAt.continuousWithinAt
  have hCZnn : 0 ≤ S.C_Z := by rw [hS.hCZ_def]; positivity
  have hCηnn : 0 ≤ S.C_η := by rw [hS.hCη_def]; positivity
  have hCLnn : 0 ≤ S.C_L := by rw [hS.hCL_def]; positivity
  have hCdϑnn : 0 ≤ S.C_dϑ := by rw [hS.hCdϑ_def]; positivity
  have hCdLnn : 0 ≤ S.C_dL := by
    rw [hS.hCdL_def, hS.hCrξ_def]
    exact add_nonneg (add_nonneg (mul_nonneg hD.le hCηnn)
      (mul_nonneg hD.le (mul_nonneg (mul_nonneg (by positivity) hS.hL0nn) hS.hCϑ_pos.le)))
      hCdϑnn
  have hCϑ_rm : S.C_ϑ ≤ S.r_max := by
    rw [hS.hrmax_def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hCL_rm : S.C_L ≤ S.r_max := by
    rw [hS.hrmax_def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hCdϑ_rm : S.C_dϑ ≤ S.r_max := by
    rw [hS.hrmax_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCdL_rm : S.C_dL ≤ S.r_max := by
    rw [hS.hrmax_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hDerivStep : ∀ s ≥ 0, V_full s ≤ 2 * S.r_V → deriv V_full s ≤ -(S.ρ₀ / 2) * V_full s := by
    intro s hs hVs
    have hVrt : Real.sqrt (V_full s) ≤ 1 / S.r_max := by
      have h2r : 2 * S.r_V = (1 / S.r_max) ^ 2 := by rw [hS.hrV_def]; ring
      rw [h2r] at hVs
      exact (Real.sqrt_le_sqrt hVs).trans_eq
        (Real.sqrt_sq (div_nonneg zero_le_one hS.hrmax_pos.le))
    have hΔZ_s := hAbsZ_le s
    have hΔη_s := hAbsη_le s
    have hΔL_s := hAbsL_le s hs
    have hΔϑ_s := hAbsϑ_le s hs
    have hΔdϑ_s : |dϑ s - dϑPi s| ≤ S.C_dϑ * Real.sqrt (V_full s) := by
      have heq : dϑ s - dϑPi s = ∫ y in (0 : ℝ)..D, wt y s := by
        rw [show dϑ s - dϑPi s = (∫ y in (0 : ℝ)..D, u y s) - ∫ y in (0 : ℝ)..D, uPi y s from rfl,
          ← intervalIntegral.integral_sub (hErr.integrable_space s hs)
            (hErrPi.integrable_space s hs)]
        exact intervalIntegral.integral_congr fun y _ ↦ huEqWt y s
      rw [heq]; exact hAbsdϑ_le s
    have hΔϑ1 : |Δϑ s| ≤ 1 := hΔϑ_s.trans (by
      calc
        S.C_ϑ * Real.sqrt (V_full s) ≤ S.C_ϑ * (1 / S.r_max) :=
          mul_le_mul_of_nonneg_left hVrt hS.hCϑ_pos.le
        _ = S.C_ϑ / S.r_max := by ring
        _ ≤ 1 := (div_le_one hS.hrmax_pos).mpr hCϑ_rm)
    have hΔL1 : |ΔL s| ≤ 1 := hΔL_s.trans (by
      calc
        S.C_L * Real.sqrt (V_full s) ≤ S.C_L * (1 / S.r_max) :=
          mul_le_mul_of_nonneg_left hVrt hCLnn
        _ = S.C_L / S.r_max := by ring
        _ ≤ 1 := (div_le_one hS.hrmax_pos).mpr hCL_rm)
    have hp := hPiBdd s hs
    have hB_ϑL : |ϑ s| ≤ 2 ∧ |L s| ≤ 2 ∧ |ϑPi s| ≤ 2 ∧ |LPi s| ≤ 2 := by
      refine ⟨?_, ?_, hp.1.trans (by norm_num), hp.2.1.trans (by norm_num)⟩
      · rw [show ϑ s = ϑPi s + Δϑ s by dsimp only [Δϑ]; ring]
        exact (abs_add_le _ _).trans (by linarith only [hp.1, hΔϑ1])
      · rw [show L s = LPi s + ΔL s by dsimp only [ΔL]; ring]
        exact (abs_add_le _ _).trans (by linarith only [hp.2.1, hΔL1])
    have hCL_Cϑ : S.C_L ≤ S.C_ϑ := by rw [hS.hCϑ_def]; linarith only [hCZnn]
    have hΔA_le : ∀ j : Fin 4, |ΔA j s| ≤ S.L₀ * (S.C_ϑ * Real.sqrt (V_full s)) := fun j ↦ by
      rw [hS.hL₀_def]
      exact (oscCoeff_bounds a K yStar H j hB_ϑL.1 hB_ϑL.2.1 hB_ϑL.1 hB_ϑL.1
        hB_ϑL.2.2.1 hB_ϑL.2.2.2 hB_ϑL.2.2.1 hB_ϑL.2.2.1 hΔϑ_s
        (hΔL_s.trans (mul_le_mul_of_nonneg_right hCL_Cϑ (Real.sqrt_nonneg _)))
        hΔϑ_s hΔϑ_s).2.2.1
    have hrξ_le : |c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s| ≤
        (S.C_rξ / ω) * Real.sqrt (V_full s) := by
      rw [abs_mul, abs_of_pos hc]
      have hSum4 : |∑ j : Fin 4, ΔA j s * oscAntideriv ω j s| ≤
          4 * (S.L₀ * S.C_ϑ * Real.sqrt (V_full s) / ω) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ j : Fin 4, |ΔA j s * oscAntideriv ω j s|
              ≤ ∑ _j : Fin 4, (S.L₀ * S.C_ϑ * Real.sqrt (V_full s) / ω) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact (mul_le_mul (hΔA_le j) (abs_oscAntideriv_le hωPos j s) (abs_nonneg _)
                  (mul_nonneg hS.hL0nn (mul_nonneg hS.hCϑ_pos.le
                    (Real.sqrt_nonneg _)))).trans_eq (by ring)
          _ = 4 * (S.L₀ * S.C_ϑ * Real.sqrt (V_full s) / ω) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      exact (mul_le_mul_of_nonneg_left hSum4 hc.le).trans_eq (by rw [hS.hCrξ_def]; ring)
    have hΔdL_le : |dL s - dLPi s| ≤ S.C_dL * Real.sqrt (V_full s) := by
      have heq : dL s - dLPi s = D * (Δη s + c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s) -
          (dϑ s - dϑPi s) := by dsimp only [dL, dLPi, Δη, Δξ]; ring
      rw [heq]
      have hCrξnn : 0 ≤ S.C_rξ := by
        rw [hS.hCrξ_def]; exact mul_nonneg (mul_nonneg (by positivity) hS.hL0nn) hS.hCϑ_pos.le
      have hrξ1 : |c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s| ≤
          S.C_rξ * Real.sqrt (V_full s) :=
        hrξ_le.trans (mul_le_mul_of_nonneg_right (div_le_self hCrξnn hω1.le)
          (Real.sqrt_nonneg _))
      have hSum := (abs_add_le (Δη s) _).trans (add_le_add hΔη_s hrξ1)
      have hMul : |D * (Δη s + c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s)| ≤
          D * (S.C_η * Real.sqrt (V_full s) + S.C_rξ * Real.sqrt (V_full s)) := by
        rw [abs_mul, abs_of_pos hD]
        exact mul_le_mul_of_nonneg_left hSum hD.le
      exact (abs_sub _ _).trans ((add_le_add hMul hΔdϑ_s).trans_eq (by rw [hS.hCdL_def]; ring))
    have hΔdϑ1 : |dϑ s - dϑPi s| ≤ 1 := hΔdϑ_s.trans (by
      calc
        S.C_dϑ * Real.sqrt (V_full s) ≤ S.C_dϑ * (1 / S.r_max) :=
          mul_le_mul_of_nonneg_left hVrt hCdϑnn
        _ = S.C_dϑ / S.r_max := by ring
        _ ≤ 1 := (div_le_one hS.hrmax_pos).mpr hCdϑ_rm)
    have hΔdL1 : |dL s - dLPi s| ≤ 1 := hΔdL_le.trans (by
      calc
        S.C_dL * Real.sqrt (V_full s) ≤ S.C_dL * (1 / S.r_max) :=
          mul_le_mul_of_nonneg_left hVrt hCdLnn
        _ = S.C_dL / S.r_max := by ring
        _ ≤ 1 := (div_le_one hS.hrmax_pos).mpr hCdL_rm)
    have hB_all : |dϑ s| ≤ 2 ∧ |dL s| ≤ 2 ∧ |dϑPi s| ≤ 2 ∧ |dLPi s| ≤ 2 := by
      refine ⟨?_, ?_, hp.2.2.1.trans (by norm_num), hp.2.2.2.trans (by norm_num)⟩
      · rw [show dϑ s = dϑPi s + (dϑ s - dϑPi s) by ring]
        exact (abs_add_le _ _).trans (by linarith only [hp.2.2.1, hΔdϑ1])
      · rw [show dL s = dLPi s + (dL s - dLPi s) by ring]
        exact (abs_add_le _ _).trans (by linarith only [hp.2.2.2, hΔdL1])
    have hCϑ_st : S.C_ϑ ≤ S.C_state := by
      rw [hS.hCstate_def, hS.hCϑ_def]; linarith only [hCZnn, hCηnn, hCLnn, hCdϑnn, hCdLnn]
    have hState : |Δϑ s| ≤ S.C_state * Real.sqrt (V_full s) ∧
        |ΔL s| ≤ S.C_state * Real.sqrt (V_full s) ∧
        |dϑ s - dϑPi s| ≤ S.C_state * Real.sqrt (V_full s) ∧
        |dL s - dLPi s| ≤ S.C_state * Real.sqrt (V_full s) := by
      have hCL_st : S.C_L ≤ S.C_state := by
        rw [hS.hCstate_def]; linarith only [hCZnn, hCηnn, hCdϑnn, hCdLnn]
      have hCdϑ_st : S.C_dϑ ≤ S.C_state := by
        rw [hS.hCstate_def]; linarith only [hCZnn, hCηnn, hCLnn, hCdLnn]
      have hCdL_st : S.C_dL ≤ S.C_state := by
        rw [hS.hCstate_def]; linarith only [hCZnn, hCηnn, hCLnn, hCdϑnn]
      exact ⟨hΔϑ_s.trans (mul_le_mul_of_nonneg_right hCϑ_st (Real.sqrt_nonneg _)),
        hΔL_s.trans (mul_le_mul_of_nonneg_right hCL_st (Real.sqrt_nonneg _)),
        hΔdϑ_s.trans (mul_le_mul_of_nonneg_right hCdϑ_st (Real.sqrt_nonneg _)),
        hΔdL_le.trans (mul_le_mul_of_nonneg_right hCdL_st (Real.sqrt_nonneg _))⟩
    have hΔdA_le : ∀ j : Fin 4, |ΔdA j s| ≤ S.L₁ * (S.C_state * Real.sqrt (V_full s)) :=
      fun j ↦ by
        rw [hS.hL₁_def]
        exact (oscCoeff_bounds a K yStar H j hB_ϑL.1 hB_ϑL.2.1 hB_all.1 hB_all.2.1
          hB_ϑL.2.2.1 hB_ϑL.2.2.2 hB_all.2.2.1 hB_all.2.2.2
          hState.1 hState.2.1 hState.2.2.1 hState.2.2.2).2.2.2
    let rZ := D * c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s
    let rη := -c ^ 2 * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s -
      c * ∑ j : Fin 4, ΔdA j s * oscAntideriv ω j s
    have hrZ_le : |rZ| ≤ (S.C_rZ / ω) * Real.sqrt (V_full s) := by
      have h1 : |rZ| = D * |c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s| := by
        dsimp only [rZ]; rw [mul_assoc, abs_mul, abs_of_pos hD]
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hrξ_le hD.le).trans_eq
        (by rw [hS.hCrZ_def, hS.hCrξ_def]; ring)
    have hrη_le : |rη| ≤ (S.C_rη / ω) * Real.sqrt (V_full s) := by
      have hCstnn : 0 ≤ S.C_state := by
        rw [hS.hCstate_def]; linarith only [hCZnn, hCηnn, hCLnn, hCdϑnn, hCdLnn]
      have hSum1 : |∑ j : Fin 4, ΔA j s * oscAntideriv ω j s| ≤
          4 * S.L₀ * S.C_ϑ * Real.sqrt (V_full s) / ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ j : Fin 4, |ΔA j s * oscAntideriv ω j s|
              ≤ ∑ _j : Fin 4, (S.L₀ * S.C_ϑ * Real.sqrt (V_full s) / ω) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact (mul_le_mul (hΔA_le j) (abs_oscAntideriv_le hωPos j s) (abs_nonneg _)
                  (mul_nonneg hS.hL0nn (mul_nonneg hS.hCϑ_pos.le
                    (Real.sqrt_nonneg _)))).trans_eq (by ring)
          _ = 4 * S.L₀ * S.C_ϑ * Real.sqrt (V_full s) / ω := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; ring
      have hSum2 : |∑ j : Fin 4, ΔdA j s * oscAntideriv ω j s| ≤
          4 * S.L₁ * S.C_state * Real.sqrt (V_full s) / ω := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ j : Fin 4, |ΔdA j s * oscAntideriv ω j s|
              ≤ ∑ _j : Fin 4, (S.L₁ * S.C_state * Real.sqrt (V_full s) / ω) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact (mul_le_mul (hΔdA_le j) (abs_oscAntideriv_le hωPos j s) (abs_nonneg _)
                  (mul_nonneg hS.hL1nn (mul_nonneg hCstnn (Real.sqrt_nonneg _)))).trans_eq (by ring)
          _ = 4 * S.L₁ * S.C_state * Real.sqrt (V_full s) / ω := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; ring
      have hT1 : |-c ^ 2 * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s| ≤
          4 * c ^ 2 * S.L₀ * S.C_state * Real.sqrt (V_full s) / ω := by
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg c)]
        calc
          c ^ 2 * |∑ j : Fin 4, ΔA j s * oscAntideriv ω j s|
              ≤ c ^ 2 * (4 * S.L₀ * S.C_ϑ * Real.sqrt (V_full s) / ω) :=
                mul_le_mul_of_nonneg_left hSum1 (sq_nonneg c)
          _ ≤ 4 * c ^ 2 * S.L₀ * S.C_state * Real.sqrt (V_full s) / ω := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCϑ_st
                (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg c)) hS.hL0nn))
              (Real.sqrt_nonneg (V_full s))
            exact ((div_le_div_of_nonneg_right hm hωPos.le).trans_eq' (by ring)).trans_eq (by ring)
      have hT2 : |c * ∑ j : Fin 4, ΔdA j s * oscAntideriv ω j s| ≤
          4 * c * S.L₁ * S.C_state * Real.sqrt (V_full s) / ω := by
        rw [abs_mul, abs_of_pos hc]
        exact (mul_le_mul_of_nonneg_left hSum2 hc.le).trans_eq (by ring)
      exact (abs_sub _ _).trans ((add_le_add hT1 hT2).trans_eq (by rw [hS.hCrη_def]; ring))
    have hdE := hEαDeriv s hs
    have hdO := hasDerivAt_hurwitzOdeV hD hc hK hH
      (rZ := fun _ ↦ rZ) (rη := fun _ ↦ rη) (hΔZDeriv s hs) (hΔηDeriv s hs)
    have hVdot : deriv V_full s =
        deriv E_α s + S.M_w * deriv (fun r ↦ hurwitzOdeV D c K H (ΔZ r) (Δη r)) s :=
      (hdE.1.add (hdO.differentiableAt.hasDerivAt.const_mul S.M_w)).deriv
    have hOdeRem : ((-K * H) * ΔZ s + S.ε_ode * (ΔZ s + (D / c) * Δη s)) * rZ +
        ((D / c) * Δη s + S.ε_ode * (D / c) * (ΔZ s + (D / c) * Δη s)) * rη ≤
        S.G_ode * (|ΔZ s| + |Δη s|) * (|rZ| + |rη|) := by
      have h0 := hurwitzOdeV_grad_le hD hc hK hH (ΔZ s) (Δη s) rZ rη
      dsimp only at h0
      rwa [← hS.hε_def, ← hS.hGode_def] at h0
    have hProd : (|ΔZ s| + |Δη s|) * (|rZ| + |rη|) ≤
        (S.C_Z + S.C_η) * ((S.C_rZ + S.C_rη) / ω) * V_full s := by
      have h1 : |ΔZ s| + |Δη s| ≤ (S.C_Z + S.C_η) * Real.sqrt (V_full s) :=
        (add_le_add hΔZ_s hΔη_s).trans_eq (by ring)
      have h2 : |rZ| + |rη| ≤ ((S.C_rZ + S.C_rη) / ω) * Real.sqrt (V_full s) :=
        (add_le_add hrZ_le hrη_le).trans_eq (by ring)
      have hm := mul_le_mul h1 h2 (by positivity)
        (mul_nonneg (add_nonneg hCZnn hCηnn) (Real.sqrt_nonneg _))
      exact hm.trans_eq (by
        rw [show (S.C_Z + S.C_η) * Real.sqrt (V_full s) *
              (((S.C_rZ + S.C_rη) / ω) * Real.sqrt (V_full s)) =
            (S.C_Z + S.C_η) * ((S.C_rZ + S.C_rη) / ω) *
              (Real.sqrt (V_full s) * Real.sqrt (V_full s)) by ring,
          Real.mul_self_sqrt (hV_pos s)])
    have hξSq : Δξ s ^ 2 ≤ 2 * Δη s ^ 2 + 2 * (S.C_rξ ^ 2 / ω ^ 2) * V_full s := by
      have heq : Δξ s = Δη s + c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s := by
        dsimp only [Δη]; ring
      have hrSq : (c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s) ^ 2 ≤
          (S.C_rξ ^ 2 / ω ^ 2) * V_full s := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hrξ_le 2
        simp only [sq_abs, mul_pow, div_pow, Real.sq_sqrt (hV_pos s)] at hsq
        rw [mul_pow]; exact hsq
      rw [heq]
      nlinarith only [sq_nonneg (Δη s - c * ∑ j : Fin 4, ΔA j s * oscAntideriv ω j s), hrSq]
    have hωInvSq : (ω ^ 2)⁻¹ ≤ ω⁻¹ := inv_anti₀ hωPos (by nlinarith only [hω1])
    have hRemAll : 2 * S.C_ξ * ((S.C_rξ ^ 2 / ω ^ 2) * V_full s) +
        S.M_w * (S.G_ode * (S.C_Z + S.C_η) * ((S.C_rZ + S.C_rη) / ω) * V_full s) ≤
          (S.ρ₀ / 2) * V_full s := by
      have h1 : S.C_rξ ^ 2 / ω ^ 2 ≤ S.C_rξ ^ 2 / ω := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hωInvSq (sq_nonneg _)
      have hSum : (2 * S.C_ξ * (S.C_rξ ^ 2 / ω) +
            S.M_w * S.G_ode * (S.C_Z + S.C_η) * ((S.C_rZ + S.C_rη) / ω)) *
          V_full s = (S.C_rem / ω) * V_full s := by rw [hS.hCrem_def]; ring
      have hωBd : S.C_rem / ω ≤ S.ρ₀ / 2 := by
        have hgt : 2 * S.C_rem / S.ρ₀ < ω := by
          rw [hS.hωBar_def] at hωGt
          exact (lt_add_one (2 * S.C_rem / S.ρ₀)).trans ((le_max_right _ _).trans_lt hωGt)
        rw [div_le_iff₀ hωPos]
        have hm := mul_lt_mul_of_pos_left hgt (half_pos hS.hρ₀)
        have hL : (S.ρ₀ / 2) * (2 * S.C_rem / S.ρ₀) = S.C_rem := by field_simp [hS.hρ₀.ne']
        linarith only [hm, hL]
      have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hV_pos s))
        (mul_nonneg zero_le_two hS.hCξ_pos.le)
      have hm2 := mul_le_mul_of_nonneg_right hωBd (hV_pos s)
      linarith only [hm1, hSum, hm2]
    have hNegMain : -(S.δ_w / 2) * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) +
          (∫ y in (0 : ℝ)..D, wt y s ^ 2)) - S.d3 * Δη s ^ 2 - S.d2 * ΔZ s ^ 2 ≤
        -S.ρ₀ * V_full s := by
      have hE : S.ρ₀ * E_α s ≤ (S.δ_w / 2) * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) +
          (∫ y in (0 : ℝ)..D, wt y s ^ 2)) := by
        have hρ1 : S.ρ₀ ≤ (2 / 3) * S.δ_w := by rw [hS.hρ₀_def]; exact min_le_left _ _
        have h3 : (2 / 3) * S.δ_w * E_α s ≤ (S.δ_w / 2) * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) +
            (∫ y in (0 : ℝ)..D, wt y s ^ 2)) := by
          have hb := (hEα_bnds s).2; nlinarith only [hS.hδw_pos, hb]
        have hX : 0 ≤ ∫ y in (0 : ℝ)..D, wx y s ^ 2 :=
          intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
        have hT : 0 ≤ ∫ y in (0 : ℝ)..D, wt y s ^ 2 :=
          intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
        have hEnn : 0 ≤ E_α s := (mul_nonneg (by norm_num) (add_nonneg hX hT)).trans (hEα_bnds s).1
        exact (mul_le_mul_of_nonneg_right hρ1 hEnn).trans h3
      have hO : S.ρ₀ * (S.M_w * hurwitzOdeV D c K H (ΔZ s) (Δη s)) ≤
          min S.d2 S.d3 * (ΔZ s ^ 2 + Δη s ^ 2) := by
        have hρ2 : S.ρ₀ ≤ min S.d2 S.d3 / (S.M_w * S.M_ode) := by
          rw [hS.hρ₀_def]; exact min_le_right _ _
        have hOb := (hurwitzOdeV_bounds hD hc hK hH (ΔZ s) (Δη s)).2
        have hOlo := (hurwitzOdeV_bounds hD hc hK hH (ΔZ s) (Δη s)).1
        rw [← hS.hMode_def] at hOb; rw [← hS.hmOde_def] at hOlo
        have hOnn : 0 ≤ S.M_w * hurwitzOdeV D c K H (ΔZ s) (Δη s) :=
          mul_nonneg hS.hMw_pos.le ((mul_nonneg hS.hmOde_pos.le (by positivity)).trans hOlo)
        have hP : (min S.d2 S.d3 / (S.M_w * S.M_ode)) *
              (S.M_w * hurwitzOdeV D c K H (ΔZ s) (Δη s)) ≤
            min S.d2 S.d3 * (ΔZ s ^ 2 + Δη s ^ 2) := by
          have hm1 : S.M_w * hurwitzOdeV D c K H (ΔZ s) (Δη s) ≤
              (S.M_w * S.M_ode) * (ΔZ s ^ 2 + Δη s ^ 2) := by nlinarith only [hS.hMw_pos, hOb]
          calc
            (min S.d2 S.d3 / (S.M_w * S.M_ode)) * (S.M_w * hurwitzOdeV D c K H (ΔZ s) (Δη s))
                ≤ (min S.d2 S.d3 / (S.M_w * S.M_ode)) *
                    ((S.M_w * S.M_ode) * (ΔZ s ^ 2 + Δη s ^ 2)) :=
                  mul_le_mul_of_nonneg_left hm1
                    (div_nonneg (le_min hS.hd2.le hS.hd3.le) (mul_pos hS.hMw_pos hS.hMode_pos).le)
            _ = min S.d2 S.d3 * (ΔZ s ^ 2 + Δη s ^ 2) := by
              rw [← mul_assoc, div_mul_cancel₀ _ (mul_pos hS.hMw_pos hS.hMode_pos).ne']
        exact (mul_le_mul_of_nonneg_right hρ2 hOnn).trans hP
      have hd2le : min S.d2 S.d3 ≤ S.d2 := min_le_left _ _
      have hd3le : min S.d2 S.d3 ≤ S.d3 := min_le_right _ _
      dsimp only [V_full]; nlinarith only [sq_nonneg (ΔZ s), sq_nonneg (Δη s), hE, hO, hd2le, hd3le]
    have hMwd : S.M_w * (-(D / 2) * Δη s ^ 2) = -(4 * S.C_ξ + 1) * Δη s ^ 2 := by
      rw [hS.hMw_def]; field_simp [hD.ne']; ring
    have hSqD : 0 ≤ (D * Δη s + c * ΔZ s) ^ 2 / (2 * D) := by positivity
    rw [hVdot]
    have hdE' : deriv E_α s ≤ -(S.δ_w / 2) * ((∫ y in (0 : ℝ)..D, wx y s ^ 2) +
        (∫ y in (0 : ℝ)..D, wt y s ^ 2)) + 2 * S.C_ξ * Δη s ^ 2 +
        2 * S.C_ξ * ((S.C_rξ ^ 2 / ω ^ 2) * V_full s) := by
      have hCξ_eq : 1 / (2 * c₀) + S.δ_w * D / 2 = S.C_ξ := hS.hCξ_def.symm
      rw [hCξ_eq] at hdE
      linarith only [hdE.2, mul_le_mul_of_nonneg_left hξSq hS.hCξ_pos.le]
    have hdO' : deriv (fun r ↦ hurwitzOdeV D c K H (ΔZ r) (Δη r)) s ≤
        -(D / 2) * Δη s ^ 2 - (c ^ 2 / (2 * D)) * ΔZ s ^ 2 +
          S.G_ode * (S.C_Z + S.C_η) * ((S.C_rZ + S.C_rη) / ω) * V_full s := by
      rw [hdO.deriv, ← hS.hε_def]
      linarith only [hOdeRem, mul_le_mul_of_nonneg_left hProd hS.hGode_nn, hSqD]
    have hMwO' := mul_le_mul_of_nonneg_left hdO' hS.hMw_pos.le
    have hComb : S.M_w * (-(D / 2) * Δη s ^ 2 - (c ^ 2 / (2 * D)) * ΔZ s ^ 2) +
        2 * S.C_ξ * Δη s ^ 2 = -S.d3 * Δη s ^ 2 - S.d2 * ΔZ s ^ 2 := by
      rw [mul_sub, hMwd, hS.hd3_def, hS.hd2_def]; ring
    linarith only [hdE', hMwO', hComb, hNegMain, hRemAll]
  have hBallAll : ∀ s ≥ 0, V_full s ≤ 2 * S.r_V := by
    intro T0 hT0
    by_contra hNot
    push Not at hNot
    let Sset : Set ℝ := Icc 0 T0 ∩ {s : ℝ | (3 / 2) * S.r_V ≤ V_full s}
    have hS_closed : IsClosed Sset := by
      have hContIcc : ContinuousOn V_full (Icc 0 T0) := hVCont.mono Icc_subset_Ici_self
      exact hContIcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hT0_mem : T0 ∈ Sset :=
      ⟨⟨hT0, le_rfl⟩, show (3 / 2) * S.r_V ≤ V_full T0 by linarith only [hNot, hS.hrV_pos]⟩
    have hS_bdd : BddBelow Sset := ⟨0, fun s hs ↦ hs.1.1⟩
    let t1 := sInf Sset
    have ht1_mem : t1 ∈ Sset := hS_closed.csInf_mem ⟨T0, hT0_mem⟩ hS_bdd
    have ht1_pos : 0 < t1 := by
      rcases lt_or_eq_of_le ht1_mem.1.1 with hlt | heq
      · exact hlt
      · exfalso
        have hV : (3 / 2) * S.r_V ≤ V_full 0 := heq ▸ ht1_mem.2
        linarith only [hV, hV0, hS.hrV_pos]
    have hAnti : AntitoneOn V_full (Icc 0 t1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) t1)
        (hVCont.mono Icc_subset_Ici_self) (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hVDerivAll s hs.1.le).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hlt : s < t1 := hs.2
      have hNotMem : s ∉ Sset := fun hm ↦ hlt.not_ge (csInf_le hS_bdd hm)
      have hsIn : s ∈ Icc 0 T0 := ⟨hs.1.le, hs.2.le.trans ht1_mem.1.2⟩
      have hVs : V_full s < (3 / 2) * S.r_V := by
        by_contra hge; exact hNotMem ⟨hsIn, not_lt.mp hge⟩
      have hd := hDerivStep s hs.1.le (by linarith only [hVs, hS.hrV_pos])
      have hnn := hV_pos s
      nlinarith only [hd, hnn, hS.hρ₀]
    have ht1_le0 : V_full t1 ≤ V_full 0 :=
      hAnti ⟨le_rfl, ht1_pos.le⟩ ⟨ht1_pos.le, le_rfl⟩ ht1_pos.le
    have hV1 : (3 / 2) * S.r_V ≤ V_full t1 := ht1_mem.2
    linarith only [hV1, ht1_le0, hV0, hS.hrV_pos]
  have hVExp : V_full t ≤ V_full 0 * Real.exp (-(S.ρ₀ / 2) * t) :=
    mul_exp_le_of_deriv_le hVCont (fun s hs ↦ ⟨hVDerivAll s hs.le |>.deriv ▸ hVDerivAll s hs.le,
      hDerivStep s hs.le (hBallAll s hs.le)⟩) ht
  have hVs_t := hBallAll t ht
  have hVrt_t : Real.sqrt (V_full t) ≤ 1 / S.r_max := by
    have h2r : 2 * S.r_V = (1 / S.r_max) ^ 2 := by rw [hS.hrV_def]; ring
    rw [h2r] at hVs_t
    exact (Real.sqrt_le_sqrt hVs_t).trans_eq
      (Real.sqrt_sq (div_nonneg zero_le_one hS.hrmax_pos.le))
  have hΔϑ_t := hAbsϑ_le t ht
  have hΔL_t := hAbsL_le t ht
  have hΔϑ1_t : |Δϑ t| ≤ 1 := hΔϑ_t.trans (by
    calc
      S.C_ϑ * Real.sqrt (V_full t) ≤ S.C_ϑ * (1 / S.r_max) :=
        mul_le_mul_of_nonneg_left hVrt_t hS.hCϑ_pos.le
      _ = S.C_ϑ / S.r_max := by ring
      _ ≤ 1 := (div_le_one hS.hrmax_pos).mpr hCϑ_rm)
  have hΔL1_t : |ΔL t| ≤ 1 := hΔL_t.trans (by
    calc
      S.C_L * Real.sqrt (V_full t) ≤ S.C_L * (1 / S.r_max) :=
        mul_le_mul_of_nonneg_left hVrt_t hCLnn
      _ = S.C_L / S.r_max := by ring
      _ ≤ 1 := (div_le_one hS.hrmax_pos).mpr hCL_rm)
  have hp_t := hPiBdd t ht
  have hB_t : |ϑ t| ≤ 2 ∧ |L t| ≤ 2 ∧ |ϑPi t| ≤ 2 ∧ |LPi t| ≤ 2 := by
    refine ⟨?_, ?_, hp_t.1.trans (by norm_num), hp_t.2.1.trans (by norm_num)⟩
    · rw [show ϑ t = ϑPi t + Δϑ t by dsimp only [Δϑ]; ring]
      exact (abs_add_le _ _).trans (by linarith only [hp_t.1, hΔϑ1_t])
    · rw [show L t = LPi t + ΔL t by dsimp only [ΔL]; ring]
      exact (abs_add_le _ _).trans (by linarith only [hp_t.2.1, hΔL1_t])
  have hrξ_t : |c * ∑ j : Fin 4, ΔA j t * oscAntideriv ω j t| ≤
      S.C_rξ * Real.sqrt (V_full t) := by
    rw [abs_mul, abs_of_pos hc]
    have h4 : |∑ j : Fin 4, ΔA j t * oscAntideriv ω j t| ≤
        4 * (S.L₀ * S.C_ϑ * Real.sqrt (V_full t) / ω) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j : Fin 4, |ΔA j t * oscAntideriv ω j t|
            ≤ ∑ _j : Fin 4, (S.L₀ * S.C_ϑ * Real.sqrt (V_full t) / ω) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hCL_Cϑ : S.C_L ≤ S.C_ϑ := by rw [hS.hCϑ_def]; linarith only [hCZnn]
              have hA : |ΔA j t| ≤ S.L₀ * (S.C_ϑ * Real.sqrt (V_full t)) := by
                rw [hS.hL₀_def]
                exact (oscCoeff_bounds a K yStar H j hB_t.1 hB_t.2.1 hB_t.1 hB_t.1
                  hB_t.2.2.1 hB_t.2.2.2 hB_t.2.2.1 hB_t.2.2.1 hΔϑ_t
                  (hΔL_t.trans (mul_le_mul_of_nonneg_right hCL_Cϑ (Real.sqrt_nonneg _)))
                  hΔϑ_t hΔϑ_t).2.2.1
              rw [abs_mul]
              exact (mul_le_mul hA (abs_oscAntideriv_le hωPos j t) (abs_nonneg _)
                (mul_nonneg hS.hL0nn (mul_nonneg hS.hCϑ_pos.le
                  (Real.sqrt_nonneg _)))).trans_eq (by ring)
        _ = 4 * (S.L₀ * S.C_ϑ * Real.sqrt (V_full t) / ω) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hdiv : S.L₀ * S.C_ϑ * Real.sqrt (V_full t) / ω ≤ S.L₀ * S.C_ϑ * Real.sqrt (V_full t) :=
      div_le_self (mul_nonneg (mul_nonneg hS.hL0nn hS.hCϑ_pos.le) (Real.sqrt_nonneg _)) hω1.le
    exact (mul_le_mul_of_nonneg_left
      (h4.trans (mul_le_mul_of_nonneg_left hdiv (by norm_num))) hc.le).trans_eq
      (by rw [hS.hCrξ_def]; ring)
  have hΘ_sq : (Θ t - ΘPi t) ^ 2 ≤ (2 * S.C_Z ^ 2 + 2 * S.C_L ^ 2) * V_full t := by
    rw [← hΔϑEq t, show Δϑ t = ΔZ t - ΔL t by dsimp only [Δϑ, ΔZ, ΔL, L, LPi]; ring]
    have h1 : (ΔZ t - ΔL t) ^ 2 ≤ 2 * ΔZ t ^ 2 + 2 * ΔL t ^ 2 := by
      nlinarith only [sq_nonneg (ΔZ t + ΔL t)]
    have hZsq : ΔZ t ^ 2 ≤ S.C_Z ^ 2 * V_full t := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hAbsZ_le t) 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (hV_pos t)] at h
    have hLsq : ΔL t ^ 2 ≤ S.C_L ^ 2 * V_full t := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hΔL_t 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (hV_pos t)] at h
    linarith only [h1, hZsq, hLsq]
  have hξ_sq : (ξ t - ξPi t) ^ 2 ≤ (2 * S.C_η ^ 2 + 2 * S.C_rξ ^ 2) * V_full t := by
    have heq : ξ t - ξPi t = Δη t + c * ∑ j : Fin 4, ΔA j t * oscAntideriv ω j t := by
      dsimp only [Δη, Δξ]; ring
    rw [heq]
    have h1 : (Δη t + c * ∑ j : Fin 4, ΔA j t * oscAntideriv ω j t) ^ 2 ≤
        2 * Δη t ^ 2 + 2 * (c * ∑ j : Fin 4, ΔA j t * oscAntideriv ω j t) ^ 2 := by
      nlinarith only [sq_nonneg (Δη t - c * ∑ j : Fin 4, ΔA j t * oscAntideriv ω j t)]
    have hηsq : Δη t ^ 2 ≤ S.C_η ^ 2 * V_full t := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hAbsη_le t) 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (hV_pos t)] at h
    have hrSq : (c * ∑ j : Fin 4, ΔA j t * oscAntideriv ω j t) ^ 2 ≤ S.C_rξ ^ 2 * V_full t := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hrξ_t 2
      rwa [sq_abs, mul_pow S.C_rξ, Real.sq_sqrt (hV_pos t)] at h
    linarith only [h1, hηsq, hrSq]
  have hEpert_le : splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t ≤ S.C_lo_E * V_full t := by
    have hSum : (∫ y in (0 : ℝ)..D, deriv (fun z ↦ α z t - αPi z t) y ^ 2) +
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ α y s - αPi y s) t ^ 2) ≤ 4 * V_full t :=
      hNormSq_V t
    rw [splitPerturbationEnergy_apply, hS.hCloE_def]
    linarith only [hΘ_sq, hξ_sq, hSum]
  calc
    splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi t ≤ S.C_lo_E * V_full t := hEpert_le
    _ ≤ S.C_lo_E * (V_full 0 * Real.exp (-(S.ρ₀ / 2) * t)) :=
      mul_le_mul_of_nonneg_left hVExp hS.hCloE_pos.le
    _ ≤ S.C_lo_E * (S.C_init_V * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 *
          Real.exp (-(S.ρ₀ / 2) * t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV0_le (Real.exp_pos _).le)
        hS.hCloE_pos.le
    _ = S.κ * splitPerturbationEnergy D α αPi Θ ΘPi ξ ξPi 0 * Real.exp (-(S.ρ₀ / 2) * t) := by
      rw [hS.hκ_def]; ring

end

end Papers.arxiv_2601_02607
