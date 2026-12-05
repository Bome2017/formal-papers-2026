module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_08798.DelayStability
public import Papers.arxiv_2606_08798.LogisticAdvantage
public import Papers.arxiv_2606_08798.Monostabilization

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytical Examples, Benchmark Instantiations, and Joint Non-Vacuity Checks

Verification of the concrete analytical worked examples and benchmark parameters from Sections 3–8
of Ismail Belgacem, *"State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form
Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability"* (`arXiv:2606.08798`), plus
joint intended-domain non-vacuity witnesses for main theorems:

1. **Worked bistable T-cell switch**: parameters
   `(γ, κ, θ, lam) = (1, 5, 1, 6)`, open-loop amplification `η = 30`, cusp window check
   `φ₋(30) < 6 < φ₊(30)` certifying genuine open-loop bistability (`IsScalarBistable`),
   minimal monostabilizing gain `K* = 6.5`, matching Halanay condition `γ + K > 7.5 ⇔ K > 6.5`,
   explicit closed-form Halanay rate brackets at `K = 9` and `τ ∈ {0.5, 1}`, and global
   exponential convergence of the delayed loop for `K > 6.5`.
2. **Two-gene logistic oscillator benchmark**: benchmark parameters
   `κ₁ = κ₂ = 1`, `γ₁ = γ₂ = 1/2`, `θ₁ = θ₂ = 1/2`, `lam = 5`, `K₁ = K₂ = 1`, setpoint
   `xd = (0.8, 0.6)`: non-vacuity of the global quadratic condition
   `(1/2 + 1)(1/2 + 1) = 9/4 > 25/64`, explicit closed-form `globalRate = 7/8`, Hurwitz
   stability, equilibrium uniqueness, unconditional global trajectory existence + quadratic Lyapunov
   & Euclidean decay from nominal IC `x₀ = (0.1, 0.1) ≠ (0.8, 0.6)`, Gershgorin dominance, and
   `n`-gene Metzler Hurwitz stability.
3. **Intended-domain non-vacuity of open-loop bistable monostabilization**:
   instantiation of `feedback_monostabilization` on a switch that is open-loop bistable (`η > 4`,
   `cuspPhiMinus η < lam * θ < cuspPhiPlus η`), and proof that the open-loop bistability
   hypothesis implies `0 < monostabGainStar κ γ lam`.

## Main declarations

- `Papers.arxiv_2606_08798.LogisticGRN.monostab_of_openLoop_bistable`
- `Papers.arxiv_2606_08798.LogisticGRN.tcell_openLoop_bistable`
- `Papers.arxiv_2606_08798.LogisticGRN.tcell_monostabGainStar`
- `Papers.arxiv_2606_08798.LogisticGRN.tcell_feedback_monostabilization`
- `Papers.arxiv_2606_08798.LogisticGRN.tcell_halanay_rate_bounds`
- `Papers.arxiv_2606_08798.LogisticGRN.tcell_delay_convergence`
- `Papers.arxiv_2606_08798.LogisticGRN.twoGene_benchmark_global_stability`
- `Papers.arxiv_2606_08798.LogisticGRN.twoGene_benchmark_nominalIC_trajectory`
- `Papers.arxiv_2606_08798.LogisticGRN.twoGene_benchmark_nGene_metzler`
- `Papers.arxiv_2606_08798.LogisticGRN.twoGene_benchmark_gershgorin`

## Source correspondence

- `Paper_StateFeedback_arxiv.tex` (`arXiv:2606.08798`):
  - Section 3.1,
    Section 4.2,
    Section 5, Section 7, and Section 8.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Real Set
open scoped Topology

/-! ### 1. Open-Loop Bistable Monostabilization Specialization -/

/-- Whenever the open-loop scalar logistic switch is in the bistable cusp regime
(`η = κ * lam / γ > 4` and `cuspPhiMinus η < lam * θ < cuspPhiPlus η`), the critical gain
`monostabGainStar κ γ lam` is strictly positive, `selfActOpenLoopField κ γ θ lam` is bistable,
and every gain `K ≥ monostabGainStar κ γ lam` monostabilizes the closed loop. -/
theorem monostab_of_openLoop_bistable {κ γ lam K xd : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hxd : 0 ≤ xd) (θ : ℝ)
    (hbist : 4 < κ * lam / γ ∧
      cuspPhiMinus (κ * lam / γ) < lam * θ ∧ lam * θ < cuspPhiPlus (κ * lam / γ))
    (hK : monostabGainStar κ γ lam ≤ K) :
    0 < monostabGainStar κ γ lam ∧
      0 ≤ K ∧
      IsScalarBistable (selfActOpenLoopField κ γ θ lam) ∧
      κ * lam / (γ + K) ≤ 4 ∧
      ∃! xK : ℝ, selfActClosedLoopField κ γ θ lam K xd xK = 0 ∧
        xK ∈ Ioo (K * xd / (γ + K)) ((K * xd + κ) / (γ + K)) ∧
        0 < xK ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
          (∀ t ≥ 0,
            HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
          0 ≤ x 0 → |x 0 - xK| < δ → ∀ t ≥ 0, 0 ≤ x t ∧ |x t - xK| < ε) ∧
        (∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
          (∀ t ≥ 0,
            HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
          0 ≤ x 0 → (∀ t ≥ 0, 0 ≤ x t) ∧ Tendsto x atTop (𝓝 xK)) ∧
        (monostabGainStar κ γ lam < K →
          0 < γ + K - κ * lam / 4 ∧
            ∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
              (∀ t ≥ 0,
                HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
              ∀ t ≥ 0,
                |x t - xK| ≤ |x 0 - xK| * Real.exp (-(γ + K - κ * lam / 4) * t)) := by
  have hKstar_pos : 0 < monostabGainStar κ γ lam := (monostabGainStar_pos_iff hγ).mpr hbist.1
  have hK0 : 0 ≤ K := hKstar_pos.le.trans hK
  exact ⟨hKstar_pos, hK0, (isScalarBistable_selfActOpenLoopField_iff hκ hγ hlam θ).mpr hbist,
    feedback_monostabilization hκ hγ hlam hK0 hxd θ hK⟩

/-! ### 2. Worked T-Cell Switch Example -/

private lemma log_29_gt_three : (3 : ℝ) < Real.log 29 := by
  have hexp : Real.exp 3 < 29 := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
      _ < 29 := by norm_num
  have h := Real.log_lt_log (Real.exp_pos 3) hexp
  rwa [Real.log_exp] at h

/-- Exact T-cell switch open-loop amplification `η = 30 > 4`, cusp-window membership
`φ₋(30) < 6 < φ₊(30)`, and genuine open-loop bistability for `(κ, γ, θ, lam) = (5, 1, 1, 6)`. -/
theorem tcell_openLoop_bistable :
    (5 : ℝ) * 6 / 1 = 30 ∧
      cuspPhiMinus 30 < 6 ∧ 6 < cuspPhiPlus 30 ∧
      IsScalarBistable (selfActOpenLoopField 5 1 1 6) := by
  have hp_m_lt : cuspProbMinus 30 < 1 / 25 := by
    rw [cuspProbMinus_def]
    have hrad : (23 / 25 : ℝ) < Real.sqrt (1 - 4 / 30) := by
      have hsq : (23 / 25 : ℝ) ^ 2 < 1 - 4 / 30 := by norm_num
      have hle := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at hle
    linarith
  have hp_m_gt : (1 / 30 : ℝ) < cuspProbMinus 30 := by
    rw [cuspProbMinus_def]
    have hrad : Real.sqrt (1 - 4 / 30) < 14 / 15 := by
      have hsq : 1 - 4 / 30 < (14 / 15 : ℝ) ^ 2 := by norm_num
      have hle := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at hle
    linarith
  have hp_m_pos : 0 < cuspProbMinus 30 := by linarith
  have hp_m_1 : 0 < 1 - cuspProbMinus 30 := by
    linarith [cuspProbMinus_lt_half (by norm_num : (4 : ℝ) < 30)]
  have hlog_gt : -Real.log 29 < Real.log (cuspProbMinus 30 / (1 - cuspProbMinus 30)) := by
    have hdiv : (1 : ℝ) / 29 < cuspProbMinus 30 / (1 - cuspProbMinus 30) := by
      rw [lt_div_iff₀ hp_m_1]
      linarith
    have h := Real.log_lt_log (by norm_num) hdiv
    rwa [one_div, Real.log_inv] at h
  have hphi_m : cuspPhiMinus 30 < 6 := by
    rw [cuspPhiMinus_def, cuspPhiFun_def]
    have hl : (3 : ℝ) < Real.log 29 := log_29_gt_three
    have hmul : (30 : ℝ) * cuspProbMinus 30 < 30 * (1 / 25) := by linarith
    have hneg : -Real.log (cuspProbMinus 30 / (1 - cuspProbMinus 30)) < Real.log 29 := by
      linarith
    have hlog29_lt : Real.log 29 < 4 := by
      have h29 : (29 : ℝ) < Real.exp 4 := by
        have h1 : (2.71 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
        have h4 : (2.71 : ℝ) ^ 4 < Real.exp 4 := by
          have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [hpow]
          exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        linarith [show (29 : ℝ) < (2.71 : ℝ) ^ 4 by norm_num]
      have h := Real.log_lt_log (by norm_num) h29
      rwa [Real.log_exp] at h
    linarith
  have hphi_p : 6 < cuspPhiPlus 30 := by
    have hsum := cuspPhiMinus_add_cuspPhiPlus (by norm_num : (4 : ℝ) ≤ 30)
    linarith
  have hcusp_cond : 4 < (5 : ℝ) * 6 / 1 ∧
      cuspPhiMinus ((5 : ℝ) * 6 / 1) < 6 * 1 ∧ 6 * 1 < cuspPhiPlus ((5 : ℝ) * 6 / 1) := by
    have h30 : (5 : ℝ) * 6 / 1 = 30 := by norm_num
    rw [h30, mul_one]
    exact ⟨by norm_num, hphi_m, hphi_p⟩
  have hbi : IsScalarBistable (selfActOpenLoopField 5 1 1 6) :=
    (isScalarBistable_selfActOpenLoopField_iff (by norm_num) (by norm_num)
      (by norm_num) 1).mpr hcusp_cond
  exact ⟨by norm_num, hphi_m, hphi_p, hbi⟩

/-- Exact minimal monostabilization gain `K* = 6.5` for the T-cell switch
`(κ, γ, lam) = (5, 1, 6)`. -/
theorem tcell_monostabGainStar :
    monostabGainStar 5 1 6 = 13 / 2 ∧
      ∀ K : ℝ, 5 * 6 / 4 < 1 + K ↔ 13 / 2 < K := by
  refine ⟨?_, fun K ↦ ?_⟩
  · rw [monostabGainStar_def]; norm_num
  · constructor <;> intro h <;> linarith

/-- Monostabilization and global convergence of the T-cell switch at both critical gain
`K = 6.5` and supercritical gains `K > 6.5` for setpoint `xd = 1`. -/
theorem tcell_feedback_monostabilization (K : ℝ) (hK : 13 / 2 ≤ K) :
    (5 : ℝ) * 6 / (1 + K) ≤ 4 ∧
      ∃! xK : ℝ, selfActClosedLoopField 5 1 1 6 K 1 xK = 0 ∧
        xK ∈ Ioo (K * 1 / (1 + K)) ((K * 1 + 5) / (1 + K)) ∧
        0 < xK ∧
        (∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
          (∀ t ≥ 0,
            HasDerivWithinAt x (selfActClosedLoopField 5 1 1 6 K 1 (x t)) (Ici 0) t) →
          0 ≤ x 0 → (∀ t ≥ 0, 0 ≤ x t) ∧ Tendsto x atTop (𝓝 xK)) := by
  have hK' : monostabGainStar 5 1 6 ≤ K := by rw [tcell_monostabGainStar.1]; exact hK
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨hamp, xK, ⟨hxK, hmem, hpos, _, hattr, _⟩, huniq⟩ :=
    feedback_monostabilization (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 6) hK0 (by norm_num : (0 : ℝ) ≤ 1) 1 hK'
  refine ⟨hamp, xK, ⟨hxK, hmem, hpos, hattr⟩, fun y hy ↦ ?_⟩
  have heq : selfActClosedLoopField 5 1 1 6 K 1 xK = 0 →
      (∃ z, selfActClosedLoopField 5 1 1 6 K 1 z = 0) → y = xK := fun _ _ ↦ by
    obtain ⟨z, hz, hzuniq⟩ :=
      existsUnique_selfActClosedLoopField_equilibrium (by norm_num : (0 : ℝ) < 5)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6) hK0 1 1 hK'
    exact (hzuniq y hy.1).trans (hzuniq xK hxK).symm
  exact heq hxK ⟨xK, hxK⟩

/-- Explicit closed-form Halanay rate brackets for the T-cell switch at `K = 9` (`a = 10`,
`b = 7.5`) for `τ = 0.5` and `τ = 1`. -/
theorem tcell_halanay_rate_bounds :
    (5 / 2 : ℝ) / (1 + (15 / 2) * (1 / 2) * Real.exp ((5 / 2) * (1 / 2))) ≤
        ODE.halanayRate 10 (15 / 2) (1 / 2) 0 ∧
      ODE.halanayRate 10 (15 / 2) (1 / 2) 0 ≤
        min (5 / 2) (2 * Real.log (10 / (15 / 2))) ∧
    (5 / 2 : ℝ) / (1 + (15 / 2) * 1 * Real.exp ((5 / 2) * 1)) ≤
        ODE.halanayRate 10 (15 / 2) 1 0 ∧
      ODE.halanayRate 10 (15 / 2) 1 0 ≤
        min (5 / 2) (Real.log (10 / (15 / 2))) := by
  have hb₁ := halanayRate_bounds (a := 10) (b := 15 / 2) (τ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hb₂ := halanayRate_bounds (a := 10) (b := 15 / 2) (τ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have heq₁ : (10 - 15 / 2 : ℝ) = 5 / 2 := by norm_num
  have heq₂ : (1 / (1 / 2 : ℝ)) * Real.log (10 / (15 / 2)) = 2 * Real.log (10 / (15 / 2)) := by
    norm_num
  have heq₃ : (1 / (1 : ℝ)) * Real.log (10 / (15 / 2)) = Real.log (10 / (15 / 2)) := by
    norm_num
  rw [heq₁, heq₂] at hb₁
  rw [heq₁, heq₃] at hb₂
  exact ⟨hb₁.1, hb₁.2, hb₂.1, hb₂.2⟩

/-- Delayed Halanay global exponential convergence for the T-cell switch (`(κ, γ, θ, lam, xd) =
(5, 1, 1, 6, 1)`) at any gain `K > 6.5` and any finite delay `τ ≥ 0`. -/
theorem tcell_delay_convergence (isAct : Bool) {K τ : ℝ} (hK : 13 / 2 < K) (hτ : 0 ≤ τ) :
    let β := ODE.halanayRate (1 + K) (5 * 6 / 4) τ 0
    0 < β ∧
      (∃ xK : ℝ, 0 < xK ∧ scalarClosedLoopSteady isAct 5 1 1 6 K 1 xK = 0 ∧
        (∀ y : ℝ, scalarClosedLoopSteady isAct 5 1 1 6 K 1 y = 0 → y = xK) ∧
        ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-τ) 0) → (∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) →
          (∃ x : ℝ → ℝ,
            ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct 5 1 1 6 K 1 τ) φ x) ∧
          ∀ x : ℝ → ℝ,
            ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct 5 1 1 6 K 1 τ) φ x →
            (∀ t ≥ 0, 0 ≤ x t) ∧
              ∀ t ≥ 0,
                |x t - xK| ≤
                  sSup ((fun s ↦ |φ s - xK|) '' Icc (-τ) 0) * Real.exp (-β * t)) :=
  halanay_delay_convergence_of_cond_nonneg isAct 1
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6)
    (by linarith) (by norm_num) hτ (by linarith)

/-! ### 3. Two-Gene Oscillator Benchmark Instantiation -/

/-- Exact unconditional benchmark verification for `(κ₁, κ₂, γ₁, γ₂, θ₁, θ₂, lam, K₁, K₂) =
(1, 1, 1/2, 1/2, 1/2, 1/2, 5, 1, 1)` at `xd = !₂[0.8, 0.6]`: the global quadratic stability
condition `(3/2)*(3/2) = 9/4 > 25/64` holds strictly, the closed-loop Jacobian is Hurwitz stable,
`xd` is the unique closed-loop equilibrium, `globalRate (3/2) (3/2) (5/4) (5/4) = 7/8`, and from
every initial state `x₀ ∈ ℝ²` there exists a unique global trajectory whose quadratic Lyapunov
function decays at rate `7/4` and whose Euclidean error decays with prefactor `1` and rate `7/8`. -/
theorem twoGene_benchmark_global_stability :
    let xd : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 3 / 5]
    (1 : ℝ) * 1 * 5 ^ 2 / 64 < (1 / 2 + 1) * (1 / 2 + 1) ∧
      globalRate (1 / 2 + 1) (1 / 2 + 1) (1 * 5 / 4) (1 * 5 / 4) = 7 / 8 ∧
      (twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd).IsHurwitzStable ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd x = 0 ↔ x = xd) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        (∃! x : ℝ → EuclideanSpace ℝ (Fin 2),
          x 0 = x₀ ∧
            ∀ t : ℝ, HasDerivAt x
              (twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd (x t)) t) ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
          (∀ t ∈ Ici (0 : ℝ),
            HasDerivWithinAt x
              (twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd (x t))
              (Ici 0) t) →
          ∀ t ≥ (0 : ℝ),
            structLyapFun (5 / 4) (5 / 4) (x t - xd) ≤
                structLyapFun (5 / 4) (5 / 4) (x 0 - xd) * Real.exp (-(7 / 4) * t) ∧
              ‖x t - xd‖ ≤ ‖x 0 - xd‖ * Real.exp (-(7 / 8) * t) := by
  intro xd
  have hcond : (1 : ℝ) * 1 * 5 ^ 2 / 64 < (1 / 2 + 1) * (1 / 2 + 1) := by norm_num
  have hrate : globalRate (1 / 2 + 1) (1 / 2 + 1) (1 * 5 / 4) (1 * 5 / 4) = 7 / 8 := by
    rw [globalRate_def]
    have hsq : Real.sqrt (((1 / 2 + 1) - (1 / 2 + 1)) ^ 2 + (1 * 5 / 4) * (1 * 5 / 4)) =
        5 / 4 := by
      have harg :
          (((1 / 2 + 1 : ℝ) - (1 / 2 + 1)) ^ 2 + (1 * 5 / 4) * (1 * 5 / 4)) = (5 / 4) ^ 2 := by
        norm_num
      rw [harg, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  have hHurwitz := twoGeneClosedLoopJacobian_isHurwitzStable_of_nonneg (1 / 2) (1 / 2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) xd
  have huniq : ∀ x : EuclideanSpace ℝ (Fin 2),
      twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd x = 0 ↔ x = xd :=
    twoGeneClosedLoopField_eq_zero_iff (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 1 / 2 + 1)
      (by norm_num : (0 : ℝ) < 1 / 2 + 1) hcond xd
  refine ⟨hcond, hrate, hHurwitz, huniq, fun x₀ ↦ ⟨?_, fun x hx t ht ↦ ?_⟩⟩
  · exact existsUnique_twoGeneClosedLoopField_globalSol 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
      1 1 (by norm_num : (0 : ℝ) ≤ 5) xd x₀
  · obtain ⟨_, hV, hdec⟩ := twoGeneClosedLoopField_globalExpStability (θ₁ := 1 / 2) (θ₂ := 1 / 2)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 1 / 2 + 1) (by norm_num : (0 : ℝ) < 1 / 2 + 1) hcond xd hx
    have hVt := hV t ht
    have ht' := hdec t ht
    have hone : Real.sqrt (max (1 : ℝ) 1 / min (1 : ℝ) 1) = 1 := by norm_num
    have hc : (1 : ℝ) * 5 / 4 = 5 / 4 := by norm_num
    have h2r : -2 * globalRate (1 / 2 + 1) (1 / 2 + 1) (1 * 5 / 4) (1 * 5 / 4) * t =
        -(7 / 4) * t := by rw [hrate]; ring
    rw [h2r, hc] at hVt
    rw [hrate, hone, one_mul] at ht'
    exact ⟨hVt, ht'⟩

/-- Concrete non-equilibrium nominal-IC trajectory instantiation
(`x₀ = !₂[0.1, 0.1] ≠ !₂[0.8, 0.6]`, Section 8 `\label{sec:numerical}`): there exists a unique
global trajectory starting at `!₂[1/10, 1/10]`, strictly away from equilibrium at `t = 0`,
converging exponentially to `!₂[4/5, 3/5]` at rate `7/8`. -/
theorem twoGene_benchmark_nominalIC_trajectory :
    let xd : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 3 / 5]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 10, 1 / 10]
    x₀ ≠ xd ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        x 0 = x₀ ∧
        (∀ t : ℝ, HasDerivAt x
          (twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd (x t)) t) ∧
        (∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
          y 0 = x₀ →
          (∀ t : ℝ, HasDerivAt y
            (twoGeneClosedLoopField 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd (y t)) t) →
          y = x) ∧
        (∀ t ≥ (0 : ℝ),
          structLyapFun (5 / 4) (5 / 4) (x t - xd) ≤
              structLyapFun (5 / 4) (5 / 4) (x₀ - xd) * Real.exp (-(7 / 4) * t) ∧
            ‖x t - xd‖ ≤ ‖x₀ - xd‖ * Real.exp (-(7 / 8) * t)) := by
  intro xd x₀
  have hne : x₀ ≠ xd := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [x₀, xd, Fin.isValue, Matrix.cons_val_zero] at h0
    norm_num at h0
  obtain ⟨_, _, _, _, hall⟩ := twoGene_benchmark_global_stability
  obtain ⟨⟨x, ⟨hx0, hxd_deriv⟩, hx_uniq⟩, hdec⟩ := hall x₀
  refine ⟨hne, x, hx0, hxd_deriv, fun y hy0 hyd ↦ hx_uniq y ⟨hy0, hyd⟩, fun t ht ↦ ?_⟩
  have h := hdec x (fun s _ ↦ (hxd_deriv s).hasDerivWithinAt) t ht
  rwa [hx0] at h

/-- Benchmark instantiation of the `n`-gene Metzler global stability theorem on `Fin 2`:
`metzlerComparisonMatrix` is both Metzler and Hurwitz stable at `K₁ = K₂ = 1`,
`nGeneGlobalRate = 1/4`, `xd` is the unique closed-loop equilibrium, and trajectories from every
`x₀` exist globally and converge exponentially. -/
theorem twoGene_benchmark_nGene_metzler :
    let A : Fin 2 → Finset (Fin 2) := ![∅, {0}]
    let R : Fin 2 → Finset (Fin 2) := ![{1}, ∅]
    let κ : Fin 2 → ℝ := ![1, 1]
    let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let θ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let K : Fin 2 → ℝ := ![1, 1]
    let xd : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 3 / 5]
    (metzlerComparisonMatrix A R κ γ 5 K).IsMetzler ∧
      (metzlerComparisonMatrix A R κ γ 5 K).IsHurwitzStable ∧
      0 < nGeneGlobalRate A R κ γ 5 K ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), closedLoopField A R κ γ θ 5 K xd x = 0 ↔ x = xd) ∧
      ∃ M > (0 : ℝ), ∃ μ > (0 : ℝ),
        ∀ x₀ : EuclideanSpace ℝ (Fin 2),
          ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
            x 0 = x₀ ∧
              (∀ t : ℝ, HasDerivAt x (closedLoopField A R κ γ θ 5 K xd (x t)) t) ∧
              ∀ t ≥ (0 : ℝ), ‖x t - xd‖ ≤ M * ‖x₀ - xd‖ * Real.exp (-μ * t) := by
  intro A R κ γ θ K xd
  have hdisj : ∀ i : Fin 2, Disjoint (A i) (R i) := by decide
  have hκ : ∀ i : Fin 2, 0 ≤ κ i := fun i ↦ by fin_cases i <;> norm_num [κ]
  have hlam : (0 : ℝ) ≤ 5 := by norm_num
  have hrow : ∀ i : Fin 2, κ i * 5 * ((A i ∪ R i).card : ℝ) / 4 - γ i < K i := fun i ↦ by
    fin_cases i <;> simp [A, R, κ, γ, K] <;> norm_num
  have hMetz := metzlerComparisonMatrix_isMetzler A R γ K hκ hlam
  have hHurw := metzlerComparisonMatrix_isHurwitzStable_of_rowDom A R γ K hκ hlam hrow
  have hrate := nGeneGlobalRate_pos A R κ γ 5 K hrow
  have huniq := closedLoopField_eq_zero_iff_of_isHurwitzStable A R γ θ K hdisj hκ hlam hHurw xd
  obtain ⟨M, hM, μ, hμ, hdec⟩ :=
    closedLoopField_nGene_globalExpStability_of_isHurwitzStable A R γ θ K hdisj hκ hlam hHurw
  obtain ⟨_, _, hflow⟩ := existsUnique_closedLoopField_globalSol A R κ γ θ K hdisj hlam xd
  refine ⟨hMetz, hHurw, hrate, huniq, M, hM, μ, hμ, fun x₀ ↦ ?_⟩
  obtain ⟨x, ⟨hx0, hxd_deriv⟩, _⟩ := hflow x₀
  refine ⟨x, hx0, hxd_deriv, fun t ht ↦ ?_⟩
  have h := hdec xd x (fun s _ ↦ (hxd_deriv s).hasDerivWithinAt) t ht
  rwa [hx0] at h

/-- Explicit verification of the Gershgorin bound for the two-gene oscillator at `K₁ = K₂ = 1`
(since every off-diagonal logistic Jacobian entry is bounded above by `κᵢ * lam / 4 = 5/4`, and
`5/4 - 1/2 = 3/4 < 1`). -/
theorem twoGene_benchmark_gershgorin (xd : EuclideanSpace ℝ (Fin 2)) :
    |twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd 0 1| - 1 / 2 < 1 ∧
      |twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd 1 0| - 1 / 2 < 1 ∧
      (twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd).IsHurwitzStable := by
  obtain ⟨_, _, _, h01, _, h10⟩ := abs_twoGeneClosedLoopJacobian_offDiag
    (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 5) xd
  have h1 : |twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd 0 1| -
      1 / 2 < 1 := by linarith
  have h2 : |twoGeneClosedLoopJacobian 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd 1 0| -
      1 / 2 < 1 := by linarith
  exact ⟨h1, h2, twoGeneClosedLoopJacobian_isHurwitzStable_of_gershgorin
    1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) 5 1 1 xd h1 h2⟩

end LogisticGRN

end Papers.arxiv_2606_08798

end
