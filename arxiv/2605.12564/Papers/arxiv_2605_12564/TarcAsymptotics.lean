module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Neuman, Miloslav Capek, Lukas
   Jelinek, "Multiport Antenna Q-factor", arXiv:2605.12564 (v1),
   https://arxiv.org/abs/2605.12564v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12564/README.md.
-/

public import Papers.arxiv_2605_12564.TarcQFactor
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Norm

/-!
# Second-Order Efficiency Taylor Expansion and First-Order TARC Asymptotics

This module formalizes the second-order Taylor expansion of total antenna efficiency around a
resonant peak frequency $\omega_0$, the resulting first-order asymptotic approximation of the
total active reflection coefficient (TARC) in both lossless ($\eta_{\max} = 1$) and lossy
($\eta_{\max} < 1$) regimes, and the fractional bandwidth prediction formula
$F \approx 2\Gamma^{\mathrm{t}}_{\max} / Q_{\Gamma^{\mathrm{t}}}$.

## Main declarations

* `Papers.arxiv_2605_12564.tarcFirstOrderApprox`: lossless first-order TARC approximation
  $\frac{\lvert\omega - \omega_0\rvert}{\omega_0} Q_{\Gamma^{\mathrm{t}}}$.
* `Papers.arxiv_2605_12564.bandwidthApproxFromQ`: fractional bandwidth prediction
  $2\Gamma^{\mathrm{t}}_{\max} / Q_{\Gamma^{\mathrm{t}}}$.
* `Papers.arxiv_2605_12564.fractionalBandwidth_eq_bandwidthApproxFromQ`: exact symmetric
  fractional bandwidth identity $(\omega_+ - \omega_-) / \omega_0 =
  2\Gamma^{\mathrm{t}}_{\max} / Q_{\Gamma^{\mathrm{t}}}$ for the first-order TARC model.
* `Papers.arxiv_2605_12564.lossyTarcFirstOrderApprox`: lossy first-order TARC approximation
  around $\eta_{\max} < 1$.
* `Papers.arxiv_2605_12564.efficiency_taylor_second_order`: second-order Taylor approximation
  of lossless total efficiency around $\omega_0$.
* `Papers.arxiv_2605_12564.tarc_first_order_asymptotic`: $O(\lvert\omega - \omega_0\rvert^2)$
  error bound for the lossless first-order TARC approximation.
* `Papers.arxiv_2605_12564.lossy_efficiency_le_rad_max`: upper bound
  $\eta(\omega) = \eta_{\mathrm{match}}(\omega)\eta_{\mathrm{rad}}(\omega) \le
  \eta_{\mathrm{rad},\max} < 1$ on lossy total efficiency.
* `Papers.arxiv_2605_12564.lossy_efficiency_taylor_second_order`: second-order Taylor
  expansion of lossy total efficiency around $\eta_{\max} < 1$.
* `Papers.arxiv_2605_12564.lossy_tarc_first_order_asymptotic`:
  $O(\lvert\omega - \omega_0\rvert^3)$ error bound for the lossy TARC approximation.

## Source correspondence

* Section IV (`sec:TARCApproximation`, `eq:EfficiencyTaylorExpansion`, `eq:TARCApprox`,
  `eq:FBWApproxQ`, `eq:TARCApproxLossy`) of `main.tex`
  (`arXiv:2605.12564v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12564

open scoped Topology
open Filter

/-- First-order TARC approximation
$\Gamma^{\mathrm{t}}(\omega) \approx \frac{\lvert\omega - \omega_0\rvert}{\omega_0}
Q_{\Gamma^{\mathrm{t}}}$. -/
noncomputable def tarcFirstOrderApprox (ω ω₀ Q_tarc : ℝ) : ℝ :=
  (|ω - ω₀| / ω₀) * Q_tarc

theorem tarcFirstOrderApprox_def (ω ω₀ Q_tarc : ℝ) :
    tarcFirstOrderApprox ω ω₀ Q_tarc = (|ω - ω₀| / ω₀) * Q_tarc := rfl

/-- Fractional bandwidth prediction $F \approx 2 \Gamma^{\mathrm{t}}_{\max} /
Q_{\Gamma^{\mathrm{t}}}$. -/
noncomputable def bandwidthApproxFromQ (tarcMax Q_tarc : ℝ) : ℝ :=
  2 * tarcMax / Q_tarc

theorem bandwidthApproxFromQ_def (tarcMax Q_tarc : ℝ) :
    bandwidthApproxFromQ tarcMax Q_tarc = 2 * tarcMax / Q_tarc := rfl

/-- Exact symmetric fractional bandwidth identity for the first-order TARC model: if
$\omega_\pm = \omega_0 \pm \Delta\omega$ satisfy
$\Gamma^{\mathrm{t}}_{\max} = \frac{\lvert\omega_\pm - \omega_0\rvert}{\omega_0}
Q_{\Gamma^{\mathrm{t}}}$ with $\Delta\omega \ge 0$, $\omega_0 > 0$, and
$Q_{\Gamma^{\mathrm{t}}} > 0$, then $(\omega_+ - \omega_-) / \omega_0 =
2 \Gamma^{\mathrm{t}}_{\max} / Q_{\Gamma^{\mathrm{t}}}$. -/
theorem fractionalBandwidth_eq_bandwidthApproxFromQ {ω₀ Δω Q_tarc tarcMax : ℝ}
    (hω₀ : 0 < ω₀) (hΔω : 0 ≤ Δω) (hQ : 0 < Q_tarc)
    (htarc : tarcMax = tarcFirstOrderApprox (ω₀ + Δω) ω₀ Q_tarc) :
    fractionalBandwidth (ω₀ - Δω) (ω₀ + Δω) ω₀ = bandwidthApproxFromQ tarcMax Q_tarc := by
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  have hQ_ne : Q_tarc ≠ 0 := hQ.ne'
  rw [fractionalBandwidth_def, bandwidthApproxFromQ_def, htarc, tarcFirstOrderApprox_def]
  have habs : |ω₀ + Δω - ω₀| = Δω := by
    have heq : ω₀ + Δω - ω₀ = Δω := by ring
    rw [heq, abs_of_nonneg hΔω]
  rw [habs]
  field_simp [hω₀_ne, hQ_ne]
  ring

/-- First-order TARC approximation with losses around $\eta_{\max} < 1$:
$\sqrt{1 - \eta_{\max} - \frac{\omega_0^2}{2}\eta'' \frac{(\omega - \omega_0)^2}{\omega_0^2}}$. -/
noncomputable def lossyTarcFirstOrderApprox (ω ω₀ η_max η'' : ℝ) : ℝ :=
  Real.sqrt (1 - η_max - (ω₀ ^ 2 / 2) * η'' * ((ω - ω₀) ^ 2 / ω₀ ^ 2))

theorem lossyTarcFirstOrderApprox_def (ω ω₀ η_max η'' : ℝ) :
    lossyTarcFirstOrderApprox ω ω₀ η_max η'' =
      Real.sqrt (1 - η_max - (ω₀ ^ 2 / 2) * η'' * ((ω - ω₀) ^ 2 / ω₀ ^ 2)) := rfl

/-- Second-order Taylor expansion of total efficiency $\eta(\omega)$ around a matched
extremal frequency $\omega_0$ where $\eta(\omega_0) = 1$ and $\eta'(\omega_0) = 0$:
$$\eta(\omega) - \left(1 + \frac{1}{2}\eta''(\omega_0)(\omega - \omega_0)^2\right)
= O\bigl(\lvert\omega - \omega_0\rvert^3\bigr) \qquad (\omega \to \omega_0).$$ -/
theorem efficiency_taylor_second_order {η : ℝ → ℝ} {ω₀ : ℝ}
    (hη : ContDiff ℝ 3 η) (hη₀ : η ω₀ = 1) (hη' : deriv η ω₀ = 0) :
    (fun ω => η ω - (1 + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2))
      =O[𝓝 ω₀] fun ω => (ω - ω₀) ^ 3 := by
  have htay := taylor_isLittleO (f := η) (x₀ := ω₀) (n := 3) (s := Set.univ)
    convex_univ (Set.mem_univ ω₀) hη.contDiffOn
  rw [nhdsWithin_univ] at htay
  have heval : ∀ ω, taylorWithinEval η 3 Set.univ ω₀ ω =
      1 + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2 +
        ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀) * (ω - ω₀) ^ 3 := by
    intro ω
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_succ',
      hη₀, hη']
    norm_num
    ring
  have hsub : (fun ω => η ω - (1 + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2)) =
      (fun ω => η ω - taylorWithinEval η 3 Set.univ ω₀ ω) +
        (fun ω => ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀) * (ω - ω₀) ^ 3) := by
    ext ω
    change η ω - (1 + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2) =
      (η ω - taylorWithinEval η 3 Set.univ ω₀ ω) +
        ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀) * (ω - ω₀) ^ 3
    rw [heval ω]
    ring
  rw [hsub]
  refine htay.isBigO.add ?_
  simpa using (Asymptotics.isBigO_refl (fun ω => (ω - ω₀) ^ 3) (𝓝 ω₀)).const_mul_left
    ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀)

/-- First-order TARC asymptotic approximation around a matched frequency $\omega_0$:
when $Q_{\Gamma^{\mathrm{t}}} = \sqrt{-(\omega_0^2 / 2)\eta''(\omega_0)} > 0$,
$$\left\lvert \Gamma^{\mathrm{t}}(\omega) -
\frac{\lvert\omega - \omega_0\rvert}{\omega_0} Q_{\Gamma^{\mathrm{t}}} \right\rvert
= O\bigl(\lvert\omega - \omega_0\rvert^2\bigr) \qquad (\omega \to \omega_0).$$ -/
theorem tarc_first_order_asymptotic {η : ℝ → ℝ} {ω₀ Q_tarc : ℝ}
    (hω₀ : 0 < ω₀) (hQ : 0 < Q_tarc)
    (hη : ContDiff ℝ 3 η) (hη₀ : η ω₀ = 1) (hη' : deriv η ω₀ = 0)
    (hη'' : -(ω₀ ^ 2 / 2) * deriv (deriv η) ω₀ = Q_tarc ^ 2) :
    (fun ω => tarc (η ω) - tarcFirstOrderApprox ω ω₀ Q_tarc) =O[𝓝 ω₀]
      fun ω => (ω - ω₀) ^ 2 := by
  have htay := efficiency_taylor_second_order hη hη₀ hη'
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  have hquad_eq : ∀ ω, 1 - (1 + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2) =
      tarcFirstOrderApprox ω ω₀ Q_tarc ^ 2 := by
    intro ω
    rw [tarcFirstOrderApprox_def]
    have h1 : -(1 / 2 : ℝ) * deriv (deriv η) ω₀ = (Q_tarc / ω₀) ^ 2 := by
      have h2 : -(ω₀ ^ 2 / 2) * deriv (deriv η) ω₀ =
          ω₀ ^ 2 * (-(1 / 2 : ℝ) * deriv (deriv η) ω₀) := by ring
      rw [h2] at hη''
      field_simp [hω₀_ne] at hη'' ⊢
      linarith
    have habs_sq : (|ω - ω₀| / ω₀ * Q_tarc) ^ 2 = (Q_tarc / ω₀) ^ 2 * (ω - ω₀) ^ 2 := by
      have hsq : |ω - ω₀| ^ 2 = (ω - ω₀) ^ 2 := sq_abs (ω - ω₀)
      calc
        (|ω - ω₀| / ω₀ * Q_tarc) ^ 2 = |ω - ω₀| ^ 2 / ω₀ ^ 2 * Q_tarc ^ 2 := by ring
        _ = (ω - ω₀) ^ 2 / ω₀ ^ 2 * Q_tarc ^ 2 := by rw [hsq]
        _ = (Q_tarc / ω₀) ^ 2 * (ω - ω₀) ^ 2 := by ring
    rw [habs_sq, ← h1]
    ring
  obtain ⟨C, hC⟩ := htay.bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C| * ω₀ / Q_tarc, ?_⟩
  have hδ_pos : 0 < Q_tarc ^ 2 / (2 * ω₀ ^ 2 * (|C| + 1)) := by positivity
  filter_upwards [hC, Metric.ball_mem_nhds ω₀ hδ_pos] with ω hωC hball
  rw [Metric.mem_ball, Real.dist_eq] at hball
  let a := tarcFirstOrderApprox ω ω₀ Q_tarc
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]
    rw [tarcFirstOrderApprox_def]
    positivity
  have h_rem_bound : |1 - η ω - a ^ 2| ≤ |C| * |ω - ω₀| ^ 3 := by
    have heq : 1 - η ω - a ^ 2 =
        -(η ω - (1 + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2)) := by
      dsimp only [a]
      rw [← hquad_eq ω]
      ring
    rw [heq, abs_neg]
    have h1 : ‖η ω - (1 + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2)‖ ≤
        C * ‖(ω - ω₀) ^ 3‖ := hωC
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h_half_sq : |C| * |ω - ω₀| ^ 3 ≤ (1 / 2 : ℝ) * a ^ 2 := by
    have hle : |C| ≤ |C| + 1 := by linarith
    have h1 : |C| * |ω - ω₀| ≤ Q_tarc ^ 2 / (2 * ω₀ ^ 2) := by
      calc
        |C| * |ω - ω₀| ≤ (|C| + 1) * (Q_tarc ^ 2 / (2 * ω₀ ^ 2 * (|C| + 1))) :=
          mul_le_mul hle (le_of_lt hball) (abs_nonneg _) (by positivity)
        _ = Q_tarc ^ 2 / (2 * ω₀ ^ 2) := by
          have : |C| + 1 ≠ 0 := by positivity
          field_simp [this]
    have h2 : |C| * |ω - ω₀| ^ 3 = (|C| * |ω - ω₀|) * |ω - ω₀| ^ 2 := by ring
    have ha_sq : (1 / 2 : ℝ) * a ^ 2 = (Q_tarc ^ 2 / (2 * ω₀ ^ 2)) * |ω - ω₀| ^ 2 := by
      dsimp only [a]
      rw [tarcFirstOrderApprox_def]
      ring
    rw [h2, ha_sq]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have h_one_sub_nonneg : 0 ≤ 1 - η ω := by
    have hlow : -(|C| * |ω - ω₀| ^ 3) ≤ 1 - η ω - a ^ 2 := (abs_le.mp h_rem_bound).1
    nlinarith [sq_nonneg a]
  rw [tarc_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  by_cases hω_eq : ω = ω₀
  · subst hω_eq
    change |Real.sqrt (1 - η ω) - tarcFirstOrderApprox ω ω Q_tarc| ≤
      |C| * ω / Q_tarc * |ω - ω| ^ 2
    simp [tarcFirstOrderApprox_def, hη₀]
  · have hdiff_pos : 0 < |ω - ω₀| := abs_pos.mpr (sub_ne_zero.mpr hω_eq)
    have ha_pos : 0 < a := by
      dsimp only [a]
      rw [tarcFirstOrderApprox_def]
      positivity
    have hsum_pos : 0 < Real.sqrt (1 - η ω) + a := by
      linarith [Real.sqrt_nonneg (1 - η ω)]
    have hprod : |Real.sqrt (1 - η ω) - a| * (Real.sqrt (1 - η ω) + a) = |1 - η ω - a ^ 2| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul]
      congr 1
      have hsq : Real.sqrt (1 - η ω) ^ 2 = 1 - η ω := Real.sq_sqrt h_one_sub_nonneg
      nlinarith
    have hle_sum : a ≤ Real.sqrt (1 - η ω) + a := by linarith [Real.sqrt_nonneg (1 - η ω)]
    have hdiv : |Real.sqrt (1 - η ω) - a| ≤ (|C| * |ω - ω₀| ^ 3) / a := by
      rw [le_div_iff₀ ha_pos]
      calc
        |Real.sqrt (1 - η ω) - a| * a
            ≤ |Real.sqrt (1 - η ω) - a| * (Real.sqrt (1 - η ω) + a) :=
              mul_le_mul_of_nonneg_left hle_sum (abs_nonneg _)
        _ = |1 - η ω - a ^ 2| := hprod
        _ ≤ |C| * |ω - ω₀| ^ 3 := h_rem_bound
    refine hdiv.trans ?_
    dsimp only [a]
    rw [tarcFirstOrderApprox_def]
    have hdiff_ne : |ω - ω₀| ≠ 0 := hdiff_pos.ne'
    have hQ_ne : Q_tarc ≠ 0 := hQ.ne'
    apply le_of_eq
    field_simp [hω₀_ne, hQ_ne, hdiff_ne]

/-- For a lossy antenna whose total efficiency factorizes as $\eta(\omega) =
\eta_{\mathrm{match}}(\omega)\eta_{\mathrm{rad}}(\omega)$ with $0 \le \eta_{\mathrm{match}}(\omega)
\le 1$ and $0 \le \eta_{\mathrm{rad}}(\omega) \le \eta_{\mathrm{rad},\max} < 1$, total efficiency
is strictly bounded below unity: $\eta(\omega) \le \eta_{\mathrm{rad},\max} < 1$ (Section IV,
`sec:TARCApproximation`). -/
theorem lossy_efficiency_le_rad_max {η_match η_rad η_rad_max : ℝ}
    (hmatch_le : η_match ≤ 1)
    (hrad_nonneg : 0 ≤ η_rad) (hrad_le : η_rad ≤ η_rad_max) (hrad_lt : η_rad_max < 1) :
    η_match * η_rad ≤ η_rad_max ∧ η_match * η_rad < 1 := by
  have h1 : η_match * η_rad ≤ 1 * η_rad :=
    mul_le_mul_of_nonneg_right hmatch_le hrad_nonneg
  have h2 : η_match * η_rad ≤ η_rad_max := by linarith
  exact ⟨h2, lt_of_le_of_lt h2 hrad_lt⟩

/-- Second-order Taylor expansion of lossy total efficiency $\eta(\omega) =
\eta_{\mathrm{match}}(\omega)\eta_{\mathrm{rad}}(\omega)$ around a peak efficiency
$\eta(\omega_0) = \eta_{\max} < 1$ with $\eta'(\omega_0) = 0$:
$$\eta(\omega) - \left(\eta_{\max} + \frac{1}{2}\eta''(\omega_0)(\omega - \omega_0)^2\right)
= O\bigl(\lvert\omega - \omega_0\rvert^3\bigr) \qquad (\omega \to \omega_0).$$ -/
theorem lossy_efficiency_taylor_second_order {η : ℝ → ℝ} {ω₀ η_max : ℝ}
    (hη : ContDiff ℝ 3 η) (hη₀ : η ω₀ = η_max) (hη' : deriv η ω₀ = 0) :
    (fun ω => η ω - (η_max + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2))
      =O[𝓝 ω₀] fun ω => (ω - ω₀) ^ 3 := by
  have htay := taylor_isLittleO (f := η) (x₀ := ω₀) (n := 3) (s := Set.univ)
    convex_univ (Set.mem_univ ω₀) hη.contDiffOn
  rw [nhdsWithin_univ] at htay
  have heval : ∀ ω, taylorWithinEval η 3 Set.univ ω₀ ω =
      η_max + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2 +
        ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀) * (ω - ω₀) ^ 3 := by
    intro ω
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedDerivWithin_univ, iteratedDeriv_zero, iteratedDeriv_succ',
      hη₀, hη']
    norm_num
    ring
  have hsub : (fun ω => η ω - (η_max + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2)) =
      (fun ω => η ω - taylorWithinEval η 3 Set.univ ω₀ ω) +
        (fun ω => ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀) * (ω - ω₀) ^ 3) := by
    ext ω
    change η ω - (η_max + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2) =
      (η ω - taylorWithinEval η 3 Set.univ ω₀ ω) +
        ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀) * (ω - ω₀) ^ 3
    rw [heval ω]
    ring
  rw [hsub]
  refine htay.isBigO.add ?_
  simpa using (Asymptotics.isBigO_refl (fun ω => (ω - ω₀) ^ 3) (𝓝 ω₀)).const_mul_left
    ((1 / 6 : ℝ) * deriv (deriv (deriv η)) ω₀)

/-- Asymptotic accuracy of the lossy TARC approximation (`eq:TARCApproxLossy`) around a peak
efficiency $\eta(\omega_0) = \eta_{\max} < 1$ with $\eta'(\omega_0) = 0$:
$$\Gamma^{\mathrm{t}}(\omega) -
\sqrt{1 - \eta_{\max} - \frac{\omega_0^2}{2}\eta''(\omega_0)
\frac{(\omega - \omega_0)^2}{\omega_0^2}}
= O\bigl(\lvert\omega - \omega_0\rvert^3\bigr) \qquad (\omega \to \omega_0).$$ -/
theorem lossy_tarc_first_order_asymptotic {η : ℝ → ℝ} {ω₀ η_max : ℝ}
    (hω₀ : 0 < ω₀) (hη_max : η_max < 1)
    (hη : ContDiff ℝ 3 η) (hη₀ : η ω₀ = η_max) (hη' : deriv η ω₀ = 0) :
    (fun ω => tarc (η ω) - lossyTarcFirstOrderApprox ω ω₀ η_max (deriv (deriv η) ω₀))
      =O[𝓝 ω₀] fun ω => (ω - ω₀) ^ 3 := by
  have htay := lossy_efficiency_taylor_second_order hη hη₀ hη'
  have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
  have hgap : 0 < 1 - η_max := sub_pos.mpr hη_max
  obtain ⟨C, hC⟩ := htay.bound
  let g := fun ω =>
    1 - η_max - (ω₀ ^ 2 / 2) * deriv (deriv η) ω₀ * ((ω - ω₀) ^ 2 / ω₀ ^ 2)
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg₀ : g ω₀ = 1 - η_max := by
    dsimp only [g]
    ring
  have hg_ev : ∀ᶠ ω in 𝓝 ω₀, (1 - η_max) / 2 ≤ g ω := by
    have hlt : (1 - η_max) / 2 < g ω₀ := by
      rw [hg₀]
      linarith
    exact (hg_cont.tendsto ω₀).eventually (Ici_mem_nhds hlt)
  have hη_ev : ∀ᶠ ω in 𝓝 ω₀, 0 ≤ 1 - η ω := by
    have hcont : Continuous (fun ω => 1 - η ω) := continuous_const.sub hη.continuous
    have hpos : 0 < 1 - η ω₀ := by rwa [hη₀]
    exact (hcont.tendsto ω₀).eventually (Ici_mem_nhds hpos)
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C| / Real.sqrt ((1 - η_max) / 2), ?_⟩
  filter_upwards [hC, hg_ev, hη_ev] with ω hωC hgω hηω
  have hg_nonneg : 0 ≤ g ω := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((1 - η_max) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_le : Real.sqrt ((1 - η_max) / 2) ≤ Real.sqrt (1 - η ω) + Real.sqrt (g ω) := by
    have h1 : Real.sqrt ((1 - η_max) / 2) ≤ Real.sqrt (g ω) := Real.sqrt_le_sqrt hgω
    linarith [Real.sqrt_nonneg (1 - η ω)]
  have hsum_pos : 0 < Real.sqrt (1 - η ω) + Real.sqrt (g ω) := lt_of_lt_of_le hsqrt_pos hsqrt_le
  have hdiff_eq : (1 - η ω) - g ω =
      -(η ω - (η_max + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2)) := by
    dsimp only [g]
    field_simp [hω₀_ne]
    ring
  have hprod : |Real.sqrt (1 - η ω) - Real.sqrt (g ω)| *
      (Real.sqrt (1 - η ω) + Real.sqrt (g ω)) = |(1 - η ω) - g ω| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1
    have hs1 : Real.sqrt (1 - η ω) ^ 2 = 1 - η ω := Real.sq_sqrt hηω
    have hs2 : Real.sqrt (g ω) ^ 2 = g ω := Real.sq_sqrt hg_nonneg
    nlinarith
  have hrem : |(1 - η ω) - g ω| ≤ |C| * |ω - ω₀| ^ 3 := by
    rw [hdiff_eq, abs_neg]
    have h1 : ‖η ω - (η_max + (1 / 2 : ℝ) * deriv (deriv η) ω₀ * (ω - ω₀) ^ 2)‖ ≤
        C * ‖(ω - ω₀) ^ 3‖ := hωC
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  rw [tarc_def, lossyTarcFirstOrderApprox_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  change |Real.sqrt (1 - η ω) - Real.sqrt (g ω)| ≤
    |C| / Real.sqrt ((1 - η_max) / 2) * |ω - ω₀| ^ 3
  rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
  calc
    |Real.sqrt (1 - η ω) - Real.sqrt (g ω)| * Real.sqrt ((1 - η_max) / 2)
        ≤ |Real.sqrt (1 - η ω) - Real.sqrt (g ω)| *
            (Real.sqrt (1 - η ω) + Real.sqrt (g ω)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg _)
    _ = |(1 - η ω) - g ω| := hprod
    _ ≤ |C| * |ω - ω₀| ^ 3 := hrem

end Papers.arxiv_2605_12564
