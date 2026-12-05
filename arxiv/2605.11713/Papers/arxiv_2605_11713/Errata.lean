module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rommel Tchinda Djeudjo, Gourab Kumar Sar,
   Timoteo Carletti, "The role of asymmetric time delay and its structure in 1D swarmalators",
   arXiv:2605.11713 (v1), https://arxiv.org/abs/2605.11713. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11713.AsyncStability
public import Papers.arxiv_2605_11713.CosineDelay

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Source Discrepancy Counterexamples for `arxiv-2605.11713`

Compiling counterexamples on genuine carriers for the minor typographical discrepancies in
Tchinda Djeudjo, Sar, and Carletti (2026), *"The role of asymmetric time delay and its structure
in 1D swarmalators"* (`arXiv:2605.11713v1`), documented in `README.md#formalization-notes`:

1. **Sign reversal in `\eqref{async_1}` (`TCarlettiEtAl.tex`, Section III.B.1, Eq. (30))**:
   Rationalizing $\tau_c^{\pm} = \frac{\pi}{2\omega_{\pm}}$ from Eq. (29) via
   $\omega_+ \omega_- = \frac{JK}{8}$ yields
   $\tau_c^{\pm} = \frac{\pi}{2JK}\bigl[-(J+K) \mp \sqrt{(J+K)^2 - 8JK}\bigr]$, whereas Eq. (30)
   prints $\pm$ instead of $\mp$. For $(J, K) = (-6, -1)$, $\omega_+ = 1$, $\omega_- = 3/4$,
   $\tau_c^+ = \pi / 2 \neq 2\pi / 3$, and $\Delta(-6, -1, 2\pi / 3)(\iota\omega_+) \neq 0$.
2. **Double-zero degeneracy at $J + K = 0$ in Eq. (23) and Eq. (A9) ($\tau = 0$)**:
   At $\tau = 0$, $\Delta(\lambda) = \lambda(\lambda - \frac{J+K}{4})$. When $J + K = 0$
   (e.g., $(J, K) = (1, -1)$), $\Delta(\lambda) = \lambda^2$ has no nonzero roots while
   $J + K < 0$ is false ($\Delta'(0) = 0$).

## Source correspondence

- `TCarlettiEtAl.tex` Section III.B.1 Eq. (30), Eq. (23), and Appendix A
  Eq. (A9).
-/

@[expose] public section

namespace Papers.arxiv_2605_11713

/-- Concrete counterexample $(J, K) = (-6, -1)$ to the sign printed before the radical in
`\eqref{async_1}` (`TCarlettiEtAl.tex`, Eq. (30)): here $(J+K)^2 - 8JK = 1 > 0$,
$\omega_+ = 1$, $\tau_c^+ = \pi / 2 \neq \frac{\pi}{2JK}[-(J+K) + \sqrt{(J+K)^2 - 8JK}] = 2\pi / 3$,
and $\Delta(-6, -1, 2\pi / 3)(\iota\omega_+) \neq 0$. -/
theorem asyncCritDelayPlus_sign_counterexample :
    asyncHopfFreqPlus (-6) (-1) = 1 ∧
      asyncCritDelayPlus (-6) (-1) = Real.pi / 2 ∧
      (Real.pi / (2 * (-6 : ℝ) * (-1 : ℝ))) *
        (-((-6 : ℝ) + (-1 : ℝ)) + Real.sqrt (asyncHopfDisc (-6) (-1))) = 2 * Real.pi / 3 ∧
      asyncCritDelayPlus (-6) (-1) ≠
        (Real.pi / (2 * (-6 : ℝ) * (-1 : ℝ))) *
          (-((-6 : ℝ) + (-1 : ℝ)) + Real.sqrt (asyncHopfDisc (-6) (-1))) ∧
      asyncCharPoly (-6) (-1) (2 * Real.pi / 3)
        (Complex.I * (asyncHopfFreqPlus (-6) (-1) : ℂ)) ≠ 0 := by
  have hdisc : asyncHopfDisc (-6) (-1) = 1 := by rw [asyncHopfDisc_def]; norm_num
  have hω : asyncHopfFreqPlus (-6) (-1) = 1 := by
    rw [asyncHopfFreqPlus_def, hdisc, Real.sqrt_one]; norm_num
  have hτ : asyncCritDelayPlus (-6) (-1) = Real.pi / 2 := by
    rw [asyncCritDelayPlus_def, hω]; ring
  have hprinted : (Real.pi / (2 * (-6 : ℝ) * (-1 : ℝ))) *
      (-((-6 : ℝ) + (-1 : ℝ)) + Real.sqrt (asyncHopfDisc (-6) (-1))) = 2 * Real.pi / 3 := by
    rw [hdisc, Real.sqrt_one]; ring
  have hne : Real.pi / 2 ≠ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  refine ⟨hω, hτ, hprinted, by rw [hτ, hprinted]; exact hne, ?_⟩
  intro hzero
  have hcos := cos_mul_delay_eq_zero_of_async_hopf (by rw [hω]; exact zero_lt_one) hzero
  rw [hω, one_mul] at hcos
  have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

/-- Concrete counterexample $(J, K) = (1, -1)$ to the unguarded $\tau = 0$ equivalence in
Eq. (23) and Appendix A Eq. (A9): at $(J, K) = (1, -1)$ ($J + K = 0$), every nonzero root of
`asyncCharPoly` and `cosineAsyncCharPoly` at $\tau = 0$ vacuously has negative real part because
$\Delta(\lambda) = \lambda^2$, even though $J + K < 0$ is false. -/
theorem async_tau_zero_double_root_counterexample :
    (∀ z : ℂ, asyncCharPoly 1 (-1) 0 z = 0 → z ≠ 0 → z.re < 0) ∧
      (∀ z : ℂ, cosineAsyncCharPoly 1 (-1) 0 z = 0 → z ≠ 0 → z.re < 0) ∧
      ¬ ((1 : ℝ) + (-1 : ℝ) < 0) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro z hz hne
    rw [asyncCharPoly_zero_delay] at hz
    have h0 : z = 0 := by
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact h1
      · have hsub : z - (((1 : ℝ) + (-1 : ℝ) : ℝ) : ℂ) / 4 = z := by norm_num
        rwa [hsub] at h2
    exact False.elim (hne h0)
  · intro z hz hne
    rw [cosineAsyncCharPoly_zero_delay] at hz
    have h0 : z = 0 := by
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact h1
      · have hsub : z - (((1 : ℝ) + (-1 : ℝ) : ℝ) : ℂ) / 4 = z := by norm_num
        rwa [hsub] at h2
    exact False.elim (hne h0)

end Papers.arxiv_2605_11713
