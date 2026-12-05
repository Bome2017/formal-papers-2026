module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.Detectability

import Papers.arxiv_2609_16497.MomentField

/-!
# Counterexamples for Printed Formula Discrepancies (Source Discrepancies)

This module formalizes concrete, standard-Lean-axioms counterexamples witnessing the typographical
and boundary formula discrepancies in Lubukayi and Ntolo (`arXiv:2609.16497v1`, Section 6,
Appendix A, and Appendix B):

1. In Equation (13) (`main.tex:406`), the critical contrast threshold is printed as
   `((2π)^{q/2} / (q + 2)) * [2(q + 2)/q]^{q/2}` instead of the exact value
   `((2π)^{q/2} * (q + 2) / 2) * [2(q + 2)/q]^{q/2}` derived from Appendix A (`main.tex:675-678`).
   At `q = 2` (filaments), the literal printed expression evaluates to `2π` rather than `16π`, and
   at contrast `χ = 10π` (`η = 10π`, `ρ_b = 1`, `w = 1`) it exceeds `2π` even though the sub-half
   detectability window `{σ > 0 | s_N(σ) < 1/2}` is empty.
2. In Section 6 (`main.tex:409`), the wall (`q = 1`) critical contrast is printed as
   `3 * sqrt(12π)` rather than `(3 / 2) * sqrt(12π)`. At contrast `χ = 2 * sqrt(12π)`
   (`η = 2 * sqrt(12π)`, `ρ_b = 1`, `w = 1`), the contrast lies strictly below `3 * sqrt(12π)`
   even though the sub-half detectability window is already nonempty.
3. In Appendix A (`main.tex:643`), the reparametrized normal eigenvalue is printed as
   `1 + χ' u^{p+1} / (1 + χ' u^p)` instead of `(1 + χ' u^{p+1}) / (1 + χ' u^p)`. The literal
   printed expression is strictly greater than `1` for all `χ' > 0` and `u > 0`, whereas the true
   normal eigenvalue is strictly less than `1` on `u ∈ (0, 1)`.
4. In Proposition 6.1 (`main.tex:345`), the strict eigenvalue count `#{i : s_i > 1/2} = m` is
   stated with the strict inequality `σ > w` instead of `σ ≥ w`; at the boundary `σ = w`, the
   normal eigenvalues equal `1 / 2`, which is not strictly greater than `1 / 2`, so the strict
   count already equals `m`.
5. In Appendix B (`main.tex:751`), at the paper's truncation threshold `τ = 3`
   (`main.tex:157, 425`), the printed rate constant `(3 / 8) * (C_d(τ) / C_1)^2` omits the factor
   `1 / τ^4 = 1 / 81` from the Step 1 Matrix Bernstein exponent `3 α^2 / (8 τ^4)`.

## Main declarations

- `printedCritContrast`, `printedCritContrast_def`: literal printed formula from Equation (13)
  (`main.tex:406`).
- `erratum_eq13_printed_formula_ne_true_at_two`: proves `printedCritContrast 2 = 2 * π` and
  `printedCritContrast 2 ≠ critContrast 2`.
- `erratum_eq13_printed_threshold_insufficient_at_two`: counterexample at `q = 2`, `η = 10 * π`,
  `ρ_b = 1`, `w = 1` where `printedCritContrast 2 < η / (ρ_b * w^2)` yet the sub-half
  detectability window is empty.
- `erratum_wall_threshold_printed_ne_true`: counterexample at `q = 1`, `η = 2 * sqrt(12 * π)`,
  `ρ_b = 1`, `w = 1` where `η / (ρ_b * w^1) < 3 * sqrt(12 * π)` yet the sub-half detectability
  window is nonempty.
- `erratum_appA_printed_formula_gt_one`: proves `1 < 1 + χ' * u^{p+1} / (1 + χ' * u^p)` for all
  `0 < χ'` and `0 < u`, while `(1 + χ' * u^{p+1}) / (1 + χ' * u^p) < 1` on `u ∈ (0, 1)`.
- `erratum_prop61_boundary_eq_width`: boundary witness at `σ = w` for Proposition 6.1
  (`main.tex:345`) showing `dimCountAboveHalf (normalizedSpectrumInc hS w) = m` despite `¬ (w < w)`.
- `erratum_appB_rate_const_tau_three`: rate-constant comparison at `τ = 3` (`main.tex:751`) showing
  `c_step1 < c_printed` and `c_step1 = c_printed / 81`.
-/

public section

noncomputable section

open Real Set

namespace Papers.arxiv_2609_16497

section ErrataCounterexamples

/-- Literal formula printed in Equation (13) (`main.tex:406`), which differs from the true
critical contrast threshold `critContrast q` by a factor of `2 / (q + 2)^2`. -/
def printedCritContrast (q : ℕ) : ℝ :=
  ((2 * Real.pi) ^ ((q : ℝ) / 2) / ((q : ℝ) + 2)) *
    (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2)

/-- Definitional unfolding of `printedCritContrast`. -/
lemma printedCritContrast_def (q : ℕ) :
    printedCritContrast q =
      ((2 * Real.pi) ^ ((q : ℝ) / 2) / ((q : ℝ) + 2)) *
        (2 * ((q : ℝ) + 2) / (q : ℝ)) ^ ((q : ℝ) / 2) := by
  unfold printedCritContrast; rfl

/-- At `q = 2` (filaments), the literal printed expression in Equation (13) (`main.tex:406`)
evaluates to `2 * π`, which disagrees with the true critical contrast `critContrast 2 = 16 * π`. -/
theorem erratum_eq13_printed_formula_ne_true_at_two :
    printedCritContrast 2 = 2 * Real.pi ∧ printedCritContrast 2 ≠ critContrast 2 := by
  have hval : printedCritContrast 2 = 2 * Real.pi := by
    rw [printedCritContrast_def]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, lemma_6_3_critContrast_two]
  linarith [Real.pi_pos]

/-- Counterexample showing that the literal printed threshold in Equation (13) (`main.tex:406`)
is insufficient at `q = 2`: for `η = 10 * π`, `ρ_b = 1`, `w = 1`, the contrast `10 * π` strictly
exceeds `printedCritContrast 2 = 2 * π`, yet `{σ > 0 | normalNormSpectrum 2 η ρ_b w σ < 1 / 2}`
is empty. -/
theorem erratum_eq13_printed_threshold_insufficient_at_two :
    let η : ℝ := 10 * Real.pi
    let ρ_b : ℝ := 1
    let w : ℝ := 1
    printedCritContrast 2 < η / (ρ_b * w ^ 2) ∧
      ¬ {σ : ℝ | 0 < σ ∧ normalNormSpectrum 2 η ρ_b w σ < 1 / 2}.Nonempty := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprinted : printedCritContrast 2 = 2 * Real.pi :=
    erratum_eq13_printed_formula_ne_true_at_two.1
  have hratio : (10 * Real.pi) / (1 * (1 : ℝ) ^ 2) = 10 * Real.pi := by ring
  refine ⟨?_, ?_⟩
  · rw [hprinted, hratio]
    linarith
  · rw [lemma_6_3_detectability_iff (by norm_num) (by positivity) zero_lt_one zero_lt_one,
      lemma_6_3_critContrast_two, hratio]
    linarith

/-- Counterexample showing that the printed wall (`q = 1`) threshold `3 * sqrt(12 * π)`
(`main.tex:409`) is twice the true threshold `critContrast 1 = (3 / 2) * sqrt(12 * π)`: at
`η = 2 * sqrt(12 * π)`, `ρ_b = 1`, `w = 1`, the contrast is strictly below `3 * sqrt(12 * π)`
while `{σ > 0 | normalNormSpectrum 1 η ρ_b w σ < 1 / 2}` is already nonempty. -/
theorem erratum_wall_threshold_printed_ne_true :
    let η : ℝ := 2 * Real.sqrt (12 * Real.pi)
    let ρ_b : ℝ := 1
    let w : ℝ := 1
    3 * Real.sqrt (12 * Real.pi) ≠ critContrast 1 ∧
      η / (ρ_b * w ^ 1) < 3 * Real.sqrt (12 * Real.pi) ∧
      {σ : ℝ | 0 < σ ∧ normalNormSpectrum 1 η ρ_b w σ < 1 / 2}.Nonempty := by
  dsimp only
  have hsq : 0 < Real.sqrt (12 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hratio : (2 * Real.sqrt (12 * Real.pi)) / (1 * (1 : ℝ) ^ 1) =
      2 * Real.sqrt (12 * Real.pi) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [lemma_6_3_critContrast_one]
    linarith
  · rw [hratio]
    linarith
  · rw [lemma_6_3_detectability_iff le_rfl (by positivity) zero_lt_one zero_lt_one,
      lemma_6_3_critContrast_one, hratio]
    linarith

/-- Counterexample for Appendix A (`main.tex:643`): for any `0 < χ'` and `0 < u`, the literal
printed expression `1 + χ' * u ^ (p + 1) / (1 + χ' * u ^ p)` is strictly greater than `1`,
whereas for `u ∈ (0, 1)` the true reparametrized normal eigenvalue
`(1 + χ' * u ^ (p + 1)) / (1 + χ' * u ^ p)` is strictly less than `1`. -/
theorem erratum_appA_printed_formula_gt_one {p χ' u : ℝ} (hχ' : 0 < χ') (hu : 0 < u) :
    1 < 1 + χ' * u ^ (p + 1) / (1 + χ' * u ^ p) ∧
      (u ∈ Set.Ioo (0 : ℝ) 1 → (1 + χ' * u ^ (p + 1)) / (1 + χ' * u ^ p) < 1) := by
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have hup1 : 0 < u ^ (p + 1) := Real.rpow_pos_of_pos hu (p + 1)
  have hden : 0 < 1 + χ' * u ^ p := by positivity
  refine ⟨?_, fun hu_mem ↦ ?_⟩
  · have hterm : 0 < χ' * u ^ (p + 1) / (1 + χ' * u ^ p) := by positivity
    linarith
  · rw [div_lt_one hden]
    have hrpow_lt : u ^ (p + 1) < u ^ p := by
      rw [Real.rpow_add_one hu.ne' p]
      exact mul_lt_of_lt_one_right hup hu_mem.2
    linarith [mul_lt_mul_of_pos_left hrpow_lt hχ']

/-- Boundary witness for Proposition 6.1 (`main.tex:345`): at `σ = w`, the strict inequality
`w < w` fails, yet the strict count `dimCountAboveHalf (normalizedSpectrumInc hS w)` already
equals `m` because the normal eigenvalues equal `1 / 2`. -/
theorem erratum_prop61_boundary_eq_width {d m : ℕ} (hm : m < d) {η w : ℝ} (hη : 0 < η)
    (hw : 0 < w) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, m ≤ i.val → x i = 0)
    (hS : (localCov (normGaussianKernel d w) (subspaceGaussianMeasure d m η w) x).IsHermitian) :
    dimCountAboveHalf (normalizedSpectrumInc hS w) = m ∧ ¬ (w < w) :=
  ⟨(prop_6_1_dimCount_iff hm hη hw hw hx hS).mpr le_rfl, lt_irrefl w⟩

/-- Rate-constant witness for Appendix B (`main.tex:751`): at truncation `τ = 3`
(`main.tex:157, 425`), the Step 1 Matrix Bernstein exponent includes the extra factor `1 / τ^4`
(`1 / 81`) omitted from the printed expression `(3 / 8) * (C_d(3) / C_1)^2`. -/
theorem erratum_appB_rate_const_tau_three {d : ℕ} (hd : 1 ≤ d) :
    let C1 : ℝ := 2 * (1 + 3) * (1 + 3 * 3)
    let c_printed : ℝ := (3 / 8) * (truncFactor d 3 / C1) ^ 2
    let c_step1 : ℝ := (3 / (8 * (3 : ℝ) ^ 4)) * (truncFactor d 3 / C1) ^ 2
    c_step1 < c_printed ∧ c_step1 = c_printed / 81 := by
  dsimp only
  have htf : 0 < truncFactor d 3 := truncFactor_pos hd (by norm_num)
  have hC1 : (0 : ℝ) < 2 * (1 + 3) * (1 + 3 * 3) := by norm_num
  have hsq : 0 < (truncFactor d 3 / (2 * (1 + 3) * (1 + 3 * 3))) ^ 2 := by positivity
  refine ⟨?_, by ring⟩
  nlinarith

end ErrataCounterexamples

end Papers.arxiv_2609_16497
