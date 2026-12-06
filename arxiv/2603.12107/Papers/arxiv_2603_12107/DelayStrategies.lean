module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor D Olson, Timothy C Reluga, "Social
   Distancing Equilibria in Games under Conventional SI Dynamics", arXiv:2603.12107 (v3),
   https://arxiv.org/abs/2603.12107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2603_12107.PreliminaryBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp

/-!
# Differentiability, Special-Function Minima, and ESS Stability of Delay Strategies

Formalization of Appendices A, B, and C of Connor D. Olson and Timothy C. Reluga,
*"Social Distancing Equilibria in Games under Conventional SI Dynamics"* (`arXiv:2603.12107v3`),
under standard Lean axioms.

## Main declarations

- `restrictedSurvivalDerivX`, `restrictedSurvivalDerivXbar`, `hasDerivAt_restrictedSurvival_x`,
  `hasDerivAt_restrictedSurvival_xbar`, `continuous_restrictedSurvivalDerivX`,
  `continuous_restrictedSurvivalDerivXbar`, `hasFDerivAt_restrictedSurvival`,
  `contDiff_restrictedSurvival`: explicit partial derivatives, total Fréchet differentiability, and
  joint `C¹` regularity of the survival probability `restrictedSurvival` on `ℝ²` (and hence on
  `(0, t_f) × (0, t_f)`).
- `restrictedDisutilityDerivX`, `restrictedDisutilityDerivXbar`,
  `hasDerivAt_restrictedDisutility_x`, `hasDerivAt_restrictedDisutility_xbar`,
  `hasDerivAt_restrictedDisutility_diag`, `continuous_restrictedDisutilityDerivX`,
  `continuous_restrictedDisutilityDerivXbar`, `hasFDerivAt_restrictedDisutility`,
  `contDiff_restrictedDisutility`: partial, diagonal, and total Fréchet derivatives and joint `C¹`
  regularity of `restrictedDisutility` for `m > 0` and `I₀ ∈ [0, 1]`.
- `first_special_global_min`, `second_special_global_min`: global minimization properties of the
  two auxiliary functions governing best-response and invasion payoffs.
- `restrictedDisutility_local_best_response_critical_iff`,
  `restrictedDisutility_diagonal_critical_iff`, `delay_interior_nash`, `delay_interior_invasion`,
  `delay_interior_ess`, `delay_interior_ess_of_Ioc`, `delay_zero_ess`, `delay_full_ess`:
  equivalence of local best-response and social-optimum criticality (`I(t_f - x) = 1 / (m - x)`),
  global evolutionarily stable strategy (ESS) optimality of interior delay equilibria, and
  boundary-regime ESS helpers for `x* = 0` and `x* = t_f`.
- `appendixB_eqB4b_erratum_witness`, `appendixC_deriv_sign_erratum_witness`,
  `appendixC_firstmin_invasion_erratum_witness`: compiling Lean counterexamples for the
  discrepancies in Appendices B and C.

## Source correspondence

`arXiv:2603.12107v3`:
- Appendix B (`main.tex:1508-1607`): `restrictedSurvivalDerivX`, `restrictedSurvivalDerivXbar`,
  `hasDerivAt_restrictedSurvival_x`, `hasDerivAt_restrictedSurvival_xbar`,
  `continuous_restrictedSurvivalDerivX`, `continuous_restrictedSurvivalDerivXbar`,
  `hasFDerivAt_restrictedSurvival`, `contDiff_restrictedSurvival`,
  `hasFDerivAt_restrictedDisutility`, `contDiff_restrictedDisutility`,
  `appendixB_eqB4b_erratum_witness`.
- Appendix A (Lemma 8 and Lemma 9, `main.tex:1440-1505`):
  `first_special_global_min`, `second_special_global_min`.
- Appendix C (Eq. (58), Theorem 12, Eqs. (59a)–(59b) at `main.tex:1611-1699`):
  `restrictedDisutility_local_best_response_critical_iff`,
  `restrictedDisutility_diagonal_critical_iff`, `delay_interior_ess`, boundary-regime helpers
  `delay_zero_ess` and `delay_full_ess` for Section 4.1 (Eq. (12), `main.tex:631-641`), and
  `appendixC_deriv_sign_erratum_witness`, `appendixC_firstmin_invasion_erratum_witness`.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_12107

/-! ### 1. Differentiability and `C¹` Regularity of Restricted Survival and Disutility -/

section RestrictedCalculus

private lemma logistic_den_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    0 < I₀ + (1 - I₀) * Real.exp (-u) := by
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rcases hI₀.1.eq_or_lt with rfl | hpos
  · simpa using hexp
  · nlinarith [hI₀.2]

private lemma logisticPrevalence_mem_Icc {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (u : ℝ) :
    logisticPrevalence I₀ u ∈ Icc 0 1 := by
  have hden := logistic_den_pos hI₀ u
  rw [logisticPrevalence_apply]
  exact ⟨div_nonneg hI₀.1 hden.le, (div_le_one hden).mpr (by nlinarith [hI₀.2, Real.exp_pos (-u)])⟩

private lemma hasDerivAt_logistic_sub {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (t_f z : ℝ) :
    HasDerivAt (fun w ↦ logisticPrevalence I₀ (t_f - w))
      (-logisticPrevalence I₀ (t_f - z) * (1 - logisticPrevalence I₀ (t_f - z))) z := by
  have hsub : HasDerivAt (fun w : ℝ ↦ t_f - w) (-1) z := by
    simpa [sub_eq_add_neg] using (hasDerivAt_id z).neg.const_add t_f
  exact ((hasDerivAt_logisticPrevalence hI₀ (t_f - z)).comp z hsub).congr_deriv (by ring)

/-- Continuity of the logistic prevalence trajectory `u ↦ logisticPrevalence I₀ u` for
`I₀ ∈ [0, 1]`. -/
theorem continuous_logisticPrevalence {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) :
    Continuous (logisticPrevalence I₀) := by
  rw [logisticPrevalence_def]
  exact continuous_const.div
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))
    fun u ↦ (logistic_den_pos hI₀ u).ne'

/-- Joint continuity of `restrictedSurvival t_f I₀` on `ℝ × ℝ` for `I₀ ∈ [0, 1]`. -/
theorem continuous_restrictedSurvival {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (t_f : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ restrictedSurvival t_f I₀ q.1 q.2) := by
  have hI_cont := continuous_logisticPrevalence hI₀
  have hs_cont : Continuous (fun q : ℝ × ℝ ↦ logisticPrevalence I₀ (t_f - max q.1 q.2)) :=
    hI_cont.comp (continuous_const.sub (continuous_fst.max continuous_snd))
  simp only [restrictedSurvival_def]
  exact ((continuous_const.sub hs_cont).div_const (1 - I₀)).mul
    (Real.continuous_exp.comp
      (hs_cont.neg.mul (continuous_const.max (continuous_snd.sub continuous_fst))))

/-- Explicit `x`-partial derivative of `restrictedSurvival t_f I₀ x xbar`. -/
noncomputable def restrictedSurvivalDerivX (t_f I₀ x xbar : ℝ) : ℝ :=
  @ite ℝ (x ≤ xbar) (Classical.propDecidable _)
    ((logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) / (1 - I₀)) *
      Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)))
    (logisticPrevalence I₀ (t_f - x) * (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀))

/-- Definitional equality for `restrictedSurvivalDerivX`. -/
theorem restrictedSurvivalDerivX_def (t_f I₀ : ℝ) : restrictedSurvivalDerivX t_f I₀ =
    fun x xbar ↦ @ite ℝ (x ≤ xbar) (Classical.propDecidable _)
      ((logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) / (1 - I₀)) *
        Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)))
      (logisticPrevalence I₀ (t_f - x) * (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀)) := by
  rfl

/-- Pointwise evaluation of `restrictedSurvivalDerivX`. -/
@[simp, grind =] theorem restrictedSurvivalDerivX_apply (t_f I₀ x xbar : ℝ) :
    restrictedSurvivalDerivX t_f I₀ x xbar =
      @ite ℝ (x ≤ xbar) (Classical.propDecidable _)
        ((logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) /
          (1 - I₀)) * Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)))
        (logisticPrevalence I₀ (t_f - x) * (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀)) := by
  rfl

/-- Evaluation of `restrictedSurvivalDerivX` for `x ≤ xbar`. -/
theorem restrictedSurvivalDerivX_of_le {t_f I₀ x xbar : ℝ} (h : x ≤ xbar) :
    restrictedSurvivalDerivX t_f I₀ x xbar =
      (logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) / (1 - I₀)) *
        Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)) := ite_eq_left h

/-- Evaluation of `restrictedSurvivalDerivX` for `xbar < x`. -/
theorem restrictedSurvivalDerivX_of_gt {t_f I₀ x xbar : ℝ} (h : xbar < x) :
    restrictedSurvivalDerivX t_f I₀ x xbar =
      logisticPrevalence I₀ (t_f - x) * (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀) :=
  ite_eq_right (not_le.mpr h)

/-- Diagonal evaluation of `restrictedSurvivalDerivX` at `xbar = x`. -/
theorem restrictedSurvivalDerivX_diag (t_f I₀ x : ℝ) :
    restrictedSurvivalDerivX t_f I₀ x x =
      logisticPrevalence I₀ (t_f - x) * (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀) := by
  rw [restrictedSurvivalDerivX_of_le le_rfl]; simp

/-- Nonnegativity of `restrictedSurvivalDerivX` for `I₀ ∈ [0, 1)`. -/
theorem restrictedSurvivalDerivX_nonneg {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    0 ≤ restrictedSurvivalDerivX t_f I₀ x xbar := by
  have hcc : I₀ ∈ Icc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  rw [restrictedSurvivalDerivX_apply]; split_ifs
  · have hmem := logisticPrevalence_mem_Icc hcc (t_f - xbar)
    exact mul_nonneg (div_nonneg (mul_nonneg hmem.1 (sub_nonneg.mpr hmem.2))
      (sub_nonneg.mpr hI₀.2.le)) (Real.exp_pos _).le
  · have hmem := logisticPrevalence_mem_Icc hcc (t_f - x)
    exact div_nonneg (mul_nonneg hmem.1 (sub_nonneg.mpr hmem.2)) (sub_nonneg.mpr hI₀.2.le)

/-- Strict positivity of `restrictedSurvivalDerivX` for `I₀ ∈ (0, 1)`. -/
theorem restrictedSurvivalDerivX_pos {I₀ : ℝ} (hI₀ : I₀ ∈ Ioo 0 1) (t_f x xbar : ℝ) :
    0 < restrictedSurvivalDerivX t_f I₀ x xbar := by
  have hco : I₀ ∈ Ico 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have hoc : I₀ ∈ Ioc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  rw [restrictedSurvivalDerivX_apply]; split_ifs
  · exact mul_pos (div_pos (mul_pos (logisticPrevalence_pos hoc _)
      (sub_pos.mpr (logisticPrevalence_lt_one hco _))) (sub_pos.mpr hI₀.2)) (Real.exp_pos _)
  · exact div_pos (mul_pos (logisticPrevalence_pos hoc _)
      (sub_pos.mpr (logisticPrevalence_lt_one hco _))) (sub_pos.mpr hI₀.2)

/-- Explicit `xbar`-partial derivative of `restrictedSurvival t_f I₀ x xbar`. -/
noncomputable def restrictedSurvivalDerivXbar (t_f I₀ x xbar : ℝ) : ℝ :=
  @ite ℝ (x < xbar) (Classical.propDecidable _)
    ((logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) ^ 2 *
      (xbar - x) / (1 - I₀)) * Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)))
    0

/-- Definitional equality for `restrictedSurvivalDerivXbar`. -/
theorem restrictedSurvivalDerivXbar_def (t_f I₀ : ℝ) : restrictedSurvivalDerivXbar t_f I₀ =
    fun x xbar ↦ @ite ℝ (x < xbar) (Classical.propDecidable _)
      ((logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) ^ 2 *
        (xbar - x) / (1 - I₀)) * Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)))
      0 := by rfl

/-- Pointwise evaluation of `restrictedSurvivalDerivXbar`. -/
@[simp, grind =] theorem restrictedSurvivalDerivXbar_apply (t_f I₀ x xbar : ℝ) :
    restrictedSurvivalDerivXbar t_f I₀ x xbar =
      @ite ℝ (x < xbar) (Classical.propDecidable _)
        ((logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) ^ 2 *
          (xbar - x) / (1 - I₀)) * Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)))
        0 := by rfl

/-- Evaluation of `restrictedSurvivalDerivXbar` for `x < xbar`. -/
theorem restrictedSurvivalDerivXbar_of_lt {t_f I₀ x xbar : ℝ} (h : x < xbar) :
    restrictedSurvivalDerivXbar t_f I₀ x xbar =
      (logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) ^ 2 *
        (xbar - x) / (1 - I₀)) * Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)) :=
  ite_eq_left h

/-- Evaluation of `restrictedSurvivalDerivXbar` for `xbar ≤ x`. -/
theorem restrictedSurvivalDerivXbar_of_ge {t_f I₀ x xbar : ℝ} (h : xbar ≤ x) :
    restrictedSurvivalDerivXbar t_f I₀ x xbar = 0 := ite_eq_right (not_lt.mpr h)

/-- Diagonal evaluation of `restrictedSurvivalDerivXbar` at `xbar = x`. -/
theorem restrictedSurvivalDerivXbar_diag (t_f I₀ x : ℝ) :
    restrictedSurvivalDerivXbar t_f I₀ x x = 0 := restrictedSurvivalDerivXbar_of_ge le_rfl

/-- Nonnegativity of `restrictedSurvivalDerivXbar` for `I₀ ∈ [0, 1)`. -/
theorem restrictedSurvivalDerivXbar_nonneg {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    0 ≤ restrictedSurvivalDerivXbar t_f I₀ x xbar := by
  rw [restrictedSurvivalDerivXbar_apply]; split_ifs with hlt
  · have hmem := logisticPrevalence_mem_Icc ⟨hI₀.1, hI₀.2.le⟩ (t_f - xbar)
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hmem.1 (sq_nonneg _))
      (sub_nonneg.mpr hlt.le)) (sub_nonneg.mpr hI₀.2.le)) (Real.exp_pos _).le
  · exact le_rfl

/-- Joint continuity of `restrictedSurvivalDerivX` on `ℝ × ℝ` for `I₀ ∈ [0, 1)`. -/
theorem continuous_restrictedSurvivalDerivX {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ restrictedSurvivalDerivX t_f I₀ q.1 q.2) := by
  classical
  have hI_cont := continuous_logisticPrevalence ⟨hI₀.1, hI₀.2.le⟩
  have hJ₂ : Continuous (fun q : ℝ × ℝ ↦ logisticPrevalence I₀ (t_f - q.2)) :=
    hI_cont.comp (continuous_const.sub continuous_snd)
  have hJ₁ : Continuous (fun q : ℝ × ℝ ↦ logisticPrevalence I₀ (t_f - q.1)) :=
    hI_cont.comp (continuous_const.sub continuous_fst)
  have hf₁ : Continuous (fun q : ℝ × ℝ ↦
      (logisticPrevalence I₀ (t_f - q.2) * (1 - logisticPrevalence I₀ (t_f - q.2)) / (1 - I₀)) *
        Real.exp (-logisticPrevalence I₀ (t_f - q.2) * (q.2 - q.1))) :=
    ((hJ₂.mul (continuous_const.sub hJ₂)).div_const (1 - I₀)).mul
      (Real.continuous_exp.comp (hJ₂.neg.mul (continuous_snd.sub continuous_fst)))
  have hf₂ : Continuous (fun q : ℝ × ℝ ↦
      logisticPrevalence I₀ (t_f - q.1) * (1 - logisticPrevalence I₀ (t_f - q.1)) / (1 - I₀)) :=
    (hJ₁.mul (continuous_const.sub hJ₁)).div_const (1 - I₀)
  have heq : (fun q : ℝ × ℝ ↦ restrictedSurvivalDerivX t_f I₀ q.1 q.2) =
      fun q : ℝ × ℝ ↦ if q.1 ≤ q.2 then
        (logisticPrevalence I₀ (t_f - q.2) * (1 - logisticPrevalence I₀ (t_f - q.2)) / (1 - I₀)) *
          Real.exp (-logisticPrevalence I₀ (t_f - q.2) * (q.2 - q.1))
      else logisticPrevalence I₀ (t_f - q.1) *
        (1 - logisticPrevalence I₀ (t_f - q.1)) / (1 - I₀) := by
    ext q; simp only [restrictedSurvivalDerivX_apply]
  rw [heq]
  exact hf₁.if_le hf₂ continuous_fst continuous_snd fun q hq ↦ by simp [hq]

/-- Joint continuity of `restrictedSurvivalDerivXbar` on `ℝ × ℝ` for `I₀ ∈ [0, 1)`. -/
theorem continuous_restrictedSurvivalDerivXbar {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ restrictedSurvivalDerivXbar t_f I₀ q.1 q.2) := by
  classical
  have hI_cont := continuous_logisticPrevalence ⟨hI₀.1, hI₀.2.le⟩
  have hJ₂ : Continuous (fun q : ℝ × ℝ ↦ logisticPrevalence I₀ (t_f - q.2)) :=
    hI_cont.comp (continuous_const.sub continuous_snd)
  have hg₁ : Continuous (fun q : ℝ × ℝ ↦
      (logisticPrevalence I₀ (t_f - q.2) * (1 - logisticPrevalence I₀ (t_f - q.2)) ^ 2 *
        (q.2 - q.1) / (1 - I₀)) * Real.exp (-logisticPrevalence I₀ (t_f - q.2) * (q.2 - q.1))) :=
    (((hJ₂.mul ((continuous_const.sub hJ₂).pow 2)).mul
      (continuous_snd.sub continuous_fst)).div_const (1 - I₀)).mul
      (Real.continuous_exp.comp (hJ₂.neg.mul (continuous_snd.sub continuous_fst)))
  have heq : (fun q : ℝ × ℝ ↦ restrictedSurvivalDerivXbar t_f I₀ q.1 q.2) =
      fun q : ℝ × ℝ ↦ if q.1 ≤ q.2 then
        (logisticPrevalence I₀ (t_f - q.2) * (1 - logisticPrevalence I₀ (t_f - q.2)) ^ 2 *
          (q.2 - q.1) / (1 - I₀)) * Real.exp (-logisticPrevalence I₀ (t_f - q.2) * (q.2 - q.1))
      else 0 := by
    ext q; simp only [restrictedSurvivalDerivXbar_apply]; split_ifs with hlt hle hle
    · rfl
    · exact absurd hlt.le hle
    · rw [le_antisymm hle (not_lt.mp hlt)]; simp
    · rfl
  rw [heq]
  exact hg₁.if_le continuous_const continuous_fst continuous_snd fun q hq ↦ by simp [hq]

/-- Differentiability of `x ↦ restrictedSurvival t_f I₀ x xbar` on `ℝ` for `I₀ ∈ [0, 1)`. -/
theorem hasDerivAt_restrictedSurvival_x {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    HasDerivAt (fun z ↦ restrictedSurvival t_f I₀ z xbar)
      (restrictedSurvivalDerivX t_f I₀ x xbar) x := by
  have hcc : I₀ ∈ Icc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  have hcont : Continuous (fun z ↦ restrictedSurvival t_f I₀ z xbar) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_restrictedSurvival hcc t_f).comp (continuous_id.prodMk continuous_const)
  have hg_cont : Continuous (fun z ↦ restrictedSurvivalDerivX t_f I₀ z xbar) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_restrictedSurvivalDerivX hI₀ t_f).comp (continuous_id.prodMk continuous_const)
  have hleft : ∀ z < xbar, HasDerivAt (fun w ↦ restrictedSurvival t_f I₀ w xbar)
      (restrictedSurvivalDerivX t_f I₀ z xbar) z := by
    intro z hz
    have hev : (fun w ↦ restrictedSurvival t_f I₀ w xbar) =ᶠ[𝓝 z]
        fun w ↦ ((1 - logisticPrevalence I₀ (t_f - xbar)) / (1 - I₀)) *
          Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - w)) := by
      filter_upwards [isOpen_Iio.mem_nhds hz] with w hw
      have hw' : w < xbar := hw
      rw [restrictedSurvival_apply, max_eq_right hw'.le, max_eq_right (sub_nonneg.mpr hw'.le)]
    have hsub : HasDerivAt (fun w : ℝ ↦ xbar - w) (-1) z := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id z).neg.const_add xbar
    have hexp_arg : HasDerivAt (fun w : ℝ ↦ -logisticPrevalence I₀ (t_f - xbar) * (xbar - w))
        (logisticPrevalence I₀ (t_f - xbar)) z :=
      (hsub.const_mul (-logisticPrevalence I₀ (t_f - xbar))).congr_deriv (by ring)
    have hderiv : HasDerivAt (fun w ↦ ((1 - logisticPrevalence I₀ (t_f - xbar)) / (1 - I₀)) *
        Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - w)))
        (restrictedSurvivalDerivX t_f I₀ z xbar) z :=
      (hexp_arg.exp.const_mul
        ((1 - logisticPrevalence I₀ (t_f - xbar)) / (1 - I₀))).congr_deriv (by
          rw [restrictedSurvivalDerivX_of_le hz.le]; ring)
    exact hderiv.congr_of_eventuallyEq hev
  have hright : ∀ z > xbar, HasDerivAt (fun w ↦ restrictedSurvival t_f I₀ w xbar)
      (restrictedSurvivalDerivX t_f I₀ z xbar) z := by
    intro z hz
    have hev : (fun w ↦ restrictedSurvival t_f I₀ w xbar) =ᶠ[𝓝 z]
        fun w ↦ (1 - logisticPrevalence I₀ (t_f - w)) / (1 - I₀) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with w hw
      have hw' : xbar < w := hw
      rw [restrictedSurvival_apply, max_eq_left hw'.le, max_eq_left (sub_nonpos.mpr hw'.le),
        mul_zero, Real.exp_zero, mul_one]
    have hJ := hasDerivAt_logistic_sub hcc t_f z
    have hnegJ : HasDerivAt (fun w : ℝ ↦ -logisticPrevalence I₀ (t_f - w))
        (logisticPrevalence I₀ (t_f - z) * (1 - logisticPrevalence I₀ (t_f - z))) z := by
      simpa only [neg_one_mul] using (hJ.const_mul (-1)).congr_deriv (by ring)
    have h1J : HasDerivAt (fun w : ℝ ↦ 1 - logisticPrevalence I₀ (t_f - w))
        (logisticPrevalence I₀ (t_f - z) * (1 - logisticPrevalence I₀ (t_f - z))) z := by
      simpa only [sub_eq_add_neg] using hnegJ.const_add 1
    have hderiv : HasDerivAt (fun w ↦ (1 - logisticPrevalence I₀ (t_f - w)) / (1 - I₀))
        (restrictedSurvivalDerivX t_f I₀ z xbar) z :=
      (h1J.div_const (1 - I₀)).congr_deriv (by rw [restrictedSurvivalDerivX_of_gt hz])
    exact hderiv.congr_of_eventuallyEq hev
  rcases lt_trichotomy x xbar with hlt | rfl | hgt
  · exact hleft x hlt
  · exact hasDerivAt_of_left_right_univ
      (g := fun z ↦ restrictedSurvivalDerivX t_f I₀ z x) x hcont hleft hright hg_cont.continuousAt
  · exact hright x hgt

/-- Value of `deriv (fun z ↦ restrictedSurvival t_f I₀ z xbar) x` for `I₀ ∈ [0, 1)`. -/
theorem deriv_restrictedSurvival_x {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    deriv (fun z ↦ restrictedSurvival t_f I₀ z xbar) x =
      restrictedSurvivalDerivX t_f I₀ x xbar :=
  (hasDerivAt_restrictedSurvival_x hI₀ t_f x xbar).deriv

/-- Differentiability of `xbar ↦ restrictedSurvival t_f I₀ x xbar` on `ℝ` for `I₀ ∈ [0, 1)`. -/
theorem hasDerivAt_restrictedSurvival_xbar {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    HasDerivAt (fun zbar ↦ restrictedSurvival t_f I₀ x zbar)
      (restrictedSurvivalDerivXbar t_f I₀ x xbar) xbar := by
  have hcc : I₀ ∈ Icc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  have hcont : Continuous (fun zbar ↦ restrictedSurvival t_f I₀ x zbar) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_restrictedSurvival hcc t_f).comp (continuous_const.prodMk continuous_id)
  have hg_cont : Continuous (fun zbar ↦ restrictedSurvivalDerivXbar t_f I₀ x zbar) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_restrictedSurvivalDerivXbar hI₀ t_f).comp (continuous_const.prodMk continuous_id)
  have hleft : ∀ zbar < x, HasDerivAt (fun w ↦ restrictedSurvival t_f I₀ x w)
      (restrictedSurvivalDerivXbar t_f I₀ x zbar) zbar := by
    intro zbar hzbar
    have hev : (fun w ↦ restrictedSurvival t_f I₀ x w) =ᶠ[𝓝 zbar]
        fun _ ↦ (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀) := by
      filter_upwards [isOpen_Iio.mem_nhds hzbar] with w hw
      have hw' : w < x := hw
      rw [restrictedSurvival_apply, max_eq_left hw'.le, max_eq_left (sub_nonpos.mpr hw'.le),
        mul_zero, Real.exp_zero, mul_one]
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 - logisticPrevalence I₀ (t_f - x)) / (1 - I₀))
        (restrictedSurvivalDerivXbar t_f I₀ x zbar) zbar :=
      (hasDerivAt_const zbar _).congr_deriv (restrictedSurvivalDerivXbar_of_ge hzbar.le).symm
    exact hconst.congr_of_eventuallyEq hev
  have hright : ∀ zbar > x, HasDerivAt (fun w ↦ restrictedSurvival t_f I₀ x w)
      (restrictedSurvivalDerivXbar t_f I₀ x zbar) zbar := by
    intro zbar hzbar
    have hev : (fun w ↦ restrictedSurvival t_f I₀ x w) =ᶠ[𝓝 zbar]
        fun w ↦ ((1 - logisticPrevalence I₀ (t_f - w)) / (1 - I₀)) *
          Real.exp (-logisticPrevalence I₀ (t_f - w) * (w - x)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hzbar] with w hw
      have hw' : x < w := hw
      rw [restrictedSurvival_apply, max_eq_right hw'.le, max_eq_right (sub_nonneg.mpr hw'.le)]
    have hJ := hasDerivAt_logistic_sub hcc t_f zbar
    have hnegJ : HasDerivAt (fun w : ℝ ↦ -logisticPrevalence I₀ (t_f - w))
        (logisticPrevalence I₀ (t_f - zbar) * (1 - logisticPrevalence I₀ (t_f - zbar))) zbar := by
      simpa only [neg_one_mul] using (hJ.const_mul (-1)).congr_deriv (by ring)
    have h1J : HasDerivAt (fun w : ℝ ↦ 1 - logisticPrevalence I₀ (t_f - w))
        (logisticPrevalence I₀ (t_f - zbar) *
          (1 - logisticPrevalence I₀ (t_f - zbar))) zbar := by
      simpa only [sub_eq_add_neg] using hnegJ.const_add 1
    have hfactor : HasDerivAt (fun w : ℝ ↦ (1 - logisticPrevalence I₀ (t_f - w)) / (1 - I₀))
        ((logisticPrevalence I₀ (t_f - zbar) * (1 - logisticPrevalence I₀ (t_f - zbar))) /
          (1 - I₀)) zbar :=
      h1J.div_const (1 - I₀)
    have hwx : HasDerivAt (fun w : ℝ ↦ w - x) 1 zbar := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id zbar).add_const (-x)
    have harg : HasDerivAt (fun w : ℝ ↦ -logisticPrevalence I₀ (t_f - w) * (w - x))
        (logisticPrevalence I₀ (t_f - zbar) * (1 - logisticPrevalence I₀ (t_f - zbar)) *
          (zbar - x) - logisticPrevalence I₀ (t_f - zbar)) zbar :=
      (hnegJ.mul hwx).congr_deriv (by ring)
    have hprod : HasDerivAt
        (fun w ↦ ((1 - logisticPrevalence I₀ (t_f - w)) / (1 - I₀)) *
          Real.exp (-logisticPrevalence I₀ (t_f - w) * (w - x)))
        (restrictedSurvivalDerivXbar t_f I₀ x zbar) zbar :=
      (hfactor.mul harg.exp).congr_deriv (by rw [restrictedSurvivalDerivXbar_of_lt hzbar]; ring)
    exact hprod.congr_of_eventuallyEq hev
  rcases lt_trichotomy xbar x with hlt | rfl | hgt
  · exact hleft xbar hlt
  · exact hasDerivAt_of_left_right_univ
      (g := fun zbar ↦ restrictedSurvivalDerivXbar t_f I₀ xbar zbar)
      xbar hcont hleft hright hg_cont.continuousAt
  · exact hright xbar hgt

/-- Value of `deriv (fun zbar ↦ restrictedSurvival t_f I₀ x zbar) xbar` for `I₀ ∈ [0, 1)`. -/
theorem deriv_restrictedSurvival_xbar {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    deriv (fun zbar ↦ restrictedSurvival t_f I₀ x zbar) xbar =
      restrictedSurvivalDerivXbar t_f I₀ x xbar :=
  (hasDerivAt_restrictedSurvival_xbar hI₀ t_f x xbar).deriv

/-- Explicit `x`-partial derivative of `restrictedDisutility m t_f I₀ x xbar`. -/
noncomputable def restrictedDisutilityDerivX (m t_f I₀ x xbar : ℝ) : ℝ :=
  @ite ℝ (I₀ = 1) (Classical.propDecidable _)
    (Real.exp (x - t_f) * (1 / m - (1 - x / m)))
    (restrictedSurvival t_f I₀ x xbar / m -
      restrictedSurvivalDerivX t_f I₀ x xbar * (1 - x / m))

/-- Definitional equality for `restrictedDisutilityDerivX`. -/
theorem restrictedDisutilityDerivX_def (m t_f I₀ : ℝ) : restrictedDisutilityDerivX m t_f I₀ =
    fun x xbar ↦ @ite ℝ (I₀ = 1) (Classical.propDecidable _)
      (Real.exp (x - t_f) * (1 / m - (1 - x / m)))
      (restrictedSurvival t_f I₀ x xbar / m -
        restrictedSurvivalDerivX t_f I₀ x xbar * (1 - x / m)) := by rfl

/-- Pointwise evaluation of `restrictedDisutilityDerivX`. -/
@[simp, grind =] theorem restrictedDisutilityDerivX_apply (m t_f I₀ x xbar : ℝ) :
    restrictedDisutilityDerivX m t_f I₀ x xbar =
      @ite ℝ (I₀ = 1) (Classical.propDecidable _)
        (Real.exp (x - t_f) * (1 / m - (1 - x / m)))
        (restrictedSurvival t_f I₀ x xbar / m -
          restrictedSurvivalDerivX t_f I₀ x xbar * (1 - x / m)) := by rfl

/-- Evaluation of `restrictedDisutilityDerivX` at `I₀ = 1`. -/
theorem restrictedDisutilityDerivX_of_one (m t_f x xbar : ℝ) :
    restrictedDisutilityDerivX m t_f 1 x xbar =
      Real.exp (x - t_f) * (1 / m - (1 - x / m)) := ite_eq_left rfl

/-- Evaluation of `restrictedDisutilityDerivX` for `I₀ < 1`. -/
theorem restrictedDisutilityDerivX_of_lt_one {I₀ : ℝ} (hI₀ : I₀ < 1) (m t_f x xbar : ℝ) :
    restrictedDisutilityDerivX m t_f I₀ x xbar =
      restrictedSurvival t_f I₀ x xbar / m -
        restrictedSurvivalDerivX t_f I₀ x xbar * (1 - x / m) := ite_eq_right hI₀.ne

/-- Factored diagonal formula for `restrictedDisutilityDerivX` when `I₀ < 1` and `m ≠ 0`. -/
theorem restrictedDisutilityDerivX_diag_of_lt_one {m I₀ : ℝ} (hm : m ≠ 0) (hI₀ : I₀ < 1)
    (t_f x : ℝ) :
    restrictedDisutilityDerivX m t_f I₀ x x =
      ((1 - logisticPrevalence I₀ (t_f - x)) / (m * (1 - I₀))) *
        (1 - logisticPrevalence I₀ (t_f - x) * (m - x)) := by
  have h1 : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hI₀.ne'
  rw [restrictedDisutilityDerivX_of_lt_one hI₀, restrictedSurvival_diag,
    restrictedSurvivalDerivX_diag]
  field_simp [hm, h1]

/-- Factored diagonal formula for `restrictedDisutilityDerivX` at `I₀ = 1` when `m ≠ 0`. -/
theorem restrictedDisutilityDerivX_diag_of_one {m : ℝ} (hm : m ≠ 0) (t_f x : ℝ) :
    restrictedDisutilityDerivX m t_f 1 x x =
      Real.exp (x - t_f) * (1 - (m - x)) / m := by
  rw [restrictedDisutilityDerivX_of_one]; field_simp [hm]

/-- Explicit `xbar`-partial derivative of `restrictedDisutility m t_f I₀ x xbar`. -/
noncomputable def restrictedDisutilityDerivXbar (m t_f I₀ x xbar : ℝ) : ℝ :=
  @ite ℝ (I₀ = 1) (Classical.propDecidable _)
    0 (-restrictedSurvivalDerivXbar t_f I₀ x xbar * (1 - x / m))

/-- Definitional equality for `restrictedDisutilityDerivXbar`. -/
theorem restrictedDisutilityDerivXbar_def (m t_f I₀ : ℝ) : restrictedDisutilityDerivXbar m t_f I₀ =
    fun x xbar ↦ @ite ℝ (I₀ = 1) (Classical.propDecidable _)
      0 (-restrictedSurvivalDerivXbar t_f I₀ x xbar * (1 - x / m)) := by rfl

/-- Pointwise evaluation of `restrictedDisutilityDerivXbar`. -/
@[simp, grind =] theorem restrictedDisutilityDerivXbar_apply (m t_f I₀ x xbar : ℝ) :
    restrictedDisutilityDerivXbar m t_f I₀ x xbar =
      @ite ℝ (I₀ = 1) (Classical.propDecidable _)
        0 (-restrictedSurvivalDerivXbar t_f I₀ x xbar * (1 - x / m)) := by rfl

/-- Evaluation of `restrictedDisutilityDerivXbar` at `I₀ = 1`. -/
theorem restrictedDisutilityDerivXbar_of_one (m t_f x xbar : ℝ) :
    restrictedDisutilityDerivXbar m t_f 1 x xbar = 0 := ite_eq_left rfl

/-- Evaluation of `restrictedDisutilityDerivXbar` for `I₀ < 1`. -/
theorem restrictedDisutilityDerivXbar_of_lt_one {I₀ : ℝ} (hI₀ : I₀ < 1) (m t_f x xbar : ℝ) :
    restrictedDisutilityDerivXbar m t_f I₀ x xbar =
      -restrictedSurvivalDerivXbar t_f I₀ x xbar * (1 - x / m) := ite_eq_right hI₀.ne

/-- Diagonal evaluation of `restrictedDisutilityDerivXbar` at `xbar = x`. -/
theorem restrictedDisutilityDerivXbar_diag (m t_f I₀ x : ℝ) :
    restrictedDisutilityDerivXbar m t_f I₀ x x = 0 := by
  rw [restrictedDisutilityDerivXbar_apply, restrictedSurvivalDerivXbar_diag]
  split_ifs <;> simp

/-- Joint continuity of `restrictedDisutility m t_f I₀` on `ℝ × ℝ` for `I₀ ∈ [0, 1]`. -/
theorem continuous_restrictedDisutility {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ restrictedDisutility m t_f I₀ q.1 q.2) := by
  by_cases h1 : I₀ = 1
  · subst h1
    simp only [restrictedDisutility_of_one]
    exact continuous_const.sub ((Real.continuous_exp.comp
      (continuous_fst.sub continuous_const)).mul
      (continuous_const.sub (continuous_fst.div_const m)))
  · have hlt : I₀ < 1 := lt_of_le_of_ne hI₀.2 h1
    simp only [restrictedDisutility_of_lt_one hlt]
    exact continuous_const.sub ((continuous_restrictedSurvival hI₀ t_f).mul
      (continuous_const.sub (continuous_fst.div_const m)))

/-- Joint continuity of `restrictedDisutilityDerivX m t_f I₀` on `ℝ × ℝ` for `I₀ ∈ [0, 1]`. -/
theorem continuous_restrictedDisutilityDerivX {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ restrictedDisutilityDerivX m t_f I₀ q.1 q.2) := by
  by_cases h1 : I₀ = 1
  · subst h1
    simp only [restrictedDisutilityDerivX_of_one]
    exact (Real.continuous_exp.comp (continuous_fst.sub continuous_const)).mul
      (continuous_const.sub (continuous_const.sub (continuous_fst.div_const m)))
  · have hco : I₀ ∈ Ico 0 1 := ⟨hI₀.1, lt_of_le_of_ne hI₀.2 h1⟩
    simp only [restrictedDisutilityDerivX_of_lt_one hco.2]
    exact ((continuous_restrictedSurvival hI₀ t_f).div_const m).sub
      ((continuous_restrictedSurvivalDerivX hco t_f).mul
        (continuous_const.sub (continuous_fst.div_const m)))

/-- Joint continuity of `restrictedDisutilityDerivXbar m t_f I₀` on `ℝ × ℝ` for `I₀ ∈ [0, 1]`. -/
theorem continuous_restrictedDisutilityDerivXbar {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ restrictedDisutilityDerivXbar m t_f I₀ q.1 q.2) := by
  by_cases h1 : I₀ = 1
  · subst h1
    simp only [restrictedDisutilityDerivXbar_of_one]
    exact continuous_const
  · have hco : I₀ ∈ Ico 0 1 := ⟨hI₀.1, lt_of_le_of_ne hI₀.2 h1⟩
    simp only [restrictedDisutilityDerivXbar_of_lt_one hco.2]
    exact (continuous_restrictedSurvivalDerivXbar hco t_f).neg.mul
      (continuous_const.sub (continuous_fst.div_const m))

private lemma hasDerivAt_one_sub_div_const (m x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ 1 - z / m) (-(1 / m)) x := by
  simpa [sub_eq_add_neg, neg_div] using ((hasDerivAt_id x).div_const m).neg.const_add 1

private lemma hasDerivAt_div_const_sub_one (m z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ w / m - 1) (1 / m) z := by
  simpa [sub_eq_add_neg] using ((hasDerivAt_id z).div_const m).add_const (-1)

/-- Differentiability of `x ↦ restrictedDisutility m t_f I₀ x xbar` on `ℝ` for `I₀ ∈ [0, 1]`. -/
theorem hasDerivAt_restrictedDisutility_x {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f x xbar : ℝ) :
    HasDerivAt (fun z ↦ restrictedDisutility m t_f I₀ z xbar)
      (restrictedDisutilityDerivX m t_f I₀ x xbar) x := by
  by_cases h1 : I₀ = 1
  · subst h1
    simp only [restrictedDisutility_of_one, restrictedDisutilityDerivX_of_one]
    have hsub : HasDerivAt (fun z : ℝ ↦ z - t_f) 1 x := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id x).add_const (-t_f)
    have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (z - t_f)) (Real.exp (x - t_f)) x := by
      simpa using hsub.exp
    exact ((hasDerivAt_const x 1).sub (hexp.mul (hasDerivAt_one_sub_div_const m x))).congr_deriv
      (by ring)
  · have hco : I₀ ∈ Ico 0 1 := ⟨hI₀.1, lt_of_le_of_ne hI₀.2 h1⟩
    simp only [restrictedDisutility_of_lt_one hco.2, restrictedDisutilityDerivX_of_lt_one hco.2]
    have hp := hasDerivAt_restrictedSurvival_x hco t_f x xbar
    exact ((hasDerivAt_const x 1).sub (hp.mul (hasDerivAt_one_sub_div_const m x))).congr_deriv
      (by ring)

/-- Value of `deriv (fun z ↦ restrictedDisutility m t_f I₀ z xbar) x` for `I₀ ∈ [0, 1]`. -/
theorem deriv_restrictedDisutility_x {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f x xbar : ℝ) :
    deriv (fun z ↦ restrictedDisutility m t_f I₀ z xbar) x =
      restrictedDisutilityDerivX m t_f I₀ x xbar :=
  (hasDerivAt_restrictedDisutility_x hI₀ m t_f x xbar).deriv

/-- Differentiability of `xbar ↦ restrictedDisutility m t_f I₀ x xbar` on `ℝ` for `I₀ ∈ [0, 1]`. -/
theorem hasDerivAt_restrictedDisutility_xbar {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f x xbar : ℝ) :
    HasDerivAt (fun zbar ↦ restrictedDisutility m t_f I₀ x zbar)
      (restrictedDisutilityDerivXbar m t_f I₀ x xbar) xbar := by
  by_cases h1 : I₀ = 1
  · subst h1
    simp only [restrictedDisutility_of_one, restrictedDisutilityDerivXbar_of_one]
    exact hasDerivAt_const xbar _
  · have hco : I₀ ∈ Ico 0 1 := ⟨hI₀.1, lt_of_le_of_ne hI₀.2 h1⟩
    simp only [restrictedDisutility_of_lt_one hco.2,
      restrictedDisutilityDerivXbar_of_lt_one hco.2]
    have hp := hasDerivAt_restrictedSurvival_xbar hco t_f x xbar
    exact ((hasDerivAt_const xbar 1).sub (hp.mul_const (1 - x / m))).congr_deriv (by ring)

/-- Value of `deriv (fun zbar ↦ restrictedDisutility m t_f I₀ x zbar) xbar` for `I₀ ∈ [0, 1]`. -/
theorem deriv_restrictedDisutility_xbar {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f x xbar : ℝ) :
    deriv (fun zbar ↦ restrictedDisutility m t_f I₀ x zbar) xbar =
      restrictedDisutilityDerivXbar m t_f I₀ x xbar :=
  (hasDerivAt_restrictedDisutility_xbar hI₀ m t_f x xbar).deriv

/-- Differentiability along the diagonal `x ↦ restrictedDisutility m t_f I₀ x x` for `m > 0` and
`I₀ ∈ [0, 1]`. -/
theorem hasDerivAt_restrictedDisutility_diag {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Icc 0 1)
    (t_f x : ℝ) :
    HasDerivAt (fun z ↦ restrictedDisutility m t_f I₀ z z)
      (restrictedDisutilityDerivX m t_f I₀ x x) x := by
  by_cases h1 : I₀ = 1
  · subst h1
    simpa only [restrictedDisutility_of_one] using
      hasDerivAt_restrictedDisutility_x ⟨zero_le_one, le_rfl⟩ m t_f x x
  · have hlt : I₀ < 1 := lt_of_le_of_ne hI₀.2 h1
    have h1_sub : 1 - I₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq : (fun z ↦ restrictedDisutility m t_f I₀ z z) =
        fun z ↦ 1 - ((1 - logisticPrevalence I₀ (t_f - z)) / (1 - I₀)) * (1 - z / m) := by
      ext z; rw [restrictedDisutility_of_lt_one hlt, restrictedSurvival_diag]
    rw [heq, restrictedDisutilityDerivX_diag_of_lt_one hm.ne' hlt]
    have hJ := hasDerivAt_logistic_sub hI₀ t_f x
    have hsurv : HasDerivAt (fun z : ℝ ↦ (1 - logisticPrevalence I₀ (t_f - z)) / (1 - I₀))
        (logisticPrevalence I₀ (t_f - x) * (1 - logisticPrevalence I₀ (t_f - x)) /
          (1 - I₀)) x :=
      (((hasDerivAt_const x 1).sub hJ).div_const (1 - I₀)).congr_deriv (by ring)
    exact ((hasDerivAt_const x 1).sub
      (hsurv.mul (hasDerivAt_one_sub_div_const m x))).congr_deriv (by
        field_simp [hm.ne', h1_sub]; ring)

/-- Diagonal derivative formula for `restrictedDisutility` when `m > 0` and `I₀ ∈ [0, 1)`. -/
theorem hasDerivAt_restrictedDisutility_diag_of_lt_one {m I₀ : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Ico 0 1) (t_f x : ℝ) :
    HasDerivAt (fun z ↦ restrictedDisutility m t_f I₀ z z)
      (((1 - logisticPrevalence I₀ (t_f - x)) / (m * (1 - I₀))) *
        (1 - logisticPrevalence I₀ (t_f - x) * (m - x))) x := by
  rw [← restrictedDisutilityDerivX_diag_of_lt_one hm.ne' hI₀.2]
  exact hasDerivAt_restrictedDisutility_diag hm ⟨hI₀.1, hI₀.2.le⟩ t_f x

/-- Diagonal derivative formula for `restrictedDisutility` at `I₀ = 1` when `m > 0`. -/
theorem hasDerivAt_restrictedDisutility_diag_of_one {m : ℝ} (hm : 0 < m) (t_f x : ℝ) :
    HasDerivAt (fun z ↦ restrictedDisutility m t_f 1 z z)
      (Real.exp (x - t_f) * (1 - (m - x)) / m) x := by
  rw [← restrictedDisutilityDerivX_diag_of_one hm.ne']
  exact hasDerivAt_restrictedDisutility_diag hm ⟨zero_le_one, le_rfl⟩ t_f x

/-- Value of `deriv (fun z ↦ restrictedDisutility m t_f I₀ z z) x` for `m > 0` and
`I₀ ∈ [0, 1]`. -/
theorem deriv_restrictedDisutility_diag {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Icc 0 1)
    (t_f x : ℝ) :
    deriv (fun z ↦ restrictedDisutility m t_f I₀ z z) x =
      restrictedDisutilityDerivX m t_f I₀ x x :=
  (hasDerivAt_restrictedDisutility_diag hm hI₀ t_f x).deriv

/-- Diagonal `deriv` formula for `restrictedDisutility` when `m > 0` and `I₀ ∈ [0, 1)`. -/
theorem deriv_restrictedDisutility_diag_of_lt_one {m I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ico 0 1)
    (t_f x : ℝ) :
    deriv (fun z ↦ restrictedDisutility m t_f I₀ z z) x =
      ((1 - logisticPrevalence I₀ (t_f - x)) / (m * (1 - I₀))) *
        (1 - logisticPrevalence I₀ (t_f - x) * (m - x)) :=
  (hasDerivAt_restrictedDisutility_diag_of_lt_one hm hI₀ t_f x).deriv

/-- Diagonal `deriv` formula for `restrictedDisutility` at `I₀ = 1` when `m > 0`. -/
theorem deriv_restrictedDisutility_diag_of_one {m : ℝ} (hm : 0 < m) (t_f x : ℝ) :
    deriv (fun z ↦ restrictedDisutility m t_f 1 z z) x =
      Real.exp (x - t_f) * (1 - (m - x)) / m :=
  (hasDerivAt_restrictedDisutility_diag_of_one hm t_f x).deriv

private lemma hasFDerivAt_of_continuous_partial {f fx fy : ℝ × ℝ → ℝ} (p : ℝ × ℝ)
    (hx : ∀ q : ℝ × ℝ, HasDerivAt (fun z ↦ f (z, q.2)) (fx (q.1, q.2)) q.1)
    (hy : HasDerivAt (fun w ↦ f (p.1, w)) (fy p) p.2) (hfx : ContinuousAt fx p) :
    HasFDerivAt f
      (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hfx (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hy)
    (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds p (lt_min hδ₁_pos hδ₂_pos)] with q hq
  rw [Metric.mem_ball] at hq
  have hq_dist : max (dist q.1 p.1) (dist q.2 p.2) < δ₁ := by
    rw [← Prod.dist_eq]; exact hq.trans_le (min_le_left _ _)
  have hq_dist₂ : max (dist q.1 p.1) (dist q.2 p.2) < δ₂ := by
    rw [← Prod.dist_eq]; exact hq.trans_le (min_le_right _ _)
  have hq₁_dist : dist q.1 p.1 < δ₁ := (le_max_left _ _).trans_lt hq_dist
  have hq₂_dist₁ : dist q.2 p.2 < δ₁ := (le_max_right _ _).trans_lt hq_dist
  have hq₂_dist : dist q.2 p.2 < δ₂ := (le_max_right _ _).trans_lt hq_dist₂
  have h₁ : |f (q.1, q.2) - f (p.1, q.2) - fx p * (q.1 - p.1)| ≤ (ε / 2) * |q.1 - p.1| := by
    have hcont : Continuous (fun z ↦ f (z, q.2)) :=
      continuous_iff_continuousAt.mpr fun z ↦ (hx (z, q.2)).continuousAt
    rcases lt_trichotomy q.1 p.1 with hlt | heq | hgt
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun z ↦ f (z, q.2))
        (fun z ↦ fx (z, q.2)) hlt hcont.continuousOn fun z _ ↦ hx (z, q.2)
      have hc_dist : dist (c, q.2) p < δ₁ := by
        rw [Prod.dist_eq]; refine max_lt ?_ hq₂_dist₁
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
        have hpq := hq₁_dist
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hpq
        linarith [hc_mem.1]
      have hfx_diff : |fx (c, q.2) - fx p| < ε / 2 := by
        simpa only [Real.dist_eq] using hδ₁ hc_dist
      have hslope : f (q.1, q.2) - f (p.1, q.2) = fx (c, q.2) * (q.1 - p.1) := by
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc_eq; linarith
      calc |f (q.1, q.2) - f (p.1, q.2) - fx p * (q.1 - p.1)|
          = |(fx (c, q.2) - fx p) * (q.1 - p.1)| := by rw [hslope]; ring_nf
        _ = |fx (c, q.2) - fx p| * |q.1 - p.1| := abs_mul _ _
        _ ≤ (ε / 2) * |q.1 - p.1| := mul_le_mul_of_nonneg_right hfx_diff.le (abs_nonneg _)
    · rw [heq]; simp
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun z ↦ f (z, q.2))
        (fun z ↦ fx (z, q.2)) hgt hcont.continuousOn fun z _ ↦ hx (z, q.2)
      have hc_dist : dist (c, q.2) p < δ₁ := by
        rw [Prod.dist_eq]; refine max_lt ?_ hq₂_dist₁
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
        have hpq := hq₁_dist
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hpq
        linarith [hc_mem.2]
      have hfx_diff : |fx (c, q.2) - fx p| < ε / 2 := by
        simpa only [Real.dist_eq] using hδ₁ hc_dist
      have hslope : f (q.1, q.2) - f (p.1, q.2) = fx (c, q.2) * (q.1 - p.1) := by
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hc_eq; linarith
      calc |f (q.1, q.2) - f (p.1, q.2) - fx p * (q.1 - p.1)|
          = |(fx (c, q.2) - fx p) * (q.1 - p.1)| := by rw [hslope]; ring_nf
        _ = |fx (c, q.2) - fx p| * |q.1 - p.1| := abs_mul _ _
        _ ≤ (ε / 2) * |q.1 - p.1| := mul_le_mul_of_nonneg_right hfx_diff.le (abs_nonneg _)
  have h₂ : |f (p.1, q.2) - f (p.1, p.2) - fy p * (q.2 - p.2)| ≤ (ε / 2) * |q.2 - p.2| := by
    by_cases hq2 : q.2 = p.2
    · rw [hq2]; simp
    · have hbd := hδ₂ hq₂_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (norm_nonneg _)), Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hbd
      have hpos : 0 < |q.2 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hq2)
      have hmul := mul_le_mul_of_nonneg_right hbd.le hpos.le
      rw [mul_comm (|q.2 - p.2|⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one,
        mul_comm (q.2 - p.2)] at hmul
      exact hmul
  have hline : f q - f p - (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      (f (q.1, q.2) - f (p.1, q.2) - fx p * (q.1 - p.1)) +
        (f (p.1, q.2) - f (p.1, p.2) - fy p * (q.2 - p.2)) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  rw [Real.norm_eq_abs, hline]
  have hn1 : |q.1 - p.1| ≤ ‖q - p‖ := by
    rw [← Prod.fst_sub, ← Real.norm_eq_abs]; exact norm_fst_le (q - p)
  have hn2 : |q.2 - p.2| ≤ ‖q - p‖ := by
    rw [← Prod.snd_sub, ← Real.norm_eq_abs]; exact norm_snd_le (q - p)
  calc |f (q.1, q.2) - f (p.1, q.2) - fx p * (q.1 - p.1) +
        (f (p.1, q.2) - f (p.1, p.2) - fy p * (q.2 - p.2))|
      ≤ |f (q.1, q.2) - f (p.1, q.2) - fx p * (q.1 - p.1)| +
          |f (p.1, q.2) - f (p.1, p.2) - fy p * (q.2 - p.2)| := abs_add_le _ _
    _ ≤ (ε / 2) * |q.1 - p.1| + (ε / 2) * |q.2 - p.2| := add_le_add h₁ h₂
    _ ≤ (ε / 2) * ‖q - p‖ + (ε / 2) * ‖q - p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hn1 (half_pos hε).le)
          (mul_le_mul_of_nonneg_left hn2 (half_pos hε).le)
    _ = ε * ‖q - p‖ := by ring

/-- Total Fréchet differentiability of `(x, xbar) ↦ restrictedSurvival t_f I₀ x xbar` on
`ℝ × ℝ` for `I₀ ∈ [0, 1)`. -/
theorem hasFDerivAt_restrictedSurvival {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f x xbar : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ restrictedSurvival t_f I₀ q.1 q.2)
      (restrictedSurvivalDerivX t_f I₀ x xbar • ContinuousLinearMap.fst ℝ ℝ ℝ +
        restrictedSurvivalDerivXbar t_f I₀ x xbar • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, xbar) :=
  hasFDerivAt_of_continuous_partial
    (fx := fun q ↦ restrictedSurvivalDerivX t_f I₀ q.1 q.2)
    (fy := fun q ↦ restrictedSurvivalDerivXbar t_f I₀ q.1 q.2) (x, xbar)
    (fun q ↦ hasDerivAt_restrictedSurvival_x hI₀ t_f q.1 q.2)
    (hasDerivAt_restrictedSurvival_xbar hI₀ t_f x xbar)
    (continuous_restrictedSurvivalDerivX hI₀ t_f).continuousAt

/-- Joint `C¹` continuous differentiability of `restrictedSurvival t_f I₀` on `ℝ × ℝ` (and hence
on `(0, t_f) × (0, t_f)`) for `I₀ ∈ [0, 1)`. -/
theorem contDiff_restrictedSurvival {I₀ : ℝ} (hI₀ : I₀ ∈ Ico 0 1) (t_f : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ restrictedSurvival t_f I₀ q.1 q.2) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun q ↦ restrictedSurvivalDerivX t_f I₀ q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        restrictedSurvivalDerivXbar t_f I₀ q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
      ((continuous_restrictedSurvivalDerivX hI₀ t_f).smul continuous_const).add
        ((continuous_restrictedSurvivalDerivXbar hI₀ t_f).smul continuous_const),
      fun q ↦ hasFDerivAt_restrictedSurvival hI₀ t_f q.1 q.2⟩

/-- Total Fréchet differentiability of `(x, xbar) ↦ restrictedDisutility m t_f I₀ x xbar` on
`ℝ × ℝ` for `I₀ ∈ [0, 1]`. -/
theorem hasFDerivAt_restrictedDisutility {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f x xbar : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ restrictedDisutility m t_f I₀ q.1 q.2)
      (restrictedDisutilityDerivX m t_f I₀ x xbar • ContinuousLinearMap.fst ℝ ℝ ℝ +
        restrictedDisutilityDerivXbar m t_f I₀ x xbar • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x, xbar) :=
  hasFDerivAt_of_continuous_partial
    (fx := fun q ↦ restrictedDisutilityDerivX m t_f I₀ q.1 q.2)
    (fy := fun q ↦ restrictedDisutilityDerivXbar m t_f I₀ q.1 q.2) (x, xbar)
    (fun q ↦ hasDerivAt_restrictedDisutility_x hI₀ m t_f q.1 q.2)
    (hasDerivAt_restrictedDisutility_xbar hI₀ m t_f x xbar)
    (continuous_restrictedDisutilityDerivX hI₀ m t_f).continuousAt

/-- Joint `C¹` continuous differentiability of `restrictedDisutility m t_f I₀` on `ℝ × ℝ` (and
hence on `(0, t_f) × (0, t_f)`) for `I₀ ∈ [0, 1]`. -/
theorem contDiff_restrictedDisutility {I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) (m t_f : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ restrictedDisutility m t_f I₀ q.1 q.2) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun q ↦ restrictedDisutilityDerivX m t_f I₀ q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        restrictedDisutilityDerivXbar m t_f I₀ q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
      ((continuous_restrictedDisutilityDerivX hI₀ m t_f).smul continuous_const).add
        ((continuous_restrictedDisutilityDerivXbar hI₀ m t_f).smul continuous_const),
      fun q ↦ hasFDerivAt_restrictedDisutility hI₀ m t_f q.1 q.2⟩

end RestrictedCalculus

/-! ### 2. Global Minima and Monotonicity of Auxiliary Payoff Functions -/

section SpecialFunctionMinima

private lemma hasDerivAt_exp_mul_sub {m : ℝ} (hm : 0 < m) (C z : ℝ) :
    HasDerivAt (fun w ↦ Real.exp (C * w) * (w / m - 1))
      ((Real.exp (C * z) / m) * (1 - C * (m - z))) z := by
  have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (C * w)) (Real.exp (C * z) * C) z := by
    simpa using ((hasDerivAt_id z).const_mul C).exp
  exact (hexp.mul (hasDerivAt_div_const_sub_one m z)).congr_deriv (by
    field_simp [hm.ne']; ring)

private lemma exp_mul_sub_lt_of_pos_deriv {m C a b : ℝ} (hm : 0 < m) (hab : a < b)
    (hpos : ∀ z ∈ Ioo a b, C * (m - z) < 1) :
    Real.exp (C * a) * (a / m - 1) < Real.exp (C * b) * (b / m - 1) := by
  let f : ℝ → ℝ := fun w ↦ Real.exp (C * w) * (w / m - 1)
  let f' : ℝ → ℝ := fun w ↦ (Real.exp (C * w) / m) * (1 - C * (m - w))
  have hcont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_id.div_const m).sub continuous_const)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hab hcont.continuousOn
    fun z _ ↦ hasDerivAt_exp_mul_sub hm C z
  have hfc_pos : 0 < f' c :=
    mul_pos (div_pos (Real.exp_pos _) hm) (sub_pos.mpr (hpos c hc_mem))
  have hsub : 0 < f b - f a := by
    have := mul_pos hfc_pos (sub_pos.mpr hab)
    rwa [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at this
  exact sub_pos.mp hsub

private lemma exp_mul_sub_lt_of_neg_deriv {m C a b : ℝ} (hm : 0 < m) (hab : a < b)
    (hneg : ∀ z ∈ Ioo a b, 1 < C * (m - z)) :
    Real.exp (C * b) * (b / m - 1) < Real.exp (C * a) * (a / m - 1) := by
  let f : ℝ → ℝ := fun w ↦ Real.exp (C * w) * (w / m - 1)
  let f' : ℝ → ℝ := fun w ↦ (Real.exp (C * w) / m) * (1 - C * (m - w))
  have hcont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_id.div_const m).sub continuous_const)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hab hcont.continuousOn
    fun z _ ↦ hasDerivAt_exp_mul_sub hm C z
  have hfc_neg : f' c < 0 :=
    mul_neg_of_pos_of_neg (div_pos (Real.exp_pos _) hm) (sub_neg.mpr (hneg c hc_mem))
  have hsub : f b - f a < 0 := by
    have := mul_neg_of_neg_of_pos hfc_neg (sub_pos.mpr hab)
    rwa [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at this
  exact sub_neg.mp hsub

private lemma hasDerivAt_one_sub_logistic_mul_sub {m t_f I₀ : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Icc 0 1)
    (z : ℝ) :
    HasDerivAt (fun w ↦ (1 - logisticPrevalence I₀ (t_f - w)) * (w / m - 1))
      (((1 - logisticPrevalence I₀ (t_f - z)) / m) *
        (1 - logisticPrevalence I₀ (t_f - z) * (m - z))) z := by
  have hJ := hasDerivAt_logistic_sub hI₀ t_f z
  have h1J : HasDerivAt (fun w : ℝ ↦ 1 - logisticPrevalence I₀ (t_f - w))
      (logisticPrevalence I₀ (t_f - z) * (1 - logisticPrevalence I₀ (t_f - z))) z :=
    ((hasDerivAt_const z 1).sub hJ).congr_deriv (by ring)
  exact (h1J.mul (hasDerivAt_div_const_sub_one m z)).congr_deriv (by
    field_simp [hm.ne']; ring)

private lemma one_sub_logistic_mul_sub_lt_of_pos_deriv {m t_f I₀ a b : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Ico 0 1) (hab : a < b)
    (hpos : ∀ z ∈ Ioo a b, logisticPrevalence I₀ (t_f - z) * (m - z) < 1) :
    (1 - logisticPrevalence I₀ (t_f - a)) * (a / m - 1) <
      (1 - logisticPrevalence I₀ (t_f - b)) * (b / m - 1) := by
  have hcc : I₀ ∈ Icc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  let g : ℝ → ℝ := fun w ↦ (1 - logisticPrevalence I₀ (t_f - w)) * (w / m - 1)
  let g' : ℝ → ℝ := fun w ↦ ((1 - logisticPrevalence I₀ (t_f - w)) / m) *
    (1 - logisticPrevalence I₀ (t_f - w) * (m - w))
  have hcont : Continuous g :=
    (continuous_const.sub ((continuous_logisticPrevalence hcc).comp
      (continuous_const.sub continuous_id))).mul ((continuous_id.div_const m).sub continuous_const)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hab hcont.continuousOn
    fun z _ ↦ hasDerivAt_one_sub_logistic_mul_sub hm hcc z
  have hgc_pos : 0 < g' c := mul_pos
    (div_pos (sub_pos.mpr (logisticPrevalence_lt_one hI₀ (t_f - c))) hm)
    (sub_pos.mpr (hpos c hc_mem))
  have hsub : 0 < g b - g a := by
    have := mul_pos hgc_pos (sub_pos.mpr hab)
    rwa [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at this
  exact sub_pos.mp hsub

private lemma one_sub_logistic_mul_sub_lt_of_neg_deriv {m t_f I₀ a b : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Ico 0 1) (hab : a < b)
    (hneg : ∀ z ∈ Ioo a b, 1 < logisticPrevalence I₀ (t_f - z) * (m - z)) :
    (1 - logisticPrevalence I₀ (t_f - b)) * (b / m - 1) <
      (1 - logisticPrevalence I₀ (t_f - a)) * (a / m - 1) := by
  have hcc : I₀ ∈ Icc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  let g : ℝ → ℝ := fun w ↦ (1 - logisticPrevalence I₀ (t_f - w)) * (w / m - 1)
  let g' : ℝ → ℝ := fun w ↦ ((1 - logisticPrevalence I₀ (t_f - w)) / m) *
    (1 - logisticPrevalence I₀ (t_f - w) * (m - w))
  have hcont : Continuous g :=
    (continuous_const.sub ((continuous_logisticPrevalence hcc).comp
      (continuous_const.sub continuous_id))).mul ((continuous_id.div_const m).sub continuous_const)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hab hcont.continuousOn
    fun z _ ↦ hasDerivAt_one_sub_logistic_mul_sub hm hcc z
  have hgc_neg : g' c < 0 := mul_neg_of_pos_of_neg
    (div_pos (sub_pos.mpr (logisticPrevalence_lt_one hI₀ (t_f - c))) hm)
    (sub_neg.mpr (hneg c hc_mem))
  have hsub : g b - g a < 0 := by
    have := mul_neg_of_neg_of_pos hgc_neg (sub_pos.mpr hab)
    rwa [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at this
  exact sub_neg.mp hsub

private lemma mul_sub_lt_one_of_lt_inv {C m x z : ℝ} (hC_pos : 0 < C) (hx_lt : x < m)
    (hC_le : C ≤ 1 / (m - x)) (hxz : x < z) : C * (m - z) < 1 := by
  rcases le_or_gt (m - z) 0 with hmz | hmz
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hC_pos.le hmz) zero_lt_one
  · have hmx_pos : 0 < m - x := sub_pos.mpr hx_lt
    calc C * (m - z) < C * (m - x) := mul_lt_mul_of_pos_left (by linarith) hC_pos
      _ ≤ (1 / (m - x)) * (m - x) := mul_le_mul_of_nonneg_right hC_le hmx_pos.le
      _ = 1 := one_div_mul_cancel hmx_pos.ne'

private lemma one_lt_mul_sub_of_inv_le {C m x z : ℝ} (hx_lt : x < m)
    (h_le : 1 / (m - x) ≤ C) (hzx : z < x) : 1 < C * (m - z) := by
  have hmx_pos : 0 < m - x := sub_pos.mpr hx_lt
  have hC_pos : 0 < C := lt_of_lt_of_le (one_div_pos.mpr hmx_pos) h_le
  calc (1 : ℝ) = (1 / (m - x)) * (m - x) := (one_div_mul_cancel hmx_pos.ne').symm
    _ ≤ C * (m - x) := mul_le_mul_of_nonneg_right h_le hmx_pos.le
    _ < C * (m - z) := mul_lt_mul_of_pos_left (by linarith) hC_pos

/-- Unique global minimizer on `ℝ` of `z ↦ exp (C * z) * (z / m - 1)` when `m > 0`, `C > 0`,
and `C = 1 / (m - x)`. -/
theorem first_special_global_min {m C x y : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hCx : C = 1 / (m - x)) (hyx : y ≠ x) :
    Real.exp (C * x) * (x / m - 1) < Real.exp (C * y) * (y / m - 1) := by
  have hmx_pos : 0 < m - x := one_div_pos.mp (hCx ▸ hC)
  have hC_mul : C * (m - x) = 1 := by rw [hCx, one_div_mul_cancel hmx_pos.ne']
  have hmC_pos : 0 < m * C := mul_pos hm hC
  have hx_val : x / m - 1 = -1 / (m * C) := by
    field_simp [hm.ne', hmC_pos.ne']; linarith
  have hy_val : y / m - 1 = (C * (y - x) - 1) / (m * C) := by
    field_simp [hm.ne', hmC_pos.ne']
    calc (y - m) * C = C * (y - x) - C * (m - x) := by ring
      _ = C * (y - x) - 1 := by rw [hC_mul]
  have hu_ne : -(C * (y - x)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hC.ne' (sub_ne_zero.mpr hyx))
  have hexp_gt : 0 < C * (y - x) - 1 + Real.exp (-(C * (y - x))) := by
    linarith [Real.add_one_lt_exp hu_ne]
  have hprod_pos : 0 < (Real.exp (C * x) * Real.exp (C * (y - x)) / (m * C)) *
      (C * (y - x) - 1 + Real.exp (-(C * (y - x)))) :=
    mul_pos (div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hmC_pos) hexp_gt
  have hident : (Real.exp (C * x) * Real.exp (C * (y - x)) / (m * C)) *
      (C * (y - x) - 1 + Real.exp (-(C * (y - x)))) =
      Real.exp (C * y) * (y / m - 1) - Real.exp (C * x) * (x / m - 1) := by
    have hexp_split : Real.exp (C * y) = Real.exp (C * x) * Real.exp (C * (y - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_inv : Real.exp (C * (y - x)) * Real.exp (-(C * (y - x))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_split, hx_val, hy_val]
    calc (Real.exp (C * x) * Real.exp (C * (y - x)) / (m * C)) *
          (C * (y - x) - 1 + Real.exp (-(C * (y - x))))
        = Real.exp (C * x) * Real.exp (C * (y - x)) * ((C * (y - x) - 1) / (m * C)) +
            Real.exp (C * x) * (Real.exp (C * (y - x)) * Real.exp (-(C * (y - x)))) / (m * C) := by
          ring
      _ = Real.exp (C * x) * Real.exp (C * (y - x)) * ((C * (y - x) - 1) / (m * C)) -
            Real.exp (C * x) * (-1 / (m * C)) := by rw [hexp_inv]; ring
  linarith

/-- Unique global minimizer on `ℝ` of `z ↦ (1 - logisticPrevalence I₀ (t_f - z)) * (z / m - 1)`
when `m > 0`, `I₀ ∈ (0, 1)`, and `logisticPrevalence I₀ (t_f - x) = 1 / (m - x)`. -/
theorem second_special_global_min {m t_f I₀ x y : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioo 0 1)
    (hx : logisticPrevalence I₀ (t_f - x) = 1 / (m - x)) (hyx : y ≠ x) :
    (1 - logisticPrevalence I₀ (t_f - x)) * (x / m - 1) <
      (1 - logisticPrevalence I₀ (t_f - y)) * (y / m - 1) := by
  have hco : I₀ ∈ Ico 0 1 := ⟨hI₀.1.le, hI₀.2⟩
  have hJx_pos : 0 < logisticPrevalence I₀ (t_f - x) :=
    logisticPrevalence_pos ⟨hI₀.1, hI₀.2.le⟩ (t_f - x)
  have hmx_pos : 0 < m - x := one_div_pos.mp (hx ▸ hJx_pos)
  have hx_lt_m : x < m := sub_pos.mp hmx_pos
  rcases lt_or_gt_of_ne hyx with hy_lt | hx_lt
  · refine one_sub_logistic_mul_sub_lt_of_neg_deriv hm hco hy_lt fun z hz ↦ ?_
    have hJ_gt : logisticPrevalence I₀ (t_f - x) < logisticPrevalence I₀ (t_f - z) :=
      logisticPrevalence_strictMono hI₀ (by linarith [hz.2])
    exact one_lt_mul_sub_of_inv_le hx_lt_m (hx ▸ hJ_gt.le) hz.2
  · refine one_sub_logistic_mul_sub_lt_of_pos_deriv hm hco hx_lt fun z hz ↦ ?_
    have hJz_pos : 0 < logisticPrevalence I₀ (t_f - z) :=
      logisticPrevalence_pos ⟨hI₀.1, hI₀.2.le⟩ (t_f - z)
    have hJ_lt : logisticPrevalence I₀ (t_f - z) < logisticPrevalence I₀ (t_f - x) :=
      logisticPrevalence_strictMono hI₀ (by linarith [hz.1])
    exact mul_sub_lt_one_of_lt_inv hJz_pos hx_lt_m (hx ▸ hJ_lt.le) hz.1

end SpecialFunctionMinima

/-! ### 3. Local Optimality and Global ESS Stability in the Restricted Game -/

section DelayESS

/-- Equivalence between local best-response criticality at `x` (`d/dz D(z, x)|_{z = x} = 0`) and
`logisticPrevalence I₀ (t_f - x) = 1 / (m - x)` for `m > 0`, `I₀ ∈ [0, 1)`, and `x ≠ m`. -/
theorem restrictedDisutility_local_best_response_critical_iff {m t_f I₀ x : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Ico 0 1) (hxm : x ≠ m) :
    deriv (fun z ↦ restrictedDisutility m t_f I₀ z x) x = 0 ↔
      logisticPrevalence I₀ (t_f - x) = 1 / (m - x) := by
  have hcc : I₀ ∈ Icc 0 1 := ⟨hI₀.1, hI₀.2.le⟩
  rw [deriv_restrictedDisutility_x hcc m t_f x x,
    restrictedDisutilityDerivX_diag_of_lt_one hm.ne' hI₀.2]
  have hpref : (1 - logisticPrevalence I₀ (t_f - x)) / (m * (1 - I₀)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (logisticPrevalence_lt_one hI₀ (t_f - x)).ne')
      (mul_ne_zero hm.ne' (sub_ne_zero.mpr hI₀.2.ne'))
  have hmx : m - x ≠ 0 := sub_ne_zero.mpr hxm.symm
  rw [mul_eq_zero, or_iff_right hpref, sub_eq_zero, eq_comm, mul_eq_one_iff_eq_inv₀ hmx,
    one_div]

/-- Equivalence between diagonal social-optimum criticality (`d/dx D(x, x) = 0`) and
`logisticPrevalence I₀ (t_f - x) = 1 / (m - x)` for `m > 0`, `I₀ ∈ [0, 1)`, and `x ≠ m`. -/
theorem restrictedDisutility_diagonal_critical_iff {m t_f I₀ x : ℝ} (hm : 0 < m)
    (hI₀ : I₀ ∈ Ico 0 1) (hxm : x ≠ m) :
    deriv (fun z ↦ restrictedDisutility m t_f I₀ z z) x = 0 ↔
      logisticPrevalence I₀ (t_f - x) = 1 / (m - x) := by
  rw [deriv_restrictedDisutility_diag_of_lt_one hm hI₀ t_f x,
    ← restrictedDisutilityDerivX_diag_of_lt_one hm.ne' hI₀.2,
    ← deriv_restrictedDisutility_x ⟨hI₀.1, hI₀.2.le⟩ m t_f x x]
  exact restrictedDisutility_local_best_response_critical_iff hm hI₀ hxm

private lemma restrictedDisutility_sub_of_lt_one {I₀ : ℝ} (hI₀ : I₀ < 1) (m t_f x₁ x₂ xbar : ℝ) :
    restrictedDisutility m t_f I₀ x₂ xbar - restrictedDisutility m t_f I₀ x₁ xbar =
      restrictedSurvival t_f I₀ x₂ xbar * (x₂ / m - 1) -
        restrictedSurvival t_f I₀ x₁ xbar * (x₁ / m - 1) := by
  rw [restrictedDisutility_of_lt_one hI₀, restrictedDisutility_of_lt_one hI₀]; ring

private lemma restrictedDisutility_sub_of_one (m t_f x₁ x₂ xbar : ℝ) :
    restrictedDisutility m t_f 1 x₂ xbar - restrictedDisutility m t_f 1 x₁ xbar =
      Real.exp (-t_f) * (Real.exp (1 * x₂) * (x₂ / m - 1) -
        Real.exp (1 * x₁) * (x₁ / m - 1)) := by
  rw [restrictedDisutility_of_one, restrictedDisutility_of_one]
  have h1 : Real.exp (x₂ - t_f) = Real.exp (-t_f) * Real.exp (1 * x₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (x₁ - t_f) = Real.exp (-t_f) * Real.exp (1 * x₁) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

private lemma interior_eq_implies_I₀_pos {m t_f I₀ x_star : ℝ} (hI₀ : I₀ ∈ Icc 0 1)
    (hx_ne : x_star ≠ m) (h_eq : logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star)) :
    I₀ ∈ Ioc 0 1 := by
  refine ⟨lt_of_le_of_ne hI₀.1 ?_, hI₀.2⟩
  intro h0
  rw [← h0, logisticPrevalence_zero_left] at h_eq
  exact one_div_ne_zero (sub_ne_zero.mpr hx_ne.symm) h_eq.symm

private lemma survival_exp_lt {A B C m x₁ x₂ : ℝ} (hA : 0 < A)
    (hmin : Real.exp (C * x₁) * (x₁ / m - 1) < Real.exp (C * x₂) * (x₂ / m - 1)) :
    A * Real.exp B * Real.exp (C * x₁) * (x₁ / m - 1) <
      A * Real.exp B * Real.exp (C * x₂) * (x₂ / m - 1) := by
  have hpref : 0 < A * Real.exp B := mul_pos hA (Real.exp_pos B)
  have hfact : A * Real.exp B * Real.exp (C * x₂) * (x₂ / m - 1) -
      A * Real.exp B * Real.exp (C * x₁) * (x₁ / m - 1) =
      (A * Real.exp B) * (Real.exp (C * x₂) * (x₂ / m - 1) -
        Real.exp (C * x₁) * (x₁ / m - 1)) := by ring
  linarith [mul_pos hpref (sub_pos.mpr hmin)]

private lemma survival_div_lt {D m J₁ J₂ x₁ x₂ : ℝ} (hD : 0 < D)
    (hmin : (1 - J₁) * (x₁ / m - 1) < (1 - J₂) * (x₂ / m - 1)) :
    ((1 - J₁) / D) * (x₁ / m - 1) < ((1 - J₂) / D) * (x₂ / m - 1) := by
  have hfact : ((1 - J₂) / D) * (x₂ / m - 1) - ((1 - J₁) / D) * (x₁ / m - 1) =
      (1 / D) * ((1 - J₂) * (x₂ / m - 1) - (1 - J₁) * (x₁ / m - 1)) := by ring
  linarith [mul_pos (one_div_pos.mpr hD) (sub_pos.mpr hmin)]

private lemma survival_diag_exp_eq (A C x : ℝ) :
    A = A * Real.exp (-C * x) * Real.exp (C * x) := by
  rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- Global strict Nash inequality `D(x_star, x_star) < D(y, x_star)` for any interior
equilibrium candidate `x_star ∈ (0, t_f)` satisfying `I(t_f - x_star) = 1 / (m - x_star)`. -/
theorem delay_interior_nash {m t_f I₀ x_star y : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Icc 0 1)
    (hx_ne : x_star ≠ m) (h_eq : logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))
    (hyx : y ≠ x_star) :
    restrictedDisutility m t_f I₀ x_star x_star < restrictedDisutility m t_f I₀ y x_star := by
  have hI₀_oc := interior_eq_implies_I₀_pos hI₀ hx_ne h_eq
  by_cases h1 : I₀ = 1
  · subst h1
    rw [logisticPrevalence_one_left] at h_eq
    have hdiff := restrictedDisutility_sub_of_one m t_f x_star y x_star
    have hmin := first_special_global_min hm zero_lt_one h_eq hyx
    linarith [mul_pos (Real.exp_pos (-t_f)) (sub_pos.mpr hmin)]
  · have hI₀_oo : I₀ ∈ Ioo 0 1 := ⟨hI₀_oc.1, lt_of_le_of_ne hI₀.2 h1⟩
    have hI₀_co : I₀ ∈ Ico 0 1 := ⟨hI₀.1, hI₀_oo.2⟩
    have hdiff := restrictedDisutility_sub_of_lt_one hI₀_oo.2 m t_f x_star y x_star
    rcases lt_or_gt_of_ne hyx with hy_lt | hx_lt
    · let C := logisticPrevalence I₀ (t_f - x_star)
      have hmin : Real.exp (C * x_star) * (x_star / m - 1) <
          Real.exp (C * y) * (y / m - 1) :=
        first_special_global_min hm (logisticPrevalence_pos hI₀_oc _) h_eq hyx
      have hp_y : restrictedSurvival t_f I₀ y x_star =
          ((1 - C) / (1 - I₀)) * Real.exp (-C * x_star) * Real.exp (C * y) := by
        rw [restrictedSurvival_apply, max_eq_right hy_lt.le,
          max_eq_right (sub_nonneg.mpr hy_lt.le)]
        dsimp only [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hp_x : restrictedSurvival t_f I₀ x_star x_star =
          ((1 - C) / (1 - I₀)) * Real.exp (-C * x_star) * Real.exp (C * x_star) := by
        rw [restrictedSurvival_diag]; exact survival_diag_exp_eq _ C x_star
      have hA_pos : 0 < (1 - C) / (1 - I₀) :=
        div_pos (sub_pos.mpr (logisticPrevalence_lt_one hI₀_co _)) (sub_pos.mpr hI₀_oo.2)
      rw [hp_y, hp_x] at hdiff
      linarith [survival_exp_lt (B := -C * x_star) hA_pos hmin]
    · have hp_y : restrictedSurvival t_f I₀ y x_star =
          (1 - logisticPrevalence I₀ (t_f - y)) / (1 - I₀) := by
        rw [restrictedSurvival_apply, max_eq_left hx_lt.le,
          max_eq_left (sub_nonpos.mpr hx_lt.le), mul_zero, Real.exp_zero, mul_one]
      have hmin := second_special_global_min hm hI₀_oo h_eq hyx
      rw [hp_y, restrictedSurvival_diag] at hdiff
      linarith [survival_div_lt (sub_pos.mpr hI₀_oo.2) hmin]

/-- Global strict invasion inequality `D(x_star, y) < D(y, y)` for any interior equilibrium
candidate `x_star ∈ (0, t_f)` satisfying `I(t_f - x_star) = 1 / (m - x_star)`. -/
theorem delay_interior_invasion {m t_f I₀ x_star y : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Icc 0 1)
    (hx_ne : x_star ≠ m) (h_eq : logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star))
    (hyx : y ≠ x_star) :
    restrictedDisutility m t_f I₀ x_star y < restrictedDisutility m t_f I₀ y y := by
  have hI₀_oc := interior_eq_implies_I₀_pos hI₀ hx_ne h_eq
  by_cases h1 : I₀ = 1
  · subst h1
    rw [logisticPrevalence_one_left] at h_eq
    have hdiff := restrictedDisutility_sub_of_one m t_f x_star y y
    have hmin := first_special_global_min hm zero_lt_one h_eq hyx
    linarith [mul_pos (Real.exp_pos (-t_f)) (sub_pos.mpr hmin)]
  · have hI₀_oo : I₀ ∈ Ioo 0 1 := ⟨hI₀_oc.1, lt_of_le_of_ne hI₀.2 h1⟩
    have hI₀_co : I₀ ∈ Ico 0 1 := ⟨hI₀.1, hI₀_oo.2⟩
    have hdiff := restrictedDisutility_sub_of_lt_one hI₀_oo.2 m t_f x_star y y
    rcases lt_or_gt_of_ne hyx with hy_lt | hx_lt
    · have hp_x : restrictedSurvival t_f I₀ x_star y =
          (1 - logisticPrevalence I₀ (t_f - x_star)) / (1 - I₀) := by
        rw [restrictedSurvival_apply, max_eq_left hy_lt.le,
          max_eq_left (sub_nonpos.mpr hy_lt.le), mul_zero, Real.exp_zero, mul_one]
      have hmin := second_special_global_min hm hI₀_oo h_eq hyx
      rw [restrictedSurvival_diag, hp_x] at hdiff
      linarith [survival_div_lt (sub_pos.mpr hI₀_oo.2) hmin]
    · let C := logisticPrevalence I₀ (t_f - y)
      have hC_pos : 0 < C := logisticPrevalence_pos hI₀_oc (t_f - y)
      have hx_lt_m : x_star < m :=
        sub_pos.mp (one_div_pos.mp (h_eq ▸ logisticPrevalence_pos hI₀_oc _))
      have hC_lt : C < 1 / (m - x_star) := by
        rw [← h_eq]; exact logisticPrevalence_strictMono hI₀_oo (by linarith)
      have hmono := exp_mul_sub_lt_of_pos_deriv hm hx_lt fun z hz ↦
        mul_sub_lt_one_of_lt_inv hC_pos hx_lt_m hC_lt.le hz.1
      have hp_y : restrictedSurvival t_f I₀ y y =
          ((1 - C) / (1 - I₀)) * Real.exp (-C * y) * Real.exp (C * y) := by
        rw [restrictedSurvival_diag]; exact survival_diag_exp_eq _ C y
      have hp_x : restrictedSurvival t_f I₀ x_star y =
          ((1 - C) / (1 - I₀)) * Real.exp (-C * y) * Real.exp (C * x_star) := by
        rw [restrictedSurvival_apply, max_eq_right hx_lt.le,
          max_eq_right (sub_nonneg.mpr hx_lt.le)]
        dsimp only [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hA_pos : 0 < (1 - C) / (1 - I₀) :=
        div_pos (sub_pos.mpr (logisticPrevalence_lt_one hI₀_co _)) (sub_pos.mpr hI₀_oo.2)
      rw [hp_y, hp_x] at hdiff
      linarith [survival_exp_lt (B := -C * y) hA_pos hmono]

/-- Global ESS theorem for any interior delay equilibrium `x_star ∈ (0, t_f)` satisfying
`logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star)`. -/
theorem delay_interior_ess {m t_f I₀ x_star : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Icc 0 1)
    (hx_star : x_star ∈ Ioo 0 t_f) (hx_ne : x_star ≠ m)
    (h_eq : logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star)) :
    IsDSISDGESS m t_f I₀ x_star := by
  have hx_cc : x_star ∈ Icc 0 t_f := Ioo_subset_Icc_self hx_star
  rw [isDSISDGESS_iff, isDSISDGStrictNash_iff, isDSISDGInvasionStable_iff]
  exact ⟨⟨hx_cc, fun _ _ hyx ↦ delay_interior_nash hm hI₀ hx_ne h_eq hyx⟩,
    ⟨hx_cc, fun _ _ hyx ↦ delay_interior_invasion hm hI₀ hx_ne h_eq hyx⟩⟩

/-- Variant of `delay_interior_ess` for `I₀ ∈ (0, 1]`, where `x_star ≠ m` follows automatically
from `logisticPrevalence I₀ (t_f - x_star) > 0`. -/
theorem delay_interior_ess_of_Ioc {m t_f I₀ x_star : ℝ} (hm : 0 < m) (hI₀ : I₀ ∈ Ioc 0 1)
    (hx_star : x_star ∈ Ioo 0 t_f)
    (h_eq : logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star)) :
    IsDSISDGESS m t_f I₀ x_star := by
  have hpos : 0 < 1 / (m - x_star) := h_eq ▸ logisticPrevalence_pos hI₀ (t_f - x_star)
  have hx_ne : x_star ≠ m := (sub_pos.mp (one_div_pos.mp hpos)).ne
  exact delay_interior_ess hm ⟨hI₀.1.le, hI₀.2⟩ hx_star hx_ne h_eq

/-- Algebraic equivalence `I(t_f) * m ≤ 1 ↔ I₀ * (1 + (m - 1) * exp t_f) ≤ 1` for
`I₀ ∈ [0, 1]`. -/
theorem logisticPrevalence_mul_le_one_iff {m t_f I₀ : ℝ} (hI₀ : I₀ ∈ Icc 0 1) :
    logisticPrevalence I₀ t_f * m ≤ 1 ↔ I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1 := by
  have hden_pos : 0 < I₀ + (1 - I₀) * Real.exp (-t_f) := logistic_den_pos hI₀ t_f
  have hexp_pos : 0 < Real.exp t_f := Real.exp_pos t_f
  have hexp_inv : Real.exp (-t_f) * Real.exp t_f = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [logisticPrevalence_apply, div_mul_eq_mul_div, div_le_one hden_pos]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right h hexp_pos.le
    have hmul' : I₀ * m * Real.exp t_f ≤ I₀ * Real.exp t_f + (1 - I₀) := by
      calc I₀ * m * Real.exp t_f ≤ (I₀ + (1 - I₀) * Real.exp (-t_f)) * Real.exp t_f := hmul
        _ = I₀ * Real.exp t_f + (1 - I₀) * (Real.exp (-t_f) * Real.exp t_f) := by ring
        _ = I₀ * Real.exp t_f + (1 - I₀) := by rw [hexp_inv, mul_one]
    linarith
  · intro h
    have hmul' : I₀ * m * Real.exp t_f ≤ I₀ * Real.exp t_f + (1 - I₀) := by linarith
    have hmul : (I₀ * m) * Real.exp t_f ≤ (I₀ + (1 - I₀) * Real.exp (-t_f)) * Real.exp t_f := by
      calc (I₀ * m) * Real.exp t_f ≤ I₀ * Real.exp t_f + (1 - I₀) := hmul'
        _ = I₀ * Real.exp t_f + (1 - I₀) * (Real.exp (-t_f) * Real.exp t_f) := by
          rw [hexp_inv, mul_one]
        _ = (I₀ + (1 - I₀) * Real.exp (-t_f)) * Real.exp t_f := by ring
    exact le_of_mul_le_mul_right hmul hexp_pos

/-- Boundary-regime global ESS helper for zero distancing `x_star = 0` when
`I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1`. -/
theorem delay_zero_ess {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1)
    (h_low : I₀ * (1 + (m - 1) * Real.exp t_f) ≤ 1) :
    IsDSISDGESS m t_f I₀ 0 := by
  have h0_cc : (0 : ℝ) ∈ Icc 0 t_f := ⟨le_rfl, htf.le⟩
  have hIm_le : logisticPrevalence I₀ t_f * m ≤ 1 :=
    (logisticPrevalence_mul_le_one_iff hI₀).mpr h_low
  rw [isDSISDGESS_iff, isDSISDGStrictNash_iff, isDSISDGInvasionStable_iff]
  rcases hI₀.1.eq_or_lt with h0 | hI₀_pos
  · subst h0
    have hval : ∀ y xbar : ℝ, restrictedDisutility m t_f 0 y xbar = y / m := fun y xbar ↦ by
      rw [restrictedDisutility_of_lt_one zero_lt_one, restrictedSurvival_apply]
      simp only [logisticPrevalence_zero_left, sub_zero, div_one, neg_zero, zero_mul,
        Real.exp_zero, mul_one]
      ring
    refine ⟨⟨h0_cc, fun y hy hy0 ↦ ?_⟩, ⟨h0_cc, fun y hy hy0 ↦ ?_⟩⟩
    · rw [hval, hval, zero_div]
      exact div_pos (lt_of_le_of_ne hy.1 hy0.symm) hm
    · rw [hval, hval, zero_div]
      exact div_pos (lt_of_le_of_ne hy.1 hy0.symm) hm
  · by_cases h1 : I₀ = 1
    · subst h1
      rw [logisticPrevalence_one_left, one_mul] at hIm_le
      have hstrict : ∀ y xbar : ℝ, 0 < y →
          restrictedDisutility m t_f 1 0 xbar < restrictedDisutility m t_f 1 y xbar := by
        intro y xbar hy_pos
        have hdiff := restrictedDisutility_sub_of_one m t_f 0 y xbar
        have hexp_lt : Real.exp y * (1 - y / m) < 1 := by
          rcases le_or_gt (1 - y / m) 0 with hle | hgt
          · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos y).le hle)
              zero_lt_one
          · have hym : y ≤ y / m := (le_div_iff₀ hm).mpr (by nlinarith)
            have hexp_neg : 1 - y < Real.exp (-y) := by
              linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hy_pos.ne')]
            calc Real.exp y * (1 - y / m) ≤ Real.exp y * (1 - y) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos y).le
              _ < Real.exp y * Real.exp (-y) := mul_lt_mul_of_pos_left hexp_neg (Real.exp_pos y)
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hpos_rhs : 0 < Real.exp (-t_f) * (Real.exp (1 * y) * (y / m - 1) -
            Real.exp (1 * 0) * ((0 : ℝ) / m - 1)) := by
          refine mul_pos (Real.exp_pos (-t_f)) ?_
          simp only [one_mul, mul_zero, Real.exp_zero, zero_div, zero_sub, mul_neg_one,
            sub_neg_eq_add]
          linarith
        linarith
      refine ⟨⟨h0_cc, fun y hy hy0 ↦ hstrict y 0 (lt_of_le_of_ne hy.1 hy0.symm)⟩,
        ⟨h0_cc, fun y hy hy0 ↦ hstrict y y (lt_of_le_of_ne hy.1 hy0.symm)⟩⟩
    · have hI₀_oo : I₀ ∈ Ioo 0 1 := ⟨hI₀_pos, lt_of_le_of_ne hI₀.2 h1⟩
      have hI₀_co : I₀ ∈ Ico 0 1 := ⟨hI₀.1, hI₀_oo.2⟩
      have hI_le : logisticPrevalence I₀ t_f ≤ 1 / (m - 0) := by
        rw [sub_zero, le_div_iff₀ hm]; exact hIm_le
      refine ⟨⟨h0_cc, fun y hy hy0 ↦ ?_⟩, ⟨h0_cc, fun y hy hy0 ↦ ?_⟩⟩
      · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 hy0.symm
        have hdiff := restrictedDisutility_sub_of_lt_one hI₀_oo.2 m t_f 0 y 0
        have hp_y : restrictedSurvival t_f I₀ y 0 =
            (1 - logisticPrevalence I₀ (t_f - y)) / (1 - I₀) := by
          rw [restrictedSurvival_apply, max_eq_left hy.1,
            max_eq_left (sub_nonpos.mpr hy.1), mul_zero, Real.exp_zero, mul_one]
        have hp_0 : restrictedSurvival t_f I₀ 0 0 =
            (1 - logisticPrevalence I₀ (t_f - 0)) / (1 - I₀) := by
          rw [restrictedSurvival_diag, sub_zero]
        have hmono := one_sub_logistic_mul_sub_lt_of_pos_deriv hm hI₀_co hy_pos fun z hz ↦ by
          have hJz_pos : 0 < logisticPrevalence I₀ (t_f - z) :=
            logisticPrevalence_pos ⟨hI₀_pos, hI₀.2⟩ (t_f - z)
          have hJ_lt : logisticPrevalence I₀ (t_f - z) < logisticPrevalence I₀ t_f :=
            logisticPrevalence_strictMono hI₀_oo (by linarith [hz.1])
          exact mul_sub_lt_one_of_lt_inv hJz_pos (by linarith) (hJ_lt.le.trans hI_le) hz.1
        rw [hp_y, hp_0] at hdiff
        linarith [survival_div_lt (sub_pos.mpr hI₀_oo.2) hmono]
      · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 hy0.symm
        have hdiff := restrictedDisutility_sub_of_lt_one hI₀_oo.2 m t_f 0 y y
        let C := logisticPrevalence I₀ (t_f - y)
        have hC_pos : 0 < C := logisticPrevalence_pos ⟨hI₀_pos, hI₀.2⟩ (t_f - y)
        have hC_lt : C < 1 / (m - 0) :=
          lt_of_lt_of_le (logisticPrevalence_strictMono hI₀_oo (by linarith)) hI_le
        have hmono := exp_mul_sub_lt_of_pos_deriv hm hy_pos fun z hz ↦
          mul_sub_lt_one_of_lt_inv hC_pos (by linarith) hC_lt.le hz.1
        have hp_y : restrictedSurvival t_f I₀ y y =
            ((1 - C) / (1 - I₀)) * Real.exp (-C * y) * Real.exp (C * y) := by
          rw [restrictedSurvival_diag]; exact survival_diag_exp_eq _ C y
        have hp_0 : restrictedSurvival t_f I₀ 0 y =
            ((1 - C) / (1 - I₀)) * Real.exp (-C * y) * Real.exp (C * 0) := by
          rw [restrictedSurvival_apply, max_eq_right hy.1,
            max_eq_right (sub_nonneg.mpr hy.1), sub_zero]
          dsimp only [C]; rw [mul_zero, Real.exp_zero, mul_one]
        have hA_pos : 0 < (1 - C) / (1 - I₀) :=
          div_pos (sub_pos.mpr (logisticPrevalence_lt_one hI₀_co _)) (sub_pos.mpr hI₀_oo.2)
        rw [hp_y, hp_0] at hdiff
        linarith [survival_exp_lt (B := -C * y) hA_pos hmono]

/-- Boundary-regime global ESS helper for full-duration distancing `x_star = t_f` when
`1 ≤ I₀ * (m - t_f)`. -/
theorem delay_full_ess {m t_f I₀ : ℝ} (hm : 0 < m) (htf : 0 < t_f) (hI₀ : I₀ ∈ Icc 0 1)
    (h_high : 1 ≤ I₀ * (m - t_f)) :
    IsDSISDGESS m t_f I₀ t_f := by
  have htf_cc : t_f ∈ Icc 0 t_f := ⟨htf.le, le_rfl⟩
  have hI₀_pos : 0 < I₀ := by
    rcases hI₀.1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul] at h_high; linarith
    · exact hpos
  have hmtf_pos : 0 < m - t_f := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hI₀_pos.le hle]
  have htf_lt_m : t_f < m := sub_pos.mp hmtf_pos
  have h_inv_le : 1 / (m - t_f) ≤ I₀ := (div_le_iff₀ hmtf_pos).mpr (by linarith)
  rw [isDSISDGESS_iff, isDSISDGStrictNash_iff, isDSISDGInvasionStable_iff]
  by_cases h1 : I₀ = 1
  · subst h1
    have hstrict : ∀ y xbar : ℝ, y < t_f →
        restrictedDisutility m t_f 1 t_f xbar < restrictedDisutility m t_f 1 y xbar := by
      intro y xbar hy_lt
      have hdiff := restrictedDisutility_sub_of_one m t_f t_f y xbar
      have hmono := exp_mul_sub_lt_of_neg_deriv hm hy_lt fun z hz ↦
        one_lt_mul_sub_of_inv_le htf_lt_m h_inv_le hz.2
      linarith [mul_pos (Real.exp_pos (-t_f)) (sub_pos.mpr hmono)]
    refine ⟨⟨htf_cc, fun y hy hytf ↦ hstrict y t_f (lt_of_le_of_ne hy.2 hytf)⟩,
      ⟨htf_cc, fun y hy hytf ↦ hstrict y y (lt_of_le_of_ne hy.2 hytf)⟩⟩
  · have hI₀_oo : I₀ ∈ Ioo 0 1 := ⟨hI₀_pos, lt_of_le_of_ne hI₀.2 h1⟩
    have hI₀_co : I₀ ∈ Ico 0 1 := ⟨hI₀.1, hI₀_oo.2⟩
    refine ⟨⟨htf_cc, fun y hy hytf ↦ ?_⟩, ⟨htf_cc, fun y hy hytf ↦ ?_⟩⟩
    · have hy_lt : y < t_f := lt_of_le_of_ne hy.2 hytf
      have hdiff := restrictedDisutility_sub_of_lt_one hI₀_oo.2 m t_f t_f y t_f
      have hmono := exp_mul_sub_lt_of_neg_deriv hm hy_lt fun z hz ↦
        one_lt_mul_sub_of_inv_le htf_lt_m h_inv_le hz.2
      have hp_y : restrictedSurvival t_f I₀ y t_f =
          ((1 - I₀) / (1 - I₀)) * Real.exp (-I₀ * t_f) * Real.exp (I₀ * y) := by
        rw [restrictedSurvival_apply, max_eq_right hy.2, max_eq_right (sub_nonneg.mpr hy.2),
          sub_self, logisticPrevalence_zero, mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hp_tf : restrictedSurvival t_f I₀ t_f t_f =
          ((1 - I₀) / (1 - I₀)) * Real.exp (-I₀ * t_f) * Real.exp (I₀ * t_f) := by
        rw [restrictedSurvival_diag, sub_self, logisticPrevalence_zero]
        exact survival_diag_exp_eq _ I₀ t_f
      have hA_pos : 0 < (1 - I₀) / (1 - I₀) :=
        div_pos (sub_pos.mpr hI₀_oo.2) (sub_pos.mpr hI₀_oo.2)
      rw [hp_y, hp_tf] at hdiff
      linarith [survival_exp_lt (B := -I₀ * t_f) hA_pos hmono]
    · have hy_lt : y < t_f := lt_of_le_of_ne hy.2 hytf
      have hdiff := restrictedDisutility_sub_of_lt_one hI₀_oo.2 m t_f t_f y y
      have hp_tf : restrictedSurvival t_f I₀ t_f y =
          (1 - logisticPrevalence I₀ (t_f - t_f)) / (1 - I₀) := by
        rw [restrictedSurvival_apply, max_eq_left hy.2,
          max_eq_left (sub_nonpos.mpr hy.2), mul_zero, Real.exp_zero, mul_one]
      have hmono := one_sub_logistic_mul_sub_lt_of_neg_deriv hm hI₀_co hy_lt fun z hz ↦ by
        have hJ_gt : I₀ < logisticPrevalence I₀ (t_f - z) := by
          simpa only [logisticPrevalence_zero] using
            logisticPrevalence_strictMono hI₀_oo (sub_pos.mpr hz.2)
        exact one_lt_mul_sub_of_inv_le htf_lt_m (h_inv_le.trans hJ_gt.le) hz.2
      rw [restrictedSurvival_diag, hp_tf] at hdiff
      linarith [survival_div_lt (sub_pos.mpr hI₀_oo.2) hmono]

/-- **Appendix B (Eq. (53b), `main.tex:1551`) Discrepancy Witness**: at `t_f = 2`, `I₀ = 1 / 2`,
`x = 1 / 2`, `xbar = 1` (with `0 < x < xbar < t_f`), the true `xbar`-derivative of
`restrictedSurvival` has a squared `(1 - I(t_f - xbar)) ^ 2` factor and is strictly smaller than
the linear expression printed in `arXiv:2603.12107v3`. -/
theorem appendixB_eqB4b_erratum_witness :
    let t_f : ℝ := 2
    let I₀ : ℝ := 1 / 2
    let x : ℝ := 1 / 2
    let xbar : ℝ := 1
    I₀ ∈ Ioo 0 1 ∧ x ∈ Ioo 0 t_f ∧ xbar ∈ Ioo 0 t_f ∧ x < xbar ∧
      deriv (fun zbar ↦ restrictedSurvival t_f I₀ x zbar) xbar <
        (logisticPrevalence I₀ (t_f - xbar) * (1 - logisticPrevalence I₀ (t_f - xbar)) *
          (xbar - x) / (1 - I₀)) *
          Real.exp (-logisticPrevalence I₀ (t_f - xbar) * (xbar - x)) := by
  dsimp only
  have hI₀_oo : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hI₀_co : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hI₀_oc : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hI₀_oo, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [deriv_restrictedSurvival_xbar hI₀_co, restrictedSurvivalDerivXbar_of_lt (by norm_num)]
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  rw [h21]
  set J : ℝ := logisticPrevalence (1 / 2) 1
  have hJ_pos : 0 < J := logisticPrevalence_pos hI₀_oc 1
  have hJ_lt : J < 1 := logisticPrevalence_lt_one hI₀_co 1
  have hsq : (1 - J) ^ 2 < 1 - J := by nlinarith [sub_pos.mpr hJ_lt]
  have hfac : 0 < J * ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2)) *
      Real.exp (-J * (1 - 1 / 2)) := by positivity
  calc (J * (1 - J) ^ 2 * (1 - 1 / 2) / (1 - 1 / 2)) * Real.exp (-J * (1 - 1 / 2))
      = (1 - J) ^ 2 * (J * ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2)) * Real.exp (-J * (1 - 1 / 2))) := by
        ring
    _ < (1 - J) * (J * ((1 - (1 / 2 : ℝ)) / (1 - 1 / 2)) * Real.exp (-J * (1 - 1 / 2))) :=
        mul_lt_mul_of_pos_right hsq hfac
    _ = (J * (1 - J) * (1 - 1 / 2) / (1 - 1 / 2)) * Real.exp (-J * (1 - 1 / 2)) := by ring

/-- **Appendix C (Eq. (57), `main.tex:1622`) Discrepancy Witness**: at `m = 1`, `t_f = 2`,
`I₀ = 1 / 2`, `x = 1`, both the horizontal best-response derivative `d/dz D(z, x)|_{z=x}` and
diagonal derivative `d/dx D(x, x)` are strictly positive, whereas the negated sign in Eq. (57)
yields a strictly negative value. -/
theorem appendixC_deriv_sign_erratum_witness :
    let m : ℝ := 1
    let t_f : ℝ := 2
    let I₀ : ℝ := 1 / 2
    let x : ℝ := 1
    0 < m ∧ I₀ ∈ Ioo 0 1 ∧ x ∈ Ioo 0 t_f ∧
      0 < deriv (fun z ↦ restrictedDisutility m t_f I₀ z x) x ∧
      0 < deriv (fun z ↦ restrictedDisutility m t_f I₀ z z) x ∧
      ((1 - logisticPrevalence I₀ (t_f - x)) / (m * (1 - I₀))) *
        (logisticPrevalence I₀ (t_f - x) * (m - x) - 1) < 0 := by
  dsimp only
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  have hI₀_cc : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hI₀_co : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  set J : ℝ := logisticPrevalence (1 / 2) 1
  have hJ_lt : J < 1 := logisticPrevalence_lt_one hI₀_co 1
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [deriv_restrictedDisutility_x hI₀_cc,
      restrictedDisutilityDerivX_diag_of_lt_one one_ne_zero (by norm_num), h21]
    change 0 < ((1 - J) / (1 * (1 - 1 / 2))) * (1 - J * (1 - 1))
    norm_num; linarith
  · rw [deriv_restrictedDisutility_diag_of_lt_one one_pos hI₀_co, h21]
    change 0 < ((1 - J) / (1 * (1 - 1 / 2))) * (1 - J * (1 - 1))
    norm_num; linarith
  · rw [h21]
    change ((1 - J) / (1 * (1 - 1 / 2))) * (J * (1 - 1) - 1) < 0
    norm_num; linarith

/-- **Appendix C (Proof of Theorem 12, Eq. (59b) for `x* < y`, `main.tex:1686`) Discrepancy
Witness**: at `m = 3`, `t_f = 2`, `I₀ = 1 / (1 + exp 1)`, `x_star = 1`, `y = 2`, `x_star` satisfies
`I(t_f - x_star) = 1 / (m - x_star)`, yet for `C = I(t_f - y)` we have `C ≠ 1 / (m - x_star)` and
`z = 0 ∈ [0, t_f]` attains a strictly smaller value of `w ↦ exp(C * w) * (w / m - 1)` than
`x_star`. -/
theorem appendixC_firstmin_invasion_erratum_witness :
    let m : ℝ := 3
    let t_f : ℝ := 2
    let I₀ : ℝ := 1 / (1 + Real.exp 1)
    let x_star : ℝ := 1
    let y : ℝ := 2
    let C : ℝ := logisticPrevalence I₀ (t_f - y)
    0 < m ∧ 0 < t_f ∧ I₀ ∈ Ioo 0 1 ∧ x_star ∈ Ioo 0 t_f ∧ y ∈ Icc 0 t_f ∧ x_star < y ∧
      logisticPrevalence I₀ (t_f - x_star) = 1 / (m - x_star) ∧ C ≠ 1 / (m - x_star) ∧
      Real.exp (C * 0) * ((0 : ℝ) / m - 1) < Real.exp (C * x_star) * (x_star / m - 1) := by
  dsimp only
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hI₀_pos : (0 : ℝ) < 1 / (1 + Real.exp 1) := by positivity
  have hI₀_lt : (1 : ℝ) / (1 + Real.exp 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hI_eq : logisticPrevalence (1 / (1 + Real.exp 1)) (2 - 1) = 1 / (3 - 1) := by
    rw [show (2 - 1 : ℝ) = 1 by norm_num, show (3 - 1 : ℝ) = 2 by norm_num,
      logisticPrevalence_apply]
    have hden_ne : (1 : ℝ) + Real.exp 1 ≠ 0 := by linarith
    have hexp_inv : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden_eq : 1 / (1 + Real.exp 1) + (1 - 1 / (1 + Real.exp 1)) * Real.exp (-1) =
        2 / (1 + Real.exp 1) := by
      field_simp [hden_ne]; linarith
    rw [hden_eq]; field_simp [hden_ne]
  have hC_eq : logisticPrevalence (1 / (1 + Real.exp 1)) (2 - 2) = 1 / (1 + Real.exp 1) := by
    rw [sub_self, logisticPrevalence_zero]
  have hC_lt_third : logisticPrevalence (1 / (1 + Real.exp 1)) (2 - 2) < 1 / 3 := by
    rw [hC_eq]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  refine ⟨by norm_num, by norm_num, ⟨hI₀_pos, hI₀_lt⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, hI_eq, ?_, ?_⟩
  · exact ne_of_lt (lt_trans hC_lt_third (by norm_num))
  · refine exp_mul_sub_lt_of_pos_deriv (by norm_num : (0 : ℝ) < 3) zero_lt_one fun w hw ↦ ?_
    have hC_nn : 0 ≤ logisticPrevalence (1 / (1 + Real.exp 1)) (2 - 2) := by rw [hC_eq]; positivity
    nlinarith [hw.1, hw.2]

end DelayESS

end Papers.arxiv_2603_12107
