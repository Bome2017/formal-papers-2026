/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.Preliminaries
public import Papers.arxiv_2607_05610.Stationary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Survival Analysis Step 1: Upper-Threshold Oscillatory Escape

Hyperbolic barrier frequency `M`, explicit step-1 survival threshold `\delta_0`, pointwise lower
and differential inequalities for the comparison barrier `v(r, t)`, and proof that `s(t)`
repeatedly exceeds `\varepsilon + \delta_0` at arbitrarily large times.

## Main declarations

* `Papers.arxiv_2607_05610.barrierFreqM`, `Papers.arxiv_2607_05610.barrierFreqM_sq_sub_lam`:
  step-1 hyperbolic barrier frequency `M` and spectral gap `M^2 - \lambda > 0`.
* `Papers.arxiv_2607_05610.deltaZero`, `Papers.arxiv_2607_05610.deltaZero_pos`,
  `Papers.arxiv_2607_05610.continuousOn_deltaZero`: explicit step-1 radius margin `\delta_0 > 0`
  and its continuity in `\kappa \in (0, +\infty)`.
* `Papers.arxiv_2607_05610.survivalBarrierV_lower_bound`,
  `Papers.arxiv_2607_05610.survivalBarrierV_pde_strict_neg`: pointwise lower bound and strict
  subsolution inequality `\kappa \partial_t v - \partial_r^2 v + \lambda v < 0`.
* `Papers.arxiv_2607_05610.proposition_4_1`: oscillatory escape showing
  `\forall t > 0, \exists t_1 > t, s(t_1) > \varepsilon + \delta_0`.

## Source correspondence

* **Section 4 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\eqref{vbuewi58221wsd4trg7uij}`,
  `\eqref{vcew3495863tfhfaefojgews}`, Proposition 4.1,
  `\eqref{delta0esplicita}`, `\eqref{98765ujhygfhueoirshyor}`,
  `\eqref{758gfkjhgewaqy5t38ufgggggg8765}`, and `\eqref{veqn<0}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Step-1 barrier frequency `M` and explicit margin `\delta_0` -/

/-- Step-1 hyperbolic barrier frequency `M`. -/
def barrierFreqM (P : AngiogenesisParams) (κ : ℝ) : ℝ :=
  Real.sqrt ((P.lam * P.uUnder +
      2 * κ * P.μ * (P.uOver - P.uUnder) * (P.uTilde - P.equilDensity)) /
    (P.uUnder - P.equilDensity))

/-- Explicit formula for `barrierFreqM`. -/
theorem barrierFreqM_def (P : AngiogenesisParams) (κ : ℝ) :
    barrierFreqM P κ =
      Real.sqrt ((P.lam * P.uUnder +
          2 * κ * P.μ * (P.uOver - P.uUnder) * (P.uTilde - P.equilDensity)) /
        (P.uUnder - P.equilDensity)) := rfl

private theorem barrierFreqM_radicand_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) :
    0 < (P.lam * P.uUnder +
        2 * κ * P.μ * (P.uOver - P.uUnder) * (P.uTilde - P.equilDensity)) /
      (P.uUnder - P.equilDensity) := by
  have := mul_pos P.lam_pos P.uUnder_pos; have := hsurv.uOver_sub_uUnder_pos
  have := hsurv.uTilde_sub_equilDensity_pos; have := hsurv.uUnder_sub_equilDensity_pos
  have := P.μ_pos; positivity

/-- Positivity `M > 0` under `P.HasSurvivalRegime` and `\kappa > 0`. -/
theorem barrierFreqM_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) : 0 < barrierFreqM P κ :=
  Real.sqrt_pos.mpr (barrierFreqM_radicand_pos hsurv hκ)

/-- Spectral-gap identity for `M^2 - \lambda`. -/
theorem barrierFreqM_sq_sub_lam {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) :
    barrierFreqM P κ ^ 2 - P.lam =
      (2 * κ * P.μ * (P.uOver - P.uUnder) * (P.uTilde - P.equilDensity) + P.Γ * P.uB) /
        (P.uUnder - P.equilDensity) := by
  rw [barrierFreqM_def, Real.sq_sqrt (barrierFreqM_radicand_pos hsurv hκ).le]
  have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
    rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
  field_simp [hsurv.uUnder_sub_equilDensity_pos.ne']; linarith

/-- Strict spectral gap `M^2 - \lambda > 0`. -/
theorem barrierFreqM_sq_sub_lam_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) : 0 < barrierFreqM P κ ^ 2 - P.lam := by
  rw [barrierFreqM_sq_sub_lam hsurv hκ]
  have := hsurv.uOver_sub_uUnder_pos; have := hsurv.uTilde_sub_equilDensity_pos
  have := hsurv.uUnder_sub_equilDensity_pos; have := P.μ_pos; have := P.Γ_pos; have := P.uB_pos
  positivity

private theorem survival_lin_pos {P : AngiogenesisParams} (h : P.HasSurvivalRegime) :
    0 < P.uOver + P.uUnder - P.equilDensity ∧
    0 < 2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity ∧
    0 < 3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity ∧
    0 < 3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity ∧
    0 < P.uOver + P.uUnder - 2 * P.equilDensity := by
  have := h.uOver_sub_equilDensity_pos; have := h.uUnder_sub_equilDensity_pos
  have := P.equilDensity_pos
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit step-1 radius margin `\delta_0(P, C, \kappa)`. -/
def deltaZero (P : AngiogenesisParams) (C κ : ℝ) : ℝ :=
  let R₀ := stationaryRadius P
  let M := barrierFreqM P κ
  let num := κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)
  let t1 := (R₀ - P.ε) / 2
  let t2 := 1 / M
  let t3 := (1 / (2 * M)) * Real.sqrt ((P.uUnder - P.uTilde) * (1 - Real.exp (-1)) /
    (C * (P.uOver + P.uUnder - P.equilDensity)))
  let d4 := C * (κ * P.μ * (P.uOver - P.uTilde) *
      (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
    κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder) +
    κ * C * P.μ * (P.uOver - P.uTilde) *
      (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
    2 * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity))
  let t4 := (1 / (2 * M)) * Real.sqrt (num / d4)
  let d5 := κ * C * P.μ * (P.uTilde - P.equilDensity) *
      ((3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) +
        C * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) +
        C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity)) +
    2 * C * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity)
  let t5 := (1 / (2 * M)) * Real.sqrt (num / d5)
  min (min (min t1 t2) (min t3 t4)) t5

/-- Explicit formula for `deltaZero`. -/
theorem deltaZero_def (P : AngiogenesisParams) (C κ : ℝ) :
    deltaZero P C κ =
      let R₀ := stationaryRadius P
      let M := barrierFreqM P κ
      let num := κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)
      let t1 := (R₀ - P.ε) / 2
      let t2 := 1 / M
      let t3 := (1 / (2 * M)) * Real.sqrt ((P.uUnder - P.uTilde) * (1 - Real.exp (-1)) /
        (C * (P.uOver + P.uUnder - P.equilDensity)))
      let d4 := C * (κ * P.μ * (P.uOver - P.uTilde) *
          (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
        κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder) +
        κ * C * P.μ * (P.uOver - P.uTilde) *
          (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
        2 * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity))
      let t4 := (1 / (2 * M)) * Real.sqrt (num / d4)
      let d5 := κ * C * P.μ * (P.uTilde - P.equilDensity) *
          ((3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) +
            C * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) +
            C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity)) +
        2 * C * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity)
      let t5 := (1 / (2 * M)) * Real.sqrt (num / d5)
      min (min (min t1 t2) (min t3 t4)) t5 := rfl

/-- Strict positivity `\delta_0 > 0` under `P.HasSurvivalRegime`, `C > 0`, and `\kappa > 0`. -/
theorem deltaZero_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) : 0 < deltaZero P C κ := by
  rw [deltaZero_def]; dsimp only
  have := barrierFreqM_pos hsurv hκ; have := barrierFreqM_sq_sub_lam_pos hsurv hκ
  have := eps_lt_stationaryRadius hsurv; have := P.μ_pos
  have := hsurv.uTilde_sub_equilDensity_pos; have := hsurv.uUnder_sub_uTilde_pos
  have := hsurv.uOver_sub_uUnder_pos; have := hsurv.uOver_sub_uTilde_pos
  obtain ⟨_, _, _, _, _⟩ := survival_lin_pos hsurv
  have : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min ?_ ?_)) ?_ <;>
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))

private theorem continuousOn_inv_two_mul_sqrt_div {P : AngiogenesisParams}
    (hsurv : P.HasSurvivalRegime) {num den : ℝ → ℝ} (hnum : ContinuousOn num (Ioi 0))
    (hden : ContinuousOn den (Ioi 0)) (hden_ne : ∀ κ ∈ Ioi (0 : ℝ), den κ ≠ 0) :
    ContinuousOn (fun κ ↦ (1 / (2 * barrierFreqM P κ)) * Real.sqrt (num κ / den κ)) (Ioi 0) := by
  have hM : ContinuousOn (fun κ ↦ barrierFreqM P κ) (Ioi 0) := by
    simp only [barrierFreqM_def]; fun_prop
  exact (continuousOn_const.div (continuousOn_const.mul hM)
    fun κ hκ ↦ mul_ne_zero two_ne_zero (barrierFreqM_pos hsurv hκ).ne').mul
    (hnum.div hden hden_ne).sqrt

/-- Continuity of `\kappa \mapsto \delta_0(P, C, \kappa)` on `(0, +\infty)`. -/
theorem continuousOn_deltaZero {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C : ℝ} (hC : 0 < C) : ContinuousOn (fun κ ↦ deltaZero P C κ) (Ioi 0) := by
  have hM_cont : ContinuousOn (fun κ ↦ barrierFreqM P κ) (Ioi 0) := by
    simp only [barrierFreqM_def]; fun_prop
  have := P.μ_pos; have := hsurv.uTilde_sub_equilDensity_pos
  have := hsurv.uOver_sub_uUnder_pos; have := hsurv.uOver_sub_uTilde_pos
  obtain ⟨_, _, _, _, _⟩ := survival_lin_pos hsurv; simp only [deltaZero_def]
  refine (((continuousOn_const.inf ?_).inf (ContinuousOn.inf ?_ ?_)).inf ?_)
  · exact continuousOn_const.div hM_cont fun κ hκ ↦ (barrierFreqM_pos hsurv hκ).ne'
  · exact continuousOn_inv_two_mul_sqrt_div hsurv continuousOn_const continuousOn_const
      fun _ _ ↦ by positivity
  · refine continuousOn_inv_two_mul_sqrt_div hsurv (by fun_prop) (by fun_prop) fun κ hκ ↦ ?_
    have hκ_pos : 0 < κ := hκ; have hg := barrierFreqM_sq_sub_lam_pos hsurv hκ; positivity
  · refine continuousOn_inv_two_mul_sqrt_div hsurv (by fun_prop) (by fun_prop) fun κ hκ ↦ ?_
    have hκ_pos : 0 < κ := hκ; have hg := barrierFreqM_sq_sub_lam_pos hsurv hκ; positivity

/-! ### Hyperbolic Taylor inequalities -/

private theorem sinh_ge_of_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : η - C * η ^ 3 ≤ Real.sinh η := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).1).1]]

private theorem sinh_le_of_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : Real.sinh η ≤ η + C * η ^ 3 := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).1).2]]

private theorem cosh_ge_of_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : 1 - C * η ^ 2 ≤ Real.cosh η := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).2.1).1]]

private theorem cosh_le_of_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : Real.cosh η ≤ 1 + C * η ^ 2 := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).2.1).2]]

private theorem inv_sinh_ge_of_taylor {C η : ℝ} (hC : IsHyperbolicTaylorConst C) (hp : 0 < η)
    (h1 : η ≤ 1) : η⁻¹ - C * η ≤ (Real.sinh η)⁻¹ := by
  linarith [(abs_le.mp (hC.2 η ⟨hp, h1⟩).2.2.1).1]

private theorem inv_sinh_le_of_taylor {C η : ℝ} (hC : IsHyperbolicTaylorConst C) (hp : 0 < η)
    (h1 : η ≤ 1) : (Real.sinh η)⁻¹ ≤ η⁻¹ + C * η := by
  linarith [(abs_le.mp (hC.2 η ⟨hp, h1⟩).2.2.1).2]

private theorem coth_ge_of_taylor {C η : ℝ} (hC : IsHyperbolicTaylorConst C) (hp : 0 < η)
    (h1 : η ≤ 1) : η⁻¹ - C * η ≤ Real.cosh η / Real.sinh η := by
  linarith [(abs_le.mp (hC.2 η ⟨hp, h1⟩).2.2.2).1]

private theorem coth_le_of_taylor {C η : ℝ} (hC : IsHyperbolicTaylorConst C) (hp : 0 < η)
    (h1 : η ≤ 1) : Real.cosh η / Real.sinh η ≤ η⁻¹ + C * η := by
  linarith [(abs_le.mp (hC.2 η ⟨hp, h1⟩).2.2.2).2]

/-! ### Barrier lower bound and strict subsolution PDE inequality -/

private theorem mul_sq_le_of_le_inv_two_mul_sqrt {M δ A D : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hD : 0 < D) (hle : δ ≤ (1 / (2 * M)) * Real.sqrt (A / D)) :
    D * (M ^ 2 * δ ^ 2) ≤ A / 4 := by
  have hsq := mul_self_le_mul_self hδ hle
  rw [← sq, show ((1 / (2 * M)) * Real.sqrt (A / D)) * ((1 / (2 * M)) * Real.sqrt (A / D)) =
      (1 / (4 * M ^ 2)) * (Real.sqrt (A / D) * Real.sqrt (A / D)) by ring,
    Real.mul_self_sqrt (div_nonneg hA hD.le)] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hD.le (sq_nonneg M))
  have hc : D * M ^ 2 * ((1 / (4 * M ^ 2)) * (A / D)) = A / 4 := by field_simp [hM.ne', hD.ne']
  linarith [show D * M ^ 2 * δ ^ 2 = D * (M ^ 2 * δ ^ 2) by ring]

private theorem mul_barrierFreqM_le_one {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ δ : ℝ} (hκ : 0 < κ) (hδ : δ ≤ deltaZero P C κ) : barrierFreqM P κ * δ ≤ 1 := by
  have hM := barrierFreqM_pos hsurv hκ
  have hle : δ ≤ 1 / barrierFreqM P κ := hδ.trans <| by
    rw [deltaZero_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmul := mul_le_mul_of_nonneg_left hle hM.le; rwa [mul_one_div_cancel hM.ne'] at hmul

private theorem deltaZero_t3_sq_le {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ δ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ deltaZero P C κ) :
    C * (P.uOver + P.uUnder - P.equilDensity) * (barrierFreqM P κ ^ 2 * δ ^ 2) ≤
      (P.uUnder - P.uTilde) * (1 - Real.exp (-1)) / 4 := by
  have hle : δ ≤ (1 / (2 * barrierFreqM P κ)) *
      Real.sqrt ((P.uUnder - P.uTilde) * (1 - Real.exp (-1)) /
        (C * (P.uOver + P.uUnder - P.equilDensity))) := hδ.trans <| by
    rw [deltaZero_def]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hexp : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  exact mul_sq_le_of_le_inv_two_mul_sqrt (barrierFreqM_pos hsurv hκ) hδ₀
    (mul_nonneg hsurv.uUnder_sub_uTilde_pos.le hexp) (mul_pos hC (survival_lin_pos hsurv).1) hle

private theorem taylor_quad_le_one {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ δ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ deltaZero P C κ) :
    C * (barrierFreqM P κ ^ 2 * δ ^ 2) ≤ 1 := by
  have hsq := deltaZero_t3_sq_le hsurv hC hκ hδ₀ hδ
  have hc1 := (survival_lin_pos hsurv).1
  have hm := mul_le_mul_of_nonneg_left
    (show 1 - Real.exp (-1) ≤ 1 by linarith [Real.exp_pos (-1)]) hsurv.uUnder_sub_uTilde_pos.le
  refine le_of_mul_le_mul_right (a := P.uOver + P.uUnder - P.equilDensity) ?_ hc1
  linarith [P.uOver_pos, hsurv.1, show C * (P.uOver + P.uUnder - P.equilDensity) *
      (barrierFreqM P κ ^ 2 * δ ^ 2) =
    C * (barrierFreqM P κ ^ 2 * δ ^ 2) * (P.uOver + P.uUnder - P.equilDensity) by ring]

/-- Pointwise lower bound on `survivalBarrierV` when
`\varepsilon < s(t) \le \varepsilon + \delta_0`. -/
theorem survivalBarrierV_lower_bound {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ : ℝ} (hC : IsHyperbolicTaylorConst C) (hκ : 0 < κ) {s : ℝ → ℝ} {r t : ℝ}
    (hst_lo : P.ε < s t) (hst_hi : s t ≤ P.ε + deltaZero P C κ) (hr : r ∈ Icc P.ε (s t)) :
    P.uUnder - 2 * C * barrierFreqM P κ ^ 2 *
        (P.uOver + P.uUnder - P.equilDensity) * (s t - P.ε) ^ 2 +
      C ^ 2 * barrierFreqM P κ ^ 4 *
        (P.uOver + P.uUnder - 2 * P.equilDensity) * (s t - P.ε) ^ 4 ≤
      survivalBarrierV P (barrierFreqM P κ) s r t := by
  obtain ⟨M, hM_eq⟩ : ∃ M, M = barrierFreqM P κ := ⟨_, rfl⟩
  have hM : 0 < M := hM_eq ▸ barrierFreqM_pos hsurv hκ
  obtain ⟨δ, hδ_eq⟩ : ∃ δ, δ = s t - P.ε := ⟨_, rfl⟩
  obtain ⟨x, hx_eq⟩ : ∃ x, x = r - P.ε := ⟨_, rfl⟩
  obtain ⟨y, hy_eq⟩ : ∃ y, y = s t - r := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_eq ▸ sub_pos.mpr hst_lo
  have hx_nn : 0 ≤ x := hx_eq ▸ sub_nonneg.mpr hr.1
  have hy_nn : 0 ≤ y := hy_eq ▸ sub_nonneg.mpr hr.2
  have hxy : x + y = δ := by rw [hx_eq, hy_eq, hδ_eq]; ring
  have hδ_le_δ₀ : δ ≤ deltaZero P C κ := by rw [hδ_eq]; linarith
  have hMδ_pos : 0 < M * δ := mul_pos hM hδ_pos
  have hMδ_le1 : M * δ ≤ 1 := hM_eq ▸ mul_barrierFreqM_le_one hsurv hκ hδ_le_δ₀
  have hsh_sub (z : ℝ) (hz0 : 0 ≤ z) (hzδ : z ≤ δ) :
      M * z - C * M ^ 3 * δ ^ 3 ≤ Real.sinh (M * z) := by
    have h1 := sinh_ge_of_taylor hC (mul_nonneg hM.le hz0)
      ((mul_le_mul_of_nonneg_left hzδ hM.le).trans hMδ_le1)
    have h2 : (M * z) ^ 3 ≤ M ^ 3 * δ ^ 3 :=
      mul_pow M z 3 ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzδ 3) (pow_nonneg hM.le 3)
    linarith [mul_le_mul_of_nonneg_left h2 hC.1.le]
  have ha := hsurv.uOver_sub_equilDensity_pos; have hb := hsurv.uUnder_sub_equilDensity_pos
  obtain ⟨N_low, hN_low_eq⟩ : ∃ N_low, N_low = (P.uOver - P.equilDensity) *
      (M * x - C * M ^ 3 * δ ^ 3) + (P.uUnder - P.equilDensity) * (M * y - C * M ^ 3 * δ ^ 3) :=
    ⟨_, rfl⟩
  obtain ⟨Nt, hNt⟩ : ∃ Nt, Nt = (P.uOver - P.equilDensity) * Real.sinh (M * x) +
      (P.uUnder - P.equilDensity) * Real.sinh (M * y) := ⟨_, rfl⟩
  have hN_le : N_low ≤ Nt := hN_low_eq ▸ hNt ▸
    add_le_add (mul_le_mul_of_nonneg_left (hsh_sub x hx_nn (by linarith)) ha.le)
      (mul_le_mul_of_nonneg_left (hsh_sub y hy_nn (by linarith)) hb.le)
  have hlin_ge : (P.uUnder - P.equilDensity) * δ ≤
      (P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y := by
    linarith [mul_le_mul_of_nonneg_right
        (show P.uUnder - P.equilDensity ≤ P.uOver - P.equilDensity by linarith [hsurv.2.2]) hx_nn,
      show (P.uUnder - P.equilDensity) * δ =
        (P.uUnder - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y by rw [← hxy]; ring]
  have hN_nonneg : 0 ≤ N_low := by
    have hsq : C * (P.uOver + P.uUnder - P.equilDensity) * (M ^ 2 * δ ^ 2) ≤
        (P.uUnder - P.uTilde) * (1 - Real.exp (-1)) / 4 :=
      hM_eq ▸ deltaZero_t3_sq_le hsurv hC.1 hκ hδ_pos.le hδ_le_δ₀
    have hm_exp := mul_le_mul_of_nonneg_left
      (show 1 - Real.exp (-1) ≤ 1 by linarith [Real.exp_pos (-1)]) hsurv.uUnder_sub_uTilde_pos.le
    have hcoeff_le : C * M ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 2 ≤
        P.uUnder - P.equilDensity := by
      have hm1 := mul_le_mul_of_nonneg_right (show P.uOver + P.uUnder - 2 * P.equilDensity ≤
          P.uOver + P.uUnder - P.equilDensity by linarith [P.equilDensity_pos])
        (mul_nonneg (mul_nonneg hC.1.le (sq_nonneg M)) (sq_nonneg δ))
      linarith [hsurv.1, show (P.uOver + P.uUnder - 2 * P.equilDensity) * (C * M ^ 2 * δ ^ 2) =
          C * M ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 2 by ring,
        show (P.uOver + P.uUnder - P.equilDensity) * (C * M ^ 2 * δ ^ 2) =
          C * (P.uOver + P.uUnder - P.equilDensity) * (M ^ 2 * δ ^ 2) by ring]
    rw [hN_low_eq]
    linarith [mul_le_mul_of_nonneg_left hlin_ge hM.le,
      mul_le_mul_of_nonneg_right hcoeff_le hMδ_pos.le,
      show M * ((P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y) -
          (C * M ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 2) * (M * δ) =
        (P.uOver - P.equilDensity) * (M * x - C * M ^ 3 * δ ^ 3) +
          (P.uUnder - P.equilDensity) * (M * y - C * M ^ 3 * δ ^ 3) by ring,
      show M * ((P.uUnder - P.equilDensity) * δ) = (P.uUnder - P.equilDensity) * (M * δ) by ring]
  have hsh_pos : 0 < Real.sinh (M * δ) := Real.sinh_pos_iff.mpr hMδ_pos
  have hprod_le : N_low * ((M * δ)⁻¹ - C * (M * δ)) ≤ Nt * (Real.sinh (M * δ))⁻¹ :=
    (mul_le_mul_of_nonneg_left (inv_sinh_ge_of_taylor hC hMδ_pos hMδ_le1) hN_nonneg).trans
      (mul_le_mul_of_nonneg_right hN_le (inv_nonneg.mpr hsh_pos.le))
  have hexp_N : N_low * ((M * δ)⁻¹ - C * (M * δ)) =
      ((P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y) / δ -
      C * M ^ 2 * ((P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y) * δ -
      C * M ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 2 +
      C ^ 2 * M ^ 4 * (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 4 := by
    rw [hN_low_eq]; field_simp [hM.ne', hδ_pos.ne']; ring
  have hterm2 : (P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y ≤
      (P.uOver + P.uUnder - P.equilDensity) * δ := by
    linarith [mul_le_mul_of_nonneg_left (show x ≤ δ by linarith) ha.le,
      mul_le_mul_of_nonneg_left (show y ≤ δ by linarith) hb.le,
      mul_nonneg P.equilDensity_pos.le hδ_pos.le]
  rw [survivalBarrierV_def, div_eq_mul_inv, ← hM_eq, ← hx_eq, ← hy_eq, ← hδ_eq, ← hNt]
  have hm2 := mul_le_mul_of_nonneg_left hterm2
    (mul_nonneg (mul_nonneg hC.1.le (sq_nonneg M)) hδ_pos.le)
  have hm3 := mul_le_mul_of_nonneg_right (show P.uOver + P.uUnder - 2 * P.equilDensity ≤
      P.uOver + P.uUnder - P.equilDensity by linarith [P.equilDensity_pos])
    (mul_nonneg (mul_nonneg hC.1.le (sq_nonneg M)) (sq_nonneg δ))
  linarith [(le_div_iff₀ hδ_pos).mpr hlin_ge,
    show C * M ^ 2 * δ * ((P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y) =
      C * M ^ 2 * ((P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y) * δ by ring,
    show C * M ^ 2 * δ * ((P.uOver + P.uUnder - P.equilDensity) * δ) =
      C * M ^ 2 * (P.uOver + P.uUnder - P.equilDensity) * δ ^ 2 by ring,
    show (P.uOver + P.uUnder - 2 * P.equilDensity) * (C * M ^ 2 * δ ^ 2) =
      C * M ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 2 by ring,
    show (P.uOver + P.uUnder - P.equilDensity) * (C * M ^ 2 * δ ^ 2) =
      C * M ^ 2 * (P.uOver + P.uUnder - P.equilDensity) * δ ^ 2 by ring]

private theorem barrierFreqM_const_term {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) :
    -(barrierFreqM P κ ^ 2 - P.lam) * P.uUnder + barrierFreqM P κ ^ 2 * P.equilDensity =
      -2 * (κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)) := by
  rw [barrierFreqM_def, Real.sq_sqrt (barrierFreqM_radicand_pos hsurv hκ).le]
  field_simp [hsurv.uUnder_sub_equilDensity_pos.ne']; ring

private theorem quad_taylor_sum_le {a b x y δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 < δ) (hxy : x + y = δ) :
    b * y ^ 2 + (a * x + b * y) * δ + (a * x ^ 3 + b * y ^ 3) / δ ≤ (2 * a + 3 * b) * δ ^ 2 := by
  have hx_le : x ≤ δ := by linarith
  have hy_le : y ≤ δ := by linarith
  have h2 : (a * x + b * y) * δ ≤ (a + b) * δ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)) hδ.le
    linarith [show (a * δ + b * δ) * δ = (a + b) * δ ^ 2 by ring]
  have h3 : (a * x ^ 3 + b * y ^ 3) / δ ≤ (a + b) * δ ^ 2 := by
    rw [div_le_iff₀ hδ]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx_le 3) ha,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy_le 3) hb,
      show (a + b) * δ ^ 2 * δ = a * δ ^ 3 + b * δ ^ 3 by ring]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy_le 2) hb]

private theorem mul_inv_sinh_le_of_le_mul {C M δ K q : ℝ} (hC : IsHyperbolicTaylorConst C)
    (hM : 0 < M) (hδ : 0 < δ) (hMδ : M * δ ≤ 1) (hK : 0 ≤ K) (hq : q ≤ K * δ) :
    M * q * (Real.sinh (M * δ))⁻¹ ≤ K * (1 + C * (M ^ 2 * δ ^ 2)) := by
  have hsh : 0 < Real.sinh (M * δ) := Real.sinh_pos_iff.mpr (mul_pos hM hδ)
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hq hM.le)
    (inv_sinh_le_of_taylor hC (mul_pos hM hδ) hMδ) (inv_nonneg.mpr hsh.le)
    (mul_nonneg hM.le (mul_nonneg hK hδ.le))
  linarith [show M * (K * δ) * ((M * δ)⁻¹ + C * (M * δ)) = K * (1 + C * (M ^ 2 * δ ^ 2)) by
    field_simp [hM.ne', hδ.ne']]

private theorem bracket_pos_branch_le {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C M x y δ : ℝ} (hC : IsHyperbolicTaylorConst C) (hM : 0 < M) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = δ) (hMδ : M * δ ≤ 1) (hCMδ2 : C * (M ^ 2 * δ ^ 2) ≤ 1) :
    (P.uUnder - P.equilDensity) * Real.cosh (M * y) -
        ((P.uOver - P.equilDensity) * Real.sinh (M * x) +
          (P.uUnder - P.equilDensity) * Real.sinh (M * y)) *
          (Real.cosh (M * δ) / Real.sinh (M * δ)) ≤
      C * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) * (M ^ 2 * δ ^ 2) := by
  have hδ : 0 < δ := by linarith
  have hMδ_pos : 0 < M * δ := mul_pos hM hδ
  have hMx : M * x ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  have hMy : M * y ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  have ha := hsurv.uOver_sub_equilDensity_pos; have hb := hsurv.uUnder_sub_equilDensity_pos
  obtain ⟨S_low, hS_low_eq⟩ : ∃ S_low, S_low = (P.uOver - P.equilDensity) *
      (M * x - C * (M * x) ^ 3) + (P.uUnder - P.equilDensity) * (M * y - C * (M * y) ^ 3) :=
    ⟨_, rfl⟩
  have hterm_nn (z : ℝ) (hz : 0 ≤ z) (hzδ : z ≤ δ) : 0 ≤ M * z - C * (M * z) ^ 3 := by
    have hCz : C * (M ^ 2 * z ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzδ 2)
        (sq_nonneg M)) hC.1.le).trans hCMδ2
    rw [show M * z - C * (M * z) ^ 3 = (M * z) * (1 - C * (M ^ 2 * z ^ 2)) by ring]
    exact mul_nonneg (mul_nonneg hM.le hz) (by linarith)
  have hS_low_nn : 0 ≤ S_low := hS_low_eq ▸ add_nonneg
    (mul_nonneg ha.le (hterm_nn x hx.le (by linarith)))
    (mul_nonneg hb.le (hterm_nn y hy.le (by linarith)))
  have hS_le : S_low ≤ (P.uOver - P.equilDensity) * Real.sinh (M * x) +
      (P.uUnder - P.equilDensity) * Real.sinh (M * y) := hS_low_eq ▸ add_le_add
    (mul_le_mul_of_nonneg_left (sinh_ge_of_taylor hC (mul_nonneg hM.le hx.le) hMx) ha.le)
    (mul_le_mul_of_nonneg_left (sinh_ge_of_taylor hC (mul_nonneg hM.le hy.le) hMy) hb.le)
  have hprod_S := (mul_le_mul_of_nonneg_left (coth_ge_of_taylor hC hMδ_pos hMδ) hS_low_nn).trans
    (mul_le_mul_of_nonneg_right hS_le
      (div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.mpr hMδ_pos).le))
  have hcy := mul_le_mul_of_nonneg_left (cosh_le_of_taylor hC (mul_nonneg hM.le hy.le) hMy) hb.le
  have hB_alg : (P.uUnder - P.equilDensity) * (1 + C * (M * y) ^ 2) -
      S_low * ((M * δ)⁻¹ - C * (M * δ)) = -(P.uOver - P.uUnder) * x / δ +
      C * M ^ 2 * ((P.uUnder - P.equilDensity) * y ^ 2 +
        ((P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y) * δ +
        ((P.uOver - P.equilDensity) * x ^ 3 + (P.uUnder - P.equilDensity) * y ^ 3) / δ) -
      C ^ 2 * M ^ 4 *
        ((P.uOver - P.equilDensity) * x ^ 3 + (P.uUnder - P.equilDensity) * y ^ 3) * δ := by
    rw [hS_low_eq]; field_simp [hM.ne', hδ.ne']; rw [← hxy]; ring
  have hlin_np : -(P.uOver - P.uUnder) * x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsurv.uOver_sub_uUnder_pos.le) hx.le) hδ.le
  have hrem_nn : 0 ≤ C ^ 2 * M ^ 4 *
      ((P.uOver - P.equilDensity) * x ^ 3 + (P.uUnder - P.equilDensity) * y ^ 3) * δ := by
    positivity
  have hq_mul := mul_le_mul_of_nonneg_left (quad_taylor_sum_le ha.le hb.le hx.le hy.le hδ hxy)
    (mul_nonneg hC.1.le (sq_nonneg M))
  linarith [show C * M ^ 2 * ((2 * (P.uOver - P.equilDensity) +
      3 * (P.uUnder - P.equilDensity)) * δ ^ 2) =
    C * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) * (M ^ 2 * δ ^ 2) by ring]

private theorem bracket_neg_branch_le {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C M x y δ : ℝ} (hC : IsHyperbolicTaylorConst C) (hM : 0 < M) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = δ) (hMδ : M * δ ≤ 1) :
    -(P.uUnder - P.equilDensity) * Real.cosh (M * y) +
        ((P.uOver - P.equilDensity) * Real.sinh (M * x) +
          (P.uUnder - P.equilDensity) * Real.sinh (M * y)) *
          (Real.cosh (M * δ) / Real.sinh (M * δ)) ≤
      (P.uOver - P.uUnder) +
        C * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) * (M ^ 2 * δ ^ 2) +
        C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * (M ^ 2 * δ ^ 2) ^ 2 := by
  have hδ : 0 < δ := by linarith
  have hMδ_pos : 0 < M * δ := mul_pos hM hδ
  have hMx : M * x ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  have hMy : M * y ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  have ha := hsurv.uOver_sub_equilDensity_pos; have hb := hsurv.uUnder_sub_equilDensity_pos
  obtain ⟨S_high, hS_high_eq⟩ : ∃ S_high, S_high = (P.uOver - P.equilDensity) *
      (M * x + C * (M * x) ^ 3) + (P.uUnder - P.equilDensity) * (M * y + C * (M * y) ^ 3) :=
    ⟨_, rfl⟩
  have hS_true_nn : 0 ≤ (P.uOver - P.equilDensity) * Real.sinh (M * x) +
      (P.uUnder - P.equilDensity) * Real.sinh (M * y) :=
    add_nonneg (mul_nonneg ha.le (Real.sinh_pos_iff.mpr (mul_pos hM hx)).le)
      (mul_nonneg hb.le (Real.sinh_pos_iff.mpr (mul_pos hM hy)).le)
  have hS_le : (P.uOver - P.equilDensity) * Real.sinh (M * x) +
      (P.uUnder - P.equilDensity) * Real.sinh (M * y) ≤ S_high := hS_high_eq ▸ add_le_add
    (mul_le_mul_of_nonneg_left (sinh_le_of_taylor hC (mul_nonneg hM.le hx.le) hMx) ha.le)
    (mul_le_mul_of_nonneg_left (sinh_le_of_taylor hC (mul_nonneg hM.le hy.le) hMy) hb.le)
  have hprod_S := (mul_le_mul_of_nonneg_right hS_le
      (div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.mpr hMδ_pos).le)).trans
    (mul_le_mul_of_nonneg_left (coth_le_of_taylor hC hMδ_pos hMδ) (hS_true_nn.trans hS_le))
  have hch_y : -(P.uUnder - P.equilDensity) * Real.cosh (M * y) ≤
      -(P.uUnder - P.equilDensity) * (1 - C * (M * y) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left (cosh_ge_of_taylor hC (mul_nonneg hM.le hy.le) hMy) hb.le]
  have hB_alg : -(P.uUnder - P.equilDensity) * (1 - C * (M * y) ^ 2) +
      S_high * ((M * δ)⁻¹ + C * (M * δ)) = (P.uOver - P.uUnder) * x / δ +
      C * M ^ 2 * ((P.uUnder - P.equilDensity) * y ^ 2 +
        ((P.uOver - P.equilDensity) * x + (P.uUnder - P.equilDensity) * y) * δ +
        ((P.uOver - P.equilDensity) * x ^ 3 + (P.uUnder - P.equilDensity) * y ^ 3) / δ) +
      C ^ 2 * M ^ 4 *
        ((P.uOver - P.equilDensity) * x ^ 3 + (P.uUnder - P.equilDensity) * y ^ 3) * δ := by
    rw [hS_high_eq]; field_simp [hM.ne', hδ.ne']; rw [← hxy]; ring
  have hlin_le : (P.uOver - P.uUnder) * x / δ ≤ P.uOver - P.uUnder :=
    (div_le_iff₀ hδ).mpr (mul_le_mul_of_nonneg_left (by linarith) hsurv.uOver_sub_uUnder_pos.le)
  have hq_mul := mul_le_mul_of_nonneg_left (quad_taylor_sum_le ha.le hb.le hx.le hy.le hδ hxy)
    (mul_nonneg hC.1.le (sq_nonneg M))
  have hcub : ((P.uOver - P.equilDensity) * x ^ 3 + (P.uUnder - P.equilDensity) * y ^ 3) * δ ≤
      (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 4 := by
    have hx_le : x ≤ δ := by linarith
    have hy_le : y ≤ δ := by linarith
    have hx3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx_le 3) ha.le
    have hy3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hy_le 3) hb.le
    linarith [mul_le_mul_of_nonneg_right (add_le_add hx3 hy3) hδ.le,
      show ((P.uOver - P.equilDensity) * δ ^ 3 + (P.uUnder - P.equilDensity) * δ ^ 3) * δ =
        (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 4 by ring]
  have hcub_mul := mul_le_mul_of_nonneg_left hcub (mul_nonneg (sq_nonneg C) (pow_nonneg hM.le 4))
  linarith [
    show C * M ^ 2 * ((2 * (P.uOver - P.equilDensity) +
        3 * (P.uUnder - P.equilDensity)) * δ ^ 2) =
      C * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) * (M ^ 2 * δ ^ 2) by ring,
    show C ^ 2 * M ^ 4 * ((P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 4) =
      C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * (M ^ 2 * δ ^ 2) ^ 2 by ring,
    show C ^ 2 * M ^ 4 * ((P.uOver - P.equilDensity) * x ^ 3 +
        (P.uUnder - P.equilDensity) * y ^ 3) * δ =
      C ^ 2 * M ^ 4 * (((P.uOver - P.equilDensity) * x ^ 3 +
        (P.uUnder - P.equilDensity) * y ^ 3) * δ) by ring]

/-- Strict parabolic subsolution inequality `\kappa \partial_t v - \partial_r^2 v + \lambda v < 0`
for `survivalBarrierV` on `(\varepsilon, s(t))` whenever `t > 0` and
`s(t) \le \varepsilon + \delta_0`. -/
theorem survivalBarrierV_pde_strict_neg {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hC : IsHyperbolicTaylorConst C) {t r : ℝ} (ht : 0 < t)
    (hst_hi : s t ≤ P.ε + deltaZero P C κ) (hr : r ∈ Ioo P.ε (s t)) :
    κ * deriv (fun τ ↦ survivalBarrierV P (barrierFreqM P κ) s r τ) t -
      deriv (deriv (fun ρ ↦ survivalBarrierV P (barrierFreqM P κ) s ρ t)) r +
      P.lam * survivalBarrierV P (barrierFreqM P κ) s r t < 0 := by
  have hκ := hsol.κ_pos; have hC_pos := hC.1; have hμ := P.μ_pos
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := survival_lin_pos hsurv
  obtain ⟨M, hM_eq⟩ : ∃ M, M = barrierFreqM P κ := ⟨_, rfl⟩; rw [← hM_eq]
  have hM : 0 < M := hM_eq ▸ barrierFreqM_pos hsurv hκ
  have hgap : 0 < M ^ 2 - P.lam := hM_eq ▸ barrierFreqM_sq_sub_lam_pos hsurv hκ
  obtain ⟨δ, hδ_eq⟩ : ∃ δ, δ = s t - P.ε := ⟨_, rfl⟩; have hst_lo : P.ε < s t := hr.1.trans hr.2
  have hδ_pos : 0 < δ := hδ_eq ▸ sub_pos.mpr hst_lo
  have hδ_le_δ₀ : δ ≤ deltaZero P C κ := by rw [hδ_eq]; linarith
  have hMδ_le1 : M * δ ≤ 1 := hM_eq ▸ mul_barrierFreqM_le_one hsurv hκ hδ_le_δ₀
  have hsh_pos : 0 < Real.sinh (M * δ) := Real.sinh_pos_iff.mpr (mul_pos hM hδ_pos)
  obtain ⟨θ, hθ_eq⟩ : ∃ θ, θ = M ^ 2 * δ ^ 2 := ⟨_, rfl⟩
  have hθ_pos : 0 < θ := hθ_eq ▸ mul_pos (sq_pos_of_pos hM) (sq_pos_of_pos hδ_pos)
  have hθ_le1 : θ ≤ 1 := by
    rw [show θ = (M * δ) ^ 2 by rw [hθ_eq]; ring]
    simpa [sq] using mul_le_mul hMδ_le1 hMδ_le1 (mul_pos hM hδ_pos).le zero_le_one
  have hlow := survivalBarrierV_lower_bound hsurv hC hκ hst_lo hst_hi (Ioo_subset_Icc_self hr)
  rw [← hM_eq, ← hδ_eq] at hlow
  have hrem4_nn : 0 ≤ C ^ 2 * M ^ 4 * (P.uOver + P.uUnder - 2 * P.equilDensity) * δ ^ 4 := by
    positivity
  have hmul_v := mul_le_mul_of_nonneg_left
    (show P.uUnder - 2 * C * M ^ 2 * (P.uOver + P.uUnder - P.equilDensity) * δ ^ 2 ≤
      survivalBarrierV P M s r t by linarith) hgap.le
  obtain ⟨num, hnum_eq⟩ : ∃ num,
      num = κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder) := ⟨_, rfl⟩
  have hnp : 0 < num := hnum_eq ▸ mul_pos (mul_pos (mul_pos hκ hμ)
    hsurv.uTilde_sub_equilDensity_pos) hsurv.uOver_sub_uUnder_pos
  have hpde_base : κ * deriv (fun τ ↦ survivalBarrierV P M s r τ) t -
      deriv (deriv (fun ρ ↦ survivalBarrierV P M s ρ t)) r + P.lam * survivalBarrierV P M s r t ≤
      κ * deriv (fun τ ↦ survivalBarrierV P M s r τ) t - 2 * num +
        2 * C * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity) * θ := by
    have hconst := barrierFreqM_const_term hsurv hκ; rw [← hM_eq, ← hnum_eq] at hconst
    linarith [survivalBarrierV_ode P M s r t,
      show (M ^ 2 - P.lam) * (P.uUnder - 2 * C * M ^ 2 *
          (P.uOver + P.uUnder - P.equilDensity) * δ ^ 2) =
        (M ^ 2 - P.lam) * P.uUnder - 2 * C * (M ^ 2 - P.lam) *
          (P.uOver + P.uUnder - P.equilDensity) * θ by rw [hθ_eq]; ring]
  have hdr := radius_deriv_bounds hsurv hinit hsol t ht; rw [← hδ_eq] at hdr
  have hd_t := (hasDerivAt_t_survivalBarrierV P M (hsol.differentiableAt_s ht)
    (by rw [← hδ_eq]; exact hsh_pos.ne') r).deriv; rw [← hδ_eq] at hd_t
  have hxy : (r - P.ε) + (s t - r) = δ := by rw [hδ_eq]; ring
  rcases le_or_gt 0 (deriv s t) with hds_nn | hds_neg
  · have hB := bracket_pos_branch_le hsurv hC hM (sub_pos.mpr hr.1) (sub_pos.mpr hr.2) hxy hMδ_le1
      (hM_eq ▸ taylor_quad_le_one hsurv hC_pos hκ hδ_pos.le hδ_le_δ₀); rw [← hθ_eq] at hB
    have hpref_nn : 0 ≤ M * deriv s t * (Real.sinh (M * δ))⁻¹ :=
      mul_nonneg (mul_nonneg hM.le hds_nn) (inv_nonneg.mpr hsh_pos.le)
    have hpref_le : M * deriv s t * (Real.sinh (M * δ))⁻¹ ≤
        P.μ * (P.uOver - P.uTilde) * (1 + C) := by
      have hm := mul_inv_sinh_le_of_le_mul hC hM hδ_pos hMδ_le1
        (mul_nonneg hμ.le hsurv.uOver_sub_uTilde_pos.le) hdr.2
      rw [← hθ_eq] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left hθ_le1 hC_pos.le])
        (mul_nonneg hμ.le hsurv.uOver_sub_uTilde_pos.le))
    have hvt : κ * deriv (fun τ ↦ survivalBarrierV P M s r τ) t ≤
        C * (κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
          κ * C * P.μ * (P.uOver - P.uTilde) *
            (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity)) * θ := by
      rw [hd_t, div_eq_mul_inv]
      have hm := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hB hpref_nn).trans
          (mul_le_mul_of_nonneg_right hpref_le (by positivity))) hκ.le
      linarith [show κ * ((P.μ * (P.uOver - P.uTilde) * (1 + C)) *
          (C * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) * θ)) =
        C * (κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
          κ * C * P.μ * (P.uOver - P.uTilde) *
            (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity)) * θ by ring]
    obtain ⟨d4, hd4_eq⟩ : ∃ d4, d4 = C * (κ * P.μ * (P.uOver - P.uTilde) *
        (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) + num +
      κ * C * P.μ * (P.uOver - P.uTilde) *
        (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
      2 * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity)) := ⟨_, rfl⟩
    have hd4_pos : 0 < d4 := by rw [hd4_eq]; have := hsurv.uOver_sub_uTilde_pos; positivity
    have hδ_le_t4 : δ ≤ (1 / (2 * M)) * Real.sqrt (num / d4) := hδ_le_δ₀.trans <| by
      rw [deltaZero_def]; dsimp only; rw [← hM_eq, ← hnum_eq, ← hd4_eq]
      exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hsq4 := hθ_eq ▸ mul_sq_le_of_le_inv_two_mul_sqrt hM hδ_pos.le hnp.le hd4_pos hδ_le_t4
    have hextra_nn : 0 ≤ C * num * θ := by positivity
    linarith [show C * (κ * P.μ * (P.uOver - P.uTilde) *
          (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) +
        κ * C * P.μ * (P.uOver - P.uTilde) *
          (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity)) * θ +
        2 * C * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity) * θ + C * num * θ =
      d4 * θ by rw [hd4_eq]; ring]
  · have hnegB := bracket_neg_branch_le hsurv hC hM (sub_pos.mpr hr.1) (sub_pos.mpr hr.2) hxy
      hMδ_le1; rw [← hθ_eq] at hnegB
    have hpref_pos : 0 < M * (-deriv s t) * (Real.sinh (M * δ))⁻¹ :=
      mul_pos (mul_pos hM (neg_pos.mpr hds_neg)) (inv_pos.mpr hsh_pos)
    have hpref_le : M * (-deriv s t) * (Real.sinh (M * δ))⁻¹ ≤
        P.μ * (P.uTilde - P.equilDensity) * (1 + C * θ) :=
      hθ_eq ▸ mul_inv_sinh_le_of_le_mul hC hM hδ_pos hMδ_le1
        (mul_nonneg hμ.le hsurv.uTilde_sub_equilDensity_pos.le) (by linarith [hdr.1])
    have h1 := hsurv.uTilde_sub_equilDensity_pos; have h5 := hsurv.uOver_sub_uUnder_pos
    have hθ2_le : θ ^ 2 ≤ θ := by simpa [sq] using mul_le_mul_of_nonneg_left hθ_le1 hθ_pos.le
    have hθ3_le : θ ^ 3 ≤ θ := by
      simpa [show θ ^ 3 = θ ^ 2 * θ by ring] using mul_le_mul hθ2_le hθ_le1 hθ_pos.le hθ_pos.le
    have hvt : κ * deriv (fun τ ↦ survivalBarrierV P M s r τ) t ≤
        num + κ * C * P.μ * (P.uTilde - P.equilDensity) *
          ((3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) +
            C * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) +
            C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity)) * θ := by
      rw [show deriv (fun τ ↦ survivalBarrierV P M s r τ) t =
          (M * (-deriv s t) * (Real.sinh (M * δ))⁻¹) *
            (-(P.uUnder - P.equilDensity) * Real.cosh (M * (s t - r)) +
              ((P.uOver - P.equilDensity) * Real.sinh (M * (r - P.ε)) +
                (P.uUnder - P.equilDensity) * Real.sinh (M * (s t - r))) *
                (Real.cosh (M * δ) / Real.sinh (M * δ))) by rw [hd_t, div_eq_mul_inv]; ring]
      have hmul_κ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hnegB hpref_pos.le).trans
          (mul_le_mul_of_nonneg_right hpref_le (by positivity))) hκ.le
      rw [show κ * ((P.μ * (P.uTilde - P.equilDensity) * (1 + C * θ)) *
          ((P.uOver - P.uUnder) + C * (2 * P.uOver + 3 * P.uUnder - 5 * P.equilDensity) * θ +
            C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity) * θ ^ 2)) =
          num + κ * C * P.μ * (P.uTilde - P.equilDensity) *
            (3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) * θ +
          κ * C ^ 2 * P.μ * (P.uTilde - P.equilDensity) *
            (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) * θ ^ 2 +
          κ * C ^ 3 * P.μ * (P.uTilde - P.equilDensity) *
            (P.uOver + P.uUnder - 2 * P.equilDensity) * θ ^ 3 by rw [hnum_eq]; ring] at hmul_κ
      have hm2 := mul_le_mul_of_nonneg_left hθ2_le (show 0 ≤ κ * C ^ 2 * P.μ *
        (P.uTilde - P.equilDensity) * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) by
          positivity)
      have hm3 := mul_le_mul_of_nonneg_left hθ3_le (show 0 ≤ κ * C ^ 3 * P.μ *
        (P.uTilde - P.equilDensity) * (P.uOver + P.uUnder - 2 * P.equilDensity) by positivity)
      linarith [show κ * C * P.μ * (P.uTilde - P.equilDensity) *
          ((3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) +
            C * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) +
            C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity)) * θ =
        κ * C * P.μ * (P.uTilde - P.equilDensity) *
          (3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) * θ +
        κ * C ^ 2 * P.μ * (P.uTilde - P.equilDensity) *
          (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) * θ +
        κ * C ^ 3 * P.μ * (P.uTilde - P.equilDensity) *
          (P.uOver + P.uUnder - 2 * P.equilDensity) * θ by ring]
    obtain ⟨d5, hd5_eq⟩ : ∃ d5, d5 = κ * C * P.μ * (P.uTilde - P.equilDensity) *
        ((3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) +
          C * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) +
          C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity)) +
      2 * C * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity) := ⟨_, rfl⟩
    have hd5_pos : 0 < d5 := by rw [hd5_eq]; positivity
    have hδ_le_t5 : δ ≤ (1 / (2 * M)) * Real.sqrt (num / d5) := hδ_le_δ₀.trans <| by
      rw [deltaZero_def]; dsimp only; rw [← hM_eq, ← hnum_eq, ← hd5_eq]; exact min_le_right _ _
    have hsq5 := hθ_eq ▸ mul_sq_le_of_le_inv_two_mul_sqrt hM hδ_pos.le hnp.le hd5_pos hδ_le_t5
    linarith [show κ * C * P.μ * (P.uTilde - P.equilDensity) *
          ((3 * P.uOver + 2 * P.uUnder - 5 * P.equilDensity) +
            C * (3 * P.uOver + 4 * P.uUnder - 7 * P.equilDensity) +
            C ^ 2 * (P.uOver + P.uUnder - 2 * P.equilDensity)) * θ +
        2 * C * (M ^ 2 - P.lam) * (P.uOver + P.uUnder - P.equilDensity) * θ =
      d5 * θ by rw [hd5_eq]; ring]

/-! ### Oscillatory escape above `\varepsilon + \delta_0` -/

private theorem cube_sub_div_three_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < (b ^ 3 - a ^ 3) / 3 := by
  have := ha.trans hab; have := sub_pos.mpr hab
  rw [show b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) by ring]; positivity

private theorem continuousOn_moment_slice {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {t : ℝ} (ht : 0 ≤ t) (hst : P.ε < s t) :
    ContinuousOn (fun r ↦ (u r t - P.uTilde) * r ^ 2) (Icc P.ε (s t)) := by
  have hcu : ContinuousOn (fun r ↦ u r t) (Icc P.ε (s t)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hr ↦ ⟨ht, hst, hr.1, hr.2⟩
  exact (hcu.sub continuousOn_const).mul (continuous_pow 2).continuousOn

private theorem survivalBarrierV_le_uOver {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {M : ℝ} (hM : 0 < M) {s : ℝ → ℝ} {r t : ℝ} (hst : P.ε < s t) (hr : r ∈ Icc P.ε (s t)) :
    survivalBarrierV P M s r t ≤ P.uOver := by
  have hx : 0 ≤ M * (r - P.ε) := mul_nonneg hM.le (sub_nonneg.mpr hr.1)
  have hy : 0 ≤ M * (s t - r) := mul_nonneg hM.le (sub_nonneg.mpr hr.2)
  have hshL := Real.sinh_pos_iff.mpr (mul_pos hM (sub_pos.mpr hst))
  have hsub : Real.sinh (M * (r - P.ε)) + Real.sinh (M * (s t - r)) ≤
      Real.sinh (M * (s t - P.ε)) := by
    simpa [show M * (r - P.ε) + M * (s t - r) = M * (s t - P.ε) by ring] using
      sinh_add_sinh_le_sinh_add hx hy
  have h1 := mul_le_mul_of_nonneg_right
    (show P.uUnder - P.equilDensity ≤ P.uOver - P.equilDensity by linarith [hsurv.2.2])
    (Real.sinh_nonneg_iff.mpr hy)
  have h2 := mul_le_mul_of_nonneg_left hsub hsurv.uOver_sub_equilDensity_pos.le
  rw [survivalBarrierV_def]
  linarith [(div_le_iff₀ hshL).mpr (show (P.uOver - P.equilDensity) * Real.sinh (M * (r - P.ε)) +
      (P.uUnder - P.equilDensity) * Real.sinh (M * (s t - r)) ≤
      (P.uOver - P.equilDensity) * Real.sinh (M * (s t - P.ε)) by
    linarith [show (P.uOver - P.equilDensity) *
        (Real.sinh (M * (r - P.ε)) + Real.sinh (M * (s t - r))) =
      (P.uOver - P.equilDensity) * Real.sinh (M * (r - P.ε)) +
        (P.uOver - P.equilDensity) * Real.sinh (M * (s t - r)) by ring])]

private theorem hasDerivAt_decayAux (P : AngiogenesisParams) (κ T₀ t : ℝ) :
    HasDerivAt (decayAux P κ T₀)
      (P.uOver * (Real.exp (-P.lam * (t - T₀) / κ) * (-P.lam / κ))) t := by
  rw [funext (decayAux_def P κ T₀)]
  have hlin : HasDerivAt (fun τ ↦ -P.lam * (τ - T₀) / κ) (-P.lam / κ) t :=
    (((hasDerivAt_id' t).sub_const T₀).const_mul (-P.lam) |>.div_const κ).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp (-P.lam * (t - T₀) / κ)).comp t hlin).const_mul P.uOver

private theorem decayAux_le_of_time_ge {P : AngiogenesisParams} {κ : ℝ} (T₀ t : ℝ) {B : ℝ}
    (hκ : 0 < κ) (hB : 0 < B) (ht : T₀ - (κ / P.lam) * Real.log B ≤ t) :
    decayAux P κ T₀ t ≤ P.uOver * B := by
  have hm := mul_le_mul_of_nonneg_left (show -(κ / P.lam) * Real.log B ≤ t - T₀ by linarith)
    (div_pos P.lam_pos hκ).le
  rw [show (P.lam / κ) * (-(κ / P.lam) * Real.log B) = -Real.log B by
    field_simp [hκ.ne', P.lam_pos.ne']] at hm
  have hexp := Real.exp_le_exp.mpr (show -P.lam * (t - T₀) / κ ≤ Real.log B by
    linarith [show (P.lam / κ) * (t - T₀) = P.lam * (t - T₀) / κ by ring,
      show -P.lam * (t - T₀) / κ = -(P.lam * (t - T₀) / κ) by ring])
  rw [Real.exp_log hB] at hexp; rw [decayAux_def]
  exact mul_le_mul_of_nonneg_left hexp P.uOver_pos.le

private theorem subbarrier_sub_decayAux_le_u {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u f : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T₀ T : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hT₀ : 0 < T₀) (hT : T₀ ≤ T)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2)
      {p | p.2 ∈ Icc T₀ T ∧ p.1 ∈ Icc P.ε (s p.2)})
    (hf_init : ∀ r ∈ Icc P.ε (s T₀), f r T₀ ≤ P.uOver)
    (hf_bc : ∀ t ∈ Ioc T₀ T, f P.ε t ≤ P.uUnder ∧ f (s t) t ≤ P.uOver)
    (hf_r2 : ∀ t, ContDiff ℝ 2 (fun ρ ↦ f ρ t))
    (hf_dt : ∀ t ∈ Ioc T₀ T, ∀ r ∈ Ioo P.ε (s t), DifferentiableAt ℝ (fun τ ↦ f r τ) t)
    (hf_pde : ∀ t ∈ Ioc T₀ T, ∀ r ∈ Ioo P.ε (s t),
      κ * deriv (fun τ ↦ f r τ) t - deriv (deriv (fun ρ ↦ f ρ t)) r + P.lam * f r t ≤
        P.Γ * P.uB) :
    ∀ r ∈ Icc P.ε (s T), f r T - decayAux P κ T₀ T ≤ u r T := by
  have hs_gt := eps_lt_radius hsurv hinit hsol
  let Q : Set (ℝ × ℝ) := {p | p.2 ∈ Icc T₀ T ∧ p.1 ∈ Icc P.ε (s p.2)}
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) Q := hsol.continuousOn_u.mono
    fun p hp ↦ ⟨hT₀.le.trans hp.1.1, hs_gt p.2 (hT₀.le.trans hp.1.1), hp.2.1, hp.2.2⟩
  have hγ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ decayAux P κ T₀ p.2) Q := by
    simp_rw [decayAux_def]; exact (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_snd.sub continuous_const)).div_const κ))).continuousOn
  have hdr_eq (t : ℝ) :
      deriv (fun ρ ↦ f ρ t - decayAux P κ T₀ t) = deriv (fun ρ ↦ f ρ t) := funext fun ρ ↦ by
    have hd := ((hf_r2 t).differentiable (by norm_num) ρ).hasDerivAt
    exact (hd.sub_const _).deriv.trans hd.deriv.symm
  intro r₀ hr₀
  exact parabolic_sub_super_comparison_radial (T₀ := T₀) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
    (c := fun _ _ ↦ P.lam) (v := fun r t ↦ f r t - decayAux P κ T₀ t) (u := u) hT hsol.κ_pos
    (hsol.continuousOn_s.mono fun _ hτ ↦ hT₀.le.trans hτ.1) (fun _ _ _ _ ↦ P.lam_pos.le)
    (hf_cont.sub hγ_cont) hu_cont
    (fun r hr ↦ by
      rw [decayAux_self]; linarith [hf_init r hr,
        (radial_solution_bounds hsurv hinit hsol T₀ hT₀.le r hr).1, P.equilDensity_pos])
    (fun t ht ↦ by
      have ht_nn := hT₀.le.trans ht.1.le; have hst := hs_gt t ht_nn
      rw [hsol.bc_inner t ht_nn hst, hsol.bc_outer t ht_nn hst]
      have := hf_bc t ht; have := decayAux_pos P κ T₀ t; exact ⟨by linarith, by linarith⟩)
    (fun t _ r _ ↦ (((hf_r2 t).differentiable (by norm_num) r).sub_const _))
    (fun t ht r hr ↦
      (hsol.contDiffAt_r_two t (hT₀.trans ht.1) r hr).differentiableAt (by norm_num))
    (fun t _ r _ ↦ hdr_eq t ▸
      (((hf_r2 t).contDiffAt).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun t ht r hr ↦ ((hsol.contDiffAt_r_two t (hT₀.trans ht.1) r hr).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun t ht r hr ↦ ((hf_dt t ht r hr).hasDerivAt.sub
      (hasDerivAt_decayAux P κ T₀ t)).differentiableAt)
    (fun t ht r hr ↦ hsol.differentiableAt_t t (hT₀.trans ht.1) r hr)
    (fun t ht r hr ↦ by
      have hdt_sub : deriv (fun τ ↦ f r τ - decayAux P κ T₀ τ) t =
          deriv (fun τ ↦ f r τ) t - deriv (decayAux P κ T₀) t :=
        ((hf_dt t ht r hr).hasDerivAt.sub
          (hasDerivAt_decayAux P κ T₀ t).differentiableAt.hasDerivAt).deriv
      rw [hdt_sub, hdr_eq t]; linarith [hf_pde t ht r hr, decayAux_ode P hsol.κ_pos.ne' T₀ t,
        hsol.pde_eq t (hT₀.trans ht.1) r hr])
    T ⟨hT, le_rfl⟩ r₀ hr₀

private theorem survival_subbarrier_le_u {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C T₀ : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hC : IsHyperbolicTaylorConst C) (hT₀ : 0 < T₀)
    (h_hi : ∀ t ≥ T₀, s t ≤ P.ε + deltaZero P C κ) :
    ∀ t ≥ T₀, ∀ r ∈ Icc P.ε (s t),
      survivalBarrierV P (barrierFreqM P κ) s r t - decayAux P κ T₀ t ≤ u r t := fun T hT ↦ by
  have hs_gt := eps_lt_radius hsurv hinit hsol; have hM := barrierFreqM_pos hsurv hsol.κ_pos
  refine subbarrier_sub_decayAux_le_u hsurv hinit hsol hT₀ hT ?_
    (fun r hr ↦ survivalBarrierV_le_uOver hsurv hM (hs_gt T₀ hT₀.le) hr)
    (fun t ht ↦ by
      have hst := hs_gt t (hT₀.le.trans ht.1.le)
      rw [survivalBarrierV_eps P hM hst, survivalBarrierV_outer P hM hst]; exact ⟨le_rfl, le_rfl⟩)
    (fun t ↦ contDiff_r_survivalBarrierV P (barrierFreqM P κ) s t)
    (fun t ht r hr ↦ (hasDerivAt_t_survivalBarrierV P (barrierFreqM P κ)
      (hsol.differentiableAt_s (hT₀.trans ht.1)) (Real.sinh_pos_iff.mpr
        (mul_pos hM (sub_pos.mpr (hr.1.trans hr.2)))).ne' r).differentiableAt)
    (fun t ht r hr ↦ (survivalBarrierV_pde_strict_neg hsurv hinit hsol hC (hT₀.trans ht.1)
      (h_hi t ht.1.le) hr).le.trans (mul_pos P.Γ_pos P.uB_pos).le)
  simp_rw [survivalBarrierV_def]
  have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2)
      {p | p.2 ∈ Icc T₀ T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    hsol.continuousOn_s.comp continuousOn_snd fun _ hp ↦ hT₀.le.trans hp.1.1
  exact ((((continuousOn_const.mul (Real.continuous_sinh.comp
      (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn).add
    (continuousOn_const.mul (Real.continuous_sinh.comp_continuousOn
      (continuousOn_const.mul (hs_snd.sub continuousOn_fst))))).div
    (Real.continuous_sinh.comp_continuousOn
      (continuousOn_const.mul (hs_snd.sub continuousOn_const)))
    fun p hp ↦ (Real.sinh_pos_iff.mpr (mul_pos hM
      (sub_pos.mpr (hs_gt p.2 (hT₀.le.trans hp.1.1))))).ne').add continuousOn_const)

private theorem radius_deriv_pos_after_delay {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C T₀ t : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hC : IsHyperbolicTaylorConst C) (hT₀ : 0 < T₀)
    (h_hi : ∀ τ ≥ T₀, s τ ≤ P.ε + deltaZero P C κ)
    (ht : thresholdTimeT1 P κ T₀ + κ / P.lam ≤ t) : 0 < deriv s t := by
  have hκ := hsol.κ_pos
  have ht_ge_T₀ : T₀ ≤ t := by
    linarith [lt_thresholdTimeT1 P hsurv.hasBoundaryOrder hκ T₀, div_pos hκ P.lam_pos]
  have ht_pos : 0 < t := hT₀.trans_le ht_ge_T₀
  have hst := eps_lt_radius hsurv hinit hsol t ht_pos.le
  have hrat_pos : 0 < (P.uUnder - P.uTilde) / P.uOver :=
    div_pos hsurv.uUnder_sub_uTilde_pos P.uOver_pos
  have hγ_le : decayAux P κ T₀ t ≤ (P.uUnder - P.uTilde) * Real.exp (-1) := by
    have hB_pos := mul_pos hrat_pos (Real.exp_pos (-1))
    have hlog : Real.log ((P.uUnder - P.uTilde) / P.uOver * Real.exp (-1)) =
        Real.log ((P.uUnder - P.uTilde) / P.uOver) + (-1) := by
      rw [Real.log_mul hrat_pos.ne' (Real.exp_pos (-1)).ne', Real.log_exp]
    have hle := decayAux_le_of_time_ge (P := P) T₀ t hκ hB_pos
      (by rw [hlog]; rw [thresholdTimeT1_def] at ht; linarith)
    linarith [show P.uOver * ((P.uUnder - P.uTilde) / P.uOver * Real.exp (-1)) =
      (P.uUnder - P.uTilde) * Real.exp (-1) by field_simp [P.uOver_pos.ne']]
  have hsq3 := deltaZero_t3_sq_le hsurv hC.1 hκ (sub_pos.mpr hst).le
    (by linarith [h_hi t ht_ge_T₀])
  have hexp_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁, c₁ = (P.uUnder - P.uTilde) * (1 - Real.exp (-1)) / 2 := ⟨_, rfl⟩
  have hc₁_pos : 0 < c₁ := hc₁_eq ▸ half_pos (mul_pos hsurv.uUnder_sub_uTilde_pos hexp_pos)
  have hsub_u := survival_subbarrier_le_u hsurv hinit hsol hC hT₀ h_hi t ht_ge_T₀
  have hpt : ∀ r ∈ Icc P.ε (s t), c₁ * r ^ 2 ≤ (u r t - P.uTilde) * r ^ 2 := fun r hr ↦ by
    have hu_ge := hsub_u r hr
    have hv_ge := survivalBarrierV_lower_bound hsurv hC hκ hst (h_hi t ht_ge_T₀) hr
    have hc5 := (survival_lin_pos hsurv).2.2.2.2
    have hrem4 : 0 ≤ C ^ 2 * barrierFreqM P κ ^ 4 *
        (P.uOver + P.uUnder - 2 * P.equilDensity) * (s t - P.ε) ^ 4 := by positivity
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r); rw [hc₁_eq]
    linarith [show C * (P.uOver + P.uUnder - P.equilDensity) *
        (barrierFreqM P κ ^ 2 * (s t - P.ε) ^ 2) =
      C * barrierFreqM P κ ^ 2 * (P.uOver + P.uUnder - P.equilDensity) *
        (s t - P.ε) ^ 2 by ring]
  have hint_ge : c₁ * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
      ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
    rw [show c₁ * ((s t ^ 3 - P.ε ^ 3) / 3) = ∫ r in P.ε..(s t), c₁ * r ^ 2 by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring]
    exact intervalIntegral.integral_mono_on hst.le
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
      (uIcc_of_le hst.le ▸ continuousOn_moment_slice hsol ht_pos.le hst).intervalIntegrable hpt
  have hfb := hsol.free_boundary t ht_pos.le
  rw [max_eq_left hst.le, hsol.derivWithin_s_eq_deriv ht_pos] at hfb
  refine (mul_pos_iff_of_pos_left (sq_pos_of_pos (P.ε_pos.trans hst))).mp (hfb ▸ ?_)
  exact mul_pos P.μ_pos ((mul_pos hc₁_pos (cube_sub_div_three_pos P.ε_pos hst)).trans_le hint_ge)

private theorem stationary_subbarrier_le_u {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {T₂ s_inf : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hT₂ : 0 < T₂) (hs_inf : P.ε < s_inf) (hs_le : ∀ t ≥ T₂, s t ≤ s_inf) :
    ∀ t ≥ T₂, ∀ r ∈ Icc P.ε (s t),
      stationaryDensity P s_inf r - decayAux P κ T₂ t ≤ u r t := fun T hT ↦
  subbarrier_sub_decayAux_le_u (f := fun r _ ↦ stationaryDensity P s_inf r)
    hsurv hinit hsol hT₂ hT
    (((contDiff_stationaryDensity P s_inf (n := 1)).continuous.comp continuous_fst).continuousOn)
    (fun r hr ↦ (stationaryDensity_bounds hsurv hs_inf ⟨hr.1, hr.2.trans (hs_le T₂ le_rfl)⟩).2)
    (fun t ht ↦ by
      have hst := eps_lt_radius hsurv hinit hsol t (hT₂.le.trans ht.1.le)
      exact ⟨(stationaryDensity_eps P hs_inf).le,
        (stationaryDensity_bounds hsurv hs_inf ⟨hst.le, hs_le t ht.1.le⟩).2⟩)
    (fun _ ↦ contDiff_stationaryDensity P s_inf)
    (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun _ _ r _ ↦ by rw [deriv_const]; linarith [stationaryDensity_ode P hs_inf r])

/-- In the survival regime `\Gamma u_B / \lambda < \widetilde u < \underline u < \overline u`, for
every `t > 0` there exists `t_1 > t` at which the outer tumor radius satisfies
`s(t_1) > \varepsilon + \delta_0`. -/
theorem proposition_4_1 {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hC : IsHyperbolicTaylorConst C) : ∀ t > 0, ∃ t₁ > t, P.ε + deltaZero P C κ < s t₁ := by
  by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀, h_contr⟩ := hnot
  obtain ⟨T₀, hT₀_eq⟩ : ∃ T₀, T₀ = t₀ + 1 := ⟨_, rfl⟩; have hT₀ : 0 < T₀ := by linarith
  have h_hi : ∀ t ≥ T₀, s t ≤ P.ε + deltaZero P C κ := fun t ht ↦ h_contr t (by linarith)
  have hκ := hsol.κ_pos; have hlam := P.lam_pos
  obtain ⟨T₂, hT₂_eq⟩ : ∃ T₂, T₂ = thresholdTimeT1 P κ T₀ + κ / P.lam := ⟨_, rfl⟩
  have hT₂_gt_T₀ : T₀ < T₂ := by
    rw [hT₂_eq]; linarith [lt_thresholdTimeT1 P hsurv.hasBoundaryOrder hκ T₀, div_pos hκ hlam]
  have hT₂_pos : 0 < T₂ := hT₀.trans hT₂_gt_T₀
  have hdr_pos : ∀ t ≥ T₂, 0 < deriv s t := fun t ht ↦
    radius_deriv_pos_after_delay hsurv hinit hsol hC hT₀ h_hi (hT₂_eq ▸ ht)
  have hs_mono : MonotoneOn s (Ici T₂) := monotoneOn_of_deriv_nonneg (convex_Ici T₂)
    (hsol.continuousOn_s.mono fun _ hτ ↦ hT₂_pos.le.trans hτ)
    (fun τ hτ ↦ (hsol.differentiableAt_s
      (hT₂_pos.trans (by rwa [interior_Ici] at hτ))).differentiableWithinAt)
    (fun τ hτ ↦ (hdr_pos τ (interior_subset hτ)).le)
  let S : Set ℝ := s '' Ici T₂; have hS_ne : S.Nonempty := ⟨s T₂, T₂, le_rfl, rfl⟩
  have hS_bdd : BddAbove S := ⟨P.ε + deltaZero P C κ, by
    rintro _ ⟨τ, hτ, rfl⟩; exact h_hi τ (hT₂_gt_T₀.le.trans hτ)⟩
  obtain ⟨s_inf, hs_inf_eq⟩ : ∃ s_inf, s_inf = sSup S := ⟨_, rfl⟩
  have hs_le_sinf : ∀ t ≥ T₂, s t ≤ s_inf := fun t ht ↦ hs_inf_eq ▸ le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hs_gt := eps_lt_radius hsurv hinit hsol
  have hs_inf_lo : P.ε < s_inf := (hs_gt T₂ hT₂_pos.le).trans_le (hs_le_sinf T₂ le_rfl)
  have hs_inf_pos : 0 < s_inf := P.ε_pos.trans hs_inf_lo
  have hs_inf_hi : s_inf < stationaryRadius P := by
    have h1 := hs_inf_eq ▸ csSup_le hS_ne
      (by rintro _ ⟨τ, hτ, rfl⟩; exact h_hi τ (hT₂_gt_T₀.le.trans hτ))
    have h2 : deltaZero P C κ ≤ (stationaryRadius P - P.ε) / 2 := by
      rw [deltaZero_def]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith [eps_lt_stationaryRadius hsurv]
  obtain ⟨I_inf, hI_inf_eq⟩ : ∃ I_inf,
      I_inf = ∫ r in P.ε..s_inf, (stationaryDensity P s_inf r - P.uTilde) * r ^ 2 := ⟨_, rfl⟩
  have hI_inf_pos : 0 < I_inf :=
    hI_inf_eq ▸ stationaryMoment_pos_of_lt_stationaryRadius hsurv hs_inf_lo hs_inf_hi
  have hstat_le := stationary_subbarrier_le_u hsurv hinit hsol hT₂_pos hs_inf_lo hs_le_sinf
  obtain ⟨Mg, hMg⟩ : ∃ Mg, Mg = (P.uOver - P.uTilde) * s_inf ^ 2 := ⟨_, rfl⟩
  have hMg_pos : 0 < Mg := hMg ▸ mul_pos hsurv.uOver_sub_uTilde_pos (sq_pos_of_pos hs_inf_pos)
  obtain ⟨δ_gap, hδ_gap_eq⟩ : ∃ δ_gap, δ_gap = (I_inf / 4) / Mg := ⟨_, rfl⟩
  have hδ_gap_pos : 0 < δ_gap := hδ_gap_eq ▸ div_pos (by positivity) hMg_pos
  obtain ⟨_, ⟨T_a, hT_a_ge, rfl⟩, hT_a_gt⟩ := exists_lt_of_lt_csSup hS_ne
    (show s_inf - δ_gap < sSup S by rw [← hs_inf_eq]; linarith)
  obtain ⟨Vm, hVm⟩ : ∃ Vm, Vm = (s_inf ^ 3 - P.ε ^ 3) / 3 := ⟨_, rfl⟩
  have hVm_pos : 0 < Vm := hVm ▸ cube_sub_div_three_pos P.ε_pos hs_inf_lo
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = P.uOver * Vm / (I_inf / 4) := ⟨_, rfl⟩
  have hR₁_pos : 0 < R₁ := hR₁ ▸ div_pos (mul_pos P.uOver_pos hVm_pos) (by positivity)
  obtain ⟨T₃, hT₃_eq⟩ : ∃ T₃, T₃ = max T_a (T₂ + (κ / P.lam) * max 0 (Real.log R₁)) := ⟨_, rfl⟩
  have hT₃_ge_T₂ : T₂ ≤ T₃ := hT_a_ge.trans (hT₃_eq ▸ le_max_left _ _)
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀, c₀ = P.μ * (I_inf / 2) / s_inf ^ 2 := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ :=
    hc₀_eq ▸ div_pos (mul_pos P.μ_pos (half_pos hI_inf_pos)) (sq_pos_of_pos hs_inf_pos)
  have hderiv_ge_c₀ : ∀ t ≥ T₃, c₀ ≤ deriv s t := fun t ht ↦ by
    have ht_T₂ : T₂ ≤ t := hT₃_ge_T₂.trans ht; have ht_pos : 0 < t := hT₂_pos.trans_le ht_T₂
    have hst : P.ε < s t := hs_gt t ht_pos.le; have hst_sinf : s t ≤ s_inf := hs_le_sinf t ht_T₂
    have hg_cont : Continuous fun r ↦ (stationaryDensity P s_inf r - P.uTilde) * r ^ 2 :=
      ((contDiff_stationaryDensity P s_inf (n := 1)).continuous.sub continuous_const).mul
        (continuous_pow 2)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) P.ε (s t))
      (hg_cont.intervalIntegrable (μ := volume) (s t) s_inf)
    have htail_le : ∫ r in (s t)..s_inf, (stationaryDensity P s_inf r - P.uTilde) * r ^ 2 ≤
        I_inf / 4 := by
      have h1 : ∫ r in (s t)..s_inf, (stationaryDensity P s_inf r - P.uTilde) * r ^ 2 ≤
          ∫ _ in (s t)..s_inf, Mg := intervalIntegral.integral_mono_on hst_sinf
        (hg_cont.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _) fun r hr ↦ by
          have hz_hi := (stationaryDensity_bounds hsurv hs_inf_lo ⟨hst.le.trans hr.1, hr.2⟩).2
          rw [hMg]; exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ((P.ε_pos.trans hst).le.trans hr.1) hr.2 2)
              hsurv.uOver_sub_uTilde_pos.le)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hs_Ta_le : s T_a ≤ s t := hs_mono hT_a_ge ht_T₂ ((hT₃_eq ▸ le_max_left _ _).trans ht)
      linarith [mul_le_mul_of_nonneg_right (show s_inf - s t ≤ δ_gap by linarith) hMg_pos.le,
        show δ_gap * Mg = I_inf / 4 by rw [hδ_gap_eq, div_mul_cancel₀ _ hMg_pos.ne']]
    have hdecay_le : decayAux P κ T₂ t * ((s t ^ 3 - P.ε ^ 3) / 3) ≤ I_inf / 4 := by
      have ht_Tb := (hT₃_eq ▸ le_max_right _ _).trans ht
      have hlog_le := mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log R₁)) (div_pos hκ hlam).le
      have hγ := decayAux_le_of_time_ge (P := P) T₂ t hκ (inv_pos.mpr hR₁_pos)
        (by rw [Real.log_inv]; linarith)
      have hvol_le : (s t ^ 3 - P.ε ^ 3) / 3 ≤ Vm := by
        rw [hVm]; linarith [pow_le_pow_left₀ (P.ε_pos.trans hst).le hst_sinf 3]
      linarith [mul_le_mul_of_nonneg_left hvol_le (decayAux_pos P κ T₂ t).le,
        mul_le_mul_of_nonneg_right hγ hVm_pos.le, show P.uOver * R₁⁻¹ * Vm = I_inf / 4 by
          rw [hR₁]; field_simp [P.uOver_pos.ne', hVm_pos.ne', hI_inf_pos.ne']]
    have hint_sub : (∫ r in P.ε..(s t), (stationaryDensity P s_inf r - P.uTilde) * r ^ 2) -
        decayAux P κ T₂ t * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
        ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
      have hg_sub : Continuous fun r ↦
          (stationaryDensity P s_inf r - P.uTilde) * r ^ 2 - decayAux P κ T₂ t * r ^ 2 :=
        hg_cont.sub ((continuous_pow 2).const_mul (decayAux P κ T₂ t))
      have hmono := intervalIntegral.integral_mono_on hst.le
        (hg_sub.intervalIntegrable (μ := volume) P.ε (s t))
        (uIcc_of_le hst.le ▸ continuousOn_moment_slice hsol ht_pos.le hst).intervalIntegrable
        fun r hr ↦ by
        have hz := hstat_le t ht_T₂ r hr
        linarith [mul_le_mul_of_nonneg_right
            (show stationaryDensity P s_inf r - P.uTilde - decayAux P κ T₂ t ≤ u r t - P.uTilde
              by linarith) (sq_nonneg r),
          show (stationaryDensity P s_inf r - P.uTilde - decayAux P κ T₂ t) * r ^ 2 =
            (stationaryDensity P s_inf r - P.uTilde) * r ^ 2 - decayAux P κ T₂ t * r ^ 2 by ring]
      rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable (μ := volume) P.ε (s t))
          (((continuous_pow 2).const_mul (decayAux P κ T₂ t)).intervalIntegrable
            (μ := volume) P.ε (s t)),
        intervalIntegral.integral_const_mul, integral_pow] at hmono
      linarith [show decayAux P κ T₂ t * ((s t ^ 3 - P.ε ^ 3) / (2 + 1)) =
        decayAux P κ T₂ t * ((s t ^ 3 - P.ε ^ 3) / 3) by ring]
    have hfb := hsol.free_boundary t ht_pos.le
    rw [max_eq_left hst.le, hsol.derivWithin_s_eq_deriv ht_pos] at hfb
    have hprod_ge : P.μ * (I_inf / 2) ≤ s t ^ 2 * deriv s t := hfb ▸ mul_le_mul_of_nonneg_left
      (by linarith [hI_inf_eq, hadj, htail_le, hdecay_le, hint_sub]) P.μ_pos.le
    rw [hc₀_eq, div_le_iff₀ (sq_pos_of_pos hs_inf_pos)]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (P.ε_pos.trans hst).le hst_sinf 2)
      (hdr_pos t ht_T₂).le, mul_comm (deriv s t) (s_inf ^ 2)]
  obtain ⟨T₄, hT₄_eq⟩ : ∃ T₄, T₄ = T₃ + (s_inf - s T₃ + 1) / c₀ := ⟨_, rfl⟩
  have hT₃₄ : T₃ < T₄ := hT₄_eq ▸
    lt_add_of_pos_right T₃ (div_pos (by linarith [hs_le_sinf T₃ hT₃_ge_T₂]) hc₀_pos)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope s hT₃₄
    (hsol.continuousOn_s.mono fun _ hτ ↦ (hT₂_pos.le.trans hT₃_ge_T₂).trans hτ.1)
    (fun _ hτ ↦ (hsol.differentiableAt_s
      ((hT₂_pos.trans_le hT₃_ge_T₂).trans hτ.1)).differentiableWithinAt)
  have hspan_pos : 0 < T₄ - T₃ := sub_pos.mpr hT₃₄
  have hm := mul_le_mul_of_nonneg_right (hderiv_ge_c₀ ξ hξ_mem.1.le) hspan_pos.le
  rw [hξ_eq, div_mul_cancel₀ _ hspan_pos.ne', show c₀ * (T₄ - T₃) = s_inf - s T₃ + 1 by
    rw [show T₄ - T₃ = (s_inf - s T₃ + 1) / c₀ by rw [hT₄_eq]; ring,
      mul_div_cancel₀ _ hc₀_pos.ne']] at hm
  linarith [hs_le_sinf T₄ (hT₃_ge_T₂.trans hT₃₄.le)]

end Papers.arxiv_2607_05610
