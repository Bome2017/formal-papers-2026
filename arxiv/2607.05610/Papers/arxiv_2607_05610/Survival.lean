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

public import Papers.arxiv_2607_05610.SurvivalStep1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Global Tumor Survival and Uniform Compact-Regime Radius Bounds

Explicit auxiliary barrier frequency `\widetilde M`, positive survival margin `\delta_1`,
time-dependent hyperbolic subsolution comparison preventing shell-thickness collapse below
`\delta_1`, global tumor survival `s(t) - \varepsilon \ge \delta_* > 0` for classical radial and
three-dimensional solutions, and positive uniform lower bounds `\delta_*(\kappa) \ge C_K > 0` on
compact subsets `K \subset (0, +\infty)` of the reciprocal diffusion coefficient.

## Main declarations

* `Papers.arxiv_2607_05610.barrierFreqMtilde`,
  `Papers.arxiv_2607_05610.barrierFreqMtilde_pos`: auxiliary barrier frequency `\widetilde M`
  and its positivity in the survival regime.
* `Papers.arxiv_2607_05610.deltaOne`, `Papers.arxiv_2607_05610.deltaOne_pos`,
  `Papers.arxiv_2607_05610.continuousOn_deltaOne`: explicit survival margin `\delta_1 > 0` and
  continuity of `\kappa \mapsto \delta_1(P, C, \kappa, s_0)` on `(0, +\infty)`.
* `Papers.arxiv_2607_05610.proposition_4_2`, `Papers.arxiv_2607_05610.proposition_4_2_nonneg`:
  uniform lower bound `s(t) \ge \varepsilon + \delta_1` for all `t > 0` and all `t \ge 0`.
* `Papers.arxiv_2607_05610.deltaStar`, `Papers.arxiv_2607_05610.theorem_1_1_explicit`,
  `Papers.arxiv_2607_05610.theorem_1_1`, `Papers.arxiv_2607_05610.theorem_1_1_3D`: explicit
  survival threshold `\delta_* := \delta_1` and global persistence `s(t) - \varepsilon \ge
  \delta_* > 0` for classical radial and three-dimensional solutions under standard Lean axioms.
* `Papers.arxiv_2607_05610.compactSurvivalBound`, `Papers.arxiv_2607_05610.proposition_1_2`:
  uniform lower bound `C_K > 0` depending only on `(P, K, s_0)` on compact `K ⊂ (0, +∞)`.

## Source correspondence

* **Section 1.2 (`JULY_31.tex`, `arXiv:2607.05610v2`, lines 488–517)**: Theorem `\label{th:main1}`
  (Theorem 1.1), `\eqref{deltastarclaim}`, and Proposition `\label{propCK>0}` (Proposition 1.2).
* **Section 4 (`JULY_31.tex`, `arXiv:2607.05610v2`, lines 1529–1859)**: `\eqref{defMtilde}`,
  Proposition `\label{propstep2}` (Proposition 4.2), `\eqref{delta1esplicita}`, `\eqref{eqstep2}`,
  `\eqref{zxdrtfcfgty}`, `\eqref{zxdrtfcfgty1}`, `\eqref{xcftyvbhjmk}`, `\eqref{xdftygvbnj}`,
  `\eqref{Nbounded}`, `\eqref{claimt1t2}`, `\eqref{xdftygvbnji}`, `\eqref{xdftygvbnji1}`,
  `\eqref{xdftygvbnji5}`, `\eqref{8765jhgfdhgfd765436543}`, and `\eqref{deltastar}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Auxiliary barrier frequency `\widetilde M` and explicit survival margin `\delta_1` -/

/-- Auxiliary hyperbolic barrier frequency `\widetilde M(P, \kappa)` for time-dependent
subsolution comparison. -/
def barrierFreqMtilde (P : AngiogenesisParams) (κ : ℝ) : ℝ :=
  Real.sqrt (2 * κ * P.μ * (P.uTilde - P.equilDensity) *
    ((P.lam / (P.Γ * P.uB)) * (P.uOver - P.uUnder) + Real.log (P.uOver * P.lam / (P.Γ * P.uB))))

/-- Explicit formula for `barrierFreqMtilde`. -/
theorem barrierFreqMtilde_def (P : AngiogenesisParams) (κ : ℝ) :
    barrierFreqMtilde P κ = Real.sqrt (2 * κ * P.μ * (P.uTilde - P.equilDensity) *
      ((P.lam / (P.Γ * P.uB)) * (P.uOver - P.uUnder) +
        Real.log (P.uOver * P.lam / (P.Γ * P.uB)))) := by
  unfold barrierFreqMtilde; rfl

private theorem uOver_mul_lam_div_eq_div_equilDensity (P : AngiogenesisParams) :
    P.uOver * P.lam / (P.Γ * P.uB) = P.uOver / P.equilDensity := by
  rw [AngiogenesisParams.equilDensity_def]; field_simp [P.Γ_pos.ne', P.uB_pos.ne', P.lam_pos.ne']

private theorem log_uOver_div_equilDensity_pos {P : AngiogenesisParams}
    (hsurv : P.HasSurvivalRegime) : 0 < Real.log (P.uOver * P.lam / (P.Γ * P.uB)) := by
  rw [uOver_mul_lam_div_eq_div_equilDensity]
  exact Real.log_pos ((one_lt_div P.equilDensity_pos).mpr
    ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2))

private theorem barrierFreqMtilde_radicand_pos {P : AngiogenesisParams}
    (hsurv : P.HasSurvivalRegime) {κ : ℝ} (hκ : 0 < κ) :
    0 < 2 * κ * P.μ * (P.uTilde - P.equilDensity) *
      ((P.lam / (P.Γ * P.uB)) * (P.uOver - P.uUnder) +
        Real.log (P.uOver * P.lam / (P.Γ * P.uB))) := by
  have := P.μ_pos; have := P.lam_pos; have := P.Γ_pos; have := P.uB_pos
  have := hsurv.uTilde_sub_equilDensity_pos; have := hsurv.uOver_sub_uUnder_pos
  have := log_uOver_div_equilDensity_pos hsurv; positivity

/-- Strict positivity `\widetilde M > 0` when `\Gamma u_B / \lambda < \widetilde u < \underline u
< \overline u` and `\kappa > 0`. -/
theorem barrierFreqMtilde_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) : 0 < barrierFreqMtilde P κ := by
  rw [barrierFreqMtilde_def]; exact Real.sqrt_pos.mpr (barrierFreqMtilde_radicand_pos hsurv hκ)

/-- Squared frequency identity for `barrierFreqMtilde` when `\kappa > 0`. -/
theorem barrierFreqMtilde_sq {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) :
    barrierFreqMtilde P κ ^ 2 = 2 * κ * P.μ * (P.uTilde - P.equilDensity) *
      ((P.lam / (P.Γ * P.uB)) * (P.uOver - P.uUnder) +
        Real.log (P.uOver * P.lam / (P.Γ * P.uB))) := by
  rw [barrierFreqMtilde_def, Real.sq_sqrt (barrierFreqMtilde_radicand_pos hsurv hκ).le]

/-- Explicit survival shell-thickness lower bound `\delta_1(P, C, \kappa, s_0)`. -/
def deltaOne (P : AngiogenesisParams) (C κ s₀ : ℝ) : ℝ :=
  let δ₀ := deltaZero P C κ; let Mt := barrierFreqMtilde P κ
  let num := κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)
  let t4 := (1 / (2 * Mt)) * Real.sqrt ((P.uUnder - P.uTilde) / (4 * P.uUnder))
  let d5 := C * (num + κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
    κ * C * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
    4 * P.Γ * P.uB * Mt ^ 2 / P.lam)
  let d6 := C * (κ * P.μ * (P.uTilde - P.equilDensity) * (3 * P.uOver + 2 * P.uUnder +
    C * (3 * P.uOver + 4 * P.uUnder) + C ^ 2 * (P.uOver + P.uUnder)) +
    4 * P.Γ * P.uB * Mt ^ 2 / P.lam)
  min (min (min (δ₀ / 4) ((s₀ - P.ε) / 2)) (min (1 / Mt) t4))
    (min ((1 / (2 * Mt)) * Real.sqrt (num / d5)) ((1 / (2 * Mt)) * Real.sqrt (num / d6)))

/-- Explicit formula for `deltaOne`. -/
theorem deltaOne_def (P : AngiogenesisParams) (C κ s₀ : ℝ) :
    deltaOne P C κ s₀ =
      let δ₀ := deltaZero P C κ; let Mt := barrierFreqMtilde P κ
      let num := κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)
      let t4 := (1 / (2 * Mt)) * Real.sqrt ((P.uUnder - P.uTilde) / (4 * P.uUnder))
      let d5 := C * (num + κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
        κ * C * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
        4 * P.Γ * P.uB * Mt ^ 2 / P.lam)
      let d6 := C * (κ * P.μ * (P.uTilde - P.equilDensity) * (3 * P.uOver + 2 * P.uUnder +
        C * (3 * P.uOver + 4 * P.uUnder) + C ^ 2 * (P.uOver + P.uUnder)) +
        4 * P.Γ * P.uB * Mt ^ 2 / P.lam)
      min (min (min (δ₀ / 4) ((s₀ - P.ε) / 2)) (min (1 / Mt) t4))
        (min ((1 / (2 * Mt)) * Real.sqrt (num / d5))
          ((1 / (2 * Mt)) * Real.sqrt (num / d6))) := by
  unfold deltaOne; rfl

/-- Strict positivity `\delta_1 > 0` when `\Gamma u_B / \lambda < \widetilde u < \underline u <
\overline u`, `C > 0`, `\kappa > 0`, and `s_0 > \varepsilon`. -/
theorem deltaOne_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ s₀ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hs₀ : P.ε < s₀) : 0 < deltaOne P C κ s₀ := by
  rw [deltaOne_def]; dsimp only
  have := deltaZero_pos hsurv hC hκ; have := barrierFreqMtilde_pos hsurv hκ
  have := sub_pos.mpr hs₀; have := P.μ_pos; have := P.Γ_pos; have := P.uB_pos; have := P.lam_pos
  have := P.uUnder_pos; have := P.uOver_pos; have := hsurv.uTilde_sub_equilDensity_pos
  have := hsurv.uUnder_sub_uTilde_pos; have := hsurv.uOver_sub_uUnder_pos
  have := hsurv.uOver_sub_uTilde_pos
  refine lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) ?_))
    (lt_min ?_ ?_) <;> exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))

/-- Initial-margin bound `\delta_1(P, C, \kappa, s_0) \le (s_0 - \varepsilon) / 2`. -/
theorem deltaOne_le_half_sub (P : AngiogenesisParams) (C κ s₀ : ℝ) :
    deltaOne P C κ s₀ ≤ (s₀ - P.ε) / 2 := by
  rw [deltaOne_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))

private theorem deltaOne_le_quarter_deltaZero (P : AngiogenesisParams) (C κ s₀ : ℝ) :
    deltaOne P C κ s₀ ≤ deltaZero P C κ / 4 := by
  rw [deltaOne_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))

private theorem continuousOn_inv_two_mtilde_sqrt_div {P : AngiogenesisParams}
    (hsurv : P.HasSurvivalRegime) {num den : ℝ → ℝ} (hnum : ContinuousOn num (Ioi 0))
    (hden : ContinuousOn den (Ioi 0)) (hden_ne : ∀ κ ∈ Ioi (0 : ℝ), den κ ≠ 0) :
    ContinuousOn (fun κ ↦ (1 / (2 * barrierFreqMtilde P κ)) * Real.sqrt (num κ / den κ))
      (Ioi 0) := by
  have hMt : ContinuousOn (fun κ ↦ barrierFreqMtilde P κ) (Ioi 0) := by
    simp only [barrierFreqMtilde_def]; fun_prop
  exact (continuousOn_const.div (continuousOn_const.mul hMt)
    fun κ hκ ↦ mul_ne_zero two_ne_zero (barrierFreqMtilde_pos hsurv hκ).ne').mul
    (hnum.div hden hden_ne).sqrt

/-- Continuity of `\kappa \mapsto \delta_1(P, C, \kappa, s_0)` on `(0, +\infty)`. -/
theorem continuousOn_deltaOne {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C : ℝ} (hC : 0 < C) (s₀ : ℝ) : ContinuousOn (fun κ ↦ deltaOne P C κ s₀) (Ioi 0) := by
  have hMt_cont : ContinuousOn (fun κ ↦ barrierFreqMtilde P κ) (Ioi 0) := by
    simp only [barrierFreqMtilde_def]; fun_prop
  have := P.μ_pos; have := P.Γ_pos; have := P.uB_pos; have := P.lam_pos
  have := P.uUnder_pos; have := P.uOver_pos; have := hsurv.uTilde_sub_equilDensity_pos
  have := hsurv.uOver_sub_uUnder_pos; have := hsurv.uOver_sub_uTilde_pos; simp only [deltaOne_def]
  refine (((((continuousOn_deltaZero hsurv hC).div_const 4).inf continuousOn_const).inf
    (ContinuousOn.inf (continuousOn_const.div hMt_cont
      fun κ hκ ↦ (barrierFreqMtilde_pos hsurv hκ).ne')
      (continuousOn_inv_two_mtilde_sqrt_div hsurv continuousOn_const continuousOn_const
        fun _ _ ↦ by positivity))).inf (ContinuousOn.inf ?_ ?_)) <;>
  · refine continuousOn_inv_two_mtilde_sqrt_div hsurv (by fun_prop)
      (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun κ : ℝ ↦ _) (Ioi 0)).add
        ((continuousOn_const.mul (hMt_cont.pow 2)).div_const _))) fun κ hκ ↦ ?_
    have hκ_pos : 0 < κ := hκ; have hMt := barrierFreqMtilde_pos hsurv hκ; positivity

/-- Because `2 \delta_1 < \delta_0`, the outer tumor radius `s(t)` repeatedly exceeds
`\varepsilon + 2 \delta_1` at arbitrarily large times. -/
theorem exists_gt_eps_add_two_deltaOne {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hC : IsHyperbolicTaylorConst C) :
    ∀ t > 0, ∃ t₁ > t, P.ε + 2 * deltaOne P C κ (s 0) < s t₁ := fun t ht ↦ by
  obtain ⟨t₁, ht₁, hgt⟩ := proposition_4_1 hsurv hinit hsol hC t ht
  exact ⟨t₁, ht₁, by linarith [deltaZero_pos hsurv hC.1 hsol.κ_pos,
    deltaOne_le_quarter_deltaZero P C κ (s 0)]⟩

/-! ### Hyperbolic remainder bounds and time-dependent subsolution inequalities -/

private theorem one_half_lt_of_isHyperbolicTaylorConst {C : ℝ} (hC : IsHyperbolicTaylorConst C) :
    1 / 2 < C := by
  have h1 := (abs_le.mp (hC.2 1 ⟨zero_lt_one, le_rfl⟩).2.1).2
  have hexp_neg : (5 : ℝ) / 14 < Real.exp (-1) := by
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (Real.exp_pos 1)
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 28 / 10))
    norm_num at hinv; exact hinv
  have hexp_pos : (27 : ℝ) / 10 < Real.exp 1 :=
    lt_trans (by norm_num : (27 : ℝ) / 10 < 2.7182818283) Real.exp_one_gt_d9
  rw [Real.cosh_eq] at h1; linarith

private theorem sinh_ge_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : η - C * η ^ 3 ≤ Real.sinh η := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).1).1]]
private theorem sinh_le_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : Real.sinh η ≤ η + C * η ^ 3 := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).1).2]]
private theorem cosh_ge_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : 1 - C * η ^ 2 ≤ Real.cosh η := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).2.1).1]]
private theorem cosh_le_taylor {C η : ℝ} (h : IsHyperbolicTaylorConst C) (h0 : 0 ≤ η)
    (h1 : η ≤ 1) : Real.cosh η ≤ 1 + C * η ^ 2 := by
  rcases eq_or_lt_of_le h0 with rfl | p <;> [simp; linarith [(abs_le.mp (h.2 η ⟨p, h1⟩).2.1).2]]

private theorem mul_sq_le_of_le_half_inv_sqrt {M δ A D : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hD : 0 < D) (hle : δ ≤ (1 / (2 * M)) * Real.sqrt (A / D)) :
    D * (M ^ 2 * δ ^ 2) ≤ A / 4 := by
  have hsq := mul_self_le_mul_self hδ hle
  rw [← sq, show ((1 / (2 * M)) * Real.sqrt (A / D)) * ((1 / (2 * M)) * Real.sqrt (A / D)) =
      (1 / (4 * M ^ 2)) * (Real.sqrt (A / D) * Real.sqrt (A / D)) by ring,
    Real.mul_self_sqrt (div_nonneg hA hD.le)] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hD.le (sq_nonneg M))
  have hc : D * M ^ 2 * ((1 / (4 * M ^ 2)) * (A / D)) = A / 4 := by field_simp [hM.ne', hD.ne']
  linarith [show D * M ^ 2 * δ ^ 2 = D * (M ^ 2 * δ ^ 2) by ring]

private theorem deltaZero_t3_sq_bound {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) :
    C * (P.uOver + P.uUnder - P.equilDensity) *
      (barrierFreqM P κ ^ 2 * deltaZero P C κ ^ 2) ≤ (P.uUnder - P.uTilde) / 4 := by
  have hc1 : 0 < P.uOver + P.uUnder - P.equilDensity := by
    linarith [hsurv.uOver_sub_equilDensity_pos, P.uUnder_pos]
  have hsq := mul_sq_le_of_le_half_inv_sqrt (barrierFreqM_pos hsurv hκ)
    (deltaZero_pos hsurv hC hκ).le (mul_nonneg hsurv.uUnder_sub_uTilde_pos.le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)))) (mul_pos hC hc1)
    (by rw [deltaZero_def]; exact (min_le_left _ _).trans <|
      (min_le_right _ _).trans (min_le_left _ _))
  linarith [mul_le_of_le_one_right hsurv.uUnder_sub_uTilde_pos.le
    (by linarith [Real.exp_pos (-1)] : 1 - Real.exp (-1) ≤ 1)]

private theorem deltaOne_t4_sq_bound {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ s₀ : ℝ} (hMt : 0 < barrierFreqMtilde P κ) (hδ₁_nn : 0 ≤ deltaOne P C κ s₀) :
    4 * P.uUnder * (barrierFreqMtilde P κ ^ 2 * deltaOne P C κ s₀ ^ 2) ≤
      (P.uUnder - P.uTilde) / 4 :=
  mul_sq_le_of_le_half_inv_sqrt hMt hδ₁_nn hsurv.uUnder_sub_uTilde_pos.le
    (mul_pos (by norm_num) P.uUnder_pos) (by
      rw [deltaOne_def]
      exact (min_le_left _ _).trans <| (min_le_right _ _).trans (min_le_right _ _))

private theorem mtilde_sq_decomp {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ : 0 < κ) :
    barrierFreqMtilde P κ ^ 2 =
      (2 / P.equilDensity) * (κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)) +
      2 * κ * P.μ * (P.uTilde - P.equilDensity) * Real.log (P.uOver / P.equilDensity) := by
  rw [barrierFreqMtilde_sq hsurv hκ, uOver_mul_lam_div_eq_div_equilDensity,
    AngiogenesisParams.equilDensity_def]; field_simp [P.Γ_pos.ne', P.uB_pos.ne', P.lam_pos.ne']

private theorem two_num_lt_gamma_uB_mtilde_sq_div_lam {P : AngiogenesisParams}
    (hsurv : P.HasSurvivalRegime) {κ : ℝ} (hκ : 0 < κ) :
    2 * (κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)) <
      P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam := by
  let num := κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)
  have hE := P.equilDensity_pos
  have hlog := uOver_mul_lam_div_eq_div_equilDensity P ▸ log_uOver_div_equilDensity_pos hsurv
  have hextra : 0 < P.equilDensity *
      (2 * κ * P.μ * (P.uTilde - P.equilDensity) * Real.log (P.uOver / P.equilDensity)) := by
    have := P.μ_pos; have := hsurv.uTilde_sub_equilDensity_pos; positivity
  rw [show P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam = P.equilDensity *
      barrierFreqMtilde P κ ^ 2 by rw [AngiogenesisParams.equilDensity_def]; ring,
    mtilde_sq_decomp hsurv hκ]
  have h2 : P.equilDensity * ((2 / P.equilDensity) * num) = 2 * num := by field_simp [hE.ne']
  dsimp only [num] at h2; nlinarith

private def step2FreqMhat (P : AngiogenesisParams) (κ : ℝ) : ℝ :=
  Real.sqrt (P.lam + barrierFreqMtilde P κ ^ 2)
private theorem step2FreqMhat_pos (P : AngiogenesisParams) (κ : ℝ) : 0 < step2FreqMhat P κ :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg P.lam_pos (sq_nonneg _))
private theorem step2FreqMhat_sq (P : AngiogenesisParams) (κ : ℝ) :
    step2FreqMhat P κ ^ 2 = P.lam + barrierFreqMtilde P κ ^ 2 :=
  Real.sq_sqrt (add_pos_of_pos_of_nonneg P.lam_pos (sq_nonneg _)).le

private theorem step2_smallness_bounds {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ s₀ δ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ 2 * deltaOne P C κ s₀) :
    step2FreqMhat P κ ^ 2 * δ ^ 2 < 1 / 2 ∧
      step2FreqMhat P κ * δ ≤ 1 ∧ C * (step2FreqMhat P κ ^ 2 * δ ^ 2) ≤ 1 := by
  have hM := barrierFreqM_pos hsurv hκ; have hMt := barrierFreqMtilde_pos hsurv hκ
  have hδ₁_le_δ₀ := deltaOne_le_quarter_deltaZero P C κ s₀
  have hδ₀_le_invM : deltaZero P C κ ≤ 1 / barrierFreqM P κ := by
    rw [deltaZero_def]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hMδ_le_half : barrierFreqM P κ * δ ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * barrierFreqM P κ) := by
      linarith [div_le_div_of_nonneg_right hδ₀_le_invM zero_le_two,
        show (1 / barrierFreqM P κ) / 2 = 1 / (2 * barrierFreqM P κ) by ring]
    have hm := mul_le_mul_of_nonneg_left h1 hM.le
    linarith [show barrierFreqM P κ * (1 / (2 * barrierFreqM P κ)) = 1 / 2 by field_simp [hM.ne']]
  have hlam_lt : P.lam < barrierFreqM P κ ^ 2 := sub_pos.mp (barrierFreqM_sq_sub_lam_pos hsurv hκ)
  have hlam_sq : P.lam * δ ^ 2 < 1 / 4 := by
    nlinarith [pow_le_pow_left₀ (mul_pos hM hδ_pos).le hMδ_le_half 2, sq_pos_of_pos hδ_pos]
  have hδ₁_nn : 0 ≤ deltaOne P C κ s₀ := by linarith
  have hδ2_le4 : δ ^ 2 ≤ 4 * deltaOne P C κ s₀ ^ 2 := by
    nlinarith [pow_le_pow_left₀ hδ_pos.le hδ_le 2]
  have hMt_sq : barrierFreqMtilde P κ ^ 2 * δ ^ 2 < 1 / 4 := by
    have ht4 := deltaOne_t4_sq_bound hsurv hMt hδ₁_nn
    have hmul := mul_le_mul_of_nonneg_left hδ2_le4
      (mul_nonneg P.uUnder_pos.le (sq_nonneg (barrierFreqMtilde P κ)))
    exact lt_of_mul_lt_mul_left (by linarith [P.uTilde_pos]) P.uUnder_pos.le
  have hMhat_sq_lt : step2FreqMhat P κ ^ 2 * δ ^ 2 < 1 / 2 := by rw [step2FreqMhat_sq]; linarith
  have hMhat_le_one : step2FreqMhat P κ * δ ≤ 1 := by nlinarith [step2FreqMhat_pos P κ]
  have hCM_le : C * (P.lam * δ ^ 2) ≤ 1 / 4 := by
    have hc1 : 0 < P.uOver + P.uUnder - P.equilDensity := by
      linarith [hsurv.uOver_sub_equilDensity_pos, P.uUnder_pos]
    have ht3 := deltaZero_t3_sq_bound hsurv hC hκ
    have hCδ₀ : C * (barrierFreqM P κ ^ 2 * deltaZero P C κ ^ 2) ≤ 1 / 4 :=
      le_of_mul_le_mul_right (a := P.uOver + P.uUnder - P.equilDensity)
        (by nlinarith [P.uOver_pos, hsurv.1]) hc1
    have hδ2 : δ ^ 2 ≤ deltaZero P C κ ^ 2 := pow_le_pow_left₀ hδ_pos.le (by linarith) 2
    have hm1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hlam_lt.le (sq_nonneg δ)) hC.le
    have hm2 := mul_le_mul_of_nonneg_left hδ2 (mul_nonneg hC.le (sq_nonneg (barrierFreqM P κ)))
    linarith
  have hCMt_le : C * (barrierFreqMtilde P κ ^ 2 * δ ^ 2) ≤ 1 / 2 := by
    let num := κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)
    let X := κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder)
    have hnum_pos : 0 < num := by
      have := P.μ_pos; have := hsurv.uTilde_sub_equilDensity_pos
      have := hsurv.uOver_sub_uUnder_pos; positivity
    have hX : 0 ≤ X := by
      have := P.μ_pos; have := hsurv.uOver_sub_uTilde_pos
      have := P.uOver_pos; have := P.uUnder_pos; positivity
    let d5 := C * (num + X + κ * C * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
      4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam)
    have hd5_gt : 8 * C * num < d5 := by
      have hgam := two_num_lt_gamma_uB_mtilde_sq_div_lam hsurv hκ
      have h4G : 4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam =
          4 * (P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam) := by ring
      have hlt : 8 * num < num + X + κ * C * P.μ * (P.uOver - P.uTilde) *
          (2 * P.uOver + 3 * P.uUnder) + 4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam := by
        linarith [mul_nonneg hC.le hX, h4G, show κ * C * P.μ * (P.uOver - P.uTilde) *
          (2 * P.uOver + 3 * P.uUnder) = C * X by dsimp only [X]; ring]
      exact (show 8 * C * num = C * (8 * num) by ring) ▸ mul_lt_mul_of_pos_left hlt hC
    have hd5_pos : 0 < d5 := lt_trans (by positivity) hd5_gt
    have ht5 : d5 * (barrierFreqMtilde P κ ^ 2 * deltaOne P C κ s₀ ^ 2) ≤ num / 4 := by
      refine mul_sq_le_of_le_half_inv_sqrt hMt hδ₁_nn hnum_pos.le hd5_pos ?_
      rw [deltaOne_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 : d5 * (barrierFreqMtilde P κ ^ 2 * δ ^ 2) ≤ num := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hδ2_le4 (sq_nonneg (barrierFreqMtilde P κ))) hd5_pos.le
      linarith [show d5 * (barrierFreqMtilde P κ ^ 2 * (4 * deltaOne P C κ s₀ ^ 2)) =
        4 * (d5 * (barrierFreqMtilde P κ ^ 2 * deltaOne P C κ s₀ ^ 2)) by ring]
    have h3 : (8 * C * num) * (barrierFreqMtilde P κ ^ 2 * δ ^ 2) ≤ num :=
      (mul_le_mul_of_nonneg_right hd5_gt.le (by positivity)).trans h2
    exact le_of_mul_le_mul_left (a := 8 * num) (by linarith) (by positivity)
  refine ⟨hMhat_sq_lt, hMhat_le_one, ?_⟩; rw [step2FreqMhat_sq]; nlinarith

private def step2BarrierV (Mhat : ℝ) (uOverT uUnderT s : ℝ → ℝ) (ε r t : ℝ) : ℝ :=
  (uOverT t * Real.sinh (Mhat * (r - ε)) + uUnderT t * Real.sinh (Mhat * (s t - r))) /
    Real.sinh (Mhat * (s t - ε))

private theorem step2BarrierV_eps {Mhat : ℝ} (hM : 0 < Mhat) {uOverT uUnderT s : ℝ → ℝ}
    {ε t : ℝ} (hst : ε < s t) : step2BarrierV Mhat uOverT uUnderT s ε ε t = uUnderT t := by
  unfold step2BarrierV; have hsh := (Real.sinh_pos_iff.mpr (mul_pos hM (sub_pos.mpr hst))).ne'
  rw [sub_self, mul_zero, Real.sinh_zero, mul_zero, zero_add, mul_div_cancel_right₀ _ hsh]

private theorem step2BarrierV_outer {Mhat : ℝ} (hM : 0 < Mhat) {uOverT uUnderT s : ℝ → ℝ}
    {ε t : ℝ} (hst : ε < s t) : step2BarrierV Mhat uOverT uUnderT s ε (s t) t = uOverT t := by
  unfold step2BarrierV; have hsh := (Real.sinh_pos_iff.mpr (mul_pos hM (sub_pos.mpr hst))).ne'
  rw [sub_self, mul_zero, Real.sinh_zero, mul_zero, add_zero, mul_div_cancel_right₀ _ hsh]

private theorem contDiff_r_step2BarrierV (Mhat : ℝ) (uOverT uUnderT s : ℝ → ℝ) (ε t : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (fun r ↦ step2BarrierV Mhat uOverT uUnderT s ε r t) := by
  unfold step2BarrierV
  exact ((contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))))).div_const _

private theorem step2BarrierV_ode (Mhat : ℝ) (uOverT uUnderT s : ℝ → ℝ) (ε r t : ℝ) :
    deriv (deriv (fun ρ ↦ step2BarrierV Mhat uOverT uUnderT s ε ρ t)) r =
      Mhat ^ 2 * step2BarrierV Mhat uOverT uUnderT s ε r t := by
  have hd1 : deriv (fun ρ ↦ step2BarrierV Mhat uOverT uUnderT s ε ρ t) = fun x ↦
      (uOverT t * Mhat * Real.cosh (Mhat * (x - ε)) -
        uUnderT t * Mhat * Real.cosh (Mhat * (s t - x))) / Real.sinh (Mhat * (s t - ε)) := by
    funext x; unfold step2BarrierV
    have h1 := ((((hasDerivAt_id' x).sub_const ε).const_mul Mhat).sinh.congr_deriv
      (by ring : Real.cosh (Mhat * (x - ε)) * (Mhat * 1) =
        Mhat * Real.cosh (Mhat * (x - ε)))).const_mul (uOverT t)
    have h2 := ((((hasDerivAt_id' x).const_sub (s t)).const_mul Mhat).sinh.congr_deriv
      (by ring : Real.cosh (Mhat * (s t - x)) * (Mhat * -1) =
        -Mhat * Real.cosh (Mhat * (s t - x)))).const_mul (uUnderT t)
    exact (((h1.add h2).div_const _).congr_deriv (by ring)).deriv
  have hc1 := (((hasDerivAt_id' r).sub_const ε).const_mul Mhat).cosh.congr_deriv
    (by ring : Real.sinh (Mhat * (r - ε)) * (Mhat * 1) = Mhat * Real.sinh (Mhat * (r - ε)))
  have hc2 := (((hasDerivAt_id' r).const_sub (s t)).const_mul Mhat).cosh.congr_deriv
    (by ring : Real.sinh (Mhat * (s t - r)) * (Mhat * -1) = -Mhat * Real.sinh (Mhat * (s t - r)))
  have hd2 : HasDerivAt (fun x ↦ (uOverT t * Mhat * Real.cosh (Mhat * (x - ε)) -
      uUnderT t * Mhat * Real.cosh (Mhat * (s t - x))) / Real.sinh (Mhat * (s t - ε)))
      ((uOverT t * Mhat * (Mhat * Real.sinh (Mhat * (r - ε))) -
        uUnderT t * Mhat * (-Mhat * Real.sinh (Mhat * (s t - r)))) /
        Real.sinh (Mhat * (s t - ε))) r :=
    ((hc1.const_mul (uOverT t * Mhat)).sub (hc2.const_mul (uUnderT t * Mhat))).div_const _
  rw [hd1, hd2.deriv]; unfold step2BarrierV; ring

private theorem hasDerivAt_t_step2BarrierV {Mhat : ℝ} {uOverT uUnderT s : ℝ → ℝ}
    {N_over N_under ε r t : ℝ} (hOver : HasDerivAt uOverT (N_over * uOverT t) t)
    (hUnder : HasDerivAt uUnderT (N_under * uUnderT t) t)
    (hs : DifferentiableAt ℝ s t) (hsh : Real.sinh (Mhat * (s t - ε)) ≠ 0) :
    HasDerivAt (fun τ ↦ step2BarrierV Mhat uOverT uUnderT s ε r τ)
      ((N_over * uOverT t * Real.sinh (Mhat * (r - ε)) +
          N_under * uUnderT t * Real.sinh (Mhat * (s t - r))) / Real.sinh (Mhat * (s t - ε)) +
        (Mhat * deriv s t / Real.sinh (Mhat * (s t - ε))) *
          (uUnderT t * Real.cosh (Mhat * (s t - r)) -
            (uOverT t * Real.sinh (Mhat * (r - ε)) + uUnderT t * Real.sinh (Mhat * (s t - r))) *
              (Real.cosh (Mhat * (s t - ε)) / Real.sinh (Mhat * (s t - ε))))) t := by
  unfold step2BarrierV
  have hnum := (hOver.mul_const (Real.sinh (Mhat * (r - ε)))).add
    (hUnder.mul ((hs.hasDerivAt.sub_const r).const_mul Mhat).sinh)
  exact (hnum.div ((hs.hasDerivAt.sub_const ε).const_mul Mhat).sinh hsh).congr_deriv
    (by simp only [Pi.add_apply, Pi.mul_apply]; field_simp [hsh]; ring)

private theorem step2BarrierV_lower_bound {Mhat : ℝ} (hM : 0 < Mhat)
    {uOverT uUnderT s : ℝ → ℝ} {ε r t : ℝ} (hst : ε < s t)
    (hMδ : Mhat * (s t - ε) ≤ 1) (hr : r ∈ Icc ε (s t))
    (huUnder_nn : 0 ≤ uUnderT t) (hu_ord : uUnderT t ≤ uOverT t) :
    uUnderT t * (1 - Mhat ^ 2 * (s t - ε) ^ 2 / 4) ≤
      step2BarrierV Mhat uOverT uUnderT s ε r t := by
  let δ := s t - ε; have hL_pos : 0 < Mhat * δ := mul_pos hM (sub_pos.mpr hst)
  have hhalf_pos : 0 < Mhat * δ / 2 := half_pos hL_pos
  have hsum_sh : Real.sinh (Mhat * (r - ε)) + Real.sinh (Mhat * (s t - r)) =
      2 * Real.sinh (Mhat * δ / 2) * Real.cosh (Mhat * (2 * r - s t - ε) / 2) := by
    have h := sinh_add_sinh (Mhat * (r - ε)) (Mhat * (s t - r))
    rwa [show (Mhat * (r - ε) + Mhat * (s t - r)) / 2 = Mhat * δ / 2 by dsimp [δ]; ring,
      show (Mhat * (r - ε) - Mhat * (s t - r)) / 2 = Mhat * (2 * r - s t - ε) / 2 by ring] at h
  have hden_sh : Real.sinh (Mhat * δ) = 2 * Real.sinh (Mhat * δ / 2) * Real.cosh (Mhat * δ / 2) :=
    by simpa using sinh_add_sinh (Mhat * δ) 0
  have hcosh_pos : 0 < Real.cosh (Mhat * δ / 2) := Real.cosh_pos _
  have hquot_ge : (Real.cosh (Mhat * δ / 2))⁻¹ ≤
      (Real.sinh (Mhat * (r - ε)) + Real.sinh (Mhat * (s t - r))) / Real.sinh (Mhat * δ) := by
    rw [hsum_sh, hden_sh, mul_div_mul_left _ _
      (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr hhalf_pos)).ne', ← one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_cosh _) hcosh_pos.le
  have hcosh_le : Real.cosh (Mhat * δ / 2) ≤ 1 + Mhat ^ 2 * δ ^ 2 / 4 := by
    linarith [cosh_le_taylor isHyperbolicTaylorConst_one hhalf_pos.le (by linarith),
      show 1 * (Mhat * δ / 2) ^ 2 = Mhat ^ 2 * δ ^ 2 / 4 by ring]
  have hpos_rhs : 0 < 1 + Mhat ^ 2 * δ ^ 2 / 4 := by positivity
  have hinv_ge : 1 - Mhat ^ 2 * δ ^ 2 / 4 ≤ (Real.cosh (Mhat * δ / 2))⁻¹ :=
    (by rw [← one_div, le_div_iff₀ hpos_rhs]; nlinarith [sq_nonneg (Mhat ^ 2 * δ ^ 2 / 4)] :
        1 - Mhat ^ 2 * δ ^ 2 / 4 ≤ (1 + Mhat ^ 2 * δ ^ 2 / 4)⁻¹).trans
      ((inv_le_inv₀ hpos_rhs hcosh_pos).mpr hcosh_le)
  have hsh_x_nn := Real.sinh_nonneg_iff.mpr (mul_nonneg hM.le (sub_nonneg.mpr hr.1))
  have hv_ge : uUnderT t *
      ((Real.sinh (Mhat * (r - ε)) + Real.sinh (Mhat * (s t - r))) / Real.sinh (Mhat * δ)) ≤
      step2BarrierV Mhat uOverT uUnderT s ε r t := by
    unfold step2BarrierV; dsimp only [δ]; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (Real.sinh_pos_iff.mpr hL_pos).le
  exact (mul_le_mul_of_nonneg_left (hinv_ge.trans hquot_ge) huUnder_nn).trans hv_ge

private theorem quad_sum_le {a b x y δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 < δ) (hxy : x + y = δ) :
    b * y ^ 2 + (a * x + b * y) * δ + (a * x ^ 3 + b * y ^ 3) / δ ≤ (2 * a + 3 * b) * δ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy (by linarith : y ≤ δ) 2) hb
  have h2 := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith : x ≤ δ) ha)
    (mul_le_mul_of_nonneg_left (by linarith : y ≤ δ) hb)) hδ.le
  have h3 : (a * x ^ 3 + b * y ^ 3) / δ ≤ (a + b) * δ ^ 2 := (div_le_iff₀ hδ).mpr <| by
    have hm := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith : x ≤ δ) 3) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy (by linarith : y ≤ δ) 3) hb)
    linarith [mul_le_mul_of_nonneg_right hm hδ.le]
  linarith

private theorem step2_bracket_pos_le {C M a b x y δ : ℝ} (hC : IsHyperbolicTaylorConst C)
    (hM : 0 < M) (hb : 0 ≤ b) (hab : b ≤ a) (hx : 0 < x) (hy : 0 < y) (hxy : x + y = δ)
    (hMδ : M * δ ≤ 1) (hCMδ2 : C * (M ^ 2 * δ ^ 2) ≤ 1) :
    b * Real.cosh (M * y) - (a * Real.sinh (M * x) + b * Real.sinh (M * y)) *
      (Real.cosh (M * δ) / Real.sinh (M * δ)) ≤ C * (2 * a + 3 * b) * (M ^ 2 * δ ^ 2) := by
  have ha : 0 ≤ a := hb.trans hab; have hδ : 0 < δ := by linarith
  have hMδ_pos := mul_pos hM hδ
  have hMx : M * x ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  have hMy : M * y ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  let S_low := a * (M * x - C * (M * x) ^ 3) + b * (M * y - C * (M * y) ^ 3)
  have hterm_nn (z : ℝ) (hz : 0 ≤ z) (hzδ : z ≤ δ) : 0 ≤ M * z - C * (M * z) ^ 3 := by
    have hCz := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzδ 2)
      (sq_nonneg M)) hC.1.le).trans hCMδ2
    nlinarith [mul_nonneg hM.le hz]
  have hS_low_nn : 0 ≤ S_low := add_nonneg (mul_nonneg ha (hterm_nn x hx.le (by linarith)))
    (mul_nonneg hb (hterm_nn y hy.le (by linarith)))
  have hS_le : S_low ≤ a * Real.sinh (M * x) + b * Real.sinh (M * y) := add_le_add
    (mul_le_mul_of_nonneg_left (sinh_ge_taylor hC (mul_nonneg hM.le hx.le) hMx) ha)
    (mul_le_mul_of_nonneg_left (sinh_ge_taylor hC (mul_nonneg hM.le hy.le) hMy) hb)
  have hcoth_ge : (M * δ)⁻¹ - C * (M * δ) ≤ Real.cosh (M * δ) / Real.sinh (M * δ) := by
    linarith [(abs_le.mp (hC.2 (M * δ) ⟨hMδ_pos, hMδ⟩).2.2.2).1]
  have hprod_S := (mul_le_mul_of_nonneg_left hcoth_ge hS_low_nn).trans (mul_le_mul_of_nonneg_right
    hS_le (div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.mpr hMδ_pos).le))
  have hcy := mul_le_mul_of_nonneg_left (cosh_le_taylor hC (mul_nonneg hM.le hy.le) hMy) hb
  have hB_alg : b * (1 + C * (M * y) ^ 2) - S_low * ((M * δ)⁻¹ - C * (M * δ)) =
      -(a - b) * x / δ +
      C * M ^ 2 * (b * y ^ 2 + (a * x + b * y) * δ + (a * x ^ 3 + b * y ^ 3) / δ) -
      C ^ 2 * M ^ 4 * (a * x ^ 3 + b * y ^ 3) * δ := by
    dsimp only [S_low]; field_simp [hM.ne', hδ.ne']; rw [← hxy]; ring
  have hlin_np : -(a - b) * x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hδ.le
  have hrem_nn : 0 ≤ C ^ 2 * M ^ 4 * (a * x ^ 3 + b * y ^ 3) * δ := by positivity
  have hq_mul := mul_le_mul_of_nonneg_left (quad_sum_le ha hb hx.le hy.le hδ hxy)
    (mul_nonneg hC.1.le (sq_nonneg M))
  have hB_eq := sub_le_sub hcy hprod_S
  linarith [show C * M ^ 2 * ((2 * a + 3 * b) * δ ^ 2) =
    C * (2 * a + 3 * b) * (M ^ 2 * δ ^ 2) by ring]

private theorem step2_bracket_neg_le {C M a b x y δ : ℝ} (hC : IsHyperbolicTaylorConst C)
    (hM : 0 < M) (hb : 0 ≤ b) (hab : b ≤ a) (hx : 0 < x) (hy : 0 < y) (hxy : x + y = δ)
    (hMδ : M * δ ≤ 1) :
    -b * Real.cosh (M * y) + (a * Real.sinh (M * x) + b * Real.sinh (M * y)) *
      (Real.cosh (M * δ) / Real.sinh (M * δ)) ≤
      (a - b) + C * (2 * a + 3 * b) * (M ^ 2 * δ ^ 2) +
        C ^ 2 * (a + b) * (M ^ 2 * δ ^ 2) ^ 2 := by
  have ha : 0 ≤ a := hb.trans hab; have hδ : 0 < δ := by linarith
  have hMδ_pos := mul_pos hM hδ
  have hMx : M * x ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  have hMy : M * y ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith) hM.le).trans hMδ
  let S_high := a * (M * x + C * (M * x) ^ 3) + b * (M * y + C * (M * y) ^ 3)
  have hS_true_nn : 0 ≤ a * Real.sinh (M * x) + b * Real.sinh (M * y) :=
    add_nonneg (mul_nonneg ha (Real.sinh_pos_iff.mpr (mul_pos hM hx)).le)
      (mul_nonneg hb (Real.sinh_pos_iff.mpr (mul_pos hM hy)).le)
  have hS_le : a * Real.sinh (M * x) + b * Real.sinh (M * y) ≤ S_high := add_le_add
    (mul_le_mul_of_nonneg_left (sinh_le_taylor hC (mul_nonneg hM.le hx.le) hMx) ha)
    (mul_le_mul_of_nonneg_left (sinh_le_taylor hC (mul_nonneg hM.le hy.le) hMy) hb)
  have hcoth_le : Real.cosh (M * δ) / Real.sinh (M * δ) ≤ (M * δ)⁻¹ + C * (M * δ) := by
    linarith [(abs_le.mp (hC.2 (M * δ) ⟨hMδ_pos, hMδ⟩).2.2.2).2]
  have hprod_S := (mul_le_mul_of_nonneg_right hS_le
      (div_nonneg (Real.cosh_pos _).le (Real.sinh_pos_iff.mpr hMδ_pos).le)).trans
    (mul_le_mul_of_nonneg_left hcoth_le (hS_true_nn.trans hS_le))
  have hch_y : -b * Real.cosh (M * y) ≤ -b * (1 - C * (M * y) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left (cosh_ge_taylor hC (mul_nonneg hM.le hy.le) hMy) hb]
  have hB_alg : -b * (1 - C * (M * y) ^ 2) + S_high * ((M * δ)⁻¹ + C * (M * δ)) =
      (a - b) * x / δ +
      C * M ^ 2 * (b * y ^ 2 + (a * x + b * y) * δ + (a * x ^ 3 + b * y ^ 3) / δ) +
      C ^ 2 * M ^ 4 * (a * x ^ 3 + b * y ^ 3) * δ := by
    dsimp only [S_high]; field_simp [hM.ne', hδ.ne']; rw [← hxy]; ring
  have hlin_le : (a - b) * x / δ ≤ a - b := (div_le_iff₀ hδ).mpr (by nlinarith)
  have hq_mul := mul_le_mul_of_nonneg_left (quad_sum_le ha hb hx.le hy.le hδ hxy)
    (mul_nonneg hC.1.le (sq_nonneg M))
  have hcub : (a * x ^ 3 + b * y ^ 3) * δ ≤ (a + b) * δ ^ 4 := by
    have hm := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (by linarith : x ≤ δ) 3) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le (by linarith : y ≤ δ) 3) hb)
    linarith [mul_le_mul_of_nonneg_right hm hδ.le]
  have hcub_mul := mul_le_mul_of_nonneg_left hcub (mul_nonneg (sq_nonneg C) (pow_nonneg hM.le 4))
  linarith [show C * M ^ 2 * ((2 * a + 3 * b) * δ ^ 2) = C * (2 * a + 3 * b) * (M ^ 2 * δ ^ 2) by
      ring,
    show C ^ 2 * M ^ 4 * ((a + b) * δ ^ 4) = C ^ 2 * (a + b) * (M ^ 2 * δ ^ 2) ^ 2 by ring,
    show C ^ 2 * M ^ 4 * (a * x ^ 3 + b * y ^ 3) * δ =
      C ^ 2 * M ^ 4 * ((a * x ^ 3 + b * y ^ 3) * δ) by ring]

private theorem mul_inv_sinh_le {C M δ K q : ℝ} (hC : IsHyperbolicTaylorConst C)
    (hM : 0 < M) (hδ : 0 < δ) (hMδ : M * δ ≤ 1) (hK : 0 ≤ K) (hq : q ≤ K * δ) :
    M * q * (Real.sinh (M * δ))⁻¹ ≤ K * (1 + C * (M ^ 2 * δ ^ 2)) := by
  have hsh : 0 < Real.sinh (M * δ) := Real.sinh_pos_iff.mpr (mul_pos hM hδ)
  have hinv : (Real.sinh (M * δ))⁻¹ ≤ (M * δ)⁻¹ + C * (M * δ) := by
    linarith [(abs_le.mp (hC.2 (M * δ) ⟨mul_pos hM hδ, hMδ⟩).2.2.1).2]
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hq hM.le) hinv (inv_nonneg.mpr hsh.le)
    (mul_nonneg hM.le (mul_nonneg hK hδ.le))
  linarith [show M * (K * δ) * ((M * δ)⁻¹ + C * (M * δ)) = K * (1 + C * (M ^ 2 * δ ^ 2)) by
    field_simp [hM.ne', hδ.ne']]

private theorem step2_combined_quad_lt {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ s₀ δ K d : ℝ} (hC : IsHyperbolicTaylorConst C) (hκ : 0 < κ) (hs₀ : P.ε < s₀)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 2 * deltaOne P C κ s₀) (hK_nn : 0 ≤ K)
    (hd_ge : K + C * (4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam) ≤ d)
    (hδ₁_le : deltaOne P C κ s₀ ≤ (1 / (2 * barrierFreqMtilde P κ)) *
      Real.sqrt ((κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)) / d)) :
    (K + (κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)) / 2) *
      (step2FreqMhat P κ ^ 2 * δ ^ 2) <
        (κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)) + P.Γ * P.uB / 2 := by
  let num := κ * P.μ * (P.uTilde - P.equilDensity) * (P.uOver - P.uUnder)
  have hnum_pos : 0 < num := by
    have := P.μ_pos; have := hsurv.uTilde_sub_equilDensity_pos
    have := hsurv.uOver_sub_uUnder_pos; positivity
  have hC_half := one_half_lt_of_isHyperbolicTaylorConst hC
  have hgam := two_num_lt_gamma_uB_mtilde_sq_div_lam hsurv hκ
  have hMt := barrierFreqMtilde_pos hsurv hκ
  have hd_gt : K + num / 2 < d := by
    have h4G : 4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam =
        4 * (P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam) := by ring
    have h4 : 8 * num < 4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam := by linarith
    have h4C : 4 * num < C * (4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam) := by
      have hm := mul_lt_mul' hC_half.le h4 (by positivity) (by positivity); linarith
    linarith
  have hd_pos : 0 < d := lt_of_le_of_lt (by positivity) hd_gt
  have hsq_d := mul_sq_le_of_le_half_inv_sqrt hMt (deltaOne_pos hsurv hC.1 hκ hs₀).le
    hnum_pos.le hd_pos hδ₁_le
  have hδ2_lt : δ ^ 2 < 4 * deltaOne P C κ s₀ ^ 2 := by
    have := pow_lt_pow_left₀ hδ_lt hδ_pos.le (by norm_num : 2 ≠ 0); linarith
  have hpart1 : (K + num / 2) * (barrierFreqMtilde P κ ^ 2 * δ ^ 2) < num := by
    have hm1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hδ2_lt (sq_pos_of_pos hMt))
      (show 0 < K + num / 2 by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hd_gt.le
      (show 0 ≤ barrierFreqMtilde P κ ^ 2 * (4 * deltaOne P C κ s₀ ^ 2) by positivity)
    linarith [show d * (barrierFreqMtilde P κ ^ 2 * (4 * deltaOne P C κ s₀ ^ 2)) =
      4 * (d * (barrierFreqMtilde P κ ^ 2 * deltaOne P C κ s₀ ^ 2)) by ring]
  have hpart2 : (K + num / 2) * (P.lam * δ ^ 2) < P.Γ * P.uB / 2 := by
    have hmul := mul_lt_mul_of_pos_left hpart1 (div_pos P.lam_pos (sq_pos_of_pos hMt))
    rw [show (P.lam / barrierFreqMtilde P κ ^ 2) *
        ((K + num / 2) * (barrierFreqMtilde P κ ^ 2 * δ ^ 2)) =
        (K + num / 2) * (P.lam * δ ^ 2) by field_simp [hMt.ne']] at hmul
    refine hmul.trans ?_; rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hMt)]
    linarith [(lt_div_iff₀ P.lam_pos).mp hgam]
  rw [step2FreqMhat_sq]; nlinarith

/-! ### Core radial survival system and contradiction proof -/

private structure RadialSurvivalSystem (P : AngiogenesisParams) (κ : ℝ) (u : ℝ → ℝ → ℝ)
    (s : ℝ → ℝ) : Prop where
  κ_pos : 0 < κ
  ε_lt_s_zero : P.ε < s 0
  contDiffOn_s : ContDiffOn ℝ 1 s (Ici 0)
  eps_lt_s : ∀ t ≥ 0, P.ε < s t
  continuousOn_u : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (activeRadialClosedDomain P.ε s)
  contDiffAt_r_two : ∀ t > 0, ∀ r ∈ Ioo P.ε (s t), ContDiffAt ℝ 2 (fun ρ ↦ u ρ t) r
  differentiableAt_t : ∀ t > 0, ∀ r ∈ Ioo P.ε (s t), DifferentiableAt ℝ (fun τ ↦ u r τ) t
  pde_eq : ∀ t > 0, ∀ r ∈ Ioo P.ε (s t),
    κ * deriv (fun τ ↦ u r τ) t = deriv (deriv (fun ρ ↦ u ρ t)) r - P.lam * u r t + P.Γ * P.uB
  bc_inner : ∀ t ≥ 0, u P.ε t = P.uUnder
  bc_outer : ∀ t ≥ 0, u (s t) t = P.uOver
  u_lower : ∀ t ≥ 0, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t
  s_deriv_bounds : ∀ t > 0,
    -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ deriv s t ∧
    deriv s t ≤ P.μ * (P.uOver - P.uTilde) * (s t - P.ε)
  free_boundary_pos : ∀ t > 0,
    s t ^ 2 * deriv s t = P.μ * ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2

private theorem radialSurvivalSystem_of_radial {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    RadialSurvivalSystem P κ u s :=
  have hs_gt := eps_lt_radius hsurv hinit hsol
  { κ_pos := hsol.κ_pos, ε_lt_s_zero := hsol.ε_lt_s_zero, contDiffOn_s := hsol.contDiffOn_s
    eps_lt_s := hs_gt, continuousOn_u := hsol.continuousOn_u
    contDiffAt_r_two := hsol.contDiffAt_r_two, differentiableAt_t := hsol.differentiableAt_t
    pde_eq := hsol.pde_eq, bc_inner := fun t ht ↦ hsol.bc_inner t ht (hs_gt t ht)
    bc_outer := fun t ht ↦ hsol.bc_outer t ht (hs_gt t ht)
    u_lower := fun t ht r hr ↦ (radial_solution_bounds hsurv hinit hsol t ht r hr).1
    s_deriv_bounds := radius_deriv_bounds hsurv hinit hsol
    free_boundary_pos := fun t ht ↦ by
      have hfb := hsol.free_boundary t ht.le
      rwa [max_eq_left (hs_gt t ht.le).le, hsol.derivWithin_s_eq_deriv ht] at hfb }

private def expWall (E uEnd t₁ t₂ τ : ℝ) : ℝ :=
  E * Real.exp ((Real.log (uEnd / E) / (t₂ - t₁)) * (τ - t₁))

private theorem hasDerivAt_expWall (E uEnd t₁ t₂ τ : ℝ) :
    HasDerivAt (expWall E uEnd t₁ t₂)
      ((Real.log (uEnd / E) / (t₂ - t₁)) * expWall E uEnd t₁ t₂ τ) τ := by
  unfold expWall
  exact ((((hasDerivAt_id' τ).sub_const t₁).const_mul
    (Real.log (uEnd / E) / (t₂ - t₁))).exp.const_mul E).congr_deriv (by ring)

private theorem expWall_bounds {E uEnd t₁ t₂ τ : ℝ} (hE : 0 < E) (hEu : E < uEnd)
    (ht₁₂ : t₁ < t₂) (hτ : τ ∈ Icc t₁ t₂) :
    E ≤ expWall E uEnd t₁ t₂ τ ∧ expWall E uEnd t₁ t₂ τ ≤ uEnd ∧
      expWall E uEnd t₁ t₂ t₁ = E ∧ expWall E uEnd t₁ t₂ t₂ = uEnd := by
  have hspan : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  have hrate : 0 < Real.log (uEnd / E) / (t₂ - t₁) :=
    div_pos (Real.log_pos ((one_lt_div hE).mpr hEu)) hspan
  have h_end : expWall E uEnd t₁ t₂ t₂ = uEnd := by
    unfold expWall
    rw [div_mul_cancel₀ _ hspan.ne', Real.exp_log (div_pos (hE.trans hEu) hE),
      mul_div_cancel₀ _ hE.ne']
  refine ⟨?_, ?_, by unfold expWall; simp, h_end⟩
  · unfold expWall
    exact le_mul_of_one_le_right hE.le
      (Real.one_le_exp (mul_nonneg hrate.le (sub_nonneg.mpr hτ.1)))
  · refine (?_ : expWall E uEnd t₁ t₂ τ ≤ expWall E uEnd t₁ t₂ t₂).trans_eq h_end
    unfold expWall
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 t₁) hrate.le)) hE.le

private theorem step2_subsolution_pde_strict_neg {P : AngiogenesisParams} {κ : ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C t₁ t₂ : ℝ} (hsurv : P.HasSurvivalRegime)
    (hsys : RadialSurvivalSystem P κ u s) (hC : IsHyperbolicTaylorConst C)
    (ht₁_nn : 0 ≤ t₁) (ht₁₂ : t₁ < t₂)
    (hspan_ge : 1 / (2 * P.μ * (P.uTilde - P.equilDensity)) ≤ t₂ - t₁)
    {t r : ℝ} (ht : t ∈ Ioc t₁ t₂) (hδ_lt : s t - P.ε < 2 * deltaOne P C κ (s 0))
    (hr : r ∈ Ioo P.ε (s t)) :
    let v := step2BarrierV (step2FreqMhat P κ) (expWall P.equilDensity P.uOver t₁ t₂)
      (expWall P.equilDensity P.uUnder t₁ t₂) s P.ε
    κ * deriv (fun τ ↦ v r τ) t - deriv (deriv (fun ρ ↦ v ρ t)) r + P.lam * v r t <
      P.Γ * P.uB := by
  dsimp only; have hκ := hsys.κ_pos; have hC_pos := hC.1; have hE := P.equilDensity_pos
  have ht_pos : 0 < t := lt_of_le_of_lt ht₁_nn ht.1
  have hs_diff_t := (hsys.contDiffOn_s.differentiableOn one_ne_zero t
    ht_pos.le).differentiableAt (Ici_mem_nhds ht_pos)
  let E := P.equilDensity; let Mhat := step2FreqMhat P κ; have hMhat := step2FreqMhat_pos P κ
  let δ := s t - P.ε; have hst_lo : P.ε < s t := hr.1.trans hr.2
  have hδ_pos := sub_pos.mpr hst_lo
  obtain ⟨hθ_lt_half, hMhatδ_le1, hCMhat_le1⟩ :=
    step2_smallness_bounds hsurv hC_pos hκ hδ_pos hδ_lt.le
  let θ := Mhat ^ 2 * δ ^ 2; have hθ_pos := mul_pos (sq_pos_of_pos hMhat) (sq_pos_of_pos hδ_pos)
  have hθ_le1 : θ ≤ 1 := by linarith
  have hspan_pos := sub_pos.mpr ht₁₂
  let N_under := Real.log (P.uUnder / E) / (t₂ - t₁)
  let N_over := Real.log (P.uOver / E) / (t₂ - t₁)
  have hN_ord : N_under ≤ N_over := div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos P.uUnder_pos hE) (div_le_div_of_nonneg_right hsurv.2.2.le hE.le))
    hspan_pos.le
  let uUnderT := expWall E P.uUnder t₁ t₂; let uOverT := expWall E P.uOver t₁ t₂
  obtain ⟨hb_ge_E, hb_le_uUnder, _, hUnder2⟩ :=
    expWall_bounds hE (hsurv.1.trans hsurv.2.1) ht₁₂ ⟨ht.1.le, ht.2⟩
  obtain ⟨_, ha_le_uOver, _, hOver2⟩ :=
    expWall_bounds hE ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2) ht₁₂ ⟨ht.1.le, ht.2⟩
  have hab_ord : uUnderT t ≤ uOverT t := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_ord (sub_pos.mpr ht.1).le)) hE.le
  have hdiff_le : uOverT t - uUnderT t ≤ P.uOver - P.uUnder := by
    have hmono : MonotoneOn (fun τ ↦ uOverT τ - uUnderT τ) (Ici t₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici t₁)
        ((by unfold uOverT uUnderT expWall; fun_prop : Continuous _).continuousOn)
        (by unfold uOverT uUnderT expWall; fun_prop) fun τ hτ ↦ ?_
      rw [interior_Ici] at hτ
      have hsub := ((hasDerivAt_expWall E P.uOver t₁ t₂ τ).sub
        (hasDerivAt_expWall E P.uUnder t₁ t₂ τ)).deriv
      dsimp only [uOverT, uUnderT]; rw [show (fun τ ↦ expWall E P.uOver t₁ t₂ τ -
        expWall E P.uUnder t₁ t₂ τ) = (expWall E P.uOver t₁ t₂ - expWall E P.uUnder t₁ t₂)
        by rfl, hsub]
      have hτ_ord : uUnderT τ ≤ uOverT τ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_ord (sub_pos.mpr hτ).le)) hE.le
      have hU_nn : 0 ≤ uUnderT τ := mul_nonneg hE.le (Real.exp_pos _).le
      have hNo_nn := div_nonneg (Real.log_nonneg ((one_le_div hE).mpr
        ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le)) hspan_pos.le
      nlinarith
    have hle := hmono ht.1.le ht₁₂.le ht.2
    dsimp only [uOverT, uUnderT, E] at hle; rwa [hOver2, hUnder2] at hle
  let v := step2BarrierV Mhat uOverT uUnderT s P.ε
  have hsh_pos : 0 < Real.sinh (Mhat * δ) := Real.sinh_pos_iff.mpr (mul_pos hMhat hδ_pos)
  have hdt := (hasDerivAt_t_step2BarrierV (Mhat := Mhat) (ε := P.ε) (r := r)
    (hasDerivAt_expWall E P.uOver t₁ t₂ t) (hasDerivAt_expWall E P.uUnder t₁ t₂ t)
    hs_diff_t hsh_pos.ne').deriv
  have hdr2 := step2BarrierV_ode Mhat uOverT uUnderT s P.ε r t; have hb_nn := hE.le.trans hb_ge_E
  have hN_part : (N_over * uOverT t * Real.sinh (Mhat * (r - P.ε)) +
      N_under * uUnderT t * Real.sinh (Mhat * (s t - r))) / Real.sinh (Mhat * δ) ≤
      N_over * v r t := by
    dsimp only [v, step2BarrierV, δ]
    have hsh_y := Real.sinh_nonneg_iff.mpr (mul_nonneg hMhat.le (sub_nonneg.mpr hr.2.le))
    rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hsh_pos.le
    nlinarith [mul_le_mul_of_nonneg_right hN_ord (mul_nonneg hb_nn hsh_y)]
  let num := κ * P.μ * (P.uTilde - E) * (P.uOver - P.uUnder)
  have hnum_pos : 0 < num := by
    have := P.μ_pos; have := hsurv.uTilde_sub_equilDensity_pos
    have := hsurv.uOver_sub_uUnder_pos; positivity
  have hNo_le : N_over ≤ 2 * P.μ * (P.uTilde - E) * Real.log (P.uOver / E) := by
    have hinv_le : (t₂ - t₁)⁻¹ ≤ 2 * P.μ * (P.uTilde - E) := by
      have h1 := (inv_le_inv₀ hspan_pos (one_div_pos.mpr (mul_pos (mul_pos zero_lt_two P.μ_pos)
        hsurv.uTilde_sub_equilDensity_pos))).mpr hspan_ge
      rwa [one_div, inv_inv] at h1
    have hlog_pos := Real.log_pos
      ((one_lt_div hE).mpr ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2))
    dsimp only [N_over]; rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hinv_le hlog_pos.le).trans_eq (by ring)
  have hgap_ge : (2 / E) * num ≤ barrierFreqMtilde P κ ^ 2 - κ * N_over := by
    linarith [mul_le_mul_of_nonneg_left hNo_le hκ.le, mtilde_sq_decomp hsurv hκ]
  have hv_low : E * (1 - θ / 4) ≤ v r t :=
    (mul_le_mul_of_nonneg_right hb_ge_E (by linarith)).trans
      (step2BarrierV_lower_bound hMhat hst_lo hMhatδ_le1 (Ioo_subset_Icc_self hr) hb_nn hab_ord)
  have hreact_le :
      -(barrierFreqMtilde P κ ^ 2 - κ * N_over) * v r t ≤ -2 * num + (num / 2) * θ := by
    have hm1 := mul_le_mul hgap_ge hv_low (mul_nonneg hE.le (by linarith))
      ((by positivity : 0 ≤ (2 / E) * num).trans hgap_ge)
    have hsimp : ((2 / E) * num) * (E * (1 - θ / 4)) = 2 * num - (num / 2) * θ := by
      have hE_ne : E ≠ 0 := hE.ne'; field_simp [hE_ne]; ring
    linarith
  let B := uUnderT t * Real.cosh (Mhat * (s t - r)) -
    (uOverT t * Real.sinh (Mhat * (r - P.ε)) + uUnderT t * Real.sinh (Mhat * (s t - r))) *
      (Real.cosh (Mhat * δ) / Real.sinh (Mhat * δ))
  have hpde_split : κ * deriv (fun τ ↦ v r τ) t - deriv (deriv (fun ρ ↦ v ρ t)) r +
      P.lam * v r t ≤ -2 * num + (num / 2) * θ +
        κ * ((Mhat * deriv s t / Real.sinh (Mhat * δ)) * B) := by
    have hdt_le : κ * deriv (fun τ ↦ v r τ) t ≤
        κ * N_over * v r t + κ * ((Mhat * deriv s t / Real.sinh (Mhat * δ)) * B) := by
      rw [hdt]; linarith [mul_le_mul_of_nonneg_left hN_part hκ.le]
    have hode_eq : -deriv (deriv (fun ρ ↦ v ρ t)) r + P.lam * v r t =
        -barrierFreqMtilde P κ ^ 2 * v r t := by
      dsimp only [v]; rw [hdr2, step2FreqMhat_sq P κ]; ring
    linarith
  have hdr_s := hsys.s_deriv_bounds t ht_pos
  have hxy : (r - P.ε) + (s t - r) = δ := by dsimp [δ]; ring
  rcases le_or_gt 0 (deriv s t) with hds_nn | hds_neg
  · have hB_le : B ≤ C * (2 * P.uOver + 3 * P.uUnder) * θ :=
      (step2_bracket_pos_le hC hMhat hb_nn hab_ord (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)
        hxy hMhatδ_le1 hCMhat_le1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le) hθ_pos.le)
    have hpref_nn : 0 ≤ Mhat * deriv s t * (Real.sinh (Mhat * δ))⁻¹ :=
      mul_nonneg (mul_nonneg hMhat.le hds_nn) (inv_nonneg.mpr hsh_pos.le)
    have hpref_le : Mhat * deriv s t * (Real.sinh (Mhat * δ))⁻¹ ≤
        P.μ * (P.uOver - P.uTilde) * (1 + C) := by
      have h1 := mul_inv_sinh_le hC hMhat hδ_pos hMhatδ_le1
        (mul_nonneg P.μ_pos.le hsurv.uOver_sub_uTilde_pos.le) hdr_s.2
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_of_le_one_right hC_pos.le hθ_le1) 1)
        (mul_nonneg P.μ_pos.le hsurv.uOver_sub_uTilde_pos.le)
      linarith [h1, h2]
    let K1 := C * (κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
      κ * C * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder))
    have hK1_nn : 0 ≤ K1 := by
      have := P.μ_pos; have := hsurv.uOver_sub_uTilde_pos; have := P.uOver_pos
      have := P.uUnder_pos; dsimp only [K1]; positivity
    have hterm_le : κ * ((Mhat * deriv s t / Real.sinh (Mhat * δ)) * B) ≤ K1 * θ := by
      rw [div_eq_mul_inv]
      have hm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hB_le hpref_nn).trans
        (mul_le_mul_of_nonneg_right hpref_le
          (by have := P.uOver_pos; have := P.uUnder_pos; positivity))) hκ.le
      linarith [show κ * ((P.μ * (P.uOver - P.uTilde) * (1 + C)) *
          (C * (2 * P.uOver + 3 * P.uUnder) * θ)) = K1 * θ by dsimp [K1]; ring]
    let d5 := C * (num + κ * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
      κ * C * P.μ * (P.uOver - P.uTilde) * (2 * P.uOver + 3 * P.uUnder) +
      4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam)
    have hcomb := step2_combined_quad_lt (K := K1) (d := d5) hsurv hC hκ hsys.ε_lt_s_zero
      hδ_pos hδ_lt hK1_nn (by dsimp only [K1, d5]; linarith [mul_pos hC_pos hnum_pos])
      (by rw [deltaOne_def]; exact (min_le_right _ _).trans (min_le_left _ _))
    linarith [mul_pos P.Γ_pos P.uB_pos]
  · have hB_neg := step2_bracket_neg_le hC hMhat hb_nn hab_ord
      (sub_pos.mpr hr.1) (sub_pos.mpr hr.2) hxy hMhatδ_le1
    let Δu := P.uOver - P.uUnder; let b₁ := C * (2 * P.uOver + 3 * P.uUnder)
    let b₂ := C ^ 2 * (P.uOver + P.uUnder); let a_s := P.μ * (P.uTilde - E)
    have hb₁_nn : 0 ≤ b₁ := by have := P.uOver_pos; have := P.uUnder_pos; positivity
    have hb₂_nn : 0 ≤ b₂ := by have := P.uOver_pos; have := P.uUnder_pos; positivity
    have ha_s_nn : 0 ≤ a_s := mul_nonneg P.μ_pos.le hsurv.uTilde_sub_equilDensity_pos.le
    have hnegB_le : -B ≤ Δu + b₁ * θ + b₂ * θ ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [ha_le_uOver, hb_le_uUnder] :
          2 * uOverT t + 3 * uUnderT t ≤ 2 * P.uOver + 3 * P.uUnder) hC_pos.le) hθ_pos.le
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add ha_le_uOver hb_le_uUnder) (sq_nonneg C)) (sq_nonneg θ)
      dsimp only [B, Δu, b₁, b₂]; linarith only [hB_neg, hdiff_le, hm1, hm2]
    have hpref_le : Mhat * (-deriv s t) * (Real.sinh (Mhat * δ))⁻¹ ≤ a_s * (1 + C * θ) :=
      mul_inv_sinh_le hC hMhat hδ_pos hMhatδ_le1 ha_s_nn
        (by linarith only [hdr_s.1] : -deriv s t ≤ a_s * δ)
    have hpref_nn : 0 ≤ Mhat * (-deriv s t) * (Real.sinh (Mhat * δ))⁻¹ :=
      mul_nonneg (mul_nonneg hMhat.le (neg_nonneg.mpr hds_neg.le)) (inv_nonneg.mpr hsh_pos.le)
    have hθ2_le : θ ^ 2 ≤ θ := by rw [sq]; exact mul_le_of_le_one_right hθ_pos.le hθ_le1
    have hθ3_le : θ ^ 3 ≤ θ := by
      rw [show θ ^ 3 = θ ^ 2 * θ by ring]
      exact (mul_le_of_le_one_right (sq_nonneg θ) hθ_le1).trans hθ2_le
    let K2 := C * (κ * a_s * (3 * P.uOver + 2 * P.uUnder + C * (3 * P.uOver + 4 * P.uUnder) +
      C ^ 2 * (P.uOver + P.uUnder)))
    have hK2_nn : 0 ≤ K2 := by have := P.uOver_pos; have := P.uUnder_pos; positivity
    have hterm_le : κ * ((Mhat * deriv s t / Real.sinh (Mhat * δ)) * B) ≤ num + K2 * θ := by
      rw [show (Mhat * deriv s t / Real.sinh (Mhat * δ)) * B =
        (Mhat * (-deriv s t) * (Real.sinh (Mhat * δ))⁻¹) * (-B) by rw [div_eq_mul_inv]; ring]
      have hm := (mul_le_mul_of_nonneg_left hnegB_le hpref_nn).trans (mul_le_mul_of_nonneg_right
        hpref_le (add_nonneg (add_nonneg hsurv.uOver_sub_uUnder_pos.le
          (mul_nonneg hb₁_nn hθ_pos.le)) (mul_nonneg hb₂_nn (sq_nonneg θ))))
      have hpoly : (1 + C * θ) * (Δu + b₁ * θ + b₂ * θ ^ 2) ≤
          Δu + ((b₁ + C * Δu) + (b₂ + C * b₁) + C * b₂) * θ := by
        have h1 := mul_le_mul_of_nonneg_left hθ2_le
          (add_nonneg hb₂_nn (mul_nonneg hC_pos.le hb₁_nn))
        have h2 := mul_le_mul_of_nonneg_left hθ3_le (mul_nonneg hC_pos.le hb₂_nn)
        linarith only [h1, h2, show (1 + C * θ) * (Δu + b₁ * θ + b₂ * θ ^ 2) =
          Δu + (b₁ + C * Δu) * θ + (b₂ + C * b₁) * θ ^ 2 + (C * b₂) * θ ^ 3 by ring]
      have hm_s := hm.trans (mul_le_mul_of_nonneg_left hpoly ha_s_nn |>.trans_eq' (by ring))
      have hK2_eq : κ * (a_s * (Δu + ((b₁ + C * Δu) + (b₂ + C * b₁) + C * b₂) * θ)) =
          num + K2 * θ := by dsimp only [K2, num, a_s, Δu, b₁, b₂]; ring
      linarith only [mul_le_mul_of_nonneg_left hm_s hκ.le, hK2_eq]
    have hd6_le : K2 + C * (4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam) ≤
        C * (κ * P.μ * (P.uTilde - P.equilDensity) * (3 * P.uOver + 2 * P.uUnder +
          C * (3 * P.uOver + 4 * P.uUnder) + C ^ 2 * (P.uOver + P.uUnder)) +
          4 * P.Γ * P.uB * barrierFreqMtilde P κ ^ 2 / P.lam) := by
      dsimp only [K2, a_s, E]; linarith only
    have hcomb := step2_combined_quad_lt (K := K2) hsurv hC hκ hsys.ε_lt_s_zero hδ_pos hδ_lt
      hK2_nn hd6_le (by rw [deltaOne_def]; exact (min_le_right _ _).trans (min_le_right _ _))
    linarith only [hpde_split, hreact_le, hterm_le, hcomb, mul_pos P.Γ_pos P.uB_pos,
      show (K2 + num / 2) * θ = K2 * θ + (num / 2) * θ by ring]

private theorem shell_const_sub_uTilde_integral_le {P : AngiogenesisParams} {u : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ} {t c : ℝ} (hst : P.ε < s t)
    (hu_cont : ContinuousOn (fun r ↦ (u r t - P.uTilde) * r ^ 2) (Icc P.ε (s t)))
    (hlo : ∀ r ∈ Icc P.ε (s t), c ≤ u r t) :
    (c - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
      ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
  rw [show (c - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) = ∫ r in P.ε..(s t), (c - P.uTilde) * r ^ 2
    by rw [intervalIntegral.integral_const_mul, integral_pow]; ring]
  exact intervalIntegral.integral_mono_on hst.le
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
    (uIcc_of_le hst.le ▸ hu_cont).intervalIntegrable
    fun r hr ↦ mul_le_mul_of_nonneg_right (by linarith [hlo r hr]) (sq_nonneg r)

private theorem radialSurvivalSystem_step2 {P : AngiogenesisParams} {κ : ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C : ℝ} (hsurv : P.HasSurvivalRegime)
    (hsys : RadialSurvivalSystem P κ u s) (hC : IsHyperbolicTaylorConst C) :
    ∀ t > 0, P.ε + deltaOne P C κ (s 0) ≤ s t := by
  have hκ := hsys.κ_pos; have hC_pos := hC.1; let δ₁ := deltaOne P C κ (s 0)
  have hδ₁_pos : 0 < δ₁ := deltaOne_pos hsurv hC_pos hκ hsys.ε_lt_s_zero
  have hs0_ge : P.ε + 2 * δ₁ ≤ s 0 := by linarith [deltaOne_le_half_sub P C κ (s 0)]
  have hs_cont : ContinuousOn s (Ici 0) := hsys.contDiffOn_s.continuousOn
  by_contra hnot; push Not at hnot; obtain ⟨T, hT_pos, hsT_lt⟩ := hnot
  let Z₂ : Set ℝ := {t | t ∈ Icc 0 T ∧ s t ≤ P.ε + δ₁}
  have hZ₂_bdd : BddBelow Z₂ := ⟨0, fun _ ht ↦ ht.1.1⟩; let t₂ := sInf Z₂
  have ht₂_mem : t₂ ∈ Z₂ :=
    (isClosed_Icc.isClosed_le (hs_cont.mono Icc_subset_Ici_self) continuousOn_const).csInf_mem
      ⟨T, ⟨hT_pos.le, le_rfl⟩, hsT_lt.le⟩ hZ₂_bdd
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun h0 ↦ by
    have hm := ht₂_mem.2; rw [← h0] at hm; linarith
  have hbefore_t₂ : ∀ τ ∈ Ico 0 t₂, P.ε + δ₁ < s τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle
    linarith [csInf_le hZ₂_bdd ⟨⟨hτ.1, hτ.2.le.trans ht₂_mem.1.2⟩, hle⟩, hτ.2]
  have hst₂_eq : s t₂ = P.ε + δ₁ := le_antisymm ht₂_mem.2 <|
    ge_of_tendsto ((hs_cont t₂ ht₂_pos.le).tendsto.mono_left <| nhdsWithin_le_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ using hτ.1.le) <| by
        filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ using (hbefore_t₂ τ ⟨hτ.1.le, hτ.2⟩).le
  have hderiv_t₂_le : deriv s t₂ ≤ 0 := by
    have hs_diff := (hsys.contDiffOn_s.differentiableOn one_ne_zero t₂
      ht₂_pos.le).differentiableAt (Ici_mem_nhds ht₂_pos)
    refine le_of_tendsto (hs_diff.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono t₂ fun τ (hτ : τ ∈ Iio t₂) ↦ hτ.ne)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht₂_pos] with τ hτ
    rw [slope_def_field, hst₂_eq]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith [hbefore_t₂ τ ⟨hτ.1.le, hτ.2⟩])
      (sub_nonpos.mpr hτ.2.le)
  let Z₁ : Set ℝ := {t | t ∈ Icc 0 t₂ ∧ P.ε + 2 * δ₁ ≤ s t}
  have hZ₁_bdd : BddAbove Z₁ := ⟨t₂, fun _ ht ↦ ht.1.2⟩; let t₁ := sSup Z₁
  have ht₁_mem : t₁ ∈ Z₁ :=
    (isClosed_Icc.isClosed_le continuousOn_const (hs_cont.mono Icc_subset_Ici_self)).csSup_mem
      ⟨0, ⟨le_rfl, ht₂_pos.le⟩, hs0_ge⟩ hZ₁_bdd
  have ht₁_nn : 0 ≤ t₁ := ht₁_mem.1.1
  have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
    have hm := ht₁_mem.2; rw [heq, hst₂_eq] at hm; linarith
  have hafter_t₁ : ∀ τ ∈ Ioo t₁ t₂, s τ < P.ε + 2 * δ₁ := fun τ hτ ↦ by
    by_contra hge; push Not at hge
    linarith [le_csSup hZ₁_bdd ⟨⟨ht₁_nn.trans hτ.1.le, hτ.2.le⟩, hge⟩, hτ.1]
  have hst₁_eq : s t₁ = P.ε + 2 * δ₁ := le_antisymm
    (le_of_tendsto ((hs_cont t₁ ht₁_nn).tendsto.mono_left <| nhdsWithin_le_iff.mpr <| by
      filter_upwards [self_mem_nhdsWithin] with (τ : ℝ) (hτ : τ ∈ Ioi t₁) using
        ht₁_nn.trans hτ.le) <| by
      filter_upwards [Ioo_mem_nhdsGT ht₁₂] with τ hτ using (hafter_t₁ τ hτ).le) ht₁_mem.2
  have hδ_lt_Ioc : ∀ τ ∈ Ioc t₁ t₂, s τ - P.ε < 2 * δ₁ := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt <;>
      [linarith [hst₂_eq]; linarith [hafter_t₁ τ ⟨hτ.1, hlt⟩]]
  have hspan_ge : 1 / (2 * P.μ * (P.uTilde - P.equilDensity)) ≤ t₂ - t₁ := by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope s ht₁₂
      (hs_cont.mono fun τ hτ ↦ ht₁_nn.trans hτ.1) (fun τ hτ ↦ ((hsys.contDiffOn_s.differentiableOn
        one_ne_zero τ (ht₁_nn.trans hτ.1.le)).differentiableAt
          (Ici_mem_nhds (lt_of_le_of_lt ht₁_nn hτ.1))).differentiableWithinAt)
    have hdr_ξ := (hsys.s_deriv_bounds ξ (lt_of_le_of_lt ht₁_nn hξ_mem.1)).1
    have hspan_pos : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
    have hdr_ge : -2 * P.μ * (P.uTilde - P.equilDensity) * δ₁ ≤ deriv s ξ := by
      have h2 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hafter_t₁ ξ hξ_mem).le)
        (mul_nonneg P.μ_pos.le hsurv.uTilde_sub_equilDensity_pos.le)
      linarith
    have hm := mul_le_mul_of_nonneg_right hdr_ge hspan_pos.le
    rw [hξ_eq, div_mul_cancel₀ _ hspan_pos.ne', hst₂_eq, hst₁_eq] at hm
    rw [div_le_iff₀ (mul_pos (mul_pos zero_lt_two P.μ_pos) hsurv.uTilde_sub_equilDensity_pos)]
    simpa [mul_div_cancel_right₀ _ hδ₁_pos.ne', div_self hδ₁_pos.ne'] using
      div_le_div_of_nonneg_right
        (by linarith : δ₁ ≤ (t₂ - t₁) * (2 * P.μ * (P.uTilde - P.equilDensity)) * δ₁) hδ₁_pos.le
  let E := P.equilDensity; have hE : 0 < E := P.equilDensity_pos
  let uUnderT := expWall E P.uUnder t₁ t₂; let uOverT := expWall E P.uOver t₁ t₂
  let Mhat := step2FreqMhat P κ; have hMhat : 0 < Mhat := step2FreqMhat_pos P κ
  let v := step2BarrierV Mhat uOverT uUnderT s P.ε
  let Q : Set (ℝ × ℝ) := {p | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc P.ε (s p.2)}
  have hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) Q := by
    have hs_snd : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) Q :=
      hs_cont.comp continuousOn_snd fun _ hp ↦ ht₁_nn.trans hp.1.1
    have huO : Continuous (fun p : ℝ × ℝ ↦ uOverT p.2) := by unfold uOverT expWall; fun_prop
    have huU : Continuous (fun p : ℝ × ℝ ↦ uUnderT p.2) := by unfold uUnderT expWall; fun_prop
    dsimp only [v, step2BarrierV]
    exact (((huO.continuousOn.mul (Real.continuous_sinh.comp (continuous_const.mul
        (continuous_fst.sub continuous_const))).continuousOn).add (huU.continuousOn.mul
      (Real.continuous_sinh.comp_continuousOn
        (continuousOn_const.mul (hs_snd.sub continuousOn_fst))))).div
      (Real.continuous_sinh.comp_continuousOn
        (continuousOn_const.mul (hs_snd.sub continuousOn_const))) fun p hp ↦
      (Real.sinh_pos_iff.mpr (mul_pos hMhat (sub_pos.mpr
        (hsys.eps_lt_s p.2 (ht₁_nn.trans hp.1.1))))).ne')
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) Q := hsys.continuousOn_u.mono fun p hp ↦
    ⟨ht₁_nn.trans hp.1.1, hsys.eps_lt_s p.2 (ht₁_nn.trans hp.1.1), hp.2.1, hp.2.2⟩
  have hcomp_t₂ : ∀ r ∈ Icc P.ε (s t₂), v r t₂ ≤ u r t₂ :=
    parabolic_sub_super_comparison_radial ht₁₂.le hκ
      (hs_cont.mono fun _ hτ ↦ ht₁_nn.trans hτ.1) (fun _ _ _ _ ↦ P.lam_pos.le) hv_cont hu_cont
      (fun r hr ↦ by
        have hsh_L := Real.sinh_pos_iff.mpr
          (mul_pos hMhat (sub_pos.mpr (hsys.eps_lt_s t₁ ht₁_nn)))
        have hsub : Real.sinh (Mhat * (r - P.ε)) + Real.sinh (Mhat * (s t₁ - r)) ≤
            Real.sinh (Mhat * (s t₁ - P.ε)) := by
          have h := sinh_add_sinh_le_sinh_add (mul_nonneg hMhat.le (sub_nonneg.mpr hr.1))
            (mul_nonneg hMhat.le (sub_nonneg.mpr hr.2))
          rwa [show Mhat * (r - P.ε) + Mhat * (s t₁ - r) = Mhat * (s t₁ - P.ε) by ring] at h
        have hv_init : v r t₁ ≤ E := by
          dsimp only [v, step2BarrierV, uOverT, uUnderT, expWall]
          rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, ← mul_add, mul_div_assoc]
          exact mul_le_of_le_one_right hE.le ((div_le_one hsh_L).mpr hsub)
        exact hv_init.trans (hsys.u_lower t₁ ht₁_nn r hr))
      (fun t ht ↦ by
        have ht_nn := ht₁_nn.trans ht.1.le; have hst := hsys.eps_lt_s t ht_nn
        dsimp only [v]; rw [step2BarrierV_eps hMhat hst, step2BarrierV_outer hMhat hst,
          hsys.bc_inner t ht_nn, hsys.bc_outer t ht_nn]
        exact ⟨(expWall_bounds hE (hsurv.1.trans hsurv.2.1) ht₁₂ ⟨ht.1.le, ht.2⟩).2.1,
          (expWall_bounds hE ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2) ht₁₂
            ⟨ht.1.le, ht.2⟩).2.1⟩)
      (fun t _ r _ ↦ (contDiff_r_step2BarrierV Mhat uOverT uUnderT s P.ε t
        (n := 1)).differentiable one_ne_zero r)
      (fun t ht r hr ↦ (hsys.contDiffAt_r_two t (lt_of_le_of_lt ht₁_nn ht.1) r hr
        ).differentiableAt (by norm_num))
      (fun t _ r _ ↦ (((contDiff_r_step2BarrierV Mhat uOverT uUnderT s P.ε t
        (n := 2)).contDiffAt).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun t ht r hr ↦ ((hsys.contDiffAt_r_two t (lt_of_le_of_lt ht₁_nn ht.1) r hr).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun t ht r hr ↦ (hasDerivAt_t_step2BarrierV (hasDerivAt_expWall E P.uOver t₁ t₂ t)
        (hasDerivAt_expWall E P.uUnder t₁ t₂ t) ((hsys.contDiffOn_s.differentiableOn one_ne_zero t
          (lt_of_le_of_lt ht₁_nn ht.1).le).differentiableAt (Ici_mem_nhds
            (lt_of_le_of_lt ht₁_nn ht.1))) (Real.sinh_pos_iff.mpr
              (mul_pos hMhat (sub_pos.mpr (hr.1.trans hr.2)))).ne').differentiableAt)
      (fun t ht r hr ↦ hsys.differentiableAt_t t (lt_of_le_of_lt ht₁_nn ht.1) r hr)
      (fun t ht r hr ↦ by
        linarith only [step2_subsolution_pde_strict_neg hsurv hsys hC ht₁_nn ht₁₂ hspan_ge ht
          (hδ_lt_Ioc t ht) hr, hsys.pde_eq t (lt_of_le_of_lt ht₁_nn ht.1) r hr])
      t₂ ⟨ht₁₂.le, le_rfl⟩
  have hst₂_gt : P.ε < s t₂ := by linarith [hst₂_eq]
  have huOver_t₂ : uOverT t₂ = P.uOver :=
    (expWall_bounds hE ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2) ht₁₂ ⟨ht₁₂.le, le_rfl⟩).2.2.2
  have huUnder_t₂ : uUnderT t₂ = P.uUnder :=
    (expWall_bounds hE (hsurv.1.trans hsurv.2.1) ht₁₂ ⟨ht₁₂.le, le_rfl⟩).2.2.2
  have hMhatδ₁_le1 := (step2_smallness_bounds hsurv hC_pos hκ (sub_pos.mpr hst₂_gt)
    (by linarith [hst₂_eq])).2.1
  have hMt_t4 : P.uUnder * (barrierFreqMtilde P κ ^ 2 * δ₁ ^ 2 / 4) ≤
      (P.uUnder - P.uTilde) / 64 := by
    linarith [@deltaOne_t4_sq_bound P hsurv C κ (s 0) (barrierFreqMtilde_pos hsurv hκ) hδ₁_pos.le]
  have hlam_t3 : P.uUnder * (P.lam * δ₁ ^ 2 / 4) ≤ (P.uUnder - P.uTilde) / 128 := by
    have hsq := deltaZero_t3_sq_bound hsurv hC_pos hκ
    have hlam_lt := sub_pos.mp (barrierFreqM_sq_sub_lam_pos hsurv hκ)
    have hδ₁_sq : δ₁ ^ 2 ≤ deltaZero P C κ ^ 2 / 16 := by
      have := pow_le_pow_left₀ hδ₁_pos.le (deltaOne_le_quarter_deltaZero P C κ (s 0)) 2; linarith
    have h1 : (1 / 2) * P.uUnder ≤ C * (P.uOver + P.uUnder - E) := by
      have hm1 := mul_le_mul_of_nonneg_right (one_half_lt_of_isHyperbolicTaylorConst hC).le
        P.uUnder_pos.le
      have hm2 := mul_le_mul_of_nonneg_left
        (by linarith [hsurv.uOver_sub_equilDensity_pos] : P.uUnder ≤ P.uOver + P.uUnder - E)
        hC_pos.le
      linarith
    have hprod_le := mul_le_mul h1 (mul_le_mul_of_nonneg_right hlam_lt.le
      (sq_nonneg (deltaZero P C κ))) (mul_nonneg P.lam_pos.le (sq_nonneg (deltaZero P C κ)))
      (mul_nonneg hC_pos.le (by linarith [P.uUnder_pos, hsurv.uOver_sub_equilDensity_pos]))
    have hlam_δ₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ₁_sq P.lam_pos.le)
      P.uUnder_pos.le
    linarith
  let c_pos := (125 / 128 : ℝ) * (P.uUnder - P.uTilde)
  have hc_pos : 0 < c_pos := mul_pos (by norm_num) hsurv.uUnder_sub_uTilde_pos
  have hpt_t₂ : ∀ r ∈ Icc P.ε (s t₂), c_pos + P.uTilde ≤ u r t₂ := fun r hr ↦ by
    have hv_low := step2BarrierV_lower_bound (uOverT := uOverT) (uUnderT := uUnderT) hMhat
      hst₂_gt hMhatδ₁_le1 hr (by rw [huUnder_t₂]; exact P.uUnder_pos.le)
      (by rw [huUnder_t₂, huOver_t₂]; exact hsurv.2.2.le)
    rw [huUnder_t₂, show s t₂ - P.ε = δ₁ by linarith [hst₂_eq]] at hv_low
    have hv_u := hcomp_t₂ r hr
    have hexp_mhat : P.uUnder * (1 - Mhat ^ 2 * δ₁ ^ 2 / 4) = P.uUnder -
        P.uUnder * (P.lam * δ₁ ^ 2 / 4) -
        P.uUnder * (barrierFreqMtilde P κ ^ 2 * δ₁ ^ 2 / 4) := by
      rw [show Mhat ^ 2 = P.lam + barrierFreqMtilde P κ ^ 2 from step2FreqMhat_sq P κ]; ring
    dsimp only [c_pos, v] at hv_u ⊢; linarith
  have hu_cont_slice : ContinuousOn (fun r ↦ (u r t₂ - P.uTilde) * r ^ 2) (Icc P.ε (s t₂)) :=
    ((hsys.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun (r : ℝ) (hr : r ∈ Icc P.ε (s t₂)) ↦ ⟨ht₂_pos.le, hst₂_gt, hr.1, hr.2⟩).sub
        continuousOn_const).mul (continuous_pow 2).continuousOn
  have hint_ge := shell_const_sub_uTilde_integral_le hst₂_gt hu_cont_slice hpt_t₂
  have hvol_pos : 0 < (s t₂ ^ 3 - P.ε ^ 3) / 3 := by
    have := pow_lt_pow_left₀ hst₂_gt P.ε_pos.le (by norm_num : 3 ≠ 0); linarith
  have hint_pos : 0 < ∫ r in P.ε..(s t₂), (u r t₂ - P.uTilde) * r ^ 2 := by
    rw [add_sub_cancel_right] at hint_ge
    exact (mul_pos hc_pos hvol_pos).trans_le hint_ge
  linarith [hsys.free_boundary_pos t₂ ht₂_pos, mul_pos P.μ_pos hint_pos,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (s t₂)) hderiv_t₂_le]

/-- Uniform positive lower bound `s(t) \ge \varepsilon + \delta_1` for all `t > 0` for every
classical radial solution in the survival regime `\Gamma u_B / \lambda < \widetilde u <
\underline u < \overline u`. -/
theorem proposition_4_2 {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hC : IsHyperbolicTaylorConst C) : ∀ t > 0, P.ε + deltaOne P C κ (s 0) ≤ s t :=
  radialSurvivalSystem_step2 hsurv (radialSurvivalSystem_of_radial hsurv hinit hsol) hC

/-- Uniform positive lower bound `s(t) \ge \varepsilon + \delta_1` for all `t \ge 0` (including
`t = 0`, where `\delta_1 \le (s(0) - \varepsilon) / 2`). -/
theorem proposition_4_2_nonneg {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {C : ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hC : IsHyperbolicTaylorConst C) : ∀ t ≥ 0, P.ε + deltaOne P C κ (s 0) ≤ s t := fun t ht ↦ by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · linarith [deltaOne_pos hsurv hC.1 hsol.κ_pos hsol.ε_lt_s_zero,
      deltaOne_le_half_sub P C κ (s 0)]
  · exact proposition_4_2 hsurv hinit hsol hC t ht_pos

/-! ### Three-dimensional radial extraction for `IsClassical3DSolution` -/

private def radialSlice3D (U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r t : ℝ) : ℝ :=
  U (r • EuclideanSpace.single 0 1) t
private theorem norm_ray_e0 {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr]; simp

private theorem radialSlice3D_on_Icc {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsClassical3DSolution P κ u₀ U s) {T : ℝ} (hT : 0 ≤ T)
    (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) :
    let u := radialSlice3D U
    ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} ∧
    (∀ r ∈ Icc P.ε (s 0), u r 0 = u₀ r) ∧
    (∀ t ∈ Icc 0 T, u P.ε t = P.uUnder ∧ u (s t) t = P.uOver) ∧
    (∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t), ContDiffAt ℝ 2 (fun ρ ↦ u ρ t) r) ∧
    (∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t), DifferentiableAt ℝ (fun τ ↦ u r τ) t) ∧
    (∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t), κ * deriv (fun τ ↦ u r τ) t =
      deriv (deriv (fun ρ ↦ u ρ t)) r - P.lam * u r t + P.Γ * P.uB) ∧
    (∀ t ∈ Icc 0 T, s t ^ 2 * derivWithin s (Ici 0) t =
      P.μ * ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1; let u := radialSlice3D U
  have hsymm : ∀ t ∈ Icc 0 T, ∀ x ∈ closedSphericalShell P.ε (s t), U x t = u ‖x‖ t :=
    fun t ht x hx ↦ hsol.eq_of_norm_eq hT hs_gt ht hx (norm_ray_e0 (norm_nonneg x)).symm
  have hray_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 • e₀, p.2)) :=
    (continuous_fst.smul continuous_const).prodMk continuous_snd
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    hsol.continuousOn_U.comp hray_cont.continuousOn fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1, by
      rw [mem_closedSphericalShell, norm_ray_e0 (P.ε_pos.le.trans hp.2.1)]; exact hp.2⟩
  have hu_r2 : ∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t), ContDiffAt ℝ 2 (fun ρ ↦ u ρ t) r :=
    fun t ht r hr ↦ (hsol.contDiffAt_x_two t ht.1 (r • e₀) (by
      rw [mem_sphericalShell, norm_ray_e0 (P.ε_pos.le.trans hr.1.le)]; exact hr)).comp r
      (contDiff_id.smul contDiff_const).contDiffAt
  refine ⟨hu_cont, fun r hr ↦ ?_, fun t ht ↦ ?_, hu_r2, fun t ht r hr ↦ ?_,
    fun t ht r hr ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [u, radialSlice3D, e₀, norm_ray_e0 (P.ε_pos.le.trans hr.1)] using hsol.ic_eq (r • e₀)
      (by rw [mem_closedSphericalShell, norm_ray_e0 (P.ε_pos.le.trans hr.1)]; exact hr)
  · exact ⟨hsol.bc_inner t ht.1 (hs_gt t ht) (P.ε • e₀)
        (by rw [mem_sphere_zero_iff_norm, norm_ray_e0 P.ε_pos.le]),
      hsol.bc_outer t ht.1 (hs_gt t ht) (s t • e₀)
        (by rw [mem_sphere_zero_iff_norm, norm_ray_e0 (P.ε_pos.trans (hs_gt t ht)).le])⟩
  · exact hsol.differentiableAt_t t ht.1 (r • e₀)
      (by rw [mem_sphericalShell, norm_ray_e0 (P.ε_pos.le.trans hr.1.le)]; exact hr)
  · have hnorm : ‖r • e₀‖ = r := norm_ray_e0 (P.ε_pos.trans hr.1).le
    have hmem : r • e₀ ∈ sphericalShell P.ε (s t) := by rw [mem_sphericalShell, hnorm]; exact hr
    have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦ U y t) =ᶠ[𝓝 (r • e₀)] fun y ↦ u ‖y‖ t := by
      filter_upwards [(isOpen_sphericalShell P.ε (s t)).mem_nhds hmem] with y hy
      exact hsymm t ⟨ht.1.le, ht.2⟩ y ⟨hy.1.le, hy.2.le⟩
    have hpde3 := hsol.pde_eq t ht.1 (r • e₀) hmem
    have hrad := radial_laplacian_sub_two_drift_three
      (fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith [P.ε_pos.trans hr.1])
      (hnorm.symm ▸ hu_r2 t ht r hr)
    rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
      show fderiv ℝ (fun y ↦ U y t) (r • e₀) (r • e₀) =
        fderiv ℝ (fun y ↦ u ‖y‖ t) (r • e₀) (r • e₀) by rw [hev.fderiv_eq]] at hpde3
    rw [hnorm] at hpde3 hrad; dsimp only [u, radialSlice3D, e₀] at hpde3 hrad ⊢; linarith
  · have hst := hs_gt t ht; have hfb3 := hsol.free_boundary_3D t ht.1
    rw [max_eq_left hst.le] at hfb3
    have hcongr : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (s t) \ ball 0 P.ε,
          (U x t - P.uTilde)) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (s t) \ ball 0 P.ε, (u ‖x‖ t - P.uTilde) := by
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
      simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hx
      rw [hsymm t ht x ⟨hx.2, hx.1.le⟩]
    have hcg : ContinuousOn (fun r ↦ u r t - P.uTilde) (Icc P.ε (s t)) :=
      (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨ht, hr⟩).sub continuousOn_const
    have hshell := setIntegral_sphericalShell_radial_three (g := fun r ↦ u r t - P.uTilde)
      P.ε_pos (by rwa [max_eq_left hst.le])
    rw [max_eq_left hst.le] at hshell; rw [hcongr, hshell] at hfb3
    exact mul_left_cancel₀ (show (4 * Real.pi : ℝ) ≠ 0 by positivity) (by linear_combination hfb3)

private theorem radial_shell_vel_bounds_of_bounds {P : AngiogenesisParams} {u : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime) {T : ℝ} (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)})
    (hu_bnds : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t ∧ u r t ≤ P.uOver)
    (hu_fb : ∀ t ∈ Icc 0 T, s t ^ 2 * derivWithin s (Ici 0) t =
      P.μ * ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2) :
    ∀ t ∈ Icc 0 T, -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ derivWithin s (Ici 0) t ∧
      derivWithin s (Ici 0) t ≤ P.μ * (P.uOver - P.uTilde) * (s t - P.ε) := fun t ht ↦ by
  have hst := hs_gt t ht; have hs_sq_pos : 0 < s t ^ 2 := sq_pos_of_pos (P.ε_pos.trans hst)
  have hfb := hu_fb t ht
  have hcont_int : ContinuousOn (fun r ↦ (u r t - P.uTilde) * r ^ 2) (Icc P.ε (s t)) :=
    ((hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨ht, hr⟩).sub
      continuousOn_const).mul (continuous_pow 2).continuousOn
  have hint_lo := shell_const_sub_uTilde_integral_le hst hcont_int
    fun r hr ↦ (hu_bnds t ht r hr).1
  have hint_hi : (∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2) ≤
      (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) := by
    rw [show (P.uOver - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3) =
        ∫ r in P.ε..(s t), (P.uOver - P.uTilde) * r ^ 2 by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring]
    exact intervalIntegral.integral_mono_on hst.le
      (uIcc_of_le hst.le ▸ hcont_int : ContinuousOn _ (uIcc P.ε (s t))).intervalIntegrable
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
      fun r hr ↦ mul_le_mul_of_nonneg_right (by linarith [(hu_bnds t ht r hr).2]) (sq_nonneg r)
  have hcube_le : (s t ^ 3 - P.ε ^ 3) / 3 ≤ (s t - P.ε) * s t ^ 2 := by
    nlinarith [P.ε_pos, hst, sq_nonneg (s t - P.ε)]
  refine ⟨le_of_mul_le_mul_right ?_ hs_sq_pos, le_of_mul_le_mul_right ?_ hs_sq_pos⟩
  · linarith [mul_le_mul_of_nonneg_left ((by nlinarith [hsurv.uTilde_sub_equilDensity_pos] :
      -(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2) ≤
        (P.equilDensity - P.uTilde) * ((s t ^ 3 - P.ε ^ 3) / 3)).trans hint_lo) P.μ_pos.le]
  · have hup := mul_le_mul_of_nonneg_left (hint_hi.trans (by
      nlinarith [hsurv.uOver_sub_uTilde_pos] : (P.uOver - P.uTilde) *
        ((s t ^ 3 - P.ε ^ 3) / 3) ≤ (P.uOver - P.uTilde) * ((s t - P.ε) * s t ^ 2))) P.μ_pos.le
    linarith

private theorem radialSurvivalSystem_of_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassical3DSolution P κ u₀ U s) :
    RadialSurvivalSystem P κ (radialSlice3D U) s := by
  let u := radialSlice3D U; have hs_cont_Ici := hsol.contDiffOn_s.continuousOn
  have hbnds_on_Icc : ∀ {T : ℝ} (hT : 0 ≤ T), (∀ t ∈ Icc 0 T, P.ε < s t) →
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t ∧ u r t ≤ P.uOver) ∧
      (∀ t ∈ Icc 0 T, -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ derivWithin s (Ici 0) t ∧
        derivWithin s (Ici 0) t ≤ P.μ * (P.uOver - P.uTilde) * (s t - P.ε)) := by
    intro T hT hs_gt; obtain ⟨hu_cont, hu_ic, hu_bc, hu_r2, hu_t, hu_pde, hu_fb⟩ :=
      radialSlice3D_on_Icc hsol hT hs_gt
    have hs_cont : ContinuousOn s (Icc 0 T) := hs_cont_Ici.mono Icc_subset_Ici_self
    have hlam_eq : P.lam * P.equilDensity = P.Γ * P.uB := by
      rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
    have hdr1 (t) (ht : t ∈ Ioc 0 T) (r) (hr : r ∈ Ioo P.ε (s t)) :=
      (hu_r2 t ht r hr).differentiableAt (by norm_num)
    have hdr2 (t) (ht : t ∈ Ioc 0 T) (r) (hr : r ∈ Ioo P.ε (s t)) :=
      ((hu_r2 t ht r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hu_bnds : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t ∧ u r t ≤ P.uOver :=
      fun t ht r hr ↦ ⟨parabolic_sub_super_comparison_radial hT hsol.κ_pos hs_cont
          (fun _ _ _ _ ↦ P.lam_pos.le) continuousOn_const hu_cont
          (fun r hr ↦ by rw [hu_ic r hr]; exact (hinit r hr).1)
          (fun t ht ↦ by rw [(hu_bc t ⟨ht.1.le, ht.2⟩).1, (hu_bc t ⟨ht.1.le, ht.2⟩).2]; exact
            ⟨(hsurv.1.trans hsurv.2.1).le, ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le⟩)
          (fun _ _ _ _ ↦ differentiableAt_const _) hdr1
          (fun _ _ _ _ ↦ by rw [deriv_const']; exact differentiableAt_const _) hdr2
          (fun _ _ _ _ ↦ differentiableAt_const _) hu_t (fun t ht r hr ↦ by
            simp only [deriv_const', mul_zero, sub_self, zero_add]; linarith [hu_pde t ht r hr])
          t ht r hr,
        parabolic_sub_super_comparison_radial hT hsol.κ_pos hs_cont
          (fun _ _ _ _ ↦ P.lam_pos.le) hu_cont continuousOn_const
          (fun r hr ↦ by rw [hu_ic r hr]; exact (hinit r hr).2)
          (fun t ht ↦ by rw [(hu_bc t ⟨ht.1.le, ht.2⟩).1, (hu_bc t ⟨ht.1.le, ht.2⟩).2]; exact
            ⟨hsurv.2.2.le, le_rfl⟩) hdr1 (fun _ _ _ _ ↦ differentiableAt_const _)
          hdr2 (fun _ _ _ _ ↦ by rw [deriv_const']; exact differentiableAt_const _)
          hu_t (fun _ _ _ _ ↦ differentiableAt_const _) (fun t ht r hr ↦ by
            simp only [deriv_const', mul_zero, sub_self, zero_add]; linarith [hu_pde t ht r hr,
              mul_le_mul_of_nonneg_left hsurv.uOver_sub_equilDensity_pos.le P.lam_pos.le])
          t ht r hr⟩
    exact ⟨hu_bnds, radial_shell_vel_bounds_of_bounds hsurv hs_gt hu_cont hu_bnds hu_fb⟩
  have hs_gt_all : ∀ t ≥ 0, P.ε < s t := by
    let a := P.μ * (P.uTilde - P.equilDensity)
    have hexp_Icc : ∀ {T : ℝ} (hT : 0 ≤ T), (∀ t ∈ Icc 0 T, P.ε < s t) →
        ∀ t ∈ Icc 0 T, (s 0 - P.ε) * Real.exp (-a * t) + P.ε ≤ s t := fun {T} hT hs_gt ↦ by
      have hdr := (hbnds_on_Icc hT hs_gt).2
      have hmono : MonotoneOn (fun t ↦ (s t - P.ε) * Real.exp (a * t)) (Icc 0 T) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
          (((hs_cont_Ici.mono Icc_subset_Ici_self).sub continuousOn_const).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
          (f' := fun t ↦ (derivWithin s (Ici 0) t + a * (s t - P.ε)) * Real.exp (a * t))
        · rw [interior_Icc]; intro t ht
          have hdt : HasDerivWithinAt s (derivWithin s (Ici 0) t) (Icc 0 T) t :=
            ((hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt).mono
              Icc_subset_Ici_self
          have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (a * τ)) (Real.exp (a * t) * a)
              (Icc 0 T) t :=
            (((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by ring)).hasDerivWithinAt
          exact (((hdt.sub_const P.ε).mul hexp).congr_deriv (by ring)).mono Ioo_subset_Icc_self
        · rw [interior_Icc]; intro t ht
          have hd1 := (hdr t (Ioo_subset_Icc_self ht)).1
          dsimp only [a] at hd1 ⊢; nlinarith [Real.exp_pos (a * t)]
      intro t ht; have h0 := hmono ⟨le_rfl, hT⟩ ht ht.1
      simp only [mul_zero, Real.exp_zero, mul_one] at h0
      have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-a * t)).le
      linarith [show (s t - P.ε) * Real.exp (a * t) * Real.exp (-a * t) = s t - P.ε by
        rw [mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, mul_one]]
    by_contra hnot; push Not at hnot; obtain ⟨t_bad, ht_bad, hs_bad⟩ := hnot
    let Z : Set ℝ := {t | 0 ≤ t ∧ s t ≤ P.ε}; have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
    let tStar := sInf Z
    have htStar_mem : tStar ∈ Z := (isClosed_Ici.isClosed_le hs_cont_Ici
      continuousOn_const).csInf_mem ⟨t_bad, ht_bad, hs_bad⟩ hZ_bdd
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1 fun h0 ↦ by
      have hm := htStar_mem.2; rw [← h0] at hm; linarith [hsol.ε_lt_s_zero]
    have hbefore : ∀ τ ∈ Ico 0 tStar, P.ε < s τ := fun τ hτ ↦ by
      by_contra hle; push Not at hle; linarith [csInf_le hZ_bdd ⟨hτ.1, hle⟩, hτ.2]
    have hlim_lhs : Tendsto (fun τ ↦ (s 0 - P.ε) * Real.exp (-a * τ) + P.ε) (𝓝[<] tStar)
        (𝓝 ((s 0 - P.ε) * Real.exp (-a * tStar) + P.ε)) :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_rhs : Tendsto s (𝓝[<] tStar) (𝓝 (s tStar)) :=
      (hs_cont_Ici tStar htStar_pos.le).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ using hτ.1.le))
    have hev : (fun τ ↦ (s 0 - P.ε) * Real.exp (-a * τ) + P.ε) ≤ᶠ[𝓝[<] tStar] s := by
      filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
      exact hexp_Icc hτ.1.le (fun θ hθ ↦ hbefore θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hτ.2⟩)
        τ ⟨hτ.1.le, le_rfl⟩
    linarith [tendsto_le_of_eventuallyLE hlim_lhs hlim_rhs hev, htStar_mem.2,
      mul_pos (sub_pos.mpr hsol.ε_lt_s_zero) (Real.exp_pos (-a * tStar))]
  have hdw_eq : ∀ {t : ℝ}, 0 < t → derivWithin s (Ici 0) t = deriv s t := fun {t} ht ↦
    ((hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.le).differentiableAt
      (Ici_mem_nhds ht)).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)
  have hsl (t : ℝ) (ht : 0 ≤ t) := radialSlice3D_on_Icc hsol ht (fun τ hτ ↦ hs_gt_all τ hτ.1)
  have hbd (t : ℝ) (ht : 0 ≤ t) := hbnds_on_Icc ht (fun τ hτ ↦ hs_gt_all τ hτ.1)
  have hray_cont : Continuous (fun p : ℝ × ℝ ↦
      (p.1 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)), p.2)) :=
    (continuous_fst.smul continuous_const).prodMk continuous_snd
  exact
    { κ_pos := hsol.κ_pos, ε_lt_s_zero := hsol.ε_lt_s_zero, contDiffOn_s := hsol.contDiffOn_s
      eps_lt_s := hs_gt_all
      continuousOn_u := hsol.continuousOn_U.comp hray_cont.continuousOn fun p hp ↦ ⟨hp.1, hp.2.1,
        by rw [mem_closedSphericalShell, norm_ray_e0 (P.ε_pos.le.trans hp.2.2.1)]; exact hp.2.2⟩
      contDiffAt_r_two := fun t ht r hr ↦ (hsl t ht.le).2.2.2.1 t ⟨ht, le_rfl⟩ r hr
      differentiableAt_t := fun t ht r hr ↦ (hsl t ht.le).2.2.2.2.1 t ⟨ht, le_rfl⟩ r hr
      pde_eq := fun t ht r hr ↦ (hsl t ht.le).2.2.2.2.2.1 t ⟨ht, le_rfl⟩ r hr
      bc_inner := fun t ht ↦ ((hsl t ht).2.2.1 t ⟨ht, le_rfl⟩).1
      bc_outer := fun t ht ↦ ((hsl t ht).2.2.1 t ⟨ht, le_rfl⟩).2
      u_lower := fun t ht r hr ↦ ((hbd t ht).1 t ⟨ht, le_rfl⟩ r hr).1
      s_deriv_bounds := fun t ht ↦ hdw_eq ht ▸ (hbd t ht.le).2 t ⟨ht.le, le_rfl⟩
      free_boundary_pos := fun t ht ↦ hdw_eq ht ▸ (hsl t ht.le).2.2.2.2.2.2 t ⟨ht.le, le_rfl⟩ }

/-! ### Global tumor survival (`\delta_*`) for radial and three-dimensional solutions -/

/-- Global survival threshold `\delta_*(P, C, \kappa, s_0) := \delta_1(P, C, \kappa, s_0)`. -/
def deltaStar (P : AngiogenesisParams) (C κ s₀ : ℝ) : ℝ := deltaOne P C κ s₀
/-- Explicit formula for `deltaStar`. -/
theorem deltaStar_def (P : AngiogenesisParams) (C κ s₀ : ℝ) :
    deltaStar P C κ s₀ = deltaOne P C κ s₀ := by unfold deltaStar; rfl
/-- Strict positivity `\delta_* > 0` in the survival regime. -/
theorem deltaStar_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C κ s₀ : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hs₀ : P.ε < s₀) : 0 < deltaStar P C κ s₀ :=
  deltaStar_def P C κ s₀ ▸ deltaOne_pos hsurv hC hκ hs₀
/-- Initial-margin bound `\delta_*(P, C, \kappa, s_0) \le (s_0 - \varepsilon) / 2`. -/
theorem deltaStar_le_half_sub (P : AngiogenesisParams) (C κ s₀ : ℝ) :
    deltaStar P C κ s₀ ≤ (s₀ - P.ε) / 2 :=
  deltaStar_def P C κ s₀ ▸ deltaOne_le_half_sub P C κ s₀
/-- Continuity of `\kappa \mapsto \delta_*(P, C, \kappa, s_0)` on `(0, +\infty)`. -/
theorem continuousOn_deltaStar {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {C : ℝ} (hC : 0 < C) (s₀ : ℝ) : ContinuousOn (fun κ ↦ deltaStar P C κ s₀) (Ioi 0) := by
  simp_rw [deltaStar_def]; exact continuousOn_deltaOne hsurv hC s₀

/-- Explicit global survival bound `s(t) - \varepsilon \ge \delta_*(P, 1, \kappa, s(0))` for
`t \ge 0` for classical radial solutions. -/
theorem theorem_1_1_explicit {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ∀ t ≥ 0, deltaStar P 1 κ (s 0) ≤ s t - P.ε := fun t ht ↦ by
  rw [deltaStar_def]
  linarith [proposition_4_2_nonneg hsurv hinit hsol isHyperbolicTaylorConst_one t ht]
/-- Existence of `\delta_* > 0` with `s(t) - \varepsilon \ge \delta_*` for all `t \ge 0`
(radial solutions). -/
theorem theorem_1_1 {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ∃ δStar > 0, ∀ t ≥ 0, δStar ≤ s t - P.ε :=
  ⟨deltaStar P 1 κ (s 0), deltaStar_pos hsurv zero_lt_one hsol.κ_pos hsol.ε_lt_s_zero,
    theorem_1_1_explicit hsurv hinit hsol⟩

/-- Uniform survival threshold `\delta_* > 0` depending only on `(P, \kappa, s_0)`. -/
theorem theorem_1_1_uniform {P : AngiogenesisParams} {κ s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hκ : 0 < κ) (hs₀ : P.ε < s₀) :
    ∃ δStar > 0, ∀ {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
      s 0 = s₀ → P.HasInitialBounds s₀ u₀ → IsClassicalRadialSolution P κ u₀ u s →
      ∀ t ≥ 0, δStar ≤ s t - P.ε :=
  ⟨deltaStar P 1 κ s₀, deltaStar_pos hsurv zero_lt_one hκ hs₀,
    fun {_ _ _} hs_zero hinit hsol ↦ by
      subst hs_zero; exact theorem_1_1_explicit hsurv hinit hsol⟩

/-- Explicit global survival bound `s(t) - \varepsilon \ge \delta_*(P, 1, \kappa, s(0))` for
`t \ge 0` for classical 3D solutions on `EuclideanSpace ℝ (Fin 3)`. -/
theorem theorem_1_1_explicit_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassical3DSolution P κ u₀ U s) :
    ∀ t ≥ 0, deltaStar P 1 κ (s 0) ≤ s t - P.ε := fun t ht ↦ by
  rw [deltaStar_def]; rcases eq_or_lt_of_le ht with rfl | ht_pos
  · linarith [deltaOne_pos hsurv zero_lt_one hsol.κ_pos hsol.ε_lt_s_zero,
      deltaOne_le_half_sub P 1 κ (s 0)]
  · linarith [radialSurvivalSystem_step2 hsurv (radialSurvivalSystem_of_3D hsurv hinit hsol)
      isHyperbolicTaylorConst_one t ht_pos]
/-- Existence of `\delta_* > 0` with `s(t) - \varepsilon \ge \delta_*` for all `t \ge 0`
(3D solutions on `EuclideanSpace ℝ (Fin 3)`). -/
theorem theorem_1_1_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassical3DSolution P κ u₀ U s) :
    ∃ δStar > 0, ∀ t ≥ 0, δStar ≤ s t - P.ε :=
  ⟨deltaStar P 1 κ (s 0), deltaStar_pos hsurv zero_lt_one hsol.κ_pos hsol.ε_lt_s_zero,
    theorem_1_1_explicit_3D hsurv hinit hsol⟩

/-! ### Uniform survival lower bound `C_K` across compact subsets `K \subset (0, +\infty)` -/

/-- Uniform survival lower bound `C_K(P, K, s_0)` across `K \subset (0, +\infty)`. -/
def compactSurvivalBound (P : AngiogenesisParams) (K : Set ℝ) (s₀ : ℝ) : ℝ := by
  classical
  exact if K.Nonempty ∧ IsCompact K ∧ K ⊆ Ioi 0 then sInf ((fun κ ↦ deltaStar P 1 κ s₀) '' K)
    else (s₀ - P.ε) / 2
/-- Explicit infimum characterization of `compactSurvivalBound` on nonempty compact `K`. -/
theorem compactSurvivalBound_eq_sInf (P : AngiogenesisParams) {K : Set ℝ} (s₀ : ℝ)
    (hne : K.Nonempty) (hK_compact : IsCompact K) (hK_sub : K ⊆ Ioi 0) :
    compactSurvivalBound P K s₀ = sInf ((fun κ ↦ deltaStar P 1 κ s₀) '' K) := by
  unfold compactSurvivalBound
  split_ifs with h
  · rfl
  · exact absurd ⟨hne, hK_compact, hK_sub⟩ h
/-- Outside nonempty compact subsets of `(0, +\infty)`, `compactSurvivalBound` is
`(s_0 - \varepsilon) / 2`. -/
theorem compactSurvivalBound_of_not_nonempty_compact (P : AngiogenesisParams) {K : Set ℝ}
    (s₀ : ℝ) (h : ¬(K.Nonempty ∧ IsCompact K ∧ K ⊆ Ioi 0)) :
    compactSurvivalBound P K s₀ = (s₀ - P.ε) / 2 := by
  unfold compactSurvivalBound; split_ifs; rfl
private theorem bddBelow_deltaStar_image {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {K : Set ℝ} {s₀ : ℝ} (hs₀ : P.ε < s₀) (hK_sub : K ⊆ Ioi 0) :
    BddBelow ((fun κ ↦ deltaStar P 1 κ s₀) '' K) := ⟨0, fun _ h ↦ by
  rcases h with ⟨κ, hκ, rfl⟩; exact (deltaStar_pos hsurv zero_lt_one (hK_sub hκ) hs₀).le⟩
/-- Strict positivity `C_K > 0` for any compact subset `K \subset (0, +\infty)`. -/
theorem compactSurvivalBound_pos {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {K : Set ℝ} {s₀ : ℝ} (hs₀ : P.ε < s₀) (hK_compact : IsCompact K) (hK_sub : K ⊆ Ioi 0) :
    0 < compactSurvivalBound P K s₀ := by
  classical
  by_cases hne : K.Nonempty
  · rw [compactSurvivalBound_eq_sInf P s₀ hne hK_compact hK_sub]
    obtain ⟨κ₀, hκ₀, hmin⟩ := hK_compact.exists_isMinOn hne
      ((continuousOn_deltaStar hsurv zero_lt_one s₀).mono hK_sub)
    exact lt_of_lt_of_le (deltaStar_pos hsurv zero_lt_one (hK_sub hκ₀) hs₀)
      (le_csInf (hne.image _) fun _ h ↦ by rcases h with ⟨κ, hκ, rfl⟩; exact hmin hκ)
  · rw [compactSurvivalBound_of_not_nonempty_compact P s₀ (fun h ↦ hne h.1)]
    exact half_pos (sub_pos.mpr hs₀)
/-- Upper bound `compactSurvivalBound P K s₀ \le (s_0 - \varepsilon) / 2`. -/
theorem compactSurvivalBound_le_half_sub {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    (K : Set ℝ) {s₀ : ℝ} (hs₀ : P.ε < s₀) : compactSurvivalBound P K s₀ ≤ (s₀ - P.ε) / 2 := by
  classical
  by_cases hK : K.Nonempty ∧ IsCompact K ∧ K ⊆ Ioi 0
  · rw [compactSurvivalBound_eq_sInf P s₀ hK.1 hK.2.1 hK.2.2]; obtain ⟨κ₀, hκ₀⟩ := hK.1
    exact (csInf_le (bddBelow_deltaStar_image hsurv hs₀ hK.2.2) ⟨κ₀, hκ₀, rfl⟩).trans
      (deltaStar_le_half_sub P 1 κ₀ s₀)
  · rw [compactSurvivalBound_of_not_nonempty_compact P s₀ hK]
/-- Pointwise domination `compactSurvivalBound P K s₀ \le \delta_*(P, 1, \kappa, s_0)` for
`\kappa \in K`. -/
theorem compactSurvivalBound_le_deltaStar {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {K : Set ℝ} {s₀ κ : ℝ} (hs₀ : P.ε < s₀) (hK_compact : IsCompact K) (hK_sub : K ⊆ Ioi 0)
    (hκ_mem : κ ∈ K) : compactSurvivalBound P K s₀ ≤ deltaStar P 1 κ s₀ := by
  rw [compactSurvivalBound_eq_sInf P s₀ ⟨κ, hκ_mem⟩ hK_compact hK_sub]
  exact csInf_le (bddBelow_deltaStar_image hsurv hs₀ hK_sub) ⟨κ, hκ_mem, rfl⟩
/-- Uniform shell-thickness bound `s(t) - \varepsilon \ge compactSurvivalBound P K (s 0)`. -/
theorem compactSurvivalBound_le_sub_eps {P : AngiogenesisParams} {K : Set ℝ} {κ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hK_compact : IsCompact K) (hK_sub : K ⊆ Ioi 0)
    (hκ_mem : κ ∈ K) (hsol : IsClassicalRadialSolution P κ u₀ u s) :
    ∀ t ≥ 0, compactSurvivalBound P K (s 0) ≤ s t - P.ε := fun t ht ↦
  (compactSurvivalBound_le_deltaStar hsurv hsol.ε_lt_s_zero hK_compact hK_sub hκ_mem).trans
    (theorem_1_1_explicit hsurv hinit hsol t ht)
/-- Uniform compact-regime lower bound `C_K > 0` for classical radial solutions. -/
theorem proposition_1_2 {P : AngiogenesisParams} {K : Set ℝ} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ Ioi 0) :
    ∃ C_K > 0, ∀ {κ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
      κ ∈ K → s 0 = s₀ → P.HasInitialBounds s₀ u₀ → IsClassicalRadialSolution P κ u₀ u s →
      ∀ t ≥ 0, C_K ≤ deltaStar P 1 κ s₀ ∧ deltaStar P 1 κ s₀ ≤ s t - P.ε :=
  ⟨compactSurvivalBound P K s₀, compactSurvivalBound_pos hsurv hs₀ hK_compact hK_sub,
    fun hκ hs_z hinit hsol t ht ↦ by
      subst hs_z; exact ⟨compactSurvivalBound_le_deltaStar hsurv hs₀ hK_compact hK_sub hκ,
        theorem_1_1_explicit hsurv hinit hsol t ht⟩⟩
/-- Uniform compact-regime lower bound `C_K > 0` for classical 3D solutions. -/
theorem proposition_1_2_3D {P : AngiogenesisParams} {K : Set ℝ} {s₀ : ℝ}
    (hsurv : P.HasSurvivalRegime) (hs₀ : P.ε < s₀)
    (hK_compact : IsCompact K) (hK_sub : K ⊆ Ioi 0) :
    ∃ C_K > 0, ∀ {κ : ℝ} {u₀ : ℝ → ℝ} {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ},
      κ ∈ K → s 0 = s₀ → P.HasInitialBounds s₀ u₀ → IsClassical3DSolution P κ u₀ U s →
      ∀ t ≥ 0, C_K ≤ deltaStar P 1 κ s₀ ∧ deltaStar P 1 κ s₀ ≤ s t - P.ε :=
  ⟨compactSurvivalBound P K s₀, compactSurvivalBound_pos hsurv hs₀ hK_compact hK_sub,
    fun hκ hs_z hinit hsol t ht ↦ by
      subst hs_z; exact ⟨compactSurvivalBound_le_deltaStar hsurv hs₀ hK_compact hK_sub hκ,
        theorem_1_1_explicit_3D hsurv hinit hsol t ht⟩⟩

end Papers.arxiv_2607_05610
