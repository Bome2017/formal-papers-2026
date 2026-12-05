module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.MainStrongWellPosedness
public import Papers.arxiv_2608_19717.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Section 3 Weight Examples and Section 4 Model PDE Applications for `arXiv:2608.19717v1`

Formalizes:
1. All concrete quasi-decreasing weight examples from Section 3 (`main.tex` lines 726–755):
   * `isQuasiDecreasingWeight_exp_inv_rpow`: `exp(1 / t^α)` (`α ≥ 0`, `N_w = 1`),
   * `isQuasiDecreasingWeight_sin_inv_rpow_div_rpow` and `isQuasiDecreasingWeight_add_sin_inv_rpow`:
     `(2 + sin(1 / t^β)) / t^α` (`α ≥ 0`, `N_w = 3`),
   * `isQuasiDecreasingWeight_cos_log_div_rpow`: `(2 + cos(log(1 / t))) / t^α` (`α ≥ 0`, `N_w = 3`),
   * `isQuasiDecreasingWeight_step_oscillating_div_rpow`:
     `(3/2 + 1/2 * (-1)^⌊1/t⌋) / t^α` (`α ≥ 0`, `N_w = 2`),
   * `isQuasiDecreasingWeight_exp_log_cos_exp`:
     `exp(1/t) * log(1 + 1/t) * (2 + cos(exp(1/t)))` (`N_w = 3`).
2. The isotropic fractional-exponential model PDE (`\eqref{main eqn 2}`, `main.tex` lines
   1012–1172):
   * `modelSymbol` (`-t^α exp(t^β) ‖ξ‖^γ exp(‖ξ‖^δ)`) and `modelSpectralProfile`
     (`T^α ‖ξ‖^γ exp(‖ξ‖^δ)`),
   * `modelSymbol_isSpectralCompatible`: verification of spectral compatibility
     (`Assumption \ref{main as 5}`),
   * `mainAppl1` (`Theorem \ref{main appl 1}`): spectral-limit well-posedness for arbitrary
     `α, β, γ, δ : ℝ` and arbitrary quasi-decreasing `w`,
   * `mainAppl2` (`Theorem \ref{main appl 2}`): spatial Fourier weak well-posedness for
     `w(t) = t^(2α + 2θ)`,
   * `mainAppl3` (`Theorem \ref{main appl 3}`): strong well-posedness and maximal regularity for
     `0 < T < ∞`, `α ∈ (-1, 0]`, `w(t) = t^(2α + 2θ)`, `φ(ξ) = T^α ‖ξ‖^γ exp(‖ξ‖^δ)`,
   * `joint_hypotheses_nonvacuous`: unconditional non-degenerate joint-hypothesis witness on
     `EuclideanSpace ℝ (Fin 2)` with `T = 1`, singular weight `w(t) = t^(-1/2)`, singular
     symbol `modelSymbol (-1/2) 0 1 1`, and a non-zero compactly Fourier-supported Schwartz
     source simultaneously satisfying all well-posedness, compatibility, solution, and
     regularity predicates.
   * `advectionDiffusionSymbol` & `advectionDiffusion_spectral_wellPosed`: singular
     advection-diffusion operator `-t^α (-Δ)^(γ/2) + t^(-β) b · ∇` (Remark at lines 1161–1172).

## Main declarations

* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_exp_inv_rpow`
* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_sin_inv_rpow_div_rpow`
* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_add_sin_inv_rpow`
* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_cos_log_div_rpow`
* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_step_oscillating_div_rpow`
* `Papers.«arxiv-2608.19717».isQuasiDecreasingWeight_exp_log_cos_exp`
* `Papers.«arxiv-2608.19717».modelSymbol`, `Papers.«arxiv-2608.19717».modelSpectralProfile`,
  `Papers.«arxiv-2608.19717».modelSymbol_isSpectralCompatible`
* `Papers.«arxiv-2608.19717».mainAppl1` (`Theorem \ref{main appl 1}`)
* `Papers.«arxiv-2608.19717».mainAppl2` (`Theorem \ref{main appl 2}`)
* `Papers.«arxiv-2608.19717».mainAppl3` (`Theorem \ref{main appl 3}`)
* `Papers.«arxiv-2608.19717».joint_hypotheses_nonvacuous`
* `Papers.«arxiv-2608.19717».advectionDiffusionSymbol`,
  `Papers.«arxiv-2608.19717».advectionDiffusion_spectral_wellPosed`

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * Section 3 Example (lines 726–755): the concrete weight lemmas.
  * `\label{main eqn 2}` (lines 1012–1026): `modelSymbol`.
  * `\label{main appl 1}`: `mainAppl1`.
  * `\label{main appl 2}`: `mainAppl2`.
  * `\label{main appl 3}`: `mainAppl3`.
  * Section 4 Remark (lines 1161–1172): `advectionDiffusionSymbol`,
    `advectionDiffusion_spectral_wellPosed`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2608_19717

section Section3WeightExamples

/-- Exponentially blowing-up weight `w(t) = exp(1 / t^α)` (`α ≥ 0`) is quasi-decreasing on `(0, T)`
with `N_w = 1`. -/
theorem isQuasiDecreasingWeight_exp_inv_rpow (T : ℝ≥0∞) {α : ℝ} (hα : 0 ≤ α) :
    IsQuasiDecreasingWeight T (fun t : ℝ ↦ Real.exp (1 / t ^ α)) 1 := by
  refine IsQuasiDecreasingWeight.of_antitoneOn ?_ ?_ ?_
  · exact (Real.continuous_exp.measurable.comp
      (measurable_const.div (measurable_id.pow_const α))).aemeasurable
  · exact .of_forall fun t ↦ Real.exp_pos _
  · intro s hs t _ hst
    exact Real.exp_le_exp.mpr
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hs.1 α)
        (Real.rpow_le_rpow hs.1.le hst hα))

/-- Rapidly oscillating weight `w(t) = (2 + sin(1 / t^β)) / t^α` (`α ≥ 0`, `β : ℝ`) is
quasi-decreasing on `(0, T)` with `N_w = 3`. -/
theorem isQuasiDecreasingWeight_sin_inv_rpow_div_rpow (T : ℝ≥0∞) {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    IsQuasiDecreasingWeight T (fun t : ℝ ↦ (2 + Real.sin (1 / t ^ β)) / t ^ α) 3 := by
  refine IsQuasiDecreasingWeight.of_forall_div_le (by norm_num) ?_ ?_ ?_
  · exact (((measurable_const.add (Real.continuous_sin.measurable.comp
      (measurable_const.div (measurable_id.pow_const β)))).div
      (measurable_id.pow_const α))).aemeasurable
  · intro t ht
    have hsin : 0 < 2 + Real.sin (1 / t ^ β) := by linarith [Real.neg_one_le_sin (1 / t ^ β)]
    exact div_pos hsin (Real.rpow_pos_of_pos ht.1 α)
  · intro s hs t ht hst
    have hs_sin : 1 ≤ 2 + Real.sin (1 / s ^ β) := by linarith [Real.neg_one_le_sin (1 / s ^ β)]
    have ht_sin : 2 + Real.sin (1 / t ^ β) ≤ 3 := by linarith [Real.sin_le_one (1 / t ^ β)]
    have hs_pos : 0 < (2 + Real.sin (1 / s ^ β)) / s ^ α :=
      div_pos (by linarith) (Real.rpow_pos_of_pos hs.1 α)
    rw [div_le_iff₀ hs_pos]
    have hpow : s ^ α ≤ t ^ α := Real.rpow_le_rpow hs.1.le hst.le hα
    have hinv : (t ^ α)⁻¹ ≤ (s ^ α)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hs.1 α) hpow
    have hdiv : (t ^ α)⁻¹ ≤ (2 + Real.sin (1 / s ^ β)) / s ^ α := by
      calc (t ^ α)⁻¹ ≤ (s ^ α)⁻¹ := hinv
        _ = 1 / s ^ α := (one_div _).symm
        _ ≤ (2 + Real.sin (1 / s ^ β)) / s ^ α :=
            div_le_div_of_nonneg_right hs_sin (Real.rpow_nonneg hs.1.le α)
    calc (2 + Real.sin (1 / t ^ β)) / t ^ α
        = (2 + Real.sin (1 / t ^ β)) * (t ^ α)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 3 * (t ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right ht_sin (inv_nonneg.mpr (Real.rpow_nonneg ht.1.le α))
      _ ≤ 3 * ((2 + Real.sin (1 / s ^ β)) / s ^ α) := mul_le_mul_of_nonneg_left hdiv (by norm_num)

/-- Bounded oscillating weight `w(t) = 2 + sin(1 / t^β)` (`β : ℝ`) is quasi-decreasing on `(0, T)`
with `N_w = 3`. -/
theorem isQuasiDecreasingWeight_add_sin_inv_rpow (T : ℝ≥0∞) (β : ℝ) :
    IsQuasiDecreasingWeight T (fun t : ℝ ↦ 2 + Real.sin (1 / t ^ β)) 3 := by
  simpa using isQuasiDecreasingWeight_sin_inv_rpow_div_rpow T le_rfl β

/-- Logarithmically oscillating weight `w(t) = (2 + cos(log(1 / t))) / t^α` (`α ≥ 0`) is
quasi-decreasing on `(0, T)` with `N_w = 3`. -/
theorem isQuasiDecreasingWeight_cos_log_div_rpow (T : ℝ≥0∞) {α : ℝ} (hα : 0 ≤ α) :
    IsQuasiDecreasingWeight T (fun t : ℝ ↦ (2 + Real.cos (Real.log (1 / t))) / t ^ α) 3 := by
  refine IsQuasiDecreasingWeight.of_forall_div_le (by norm_num) ?_ ?_ ?_
  · exact (((measurable_const.add (Real.continuous_cos.measurable.comp
      (Real.measurable_log.comp (measurable_const.div measurable_id)))).div
      (measurable_id.pow_const α))).aemeasurable
  · intro t ht
    have hcos : 0 < 2 + Real.cos (Real.log (1 / t)) := by
      linarith [Real.neg_one_le_cos (Real.log (1 / t))]
    exact div_pos hcos (Real.rpow_pos_of_pos ht.1 α)
  · intro s hs t ht hst
    have hs_cos : 1 ≤ 2 + Real.cos (Real.log (1 / s)) := by
      linarith [Real.neg_one_le_cos (Real.log (1 / s))]
    have ht_cos : 2 + Real.cos (Real.log (1 / t)) ≤ 3 := by
      linarith [Real.cos_le_one (Real.log (1 / t))]
    have hs_pos : 0 < (2 + Real.cos (Real.log (1 / s))) / s ^ α :=
      div_pos (by linarith) (Real.rpow_pos_of_pos hs.1 α)
    rw [div_le_iff₀ hs_pos]
    have hpow : s ^ α ≤ t ^ α := Real.rpow_le_rpow hs.1.le hst.le hα
    have hinv : (t ^ α)⁻¹ ≤ (s ^ α)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hs.1 α) hpow
    have hdiv : (t ^ α)⁻¹ ≤ (2 + Real.cos (Real.log (1 / s))) / s ^ α := by
      calc (t ^ α)⁻¹ ≤ (s ^ α)⁻¹ := hinv
        _ = 1 / s ^ α := (one_div _).symm
        _ ≤ (2 + Real.cos (Real.log (1 / s))) / s ^ α :=
            div_le_div_of_nonneg_right hs_cos (Real.rpow_nonneg hs.1.le α)
    calc (2 + Real.cos (Real.log (1 / t))) / t ^ α
        = (2 + Real.cos (Real.log (1 / t))) * (t ^ α)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 3 * (t ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right ht_cos (inv_nonneg.mpr (Real.rpow_nonneg ht.1.le α))
      _ ≤ 3 * ((2 + Real.cos (Real.log (1 / s))) / s ^ α) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)

/-- Discontinuous jump weight `w(t) = (3/2 + 1/2 * (-1)^⌊1/t⌋) / t^α` (`α ≥ 0`) is
quasi-decreasing on `(0, T)` with `N_w = 2`. -/
theorem isQuasiDecreasingWeight_step_oscillating_div_rpow (T : ℝ≥0∞) {α : ℝ} (hα : 0 ≤ α) :
    IsQuasiDecreasingWeight T
      (fun t : ℝ ↦ ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / t⌋ : ℤ)) / t ^ α) 2 := by
  have hzpow_bd : ∀ k : ℤ, -1 ≤ (-1 : ℝ) ^ k ∧ (-1 : ℝ) ^ k ≤ 1 := fun k ↦ by
    rw [← abs_le, abs_zpow, abs_neg, abs_one, one_zpow]
  refine IsQuasiDecreasingWeight.of_forall_div_le (by norm_num) ?_ ?_ ?_
  · have hm_z : Measurable fun t : ℝ ↦ (-1 : ℝ) ^ (⌊1 / t⌋ : ℤ) :=
      (measurable_of_countable _).comp
        (Int.measurable_floor.comp (measurable_const.div measurable_id))
    exact (((measurable_const.add (measurable_const.mul hm_z)).div
      (measurable_id.pow_const α))).aemeasurable
  · intro t ht
    have hnum : 0 < (3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / t⌋ : ℤ) := by
      linarith [(hzpow_bd ⌊1 / t⌋).1]
    exact div_pos hnum (Real.rpow_pos_of_pos ht.1 α)
  · intro s hs t ht hst
    have hs_num : 1 ≤ (3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / s⌋ : ℤ) := by
      linarith [(hzpow_bd ⌊1 / s⌋).1]
    have ht_num : (3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / t⌋ : ℤ) ≤ 2 := by
      linarith [(hzpow_bd ⌊1 / t⌋).2]
    have hs_pos : 0 < ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / s⌋ : ℤ)) / s ^ α :=
      div_pos (by linarith) (Real.rpow_pos_of_pos hs.1 α)
    rw [div_le_iff₀ hs_pos]
    have hpow : s ^ α ≤ t ^ α := Real.rpow_le_rpow hs.1.le hst.le hα
    have hinv : (t ^ α)⁻¹ ≤ (s ^ α)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hs.1 α) hpow
    have hdiv : (t ^ α)⁻¹ ≤ ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / s⌋ : ℤ)) / s ^ α := by
      calc (t ^ α)⁻¹ ≤ (s ^ α)⁻¹ := hinv
        _ = 1 / s ^ α := (one_div _).symm
        _ ≤ ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / s⌋ : ℤ)) / s ^ α :=
            div_le_div_of_nonneg_right hs_num (Real.rpow_nonneg hs.1.le α)
    calc ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / t⌋ : ℤ)) / t ^ α
        = ((3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / t⌋ : ℤ)) * (t ^ α)⁻¹ :=
            div_eq_mul_inv _ _
      _ ≤ 2 * (t ^ α)⁻¹ :=
          mul_le_mul_of_nonneg_right ht_num (inv_nonneg.mpr (Real.rpow_nonneg ht.1.le α))
      _ ≤ 2 * (((3 / 2 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ) ^ (⌊1 / s⌋ : ℤ)) / s ^ α) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)

/-- Combined super-exponential and ultra-high-frequency oscillating weight
`w(t) = exp(1/t) * log(1 + 1/t) * (2 + cos(exp(1/t)))` is quasi-decreasing on `(0, T)` with
`N_w = 3`. -/
theorem isQuasiDecreasingWeight_exp_log_cos_exp (T : ℝ≥0∞) :
    IsQuasiDecreasingWeight T
      (fun t : ℝ ↦ Real.exp (1 / t) * Real.log (1 + 1 / t) * (2 + Real.cos (Real.exp (1 / t))))
      3 := by
  refine IsQuasiDecreasingWeight.of_forall_div_le (by norm_num) ?_ ?_ ?_
  · have hm_inv : Measurable fun t : ℝ ↦ 1 / t := measurable_const.div measurable_id
    have hm_exp : Measurable fun t : ℝ ↦ Real.exp (1 / t) :=
      Real.continuous_exp.measurable.comp hm_inv
    have hm_log : Measurable fun t : ℝ ↦ Real.log (1 + 1 / t) :=
      Real.measurable_log.comp (measurable_const.add hm_inv)
    exact ((hm_exp.mul hm_log).mul
      (measurable_const.add (Real.continuous_cos.measurable.comp hm_exp))).aemeasurable
  · intro t ht
    have hlog : 0 < Real.log (1 + 1 / t) :=
      Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr ht.1))
    have hcos : 0 < 2 + Real.cos (Real.exp (1 / t)) := by
      linarith [Real.neg_one_le_cos (Real.exp (1 / t))]
    exact mul_pos (mul_pos (Real.exp_pos _) hlog) hcos
  · intro s hs t ht hst
    have hs_log_pos : 0 < Real.log (1 + 1 / s) :=
      Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr hs.1))
    have ht_log_pos : 0 < Real.log (1 + 1 / t) :=
      Real.log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr ht.1))
    have hs_cos : 1 ≤ 2 + Real.cos (Real.exp (1 / s)) := by
      linarith [Real.neg_one_le_cos (Real.exp (1 / s))]
    have ht_cos : 2 + Real.cos (Real.exp (1 / t)) ≤ 3 := by
      linarith [Real.cos_le_one (Real.exp (1 / t))]
    have hs_pos : 0 < Real.exp (1 / s) * Real.log (1 + 1 / s) *
        (2 + Real.cos (Real.exp (1 / s))) :=
      mul_pos (mul_pos (Real.exp_pos _) hs_log_pos) (by linarith)
    rw [div_le_iff₀ hs_pos]
    have hinv_le : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs.1 hst.le
    have hexp_le : Real.exp (1 / t) ≤ Real.exp (1 / s) := Real.exp_le_exp.mpr hinv_le
    have hlog_le : Real.log (1 + 1 / t) ≤ Real.log (1 + 1 / s) :=
      Real.log_le_log (add_pos zero_lt_one (one_div_pos.mpr ht.1)) (by linarith)
    have hmono : Real.exp (1 / t) * Real.log (1 + 1 / t) ≤
        Real.exp (1 / s) * Real.log (1 + 1 / s) :=
      mul_le_mul hexp_le hlog_le ht_log_pos.le (Real.exp_pos _).le
    calc Real.exp (1 / t) * Real.log (1 + 1 / t) * (2 + Real.cos (Real.exp (1 / t)))
        ≤ Real.exp (1 / t) * Real.log (1 + 1 / t) * 3 :=
          mul_le_mul_of_nonneg_left ht_cos (mul_nonneg (Real.exp_pos _).le ht_log_pos.le)
      _ ≤ Real.exp (1 / s) * Real.log (1 + 1 / s) * 3 :=
          mul_le_mul_of_nonneg_right hmono (by norm_num)
      _ ≤ 3 * (Real.exp (1 / s) * Real.log (1 + 1 / s) * (2 + Real.cos (Real.exp (1 / s)))) := by
          rw [mul_comm _ 3]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hs_log_pos.le) hs_cos

end Section3WeightExamples

section ToyModelDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Isotropic fractional-exponential toy model pseudo-differential symbol
`modelSymbol α β γ δ (t, ξ) = -t^α exp(t^β) ‖ξ‖^γ exp(‖ξ‖^δ)`. -/
@[expose]
def modelSymbol (α β γ δ : ℝ) (p : ℝ × E) : ℂ :=
  -(((p.1 ^ α * Real.exp (p.1 ^ β) * ‖p.2‖ ^ γ * Real.exp (‖p.2‖ ^ δ) : ℝ) : ℂ))

/-- Definitional unfolding of `modelSymbol`. -/
theorem modelSymbol_def (α β γ δ : ℝ) (p : ℝ × E) :
    modelSymbol α β γ δ p =
      -(((p.1 ^ α * Real.exp (p.1 ^ β) * ‖p.2‖ ^ γ * Real.exp (‖p.2‖ ^ δ) : ℝ) : ℂ)) := rfl

/-- Spectral profile `φ(ξ) = T^α ‖ξ‖^γ exp(‖ξ‖^δ)` for the isotropic fractional-exponential
model PDE. -/
@[expose]
def modelSpectralProfile (T α γ δ : ℝ) (ξ : E) : ℂ :=
  ((T ^ α * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ) : ℝ) : ℂ)

/-- Definitional unfolding of `modelSpectralProfile`. -/
theorem modelSpectralProfile_def (T α γ δ : ℝ) (ξ : E) :
    modelSpectralProfile T α γ δ ξ = ((T ^ α * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ) : ℝ) : ℂ) := rfl

private lemma measurable_modelSymbol [MeasurableSpace E] [BorelSpace E] (α β γ δ : ℝ) :
    Measurable (modelSymbol α β γ δ : ℝ × E → ℂ) := by
  have ht : Measurable fun p : ℝ × E ↦ p.1 ^ α * Real.exp (p.1 ^ β) :=
    (measurable_fst.pow_const α).mul
      (Real.continuous_exp.measurable.comp (measurable_fst.pow_const β))
  have hx1 : Measurable fun p : ℝ × E ↦ ‖p.2‖ ^ γ :=
    (continuous_norm.measurable.comp measurable_snd).pow_const γ
  have hx2 : Measurable fun p : ℝ × E ↦ Real.exp (‖p.2‖ ^ δ) :=
    Real.continuous_exp.measurable.comp
      ((continuous_norm.measurable.comp measurable_snd).pow_const δ)
  exact (Complex.continuous_ofReal.measurable.comp ((ht.mul hx1).mul hx2)).neg

private lemma measurable_modelSpectralProfile [MeasurableSpace E] [BorelSpace E]
    (T α γ δ : ℝ) : Measurable (modelSpectralProfile T α γ δ : E → ℂ) :=
  Complex.continuous_ofReal.measurable.comp
    ((measurable_const.mul (continuous_norm.measurable.pow_const γ)).mul
      (Real.continuous_exp.measurable.comp (continuous_norm.measurable.pow_const δ)))

private lemma enorm_modelSymbol_zero_of_pos {s : ℝ} (hs : 0 < s) (α γ δ : ℝ) (ξ : E) :
    ‖modelSymbol α 0 γ δ (s, ξ)‖ₑ =
      ENNReal.ofReal (Real.exp 1 * s ^ α * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ)) := by
  have hnonneg : 0 ≤ s ^ α * Real.exp 1 * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le α) (Real.exp_pos 1).le)
      (Real.rpow_nonneg (norm_nonneg ξ) γ)) (Real.exp_pos _).le
  rw [modelSymbol_def, Real.rpow_zero, eNorm_neg, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hnonneg]
  congr 1; ring

end ToyModelDefs

section ToyModelPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma modelSymbol_isElliptic (T : ℝ≥0∞) (α β γ δ : ℝ) :
    IsEllipticSymbol T (modelSymbol α β γ δ : ℝ × E → ℂ) := by
  have hfst : ∀ᵐ p : ℝ × E ∂(volume.restrict (IooENN T)).prod volume, p.1 ∈ IooENN T :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (IooENN T))
      (ν := (volume : Measure E))).ae (ae_restrict_mem (measurableSet_IooENN T))
  refine hfst.mono fun p hp ↦ ?_
  rw [modelSymbol_def, Complex.neg_re, Complex.ofReal_re, neg_nonpos]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.1.le α) (Real.exp_pos _).le)
    (Real.rpow_nonneg (norm_nonneg _) γ)) (Real.exp_pos _).le

private lemma modelSymbol_isInteriorTimeLocallyIntegrable (T : ℝ≥0∞) (α β γ δ : ℝ) :
    IsInteriorTimeLocallyIntegrableSymbol T (modelSymbol α β γ δ : ℝ × E → ℂ) := by
  refine .of_forall fun ξ s t hs _ _ ↦ ?_
  have hc_real : ContinuousOn (fun r : ℝ ↦
      r ^ α * Real.exp (r ^ β) * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ)) (Icc s t) := by
    have hpos : ∀ r ∈ Icc s t, r ≠ 0 := fun r hr ↦ (hs.trans_le hr.1).ne'
    have hpowα : ContinuousOn (fun r : ℝ ↦ r ^ α) (Icc s t) := fun r hr ↦
      (ContinuousAt.rpow_const continuousAt_id (Or.inl (hpos r hr))).continuousWithinAt
    have hpowβ : ContinuousOn (fun r : ℝ ↦ r ^ β) (Icc s t) := fun r hr ↦
      (ContinuousAt.rpow_const continuousAt_id (Or.inl (hpos r hr))).continuousWithinAt
    exact ((hpowα.mul (Real.continuous_exp.comp_continuousOn hpowβ)).mul
      continuousOn_const).mul continuousOn_const
  have hc : ContinuousOn (fun r : ℝ ↦ modelSymbol α β γ δ (r, ξ)) (Icc s t) :=
    (Complex.continuous_ofReal.comp_continuousOn hc_real).neg
  exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).hasFiniteIntegral

/-- **Toy model spectral-limit well-posedness**: for arbitrary real parameters `α, β, γ, δ : ℝ` and
any quasi-decreasing weight `w`, the model Cauchy problem with symbol `modelSymbol α β γ δ` has a
unique spectral-limit solution `u = duhamelCandidate T (modelSymbol α β γ δ) f` for every
`f ∈ L_{2,loc}((0, T) × E, w)`, satisfying the weighted `L_{∞,2,loc}(w/t)` and `L_{2,loc}(w/t²)`
a priori bounds. -/
theorem mainAppl1 {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} (α β γ δ : ℝ) {f : ℝ × E → ℂ}
    (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f) :
    IsSpectralLimitSolution T (modelSymbol α β γ δ) f
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1)
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ w p.1 / p.1)
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1)
          (duhamelCandidate T (modelSymbol α β γ δ) f) ^ 2 ≤
        ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
            (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
          (duhamelCandidate T (modelSymbol α β γ δ) f) ^ 2 ≤
        4 * ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
            (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ v : ℝ × E → ℂ, IsSpectralLimitSolution T (modelSymbol α β γ δ) f v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume]
        duhamelCandidate T (modelSymbol α β γ δ) f) :=
  mainThm hw hf_w (measurable_modelSymbol α β γ δ).aestronglyMeasurable
    (modelSymbol_isElliptic T α β γ δ) (modelSymbol_isInteriorTimeLocallyIntegrable T α β γ δ)

private lemma integrableOn_Ioo_rpow_enorm {t r : ℝ} (ht : 0 < t) (hr : -1 < r) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ r) ∂volume < ⊤ := by
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr hr
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)).trans_lt
    hi.hasFiniteIntegral
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le r)]

private lemma integrableOn_ball_norm_rpow_enorm {R s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) :
    ∫⁻ ξ in Metric.ball (0 : E) R, ENNReal.ofReal (‖ξ‖ ^ s) ∂volume < ⊤ := by
  have hi : IntegrableOn (fun ξ : E ↦ ‖ξ‖ ^ s) (Metric.ball 0 R) volume :=
    TauCeti.integrableOn_norm_rpow_ball hs
  refine (lintegral_mono fun ξ ↦ ?_).trans_lt hi.hasFiniteIntegral
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s)]

private lemma modelSymbol_isWeightCompatible (T : ℝ≥0∞) {α γ δ θ : ℝ}
    (hα : -1 < α) (hγ : -((Module.finrank ℝ E : ℝ) / 2) < γ) (hδ : 0 ≤ δ) (hθ : θ < 3 / 2) :
    IsWeightCompatibleLocallyIntegrableSymbol T
      (fun t : ℝ ↦ t ^ (2 * α + 2 * θ)) (modelSymbol α 0 γ δ : ℝ × E → ℂ) := by
  intro t ht R hR
  let C1 : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1 * Real.exp (R ^ δ))
  let C2 : ℝ≥0∞ := ENNReal.ofReal ((Real.exp 1 * Real.exp (R ^ δ)) ^ 2)
  have hB1 : ∀ s ∈ Ioo 0 t, ∀ ξ ∈ Metric.ball (0 : E) R,
      ‖modelSymbol α 0 γ δ (s, ξ)‖ₑ ≤ C1 * (ENNReal.ofReal (s ^ α) * ENNReal.ofReal (‖ξ‖ ^ γ)) :=
    fun s hs ξ hξ ↦ by
      rw [enorm_modelSymbol_zero_of_pos hs.1 α γ δ ξ]
      have hξR : ‖ξ‖ ^ δ ≤ R ^ δ :=
        Real.rpow_le_rpow (norm_nonneg ξ) (mem_ball_zero_iff.mp hξ).le hδ
      have hexp_le : Real.exp (‖ξ‖ ^ δ) ≤ Real.exp (R ^ δ) := Real.exp_le_exp.mpr hξR
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le α),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnonneg : 0 ≤ Real.exp 1 * s ^ α * ‖ξ‖ ^ γ :=
        mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg hs.1.le α))
          (Real.rpow_nonneg (norm_nonneg ξ) γ)
      calc Real.exp 1 * s ^ α * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ)
          ≤ Real.exp 1 * s ^ α * ‖ξ‖ ^ γ * Real.exp (R ^ δ) :=
            mul_le_mul_of_nonneg_left hexp_le hnonneg
        _ = Real.exp 1 * Real.exp (R ^ δ) * (s ^ α * ‖ξ‖ ^ γ) := by ring
  have hB2 : ∀ s ∈ Ioo 0 t, ∀ ξ ∈ Metric.ball (0 : E) R,
      ‖modelSymbol α 0 γ δ (s, ξ)‖ₑ ^ 2 *
          (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (s ^ (2 * α + 2 * θ)) 0)) ≤
        C2 * (ENNReal.ofReal (s ^ (2 - 2 * θ)) * ENNReal.ofReal (‖ξ‖ ^ (2 * γ))) :=
    fun s hs ξ hξ ↦ by
      have hprod_nonneg : 0 ≤ Real.exp 1 * s ^ α * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg hs.1.le α))
          (Real.rpow_nonneg (norm_nonneg ξ) γ)) (Real.exp_pos _).le
      rw [enorm_modelSymbol_zero_of_pos hs.1 α γ δ ξ,
        max_eq_left (Real.rpow_pos_of_pos hs.1 _).le,
        ← ENNReal.ofReal_pow hprod_nonneg,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hs.1 _),
        ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hξR : ‖ξ‖ ^ δ ≤ R ^ δ :=
        Real.rpow_le_rpow (norm_nonneg ξ) (mem_ball_zero_iff.mp hξ).le hδ
      have hexp_sq : Real.exp (‖ξ‖ ^ δ) ^ 2 ≤ Real.exp (R ^ δ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hξR) 2
      have hs_eq : (s ^ α) ^ 2 * (s ^ 2 / s ^ (2 * α + 2 * θ)) = s ^ (2 - 2 * θ) := by
        rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_natCast s 2, Nat.cast_ofNat,
          ← Real.rpow_mul hs.1.le, mul_div_assoc', ← Real.rpow_add hs.1, ← Real.rpow_sub hs.1]
        congr 1; ring
      have hξ_eq : (‖ξ‖ ^ γ) ^ 2 = ‖ξ‖ ^ (2 * γ) := by
        rw [← Real.rpow_natCast (‖ξ‖ ^ γ) 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg ξ)]
        congr 1; ring
      calc (Real.exp 1 * s ^ α * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ)) ^ 2 *
            (s ^ 2 / s ^ (2 * α + 2 * θ))
          = Real.exp 1 ^ 2 * ((s ^ α) ^ 2 * (s ^ 2 / s ^ (2 * α + 2 * θ))) *
              (‖ξ‖ ^ γ) ^ 2 * Real.exp (‖ξ‖ ^ δ) ^ 2 := by ring
        _ = Real.exp 1 ^ 2 * s ^ (2 - 2 * θ) * ‖ξ‖ ^ (2 * γ) * Real.exp (‖ξ‖ ^ δ) ^ 2 := by
            rw [hs_eq, hξ_eq]
        _ ≤ Real.exp 1 ^ 2 * s ^ (2 - 2 * θ) * ‖ξ‖ ^ (2 * γ) * Real.exp (R ^ δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hexp_sq (mul_nonneg (mul_nonneg (sq_nonneg _)
              (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (norm_nonneg ξ) _))
        _ = (Real.exp 1 * Real.exp (R ^ δ)) ^ 2 * (s ^ (2 - 2 * θ) * ‖ξ‖ ^ (2 * γ)) := by ring
  have hm_s1 : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ α) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)
  have hm_s2 : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (2 - 2 * θ)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (2 - 2 * θ))
  have hm_x1 : Measurable fun ξ : E ↦ ENNReal.ofReal (‖ξ‖ ^ γ) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const γ)
  have hm_x2 : Measurable fun ξ : E ↦ ENNReal.ofReal (‖ξ‖ ^ (2 * γ)) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const (2 * γ))
  have hrow1 : ∀ s : ℝ,
      ∫⁻ ξ in Metric.ball (0 : E) R, C1 * (ENNReal.ofReal (s ^ α) * ENNReal.ofReal (‖ξ‖ ^ γ))
        ∂volume =
      C1 * ENNReal.ofReal (s ^ α) *
        ∫⁻ ξ in Metric.ball (0 : E) R, ENNReal.ofReal (‖ξ‖ ^ γ) ∂volume := fun s ↦ by
    simp_rw [← mul_assoc]
    exact lintegral_const_mul _ hm_x1
  have hrow2 : ∀ s : ℝ,
      ∫⁻ ξ in Metric.ball (0 : E) R,
        C2 * (ENNReal.ofReal (s ^ (2 - 2 * θ)) * ENNReal.ofReal (‖ξ‖ ^ (2 * γ))) ∂volume =
      C2 * ENNReal.ofReal (s ^ (2 - 2 * θ)) *
        ∫⁻ ξ in Metric.ball (0 : E) R, ENNReal.ofReal (‖ξ‖ ^ (2 * γ)) ∂volume := fun s ↦ by
    simp_rw [← mul_assoc]
    exact lintegral_const_mul _ hm_x2
  have hm_row1 : Measurable fun s : ℝ ↦
      ∫⁻ ξ in Metric.ball (0 : E) R, C1 * (ENNReal.ofReal (s ^ α) * ENNReal.ofReal (‖ξ‖ ^ γ))
        ∂volume := by
    simp_rw [hrow1]
    exact (measurable_const.mul hm_s1).mul measurable_const
  have hle : ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
        ‖modelSymbol α 0 γ δ (s, ξ)‖ₑ + ‖modelSymbol α 0 γ δ (s, ξ)‖ₑ ^ 2 *
          (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (s ^ (2 * α + 2 * θ)) 0)) ∂volume
        ∂volume ≤
      C1 * (∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ α) ∂volume) *
          (∫⁻ ξ in Metric.ball (0 : E) R, ENNReal.ofReal (‖ξ‖ ^ γ) ∂volume) +
        C2 * (∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (2 - 2 * θ)) ∂volume) *
          (∫⁻ ξ in Metric.ball (0 : E) R, ENNReal.ofReal (‖ξ‖ ^ (2 * γ)) ∂volume) := by
    calc ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
          ‖modelSymbol α 0 γ δ (s, ξ)‖ₑ + ‖modelSymbol α 0 γ δ (s, ξ)‖ₑ ^ 2 *
            (ENNReal.ofReal (s ^ 2) / ENNReal.ofReal (max (s ^ (2 * α + 2 * θ)) 0)) ∂volume
          ∂volume
        ≤ ∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
            C1 * (ENNReal.ofReal (s ^ α) * ENNReal.ofReal (‖ξ‖ ^ γ)) +
            C2 * (ENNReal.ofReal (s ^ (2 - 2 * θ)) * ENNReal.ofReal (‖ξ‖ ^ (2 * γ))) ∂volume
            ∂volume := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun ξ hξ ↦ ?_)
          exact add_le_add (hB1 s hs ξ hξ) (hB2 s hs ξ hξ)
      _ = ∫⁻ s in Ioo 0 t,
            ((∫⁻ ξ in Metric.ball (0 : E) R,
                C1 * (ENNReal.ofReal (s ^ α) * ENNReal.ofReal (‖ξ‖ ^ γ)) ∂volume) +
              (∫⁻ ξ in Metric.ball (0 : E) R,
                C2 * (ENNReal.ofReal (s ^ (2 - 2 * θ)) * ENNReal.ofReal (‖ξ‖ ^ (2 * γ)))
                ∂volume)) ∂volume := by
          refine lintegral_congr fun s ↦ lintegral_add_left
            (measurable_const.mul (measurable_const.mul hm_x1)) _
      _ = (∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
              C1 * (ENNReal.ofReal (s ^ α) * ENNReal.ofReal (‖ξ‖ ^ γ)) ∂volume ∂volume) +
            (∫⁻ s in Ioo 0 t, ∫⁻ ξ in Metric.ball (0 : E) R,
              C2 * (ENNReal.ofReal (s ^ (2 - 2 * θ)) * ENNReal.ofReal (‖ξ‖ ^ (2 * γ)))
              ∂volume ∂volume) := lintegral_add_left hm_row1 _
      _ = C1 * (∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ α) ∂volume) *
              (∫⁻ ξ in Metric.ball (0 : E) R, ENNReal.ofReal (‖ξ‖ ^ γ) ∂volume) +
            C2 * (∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (2 - 2 * θ)) ∂volume) *
              (∫⁻ ξ in Metric.ball (0 : E) R, ENNReal.ofReal (‖ξ‖ ^ (2 * γ)) ∂volume) := by
          congr 1
          · rw [lintegral_congr fun s ↦ hrow1 s, lintegral_mul_const _ (hm_s1.const_mul C1),
              lintegral_const_mul _ hm_s1]
          · rw [lintegral_congr fun s ↦ hrow2 s, lintegral_mul_const _ (hm_s2.const_mul C2),
              lintegral_const_mul _ hm_s2]
  have hd_le : -(Module.finrank ℝ E : ℝ) ≤ -((Module.finrank ℝ E : ℝ) / 2) := by
    have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    linarith
  have hs1 := integrableOn_Ioo_rpow_enorm ht.1 hα
  have hs2 := integrableOn_Ioo_rpow_enorm ht.1 (show -1 < 2 - 2 * θ by linarith)
  have hx1 := integrableOn_ball_norm_rpow_enorm (R := R) (hd_le.trans_lt hγ)
  have hx2 := integrableOn_ball_norm_rpow_enorm (R := R) (show -(Module.finrank ℝ E : ℝ) < 2 * γ by
    linarith)
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs1) hx1,
     ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs2) hx2⟩)

/-- **Toy model spatial Fourier weak well-posedness**: for `α > -1`, `β = 0`, `γ > -d / 2`,
`δ ≥ 0`, and `θ < 3 / 2` with `θ ≤ -α`, setting `w(t) = t ^ (2α + 2θ)`, the model Cauchy problem
with symbol `modelSymbol α β γ δ` admits a spatial Fourier weak solution
`u = duhamelCandidate T (modelSymbol α β γ δ) f` in `L_{2,loc}((0, T) × E, w)` for every
`f ∈ L_{2,loc}((0, T) × E, w)`, satisfying the weighted `L_{∞,2,loc}(w/t)` and `L_{2,loc}(w/t²)`
a priori bounds, and `u` is unique among spatial Fourier weak solutions in `L_{2,loc}(w / t²)`. -/
theorem mainAppl2 {T : ℝ≥0∞} {α β γ δ θ : ℝ} (hα : -1 < α) (hβ : β = 0)
    (hγ : -((Module.finrank ℝ E : ℝ) / 2) < γ) (hδ : 0 ≤ δ) (hθ1 : θ < 3 / 2) (hθ2 : θ ≤ -α)
    {f : ℝ × E → ℂ}
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ)) f) :
    IsSpatialFourierWeakSolution T (modelSymbol α β γ δ) f
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ))
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1)
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1 ^ 2)
      (duhamelCandidate T (modelSymbol α β γ δ) f) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1)
          (duhamelCandidate T (modelSymbol α β γ δ) f) ^ 2 ≤
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ)) f ^ 2) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1 ^ 2)
          (duhamelCandidate T (modelSymbol α β γ δ) f) ^ 2 ≤
        4 * weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ)) f ^ 2) ∧
    (∀ v : ℝ × E → ℂ, IsSpatialFourierWeakSolution T (modelSymbol α β γ δ) f v →
      MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1 ^ 2) v →
        v =ᵐ[(volume.restrict (IooENN T)).prod volume]
          duhamelCandidate T (modelSymbol α β γ δ) f) := by
  subst hβ
  have hw := isQuasiDecreasingWeight_rpow_of_nonpos T (r := 2 * α + 2 * θ) (by linarith)
  have hcompat := modelSymbol_isWeightCompatible T hα hγ hδ hθ1
  have h := mainThm2 hw hf_w (measurable_modelSymbol α 0 γ δ).aestronglyMeasurable
    (modelSymbol_isElliptic T α 0 γ δ) hcompat
  simpa only [ENNReal.ofReal_one, one_mul, mul_one] using h

/-- **Spectral compatibility of the toy model symbol**: for `0 < T`, `α ≤ 0`, `θ < 1 / 2`, and
arbitrary `γ, δ : ℝ`, the symbol `modelSymbol α 0 γ δ` is spectrally compatible with
`modelSpectralProfile T α γ δ` relative to the power weight `t ↦ t ^ (2 * α + 2 * θ)` on
`(0, T)`. -/
theorem modelSymbol_isSpectralCompatible {T α γ δ θ : ℝ} (hT : 0 < T) (hα_le : α ≤ 0)
    (hθ1 : θ < 1 / 2) :
    IsSpectralCompatibleSymbol (ENNReal.ofReal T) (fun t ↦ t ^ (2 * α + 2 * θ))
      (modelSymbol α 0 γ δ : ℝ × E → ℂ) (modelSpectralProfile T α γ δ) := by
  let w : ℝ → ℝ := fun t ↦ t ^ (2 * α + 2 * θ)
  let φ : E → ℂ := modelSpectralProfile T α γ δ
  let ψ : ℝ × E → ℂ := modelSymbol α 0 γ δ
  have hφ_nonneg : ∀ ξ : E, (φ ξ).im = 0 ∧ 0 ≤ (φ ξ).re := fun ξ ↦ by
    refine ⟨by simp [φ, modelSpectralProfile_def], ?_⟩
    dsimp only [φ]
    rw [modelSpectralProfile_def, Complex.ofReal_re]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le α) (Real.rpow_nonneg (norm_nonneg ξ) γ))
      (Real.exp_pos _).le
  have hspec_ell : IsSpectralEllipticSymbol (ENNReal.ofReal T) ψ φ := by
    refine ⟨.of_forall hφ_nonneg, ?_⟩
    have hfst : ∀ᵐ p : ℝ × E ∂(volume.restrict (IooENN (ENNReal.ofReal T))).prod volume,
        p.1 ∈ IooENN (ENNReal.ofReal T) :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (IooENN (ENNReal.ofReal T)))
        (ν := (volume : Measure E))).ae (ae_restrict_mem (measurableSet_IooENN (ENNReal.ofReal T)))
    refine hfst.mono fun p hp ↦ ?_
    have hpT : p.1 < T := (ENNReal.ofReal_lt_ofReal_iff hT).mp hp.2
    have hpow_ge : T ^ α ≤ p.1 ^ α := Real.rpow_le_rpow_of_nonpos hp.1 hpT.le hα_le
    have hexp_ge : 1 ≤ Real.exp (p.1 ^ (0 : ℝ)) := by
      rw [Real.rpow_zero]; exact Real.one_le_exp zero_le_one
    have hmul_ge : T ^ α ≤ p.1 ^ α * Real.exp (p.1 ^ (0 : ℝ)) := by
      calc T ^ α ≤ p.1 ^ α := hpow_ge
        _ = p.1 ^ α * 1 := (mul_one _).symm
        _ ≤ p.1 ^ α * Real.exp (p.1 ^ (0 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg hp.1.le α)
    have hx_nonneg : 0 ≤ ‖p.2‖ ^ γ * Real.exp (‖p.2‖ ^ δ) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) γ) (Real.exp_pos _).le
    dsimp only [ψ, φ]
    rw [modelSymbol_def, Complex.neg_re, Complex.ofReal_re, modelSpectralProfile_def,
      Complex.ofReal_re, neg_le_neg_iff]
    calc T ^ α * ‖p.2‖ ^ γ * Real.exp (‖p.2‖ ^ δ)
        = T ^ α * (‖p.2‖ ^ γ * Real.exp (‖p.2‖ ^ δ)) := by ring
      _ ≤ (p.1 ^ α * Real.exp (p.1 ^ (0 : ℝ))) * (‖p.2‖ ^ γ * Real.exp (‖p.2‖ ^ δ)) :=
          mul_le_mul_of_nonneg_right hmul_ge hx_nonneg
      _ = p.1 ^ α * Real.exp (p.1 ^ (0 : ℝ)) * ‖p.2‖ ^ γ * Real.exp (‖p.2‖ ^ δ) := by ring
  refine ⟨hspec_ell, fun t ht ↦ ?_⟩
  have hratio_bd : ∀ s ∈ Ioo 0 t, ∀ ξ : E,
      symbolRatioENorm φ ψ (s, ξ) ≤ ENNReal.ofReal (Real.exp 1 * T ^ (-α) * s ^ α) :=
    fun s hs ξ ↦ by
      by_cases h0 : ψ (s, ξ) = 0
      · rw [symbolRatioENorm_of_eq_zero h0]; exact bot_le
      · rw [symbolRatioENorm_of_ne_zero h0]
        have hξ_pos : 0 < ‖ξ‖ ^ γ := by
          refine lt_of_le_of_ne (Real.rpow_nonneg (norm_nonneg ξ) γ) (Ne.symm fun heq ↦ h0 ?_)
          simp [ψ, modelSymbol_def, heq]
        have hφ_pos : 0 < T ^ α * ‖ξ‖ ^ γ * Real.exp (‖ξ‖ ^ δ) :=
          mul_pos (mul_pos (Real.rpow_pos_of_pos hT α) hξ_pos) (Real.exp_pos _)
        dsimp only [ψ, φ]
        rw [enorm_modelSymbol_zero_of_pos hs.1 α γ δ ξ, modelSpectralProfile_def,
          ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le,
          ← ENNReal.ofReal_div_of_pos hφ_pos]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hTα : T ^ α ≠ 0 := (Real.rpow_pos_of_pos hT α).ne'
        have hξγ : ‖ξ‖ ^ γ ≠ 0 := hξ_pos.ne'
        have hexpξ : Real.exp (‖ξ‖ ^ δ) ≠ 0 := (Real.exp_pos _).ne'
        rw [Real.rpow_neg hT.le α]
        field_simp [hTα, hξγ, hexpξ]
  let C : ℝ := (Real.exp 1 * T ^ (-α)) ^ 2
  have hle : ∫⁻ s in Ioo 0 t,
        (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
          (ENNReal.ofReal (max (w s) 0))⁻¹ ∂volume ≤
      ENNReal.ofReal C * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ (-2 * θ)) ∂volume := by
    rw [← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have hess : essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume ≤
        ENNReal.ofReal (Real.exp 1 * T ^ (-α) * s ^ α) :=
      essSup_le_of_ae_le _ (.of_forall (hratio_bd s hs))
    have hws_pos : 0 < w s := Real.rpow_pos_of_pos hs.1 _
    have hratio_nonneg : 0 ≤ Real.exp 1 * T ^ (-α) * s ^ α :=
      mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg hT.le _))
        (Real.rpow_nonneg hs.1.le α)
    calc (essSup (fun ξ : E ↦ symbolRatioENorm φ ψ (s, ξ)) volume) ^ 2 *
          (ENNReal.ofReal (max (w s) 0))⁻¹
        ≤ ENNReal.ofReal (Real.exp 1 * T ^ (-α) * s ^ α) ^ 2 * (ENNReal.ofReal (w s))⁻¹ := by
          rw [max_eq_left hws_pos.le]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bot_le hess 2) bot_le
      _ = ENNReal.ofReal ((Real.exp 1 * T ^ (-α) * s ^ α) ^ 2 / w s) := by
          rw [← ENNReal.ofReal_pow hratio_nonneg, ENNReal.ofReal_div_of_pos hws_pos,
            div_eq_mul_inv]
      _ = ENNReal.ofReal (C * s ^ (-2 * θ)) := by
          congr 1
          have hs_eq : (s ^ α) ^ 2 / s ^ (2 * α + 2 * θ) = s ^ (-2 * θ) := by
            rw [← Real.rpow_natCast (s ^ α) 2, Nat.cast_ofNat, ← Real.rpow_mul hs.1.le,
              ← Real.rpow_sub hs.1]
            congr 1; ring
          dsimp only [C, w]
          rw [mul_pow, mul_div_assoc, hs_eq]
      _ = ENNReal.ofReal C * ENNReal.ofReal (s ^ (-2 * θ)) :=
          ENNReal.ofReal_mul (sq_nonneg _)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (integrableOn_Ioo_rpow_enorm ht.1 (by linarith)))

/-- **Toy model strong well-posedness and maximal regularity**: for `0 < T < ∞`, `α ∈ (-1, 0]`,
`β = 0`, `γ > -d / 2`, `δ ≥ 0`, and `θ < 1 / 2` with `θ ≤ -α`, setting `w(t) = t ^ (2α + 2θ)`
and `φ(ξ) = T ^ α ‖ξ‖ ^ γ exp(‖ξ‖ ^ δ)`, the model Cauchy problem with symbol
`modelSymbol α β γ δ` admits a unique strong solution
`u = duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f` in
`L_{∞,2,loc}(w/t) ∩ L_{2,loc}(w/t²) ∩ H^φ_{2,loc}(w)`, satisfying the maximal regularity and
weighted mixed-norm a priori bounds. -/
theorem mainAppl3 {T : ℝ} (hT : 0 < T) {α β γ δ θ : ℝ} (hα_gt : -1 < α) (hα_le : α ≤ 0)
    (hβ : β = 0) (hγ : -((Module.finrank ℝ E : ℝ) / 2) < γ) (hδ : 0 ≤ δ) (hθ1 : θ < 1 / 2)
    (hθ2 : θ ≤ -α) {f : ℝ × E → ℂ}
    (hf_w : MemWeightedMixedLpLoc (ENNReal.ofReal T) 2 2
      (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ)) f) :
    IsStrongSolution (ENNReal.ofReal T) (modelSymbol α β γ δ) f
      (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc (ENNReal.ofReal T) 2 ⊤
      (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1)
      (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f) ∧
    MemWeightedMixedLpLoc (ENNReal.ofReal T) 2 2
      (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1 ^ 2)
      (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f) ∧
    MemPhiPotentialLoc (ENNReal.ofReal T) (fun t : ℝ ↦ t ^ (2 * α + 2 * θ))
      (modelSpectralProfile T α γ δ)
      (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f) ∧
    (∀ t ∈ IooENN (ENNReal.ofReal T),
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1)
          (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f) ^ 2 ≤
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ)) f ^ 2) ∧
    (∀ t ∈ IooENN (ENNReal.ofReal T),
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ) / p.1 ^ 2)
          (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f) ^ 2 ≤
        4 * weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ)) f ^ 2) ∧
    (∀ t ∈ IooENN (ENNReal.ofReal T),
      weightedMixedELpNorm 2 1 (volume.restrict (Ioo 0 t)) (fun _ ↦ 1)
          (pseudoDiffOp (ENNReal.ofReal T) (modelSymbol α β γ δ)
            (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f)) ≤
        (∫⁻ s in Ioo 0 t,
          (essSup (fun ξ : E ↦ symbolRatioENorm (modelSpectralProfile T α γ δ)
            (modelSymbol α β γ δ) (s, ξ)) volume) ^ 2 *
            (ENNReal.ofReal (max (s ^ (2 * α + 2 * θ)) 0))⁻¹ ∂volume) ^ (1 / 2 : ℝ) *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
            (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ))
            (pseudoDiffOp (ENNReal.ofReal T) (fun p : ℝ × E ↦ modelSpectralProfile T α γ δ p.2)
              (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f))) ∧
    (∀ t ∈ IooENN (ENNReal.ofReal T),
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ))
          (pseudoDiffOp (ENNReal.ofReal T) (fun p : ℝ × E ↦ modelSpectralProfile T α γ δ p.2)
            (duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f)) ^ 2 ≤
        weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
          (fun p : ℝ × E ↦ p.1 ^ (2 * α + 2 * θ)) f ^ 2) ∧
    (∀ v : ℝ × E → ℂ, IsStrongSolution (ENNReal.ofReal T) (modelSymbol α β γ δ) f v →
      MemPhiPotentialLoc (ENNReal.ofReal T) (fun t : ℝ ↦ t ^ (2 * α + 2 * θ))
        (modelSpectralProfile T α γ δ) v →
      v =ᵐ[(volume.restrict (IooENN (ENNReal.ofReal T))).prod volume]
        duhamelCandidate (ENNReal.ofReal T) (modelSymbol α β γ δ) f) := by
  subst hβ
  have hw := isQuasiDecreasingWeight_rpow_of_nonpos (ENNReal.ofReal T) (r := 2 * α + 2 * θ)
    (by linarith)
  have hcompat := modelSymbol_isWeightCompatible (ENNReal.ofReal T) hα_gt hγ hδ (θ := θ)
    (by linarith)
  have hspec_compat := modelSymbol_isSpectralCompatible (E := E) (γ := γ) (δ := δ) hT hα_le hθ1
  have h := mainThm3 hw hf_w (measurable_modelSymbol α 0 γ δ).aestronglyMeasurable
    (measurable_modelSpectralProfile T α γ δ).aestronglyMeasurable hcompat hspec_compat
  simpa only [ENNReal.ofReal_one, one_mul, mul_one] using h

end ToyModelPDE

section JointHypothesesWitness

/-- **Unconditional non-degenerate joint-hypothesis witness**: on the 2-dimensional Euclidean
space `E := EuclideanSpace ℝ (Fin 2)` with `T = 1`, singular non-constant power weight
`w(t) = t ^ (-1 / 2)` (`N_w = 1`), singular fractional-exponential symbol
`ψ = modelSymbol (-1 / 2) 0 1 1`, spectral profile `φ = modelSpectralProfile 1 (-1 / 2) 1 1`,
and a non-zero compactly Fourier-supported Schwartz tensor source `f`, all compatibility,
ellipticity, integrability, solution, and maximal regularity predicates hold simultaneously
with zero `: Prop` input binders. -/
theorem joint_hypotheses_nonvacuous :
    let E := EuclideanSpace ℝ (Fin 2)
    let T : ℝ≥0∞ := ENNReal.ofReal 1
    let w : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ)
    let ψ : ℝ × E → ℂ := modelSymbol (-1 / 2) 0 1 1
    let φ : E → ℂ := modelSpectralProfile 1 (-1 / 2) 1 1
    ∃ f : ℝ × E → ℂ,
      let u := duhamelCandidate T ψ f
      w (1 / 4) ≠ w (1 / 2) ∧
      f ≠ 0 ∧
      IsQuasiDecreasingWeight T w 1 ∧
      IsEllipticSymbol T ψ ∧
      IsInteriorTimeLocallyIntegrableSymbol T ψ ∧
      IsLocallyIntegrableL2Symbol T ψ ∧
      IsWeightCompatibleLocallyIntegrableSymbol T w ψ ∧
      IsSpectralEllipticSymbol T ψ φ ∧
      IsSpectralCompatibleSymbol T w ψ φ ∧
      MemWeightedMixedLpLoc T 2 2 (fun p ↦ w p.1) f ∧
      MemInvFourierLOneLoc T f ∧
      IsStrongSourceCompatible T ψ f ∧
      IsSourceCompatibleSymbol T ψ f ∧
      IsStrongSolution T ψ f u ∧
      IsSpatialFourierWeakSolution T ψ f u ∧
      IsSpectralLimitSolution T ψ f u ∧
      MemPhiPotentialLoc T w φ u ∧
      MemPsiOneTwoLoc T ψ u ∧
      MemInvFourierPsiOneLoc T ψ u ∧
      IsSolutionSymbolIntegrable T ψ u := by
  let E := EuclideanSpace ℝ (Fin 2)
  let T : ℝ≥0∞ := ENNReal.ofReal 1
  let w : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ)
  let ψ : ℝ × E → ℂ := modelSymbol (-1 / 2) 0 1 1
  let φ : E → ℂ := modelSpectralProfile 1 (-1 / 2) 1 1
  obtain ⟨χ, hχ_supp, -, -, -, hχ0, -⟩ :=
    SchwartzMap.exists_symm_nonneg_bochnerFourier_mollifier (E := E)
  let g : ℝ × E → ℂ :=
    fun p ↦ (Ioo (1 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ (χ p.2 : ℂ)) p.1
  let f : ℝ × E → ℂ := fun p ↦ ((Real.sqrt (w p.1) : ℂ)⁻¹) * g p
  have hg_span : g ∈ separableOpenIntervalSpan T (compactFourierFunSet E ℂ) := by
    refine mem_separableOpenIntervalSpan.mpr
      ⟨1, fun _ ↦ 1 / 4, fun _ ↦ 3 / 4, fun _ ↦ (χ : E → ℂ),
        fun _ ↦ ⟨by norm_num, by norm_num,
          (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)⟩,
        fun _ ↦ ⟨χ, hχ_supp, rfl⟩, ?_⟩
    ext ⟨t, x⟩; simp [g]
  have hf_span : f ∈ invSqrtWeightSpan T w := ⟨g, hg_span, rfl⟩
  have hw_nonconst : w (1 / 4) ≠ w (1 / 2) := by
    intro heq
    have hlt : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) < (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
    exact hlt.ne' heq
  have hχ_ne : (χ : E → ℂ) ≠ 0 := by
    intro h0
    have h1 : bochnerFourier (χ : E → ℂ) 0 = 0 := by rw [h0, bochnerFourier_zero]
    rw [hχ0] at h1
    exact one_ne_zero h1
  have hf_ne : f ≠ 0 := by
    intro hf0
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, χ x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hχ_ne (funext h)
    have hpt := congrFun hf0 (1 / 2, x₀)
    have hw_half_pos : 0 < w (1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hsqrt_ne : (Real.sqrt (w (1 / 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw_half_pos).ne'
    have hg_pt : g (1 / 2, x₀) = χ x₀ := by
      dsimp only [g]
      rw [indicator_of_mem (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo (1 / 4) (3 / 4))]
    have hmul0 : ((Real.sqrt (w (1 / 2)) : ℂ)⁻¹) * χ x₀ = 0 := by
      simpa only [f, hg_pt, Pi.zero_apply] using hpt
    rcases mul_eq_zero.mp hmul0 with hinv | hx
    · exact (inv_ne_zero hsqrt_ne) hinv
    · exact hx₀ hx
  have hw : IsQuasiDecreasingWeight T w 1 :=
    isQuasiDecreasingWeight_rpow_of_nonpos T (r := -1 / 2) (by norm_num)
  have hψ_meas : AEStronglyMeasurable ψ ((volume.restrict (IooENN T)).prod volume) :=
    (measurable_modelSymbol (-1 / 2) 0 1 1).aestronglyMeasurable
  have hψ_ell : IsEllipticSymbol T ψ := modelSymbol_isElliptic T (-1 / 2) 0 1 1
  have hψ_int : IsInteriorTimeLocallyIntegrableSymbol T ψ :=
    modelSymbol_isInteriorTimeLocallyIntegrable T (-1 / 2) 0 1 1
  have hw_eq_exp : (fun t : ℝ ↦ t ^ (2 * (-1 / 2 : ℝ) + 2 * (1 / 4 : ℝ))) = w := by
    ext t; dsimp only [w]; congr 1; ring
  have hw_eq_prod : (fun p : ℝ × E ↦ p.1 ^ (2 * (-1 / 2 : ℝ) + 2 * (1 / 4 : ℝ))) =
      fun p : ℝ × E ↦ w p.1 :=
    funext fun p ↦ congrFun hw_eq_exp p.1
  have hγ_lt : -((Module.finrank ℝ E : ℝ) / 2) < 1 := by
    linarith [show (0 : ℝ) ≤ Module.finrank ℝ E from Nat.cast_nonneg _]
  have hψ_compat : IsWeightCompatibleLocallyIntegrableSymbol T w ψ := by
    rw [← hw_eq_exp]
    exact modelSymbol_isWeightCompatible (E := E) T (α := -1 / 2) (γ := 1) (δ := 1) (θ := 1 / 4)
      (by norm_num) hγ_lt (by norm_num) (by norm_num)
  have hψ_l2 : IsLocallyIntegrableL2Symbol T ψ :=
    hψ_compat.isLocallyIntegrableL2Symbol hw hψ_meas
  have hψ_spec : IsSpectralCompatibleSymbol T w ψ φ := by
    rw [← hw_eq_exp]
    exact modelSymbol_isSpectralCompatible (E := E) (T := 1) (α := -1 / 2) (γ := 1) (δ := 1)
      (θ := 1 / 4) one_pos (by norm_num) (by norm_num)
  have hψ_spec_ell : IsSpectralEllipticSymbol T ψ φ := hψ_spec.1
  obtain ⟨hf_w, hf_l1, hf_strong_compat⟩ :=
    invSqrtWeightSpan_subset_strongSourceCompatible hw hψ_meas hψ_compat hf_span
  have hf_src : IsSourceCompatibleSymbol T ψ f :=
    hf_strong_compat.isSourceCompatibleSymbol hψ_meas
  have hst := strongSolutionThm hw hf_w hf_l1 hψ_meas hψ_ell hψ_l2 hf_strong_compat
  have hww := weakWellWeight hw hf_w hψ_meas hψ_ell hψ_l2 hf_src
  have hm1 := mainAppl1 (E := E) (-1 / 2) 0 1 1 hw hf_w
  have hf_w' : MemWeightedMixedLpLoc (ENNReal.ofReal 1) 2 2
      (fun p : ℝ × E ↦ p.1 ^ (2 * (-1 / 2 : ℝ) + 2 * (1 / 4 : ℝ))) f := by
    change MemWeightedMixedLpLoc T 2 2
      (fun p : ℝ × E ↦ p.1 ^ (2 * (-1 / 2 : ℝ) + 2 * (1 / 4 : ℝ))) f
    rwa [hw_eq_prod]
  have hm3 := mainAppl3 (E := E) (T := 1) one_pos (α := -1 / 2) (β := 0) (γ := 1) (δ := 1)
    (θ := 1 / 4) (by norm_num) (by norm_num) rfl hγ_lt (by norm_num) (by norm_num)
    (by norm_num) hf_w'
  refine ⟨f, hw_nonconst, hf_ne, hw, hψ_ell, hψ_int, hψ_l2, hψ_compat, hψ_spec_ell, hψ_spec,
    hf_w, hf_l1, hf_strong_compat, hf_src, hst.1, hww.1, hm1.1, ?_, hst.2.2.2.1, hst.2.2.2.2.1,
    hww.2.1⟩
  have hphi := hm3.2.2.2.1
  change MemPhiPotentialLoc T (fun t : ℝ ↦ t ^ (2 * (-1 / 2 : ℝ) + 2 * (1 / 4 : ℝ))) φ
    (duhamelCandidate T ψ f) at hphi
  rwa [hw_eq_exp] at hphi

end JointHypothesesWitness

section AdvectionDiffusion

/-- Singular advection-diffusion symbol `-t^α ‖ξ‖^γ + i t^{-β} ⟪b, ξ⟫_ℝ`. -/
@[expose]
def advectionDiffusionSymbol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α β γ : ℝ) (b : E) (p : ℝ × E) : ℂ :=
  -((p.1 ^ α * ‖p.2‖ ^ γ : ℝ) : ℂ) + Complex.I * (((p.1 ^ (-β) * ⟪b, p.2⟫_ℝ : ℝ) : ℂ))

/-- Definitional unfolding of `advectionDiffusionSymbol`. -/
theorem advectionDiffusionSymbol_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α β γ : ℝ) (b : E) (p : ℝ × E) :
    advectionDiffusionSymbol α β γ b p =
      -((p.1 ^ α * ‖p.2‖ ^ γ : ℝ) : ℂ) + Complex.I * (((p.1 ^ (-β) * ⟪b, p.2⟫_ℝ : ℝ) : ℂ)) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurable_advectionDiffusionSymbol (α β γ : ℝ) (b : E) :
    Measurable (advectionDiffusionSymbol α β γ b : ℝ × E → ℂ) := by
  have hm1 : Measurable fun p : ℝ × E ↦ p.1 ^ α * ‖p.2‖ ^ γ :=
    (measurable_fst.pow_const α).mul ((continuous_norm.measurable.comp measurable_snd).pow_const γ)
  have hm2 : Measurable fun p : ℝ × E ↦ p.1 ^ (-β) * ⟪b, p.2⟫_ℝ :=
    (measurable_fst.pow_const (-β)).mul
      ((continuous_const.inner continuous_snd).measurable)
  exact ((Complex.continuous_ofReal.measurable.comp hm1).neg).add
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm2))

/-- **Spectral-limit well-posedness for singular advection-diffusion**: for arbitrary
`α, β, γ : ℝ`, arbitrary drift `b : E`, and any quasi-decreasing weight `w`, the Cauchy problem
with symbol `-t^α ‖ξ‖^γ + i t^{-β} ⟪b, ξ⟫_ℝ` admits a unique spectral-limit solution
`u = duhamelCandidate T (advectionDiffusionSymbol α β γ b) f` for every
`f ∈ L_{2,loc}((0, T) × E, w)`, satisfying the weighted `L_{∞,2,loc}(w/t)` and `L_{2,loc}(w/t²)`
a priori bounds. -/
theorem advectionDiffusion_spectral_wellPosed {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} (α β γ : ℝ) (b : E)
    {f : ℝ × E → ℂ} (hw : IsQuasiDecreasingWeight T w Nw)
    (hf_w : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) f) :
    IsSpectralLimitSolution T (advectionDiffusionSymbol α β γ b) f
      (duhamelCandidate T (advectionDiffusionSymbol α β γ b) f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1)
      (duhamelCandidate T (advectionDiffusionSymbol α β γ b) f) ∧
    MemWeightedMixedLpLoc T 2 ⊤ (fun p : ℝ × E ↦ w p.1 / p.1)
      (duhamelCandidate T (advectionDiffusionSymbol α β γ b) f) ∧
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
      (duhamelCandidate T (advectionDiffusionSymbol α β γ b) f) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 ⊤ (volume.restrict (Icc 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1)
          (duhamelCandidate T (advectionDiffusionSymbol α β γ b) f) ^ 2 ≤
        ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
            (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ t ∈ IooENN T,
      weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t)) (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2)
          (duhamelCandidate T (advectionDiffusionSymbol α β γ b) f) ^ 2 ≤
        4 * ENNReal.ofReal Nw *
          weightedMixedELpNorm 2 2 (volume.restrict (Ioo 0 t))
            (fun p : ℝ × E ↦ w p.1) f ^ 2) ∧
    (∀ v : ℝ × E → ℂ, IsSpectralLimitSolution T (advectionDiffusionSymbol α β γ b) f v →
      v =ᵐ[(volume.restrict (IooENN T)).prod volume]
        duhamelCandidate T (advectionDiffusionSymbol α β γ b) f) := by
  have hell : IsEllipticSymbol T (advectionDiffusionSymbol α β γ b : ℝ × E → ℂ) := by
    have hfst : ∀ᵐ p : ℝ × E ∂(volume.restrict (IooENN T)).prod volume, p.1 ∈ IooENN T :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (IooENN T))
        (ν := (volume : Measure E))).ae (ae_restrict_mem (measurableSet_IooENN T))
    refine hfst.mono fun p hp ↦ ?_
    simp only [advectionDiffusionSymbol_def, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
      sub_self, add_zero, neg_nonpos]
    exact mul_nonneg (Real.rpow_nonneg hp.1.le α) (Real.rpow_nonneg (norm_nonneg p.2) γ)
  have hint :
      IsInteriorTimeLocallyIntegrableSymbol T (advectionDiffusionSymbol α β γ b : ℝ × E → ℂ) := by
    refine .of_forall fun ξ s t hs _ _ ↦ ?_
    have hpos : ∀ r ∈ Icc s t, r ≠ 0 := fun r hr ↦ (hs.trans_le hr.1).ne'
    have hpowα : ContinuousOn (fun r : ℝ ↦ r ^ α) (Icc s t) := fun r hr ↦
      (ContinuousAt.rpow_const continuousAt_id (Or.inl (hpos r hr))).continuousWithinAt
    have hpowβ : ContinuousOn (fun r : ℝ ↦ r ^ (-β)) (Icc s t) := fun r hr ↦
      (ContinuousAt.rpow_const continuousAt_id (Or.inl (hpos r hr))).continuousWithinAt
    have hc1 : ContinuousOn (fun r : ℝ ↦ -(((r ^ α * ‖ξ‖ ^ γ : ℝ) : ℂ))) (Icc s t) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hpowα.mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ‖ξ‖ ^ γ) (Icc s t)))).neg
    have hc2 : ContinuousOn
        (fun r : ℝ ↦ Complex.I * (((r ^ (-β) * ⟪b, ξ⟫_ℝ : ℝ) : ℂ))) (Icc s t) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ Complex.I) (Icc s t)).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (hpowβ.mul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ⟪b, ξ⟫_ℝ) (Icc s t))))
    have hc : ContinuousOn (fun r : ℝ ↦ advectionDiffusionSymbol α β γ b (r, ξ)) (Icc s t) :=
      hc1.add hc2
    exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).hasFiniteIntegral
  exact mainThm hw hf_w (measurable_advectionDiffusionSymbol α β γ b).aestronglyMeasurable
    hell hint

end AdvectionDiffusion

end Papers.arxiv_2608_19717
