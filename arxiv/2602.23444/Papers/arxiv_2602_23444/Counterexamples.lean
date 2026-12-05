module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang and Alp Yurtsever,
"Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization",
arXiv:2602.23444 (v1), https://arxiv.org/abs/2602.23444. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_23444.Examples

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Source Statement Counterexamples and Repairs

Compiling counterexamples on genuine globally smooth convex objectives and positive-variance
filtered stochastic gradient oracles illustrating the three statement discrepancies in Section 4.2
of Zimeng Wang and Alp Yurtsever, *Generalized Stochastic Gradient Descent with Momentum Methods for
Smooth Optimization* (`arXiv:2602.23444v1`), together with explicit realizations of the repaired
bounds from `Papers.arxiv_2602_23444.ConvexVarying`.

## Main declarations

* `Papers.arxiv_2602_23444.huberFour`, `Papers.arxiv_2602_23444.huberFourDeriv`,
  `Papers.arxiv_2602_23444.hasDerivAt_huberFour`,
  `Papers.arxiv_2602_23444.gradient_huberFour`,
  `Papers.arxiv_2602_23444.convexOn_huberFour`,
  `Papers.arxiv_2602_23444.isLSmooth_huberFour`,
  `Papers.arxiv_2602_23444.isMinOn_huberFour_iff`: globally `1`-smooth convex Huber-type scalar
  objective with unique global minimizer `0` (`huberFour 0 = 0`).
* `Papers.arxiv_2602_23444.erratum_thm_cvx_vary_div_zero`: proof that `\label{cor:cvx-vary}`(i)
  (`γ = 1 / L`) produces `η₁ = 0` for every `L > 0` and `β₁ ∈ [0, 1)`, so the literal divided
  compatibility equation `\eqref{eq:cvx-cond-beta}` divides by zero at `k = 2` (and fails under
  division-by-zero totalization), whereas cleared-denominator compatibility holds for all `k ≥ 2`
  and yields the deterministic `O(1 / t ^ 2)` bound on `huberFour`.
* `Papers.arxiv_2602_23444.erratum_cor_cvx_vary_eta_two_eq_zero`: counterexample at
  `L = 1, σ = 1, β₁ = 0, C = 36, t = 16` (`γ = 3 / 4 ∈ (0, 1]`) showing `η₂ = 0`, which causes
  `\eqref{eq:beta-gen}` to divide by zero at `k = 2` and makes `\eqref{eq:cvx-cond-beta}`,
  `\eqref{eq:t-square-1}`, `\eqref{eq:tilde_gamma>0}`, and `\label{lem:v-sgd}` at `k = 2`
  impossible on `huberFour` for every real choice of `β₂ : ℝ`.
* `Papers.arxiv_2602_23444.erratum_cor_cvx_vary_stoch_factor`: positive-variance (`σ = 1`)
  counterexample on `huberFour` at `x₁ = 100, L = 1, β₁ = 0, C = 125 / 9, t = 25` (`γ = 1 / 3`),
  where `η_k ≠ 0` holds for every `k ≥ 2`, yet `E[huberFour (y_25)] = 121688 / 585` strictly exceeds
  the un-repaired `\label{cor:cvx-vary}`(ii) RHS `1633559 / 8775`, while both repaired theorems
  `suboptimality_convex_varying_stoch_sharp` (RHS `2799959 / 8775`) and
  `suboptimality_convex_varying_stoch` hold.

## Source correspondence

From `main.tex` (Section 4.2, lines 526–789):

* `\label{thm:cvx-vary}` (`\eqref{eq:cvx-cond-beta}`, line 527) vs. `\label{cor:cvx-vary}`(i)
  (lines 701, 708): `Papers.arxiv_2602_23444.erratum_thm_cvx_vary_div_zero`.
* `\label{cor:cvx-vary}` (`\eqref{eq:eta-gen}`–`\eqref{eq:beta-gen}`, lines 701–705;
  `\eqref{eq:t-square-1}`–`\eqref{eq:tilde_gamma>0}`, lines 729–735):
  `Papers.arxiv_2602_23444.erratum_cor_cvx_vary_eta_two_eq_zero`.
* `\label{cor:cvx-vary}`(ii) (lines 712–720, 776–788):
  `Papers.arxiv_2602_23444.huberFour`, `Papers.arxiv_2602_23444.huberFourDeriv`,
  `Papers.arxiv_2602_23444.hasDerivAt_huberFour`,
  `Papers.arxiv_2602_23444.gradient_huberFour`,
  `Papers.arxiv_2602_23444.convexOn_huberFour`,
  `Papers.arxiv_2602_23444.isLSmooth_huberFour`,
  `Papers.arxiv_2602_23444.isMinOn_huberFour_iff`,
  `Papers.arxiv_2602_23444.erratum_cor_cvx_vary_stoch_factor`.

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of all three Section 4.2
statement discrepancies and their repaired formulations.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_2602_23444

/-! ### Huber-type globally `1`-smooth convex witness `huberFour` -/

section HuberFour

/-- Globally `1`-smooth convex Huber-type scalar function `x ↦ if |x| ≤ 4 then x ^ 2 / 2 else
4 * |x| - 8`. -/
def huberFour (x : ℝ) : ℝ :=
  if |x| ≤ 4 then x ^ 2 / 2 else 4 * |x| - 8

theorem huberFour_def (x : ℝ) :
    huberFour x = if |x| ≤ 4 then x ^ 2 / 2 else 4 * |x| - 8 := rfl

@[simp, grind =] theorem huberFour_apply (x : ℝ) :
    huberFour x = if |x| ≤ 4 then x ^ 2 / 2 else 4 * |x| - 8 := rfl

/-- Evaluation `huberFour 0 = 0`. -/
theorem huberFour_zero : huberFour 0 = 0 := by
  simp [huberFour_apply]

/-- Evaluation `huberFour x = 4 * x - 8` on `(4, ∞)`. -/
theorem huberFour_of_four_lt {x : ℝ} (hx : 4 < x) : huberFour x = 4 * x - 8 := by
  rw [huberFour_apply]
  have h1 : ¬ |x| ≤ 4 := by
    rw [abs_of_pos (by linarith)]
    linarith
  rw [ite_eq_right h1, abs_of_pos (by linarith)]

/-- Derivative of `huberFour` clipped to `[-4, 4]`. -/
def huberFourDeriv (x : ℝ) : ℝ :=
  if x ≤ -4 then -4 else if x ≤ 4 then x else 4

theorem huberFourDeriv_def (x : ℝ) :
    huberFourDeriv x = if x ≤ -4 then -4 else if x ≤ 4 then x else 4 := rfl

@[simp, grind =] theorem huberFourDeriv_apply (x : ℝ) :
    huberFourDeriv x = if x ≤ -4 then -4 else if x ≤ 4 then x else 4 := rfl

private lemma hasDerivAt_of_abs_sub_le_half_sq {φ : ℝ → ℝ} {x d : ℝ}
    (hbound : ∀ h : ℝ, |h| < 1 → |φ (x + h) - φ x - d * h| ≤ |h| ^ 2 / 2) :
    HasDerivAt φ d x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (by positivity : 0 < 2 * c))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hh
  have hb := hbound h hh.1
  rw [smul_eq_mul, mul_comm h d, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |h| ^ 2 / 2 ≤ c * |h| := by
    have hmul : |h| * |h| ≤ (2 * c) * |h| := mul_le_mul_of_nonneg_right hh.2.le (abs_nonneg h)
    linarith [show |h| ^ 2 = |h| * |h| by ring]
  exact hb.trans h2

/-- Global Fréchet derivative `HasDerivAt huberFour (huberFourDeriv x) x` at every `x : ℝ`. -/
theorem hasDerivAt_huberFour (x : ℝ) : HasDerivAt huberFour (huberFourDeriv x) x := by
  rcases lt_trichotomy x (-4) with hx_lt_neg4 | rfl | hx_gt_neg4
  · have hd : HasDerivAt (fun y : ℝ ↦ -4 * y - 8) (-4) x := by
      simpa using ((hasDerivAt_id x).const_mul (-4 : ℝ)).sub_const (8 : ℝ)
    have hev : (fun y : ℝ ↦ -4 * y - 8) =ᶠ[nhds x] huberFour := by
      filter_upwards [Iio_mem_nhds hx_lt_neg4] with y hy
      have hy4 : y < -4 := hy
      have hy0 : y < 0 := by linarith
      have hnot : ¬ |y| ≤ 4 := by rw [abs_of_neg hy0]; linarith
      rw [huberFour_apply, ite_eq_right hnot, abs_of_neg hy0]
      ring
    have hderiv := hd.congr_of_eventuallyEq hev.symm
    rw [huberFourDeriv_apply, ite_eq_left hx_lt_neg4.le]
    exact hderiv
  · have hbound : ∀ h : ℝ, |h| < 1 →
        |huberFour (-4 + h) - huberFour (-4) - (-4 : ℝ) * h| ≤ |h| ^ 2 / 2 := fun h hh ↦ by
      have hval4 : huberFour (-4) = 8 := by rw [huberFour_apply]; norm_num
      have hlt : -4 + h < 4 := by linarith [abs_lt.mp hh]
      rcases le_or_gt h 0 with hh_le | hh_gt
      · have hval : huberFour (-4 + h) = 8 - 4 * h := by
          rcases eq_or_lt_of_le hh_le with rfl | hh_lt
          · rw [add_zero, hval4]; ring
          · have hnot : ¬ |-4 + h| ≤ 4 := by
              rw [abs_of_neg (by linarith)]; linarith
            rw [huberFour_apply, ite_eq_right hnot, abs_of_neg (by linarith)]
            ring
        rw [hval, hval4]
        have hzero : 8 - 4 * h - 8 - (-4 : ℝ) * h = 0 := by ring
        rw [hzero, abs_zero]
        positivity
      · have hle : |-4 + h| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hval : huberFour (-4 + h) = (-4 + h) ^ 2 / 2 := by
          rw [huberFour_apply, ite_eq_left hle]
        rw [hval, hval4]
        have hsq : (-4 + h) ^ 2 / 2 - 8 - (-4 : ℝ) * h = h ^ 2 / 2 := by ring
        rw [hsq, abs_div, abs_of_nonneg (by positivity), sq_abs, abs_of_pos (by norm_num)]
    have hderiv := hasDerivAt_of_abs_sub_le_half_sq hbound
    rw [huberFourDeriv_apply, ite_eq_left le_rfl]
    exact hderiv
  · rcases lt_trichotomy x 4 with hx_lt4 | rfl | hx_gt4
    · have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have h := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
        have hfn : ((fun y : ℝ ↦ y) * fun y : ℝ ↦ y) = fun y : ℝ ↦ y ^ 2 := by
          ext y; simp [sq]
        rw [hfn, show 1 * x + x * 1 = 2 * x by ring] at h
        simpa using h.div_const 2
      have hev : (fun y : ℝ ↦ y ^ 2 / 2) =ᶠ[nhds x] huberFour := by
        filter_upwards [Ioo_mem_nhds hx_gt_neg4 hx_lt4] with y hy
        have hle : |y| ≤ 4 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [huberFour_apply, ite_eq_left hle]
      have hderiv := hd.congr_of_eventuallyEq hev.symm
      rw [huberFourDeriv_apply, ite_eq_right (not_le.mpr hx_gt_neg4), ite_eq_left hx_lt4.le]
      exact hderiv
    · have hbound : ∀ h : ℝ, |h| < 1 →
          |huberFour (4 + h) - huberFour 4 - (4 : ℝ) * h| ≤ |h| ^ 2 / 2 := fun h hh ↦ by
        have hval4 : huberFour 4 = 8 := by rw [huberFour_apply]; norm_num
        have hgt : -4 < 4 + h := by linarith [abs_lt.mp hh]
        rcases le_or_gt h 0 with hh_le | hh_gt
        · have hle : |4 + h| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hval : huberFour (4 + h) = (4 + h) ^ 2 / 2 := by
            rw [huberFour_apply, ite_eq_left hle]
          rw [hval, hval4]
          have hsq : (4 + h) ^ 2 / 2 - 8 - (4 : ℝ) * h = h ^ 2 / 2 := by ring
          rw [hsq, abs_div, abs_of_nonneg (by positivity), sq_abs, abs_of_pos (by norm_num)]
        · have hval : huberFour (4 + h) = 8 + 4 * h := by
            rw [huberFour_of_four_lt (by linarith)]
            ring
          rw [hval, hval4]
          have hzero : 8 + 4 * h - 8 - (4 : ℝ) * h = 0 := by ring
          rw [hzero, abs_zero]
          positivity
      have hderiv := hasDerivAt_of_abs_sub_le_half_sq hbound
      rw [huberFourDeriv_apply, ite_eq_right (by norm_num), ite_eq_left le_rfl]
      exact hderiv
    · have hd : HasDerivAt (fun y : ℝ ↦ 4 * y - 8) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).sub_const (8 : ℝ)
      have hev : (fun y : ℝ ↦ 4 * y - 8) =ᶠ[nhds x] huberFour := by
        filter_upwards [Ioi_mem_nhds hx_gt4] with y hy
        exact (huberFour_of_four_lt hy).symm
      have hderiv := hd.congr_of_eventuallyEq hev.symm
      rw [huberFourDeriv_apply, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hx_gt4)]
      exact hderiv

/-- Global differentiability of `huberFour` on `ℝ`. -/
theorem differentiable_huberFour : Differentiable ℝ huberFour :=
  fun x ↦ (hasDerivAt_huberFour x).differentiableAt

/-- Explicit Hilbert gradient of `huberFour` on `ℝ`. -/
@[simp, grind =] theorem gradient_huberFour (x : ℝ) :
    gradient huberFour x = huberFourDeriv x :=
  (hasDerivAt_huberFour x).hasGradientAt'.gradient

/-- Global convexity of `huberFour` on `ℝ`. -/
theorem convexOn_huberFour : ConvexOn ℝ Set.univ huberFour := by
  have hderiv : deriv huberFour = huberFourDeriv :=
    funext fun x ↦ (hasDerivAt_huberFour x).deriv
  have hmono : Monotone huberFourDeriv := fun x y hxy ↦ by
    rw [huberFourDeriv_apply, huberFourDeriv_apply]
    split_ifs <;> linarith
  exact Monotone.convexOn_univ_of_deriv differentiable_huberFour (hderiv ▸ hmono)

/-- Global `1`-smoothness of `huberFour` on `ℝ`. -/
theorem isLSmooth_huberFour : IsLSmooth 1 huberFour := by
  rw [isLSmooth_iff]
  refine ⟨one_pos, differentiable_huberFour, fun x y ↦ ?_⟩
  rw [gradient_huberFour, gradient_huberFour, huberFourDeriv_apply, huberFourDeriv_apply,
    Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_le]
  split_ifs <;> constructor <;>
    linarith [le_abs_self (y - x), neg_le_abs (y - x), abs_nonneg (y - x)]

/-- Unique global minimizer characterization `IsMinOn huberFour Set.univ xStar ↔ xStar = 0`. -/
@[simp, grind =] theorem isMinOn_huberFour_iff {xStar : ℝ} :
    IsMinOn huberFour Set.univ xStar ↔ xStar = 0 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle : huberFour xStar ≤ 0 := by simpa only [huberFour_zero] using hmin 0
    rw [huberFour_apply] at hle
    split_ifs at hle with h4
    · nlinarith [sq_nonneg xStar]
    · have hlt : 4 < |xStar| := lt_of_not_ge h4
      linarith
  · rintro rfl y
    rw [huberFour_zero, huberFour_apply]
    split_ifs with h4
    · positivity
    · have hlt : 4 < |y| := lt_of_not_ge h4
      linarith

end HuberFour

/-! ### Erratum 1: division by `η₁ = 0` in literal `\eqref{eq:cvx-cond-beta}` -/

section DividedCompatibilityCounterexample

/-- For every `L > 0` and `β₁ ∈ [0, 1)`, the deterministic choice `γ = 1 / L` gives `η₁ = 0`, so
the denominator `η_{2 - 1}` of the divided parameter compatibility condition vanishes at `k = 2`
(and fails under division-by-zero totalization `0 ≠ 2 / 5`). Simultaneously, the
cleared-denominator compatibility condition holds for all `k ≥ 2` and yields the `O(1 / t ^ 2)`
deterministic convergence bound on `huberFour`. -/
theorem erratum_thm_cvx_vary_div_zero {L β₁ : ℝ} (hL : 0 < L) (hβ₁ : β₁ ∈ Set.Ico 0 1) :
    gsgdmGenEta L β₁ (1 / L) 1 = 0 ∧
      gsgdmGenBeta L β₁ (1 / L) 2 * gsgdmGenEta L β₁ (1 / L) 2 /
          gsgdmGenEta L β₁ (1 / L) 1 ≠
        gsgdmGenTheta 3 * (1 / gsgdmGenTheta 2 - 1) ∧
      (∀ k, 2 ≤ k →
        gsgdmGenBeta L β₁ (1 / L) k * gsgdmGenEta L β₁ (1 / L) k =
          gsgdmGenTheta (k + 1) * (1 / gsgdmGenTheta k - 1) *
            gsgdmGenEta L β₁ (1 / L) (k - 1)) ∧
      (∀ {t : ℕ}, 1 ≤ t →
        huberFour (gsgdmLookaheadY (gsgdmGenBeta 1 β₁ 1) (fun _ ↦ 1)
            (gsgdmGenEta 1 β₁ 1) 100
            (fun k ↦ gradient huberFour
              (gsgdmDetIter (gsgdmGenBeta 1 β₁ 1) (fun _ ↦ 1) (gsgdmGenEta 1 β₁ 1) 100
                (gradient huberFour) k)) t) ≤
          20784 / ((t : ℝ) * ((t : ℝ) + 1))) := by
  have hη1 : gsgdmGenEta L β₁ (1 / L) 1 = 0 := by
    rw [gsgdmGenEta_one]
    have hnum : L * (1 / L) ^ 2 - 1 / L = 0 := by field_simp [hL.ne']; ring
    rw [hnum, zero_div]
  refine ⟨hη1, ?_, ?_, ?_⟩
  · rw [hη1, div_zero, gsgdmGenTheta_apply, gsgdmGenTheta_apply]
    norm_num
  · intro k hk
    exact gsgdmGenBeta_mul_eta L β₁ (1 / L) hk (gsgdmGenEta_pos_of_inv hL hk).ne'
  · intro t ht
    have hbd := suboptimality_convex_varying_det (x₁ := (100 : ℝ)) (xStar := (0 : ℝ))
      isLSmooth_huberFour convexOn_huberFour hβ₁ ht
    dsimp only at hbd
    have h100 : huberFour 100 = 392 := by
      rw [huberFour_of_four_lt (by norm_num)]; norm_num
    have h1 : (1 / (1 : ℝ)) = 1 := one_div_one
    rw [h1, huberFour_zero, h100] at hbd
    simp_rw [sub_zero] at hbd
    rw [Real.norm_eq_abs] at hbd
    have halg : 2 * (392 + 1 * |(100 : ℝ)| ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) =
        20784 / ((t : ℝ) * ((t : ℝ) + 1)) := by norm_num
    rwa [halg] at hbd

end DividedCompatibilityCounterexample

/-! ### Erratum 2: vanishing `η₂ = 0` in `\label{cor:cvx-vary}`(ii) -/

section StochasticEtaZeroCounterexample

/-- Concrete stochastic parameter instantiation `L = 1, σ = 1, β₁ = 0, C = 36, t = 16`
on `huberFour` with `γ = 3 / 4 ∈ (0, 1]` and positive-variance Rademacher stochastic gradient oracle
(`∫ ω, ‖g 1 ω - gradient huberFour 1‖ ^ 2 ∂rademacherProb = 1`), where `η₂ = 0`. Consequently the
divided momentum update `β_k = k * η_{k - 1} / ((k + 3) * η_k)` divides by zero at `k = 2`, and
for every real choice `b₂ : ℝ`, the parameter compatibility relation, cleared-denominator
identity, effective step-size formula, and auxiliary `v_k` recurrence at `k = 2` fail. -/
theorem erratum_cor_cvx_vary_eta_two_eq_zero :
    let γ : ℝ := gsgdmStochStep 1 1 36 16
    γ = 3 / 4 ∧ γ ∈ Set.Ioc 0 (1 / 1) ∧
      gsgdmGenEta 1 0 γ 1 = -3 / 32 ∧
      gsgdmGenEta 1 0 γ 2 = 0 ∧
      ((2 + 3 : ℝ) * gsgdmGenEta 1 0 γ 2 = 0) ∧
      (∀ b₂ : ℝ,
        b₂ * gsgdmGenEta 1 0 γ 2 ≠
          gsgdmGenTheta 3 * (1 / gsgdmGenTheta 2 - 1) * gsgdmGenEta 1 0 γ 1 ∧
        (1 - b₂) * gsgdmGenEta 1 0 γ 2 ≠
          (((2 : ℝ) + 1) * 1 * γ ^ 2 - 2 * γ) / ((2 : ℝ) + 3) ∧
        γ + (1 - b₂) / gsgdmGenTheta 3 * gsgdmGenEta 1 0 γ 2 ≠
          ((2 : ℝ) + 1) * 1 * γ ^ 2 / 2 ∧
        ∀ β : ℕ → ℝ, β 1 = 0 → β 2 = b₂ →
          let g := rademacherVaryingStochGrad huberFour 1 β (fun _ ↦ γ)
            (gsgdmGenEta 1 0 γ) 1 1
          IsStochasticGradOracle rademacherFiltration rademacherProb huberFour 1 1 β
              (fun _ ↦ γ) (gsgdmGenEta 1 0 γ) 1 g ∧
            (∫ ω, ‖g 1 ω - gradient huberFour 1‖ ^ 2 ∂rademacherProb = 1) ∧
            ∀ gseq : ℕ → ℝ, (∀ k, 1 ≤ k → gseq k = gradient huberFour
                (gsgdmIter β (fun _ ↦ γ) (gsgdmGenEta 1 0 γ) 1 gseq k)) →
              gsgdmAuxV β (fun _ ↦ γ) (gsgdmGenEta 1 0 γ) gsgdmGenTheta 1 gseq 3 ≠
                gsgdmAuxV β (fun _ ↦ γ) (gsgdmGenEta 1 0 γ) gsgdmGenTheta 1 gseq 2 -
                  (γ + (1 - β 2) / gsgdmGenTheta 3 * gsgdmGenEta 1 0 γ 2) • gseq 2) := by
  have hpow : ((16 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = 1 / 8 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast 2 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((4 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsqrt : Real.sqrt ((36 : ℝ) / (1 * 1)) = 6 := by
    rw [show (36 : ℝ) / (1 * 1) = 6 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hγ : gsgdmStochStep 1 1 36 16 = 3 / 4 := by
    rw [gsgdmStochStep_apply, hpow, hsqrt]
    norm_num
  have hη1 : gsgdmGenEta 1 0 (3 / 4) 1 = -3 / 32 := by
    rw [gsgdmGenEta_one]; norm_num
  have hη2 : gsgdmGenEta 1 0 (3 / 4) 2 = 0 := by
    rw [gsgdmGenEta_of_two_le 1 0 (3 / 4) le_rfl, show (2 - 1 : ℕ) = 1 by rfl, hη1]
    norm_num
  dsimp only
  rw [hγ]
  refine ⟨rfl, ⟨by norm_num, by norm_num⟩, hη1, hη2, by rw [hη2, mul_zero], fun b₂ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, fun β hβ1 hβ2 ↦ ?_⟩
  · rw [hη2, hη1, gsgdmGenTheta_apply, gsgdmGenTheta_apply]; norm_num
  · rw [hη2]; norm_num
  · rw [hη2]; norm_num
  · have horacle := isStochasticGradOracle_rademacherVaryingStochGrad isLSmooth_huberFour
      zero_le_one β (fun _ ↦ 3 / 4) (gsgdmGenEta 1 0 (3 / 4)) 1 1 (by norm_num)
    have hvar := integral_norm_rademacherVaryingStochGrad_one_sub_sq huberFour 1 β
      (fun _ ↦ 3 / 4) (gsgdmGenEta 1 0 (3 / 4)) 1 1 (by norm_num)
    refine ⟨horacle, by simpa using hvar, fun gseq hgseq ↦ ?_⟩
    have hg1 : gseq 1 = 1 := by
      rw [hgseq 1 le_rfl, gsgdmIter_one, gradient_huberFour, huberFourDeriv_apply]
      norm_num
    have hx2 : gsgdmIter β (fun _ ↦ 3 / 4) (gsgdmGenEta 1 0 (3 / 4)) 1 gseq 2 = 11 / 32 := by
      rw [gsgdmIter_two, hβ1, hη1, hg1]
      norm_num
    have hg2 : gseq 2 = 11 / 32 := by
      rw [hgseq 2 (by omega), hx2, gradient_huberFour, huberFourDeriv_apply]
      norm_num
    have hm2 : gsgdmMomentum β gseq 2 = b₂ + (1 - b₂) * (11 / 32) := by
      rw [gsgdmMomentum_of_one_le _ _ (by omega : 1 ≤ 2), show (2 - 1 : ℕ) = 1 by rfl,
        gsgdmMomentum_one, hβ1, hβ2, hg1, hg2]
      simp only [smul_eq_mul]
      ring
    have hx3 : gsgdmIter β (fun _ ↦ 3 / 4) (gsgdmGenEta 1 0 (3 / 4)) 1 gseq 3 = 11 / 128 := by
      rw [gsgdmIter_succ_of_one_le _ _ _ _ _ (by omega : 1 ≤ 2), hx2, hη2, hm2, hg2]
      simp only [smul_eq_mul]
      ring
    have hv2 : gsgdmAuxV β (fun _ ↦ 3 / 4) (gsgdmGenEta 1 0 (3 / 4)) gsgdmGenTheta 1 gseq 2 =
        7 / 16 := by
      rw [gsgdmAuxV_of_two_le _ _ _ _ _ _ le_rfl, show (2 - 1 : ℕ) = 1 by rfl, gsgdmIter_one,
        hx2, hg1, gsgdmGenTheta_apply]
      norm_num
    have hv3 : gsgdmAuxV β (fun _ ↦ 3 / 4) (gsgdmGenEta 1 0 (3 / 4)) gsgdmGenTheta 1 gseq 3 =
        11 / 128 := by
      rw [gsgdmAuxV_of_two_le _ _ _ _ _ _ (by omega : 2 ≤ 3), show (3 - 1 : ℕ) = 2 by rfl,
        hx2, hx3, hg2, gsgdmGenTheta_apply]
      norm_num
    rw [hv3, hv2, hη2, hg2]
    norm_num

end StochasticEtaZeroCounterexample

/-! ### Erratum 3: missing factor of `2` in `\label{cor:cvx-vary}`(ii) -/

section StochasticBoundFactorCounterexample

private lemma thirdEta_closed_form :
    ∀ {k : ℕ}, 1 ≤ k →
      gsgdmGenEta 1 0 (1 / 3) k =
        ((k : ℝ) + 4) / 36 - 8 / 27 +
          10 / (9 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))
  | 0, hk => by omega
  | 1, _ => by
    rw [gsgdmGenEta_one]
    norm_num
  | m + 2, _ => by
    have ih := thirdEta_closed_form (by omega : 1 ≤ m + 1)
    rw [gsgdmGenEta_of_two_le 1 0 (1 / 3) (by omega : 2 ≤ m + 2),
      show m + 2 - 1 = m + 1 by rfl, ih]
    push_cast
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
    have hm5 : (m : ℝ) + 5 ≠ 0 := by positivity
    field_simp [hm2, hm3, hm4, hm5]
    ring

private lemma thirdEta_sum_closed_form :
    ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, gsgdmGenEta 1 0 (1 / 3) k =
        (n : ℝ) * ((n : ℝ) + 9) / 72 - 8 * (n : ℝ) / 27 +
          (5 / 9 : ℝ) * (1 / 6 - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))
  | 0 => by norm_num
  | n + 1 => by
    have ih := thirdEta_sum_closed_form n
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih,
      thirdEta_closed_form (by omega : 1 ≤ n + 1)]
    push_cast
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have hn4 : (n : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hn2, hn3, hn4]
    ring

private lemma thirdEta_bounds {k : ℕ} (hk1 : 1 ≤ k) (hk24 : k ≤ 24) :
    -(17 / 108 : ℝ) ≤ gsgdmGenEta 1 0 (1 / 3) k ∧ gsgdmGenEta 1 0 (1 / 3) k ≤ 19 / 36 := by
  rw [thirdEta_closed_form hk1]
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ 24 := by exact_mod_cast hk24
  have h12 : (6 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith
  have hden_ge : (24 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by nlinarith
  have hpos : (0 : ℝ) ≤ 10 / (9 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by positivity
  have hle : 10 / (9 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤ 5 / 108 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  constructor <;> linarith

private lemma huber_traj_invariant (k : ℕ) (hk1 : 1 ≤ k) (hk24 : k ≤ 24) :
    (∀ ω : Bool,
      100 - ((k - 1 : ℕ) : ℝ) * (32 / 9) ≤
        gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
          (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
            (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) k) ∧
      (∀ ω : Bool,
        rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
            (gsgdmGenEta 1 0 (1 / 3)) 100 1 k ω =
          if k = 1 then 4 + (if ω then 1 else -1) else 4) ∧
      (∀ ω : Bool,
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) * gsgdmGenEta 1 0 (1 / 3) k *
            (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) k - 4) =
          if ω then -(8 / 3) else 8 / 3) ∧
      (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
          (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
            (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) k +
        gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
          (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
            (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) k = 8) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with hm0 | hm_pos
    · have hm : m = 0 := by omega
      subst hm
      have hg100 : gradient huberFour (100 : ℝ) = 4 := by
        rw [gradient_huberFour, huberFourDeriv_apply]; norm_num
      have hη1 : gsgdmGenEta 1 0 (1 / 3) 1 = -1 / 9 := by
        rw [gsgdmGenEta_one]; norm_num
      have hg : ∀ ω : Bool,
          rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
            (gsgdmGenEta 1 0 (1 / 3)) 100 1 1 ω =
          if (1 : ℕ) = 1 then 4 + (if ω then 1 else -1) else 4 := fun ω ↦ by
        rw [rademacherVaryingStochGrad_one, hg100, smul_eq_mul, mul_one, ite_eq_left rfl]
      refine ⟨fun ω ↦ by simp, hg, fun ω ↦ ?_, ?_⟩
      · rw [gsgdmMomentum_one, gsgdmGenBeta_one, sub_zero, one_smul, hg ω,
          ite_eq_left rfl, hη1]
        cases ω <;> norm_num
      · rw [gsgdmMomentum_one, gsgdmMomentum_one, gsgdmGenBeta_one, sub_zero, one_smul, one_smul,
          hg true, hg false]
        norm_num
    · have hm1 : 1 ≤ m := by omega
      have hm24 : m ≤ 24 := by omega
      obtain ⟨ihx, ihg, ihinv, ihmsum⟩ := ih hm1 hm24
      have hηm_ne : gsgdmGenEta 1 0 (1 / 3) m ≠ 0 := by
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · rw [gsgdmGenEta_one]; norm_num
        · rw [show (1 / 3 : ℝ) = 1 / (3 * 1) by norm_num]
          exact gsgdmGenEta_ne_zero_of_eq_inv_three_mul one_pos hm2
      have hηs_ne : gsgdmGenEta 1 0 (1 / 3) (m + 1) ≠ 0 := by
        rw [show (1 / 3 : ℝ) = 1 / (3 * 1) by norm_num]
        exact gsgdmGenEta_ne_zero_of_eq_inv_three_mul one_pos (by omega : 2 ≤ m + 1)
      have hx_lb : ∀ ω : Bool,
          100 - (m : ℝ) * (32 / 9) ≤
            gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) (m + 1) :=
        fun ω ↦ by
        rw [gsgdmIter_succ_of_one_le _ _ _ _ _ hm1]
        simp only [smul_eq_mul]
        have hx_prev := ihx ω
        have hg_prev := ihg ω
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · have hm_val :
              gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                  (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) 1 =
                4 + (if ω then 1 else -1) := by
            rw [gsgdmMomentum_one, gsgdmGenBeta_one, sub_zero, one_smul, hg_prev, ite_eq_left rfl]
          have hη1 : gsgdmGenEta 1 0 (1 / 3) 1 = -1 / 9 := by rw [gsgdmGenEta_one]; norm_num
          rw [gsgdmIter_one, hg_prev, ite_eq_left rfl, hm_val, hη1]
          cases ω <;> norm_num
        · have hg_m :
              rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
                (gsgdmGenEta 1 0 (1 / 3)) 100 1 m ω = 4 := by
            rw [hg_prev, ite_eq_right (by omega)]
          have hη_ub := (thirdEta_bounds hm1 hm24).2
          have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          have hm12 : (6 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by nlinarith
          have hden : (24 : ℝ) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by nlinarith
          have hinv_m := ihinv ω
          have hηm_diff_ub :
              gsgdmGenEta 1 0 (1 / 3) m *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4) ≤
                (1 / 9 : ℝ) := by
            have hprod : (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) *
                (gsgdmGenEta 1 0 (1 / 3) m *
                  (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                    (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                      (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4)) =
                if ω then -(8 / 3) else 8 / 3 := by
              linarith [hinv_m]
            have hpos_ub :
                (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) *
                  (gsgdmGenEta 1 0 (1 / 3) m *
                    (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                      (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                        (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4)) ≤
                  (8 / 3 : ℝ) := by
              rw [hprod]; cases ω <;> norm_num
            rcases le_or_gt (gsgdmGenEta 1 0 (1 / 3) m *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4)) 0
              with hle | hgt
            · linarith
            · have hmul : (24 : ℝ) * (gsgdmGenEta 1 0 (1 / 3) m *
                  (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                    (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                      (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4)) ≤
                  (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) *
                    (gsgdmGenEta 1 0 (1 / 3) m *
                      (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                        (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                          (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4)) := by
                nlinarith
              linarith
          have hcast_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm1, Nat.cast_one]
          rw [hcast_sub] at hx_prev
          have hsplit : gsgdmGenEta 1 0 (1 / 3) m *
              gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                  (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m =
              4 * gsgdmGenEta 1 0 (1 / 3) m + gsgdmGenEta 1 0 (1 / 3) m *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4) := by ring
          rw [hg_m, hsplit]
          linarith
      have hx_gt4 : ∀ ω : Bool,
          (4 : ℝ) < gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
            (gsgdmGenEta 1 0 (1 / 3)) 100
            (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
              (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) (m + 1) := fun ω ↦ by
        have hm_le : (m : ℝ) ≤ 23 := by exact_mod_cast (by omega : m ≤ 23)
        linarith [hx_lb ω]
      have hg_succ : ∀ ω : Bool,
          rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 (m + 1) ω =
            if m + 1 = 1 then 4 + (if ω then 1 else -1) else 4 := fun ω ↦ by
        rw [ite_eq_right (by omega : m + 1 ≠ 1)]
        rw [rademacherVaryingStochGrad_of_two_le _ _ _ _ _ _ _ (by omega : 2 ≤ m + 1),
          gradient_huberFour, huberFourDeriv_apply, ite_eq_right (by linarith [hx_gt4 ω]),
          ite_eq_right (not_le.mpr (hx_gt4 ω))]
      have hβ_mul : gsgdmGenBeta 1 0 (1 / 3) (m + 1) * gsgdmGenEta 1 0 (1 / 3) (m + 1) =
          ((m : ℝ) + 1) / ((m : ℝ) + 4) * gsgdmGenEta 1 0 (1 / 3) m := by
        have hcomp := gsgdmGenBeta_mul_eta 1 0 (1 / 3) (by omega : 2 ≤ m + 1) hηs_ne
        rw [show m + 1 - 1 = m by rfl, gsgdmGenTheta_apply, gsgdmGenTheta_apply] at hcomp
        push_cast at hcomp ⊢
        have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
        have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
        rw [hcomp]
        field_simp [hm3, hm4]
        ring
      have hinv_succ : ∀ ω : Bool,
          (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) * (((m + 1 : ℕ) : ℝ) + 3) *
              gsgdmGenEta 1 0 (1 / 3) (m + 1) *
              (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                  (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) (m + 1) - 4) =
            if ω then -(8 / 3) else 8 / 3 := fun ω ↦ by
        have hg_s :
            rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 (m + 1) ω = 4 := by
          rw [hg_succ ω, ite_eq_right (by omega)]
        rw [gsgdmMomentum_succ, hg_s]
        simp only [smul_eq_mul]
        have hdiff :
            gsgdmGenBeta 1 0 (1 / 3) (m + 1) *
                gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m +
                (1 - gsgdmGenBeta 1 0 (1 / 3) (m + 1)) * 4 - 4 =
              gsgdmGenBeta 1 0 (1 / 3) (m + 1) *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4) := by ring
        rw [hdiff]
        push_cast
        have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
        calc ((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 2) * ((m : ℝ) + 1 + 3) *
              gsgdmGenEta 1 0 (1 / 3) (m + 1) *
              (gsgdmGenBeta 1 0 (1 / 3) (m + 1) *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4))
            = ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) *
                (gsgdmGenBeta 1 0 (1 / 3) (m + 1) * gsgdmGenEta 1 0 (1 / 3) (m + 1)) *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4) := by ring
          _ = ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) *
                (((m : ℝ) + 1) / ((m : ℝ) + 4) * gsgdmGenEta 1 0 (1 / 3) m) *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4) := by rw [hβ_mul]
          _ = ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * gsgdmGenEta 1 0 (1 / 3) m *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) m - 4) := by
              field_simp [hm4]
          _ = if ω then -(8 / 3) else 8 / 3 := ihinv ω
      have hmsum_succ :
          gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) (m + 1) +
            gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) (m + 1) = 8 := by
        have hgt :
            rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 (m + 1) true = 4 := by
          rw [hg_succ true, ite_eq_right (by omega)]
        have hgf :
            rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 (m + 1) false = 4 := by
          rw [hg_succ false, ite_eq_right (by omega)]
        rw [gsgdmMomentum_succ, gsgdmMomentum_succ, hgt, hgf]
        simp only [smul_eq_mul]
        calc gsgdmGenBeta 1 0 (1 / 3) (m + 1) *
                gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) m +
                (1 - gsgdmGenBeta 1 0 (1 / 3) (m + 1)) * 4 +
              (gsgdmGenBeta 1 0 (1 / 3) (m + 1) *
                gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) m +
                (1 - gsgdmGenBeta 1 0 (1 / 3) (m + 1)) * 4)
            = gsgdmGenBeta 1 0 (1 / 3) (m + 1) *
                (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                  (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                    (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) m +
                  gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                    (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                      (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) m) +
                (1 - gsgdmGenBeta 1 0 (1 / 3) (m + 1)) * 8 := by ring
          _ = gsgdmGenBeta 1 0 (1 / 3) (m + 1) * 8 +
                (1 - gsgdmGenBeta 1 0 (1 / 3) (m + 1)) * 8 := by rw [ihmsum]
          _ = 8 := by ring
      simpa only [Nat.add_sub_cancel] using ⟨hx_lb, hg_succ, hinv_succ, hmsum_succ⟩

private lemma huber_traj_sum_iter (k : ℕ) (hk1 : 1 ≤ k) (hk24 : k ≤ 24) :
    gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
        (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
          (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) k +
      gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
        (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
          (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) k =
      200 - ((k - 1 : ℕ) : ℝ) * (8 / 3) -
        8 * ∑ j ∈ Finset.Icc 1 (k - 1), gsgdmGenEta 1 0 (1 / 3) j := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with hm0 | hm_pos
    · have hm : m = 0 := by omega
      subst hm
      simp only [gsgdmIter_one, Nat.zero_add, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
        Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, mul_zero]
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have ih_m := ih hm1 (by omega)
      obtain ⟨_, ihg, _, ihmsum⟩ := huber_traj_invariant m hm1 (by omega)
      have hgsum :
          rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 m true +
            rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 m false = 8 := by
        rw [ihg true, ihg false]
        by_cases hm1eq : m = 1
        · simp [hm1eq]; norm_num
        · simp [hm1eq]; norm_num
      rw [gsgdmIter_succ_of_one_le _ _ _ _ _ hm1, gsgdmIter_succ_of_one_le _ _ _ _ _ hm1]
      simp only [smul_eq_mul]
      have hadd :
          (gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) m -
            1 / 3 * rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
              (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 m true -
            gsgdmGenEta 1 0 (1 / 3) m *
              gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                  (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) m) +
          (gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) m -
            1 / 3 * rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
              (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 m false -
            gsgdmGenEta 1 0 (1 / 3) m *
              gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
                (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                  (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) m) =
          (gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) m +
            gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) m) -
          (1 / 3) *
            (rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 m true +
            rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
              (gsgdmGenEta 1 0 (1 / 3)) 100 1 m false) -
          gsgdmGenEta 1 0 (1 / 3) m *
            (gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) m +
            gsgdmMomentum (gsgdmGenBeta 1 0 (1 / 3))
              (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
                (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) m) := by ring
      have hsum_step :
          ∑ j ∈ Finset.Icc 1 m, gsgdmGenEta 1 0 (1 / 3) j =
            (∑ j ∈ Finset.Icc 1 (m - 1), gsgdmGenEta 1 0 (1 / 3) j) +
              gsgdmGenEta 1 0 (1 / 3) m := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1,
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 (m - 1)), Nat.sub_add_cancel hm1]
      rw [hadd, ih_m, hgsum, ihmsum, Nat.add_sub_cancel, hsum_step, Nat.cast_sub hm1, Nat.cast_one]
      ring

/-- Positive-variance (`σ = 1`) counterexample to the un-repaired stochastic bound on the globally
`1`-smooth convex objective `huberFour` (`xStar = 0`, `huberFour 0 = 0`) at `x₁ = 100, L = 1,
β₁ = 0, C = 125 / 9, t = 25` (`γ = 1 / 3`). Every nonvanishing condition `η_k ≠ 0` (`k ≥ 2`) and
every oracle condition holds, yet the expected objective gap at `y_25` equals `121688 / 585`,
strictly exceeding the un-repaired RHS `1633559 / 8775`, while both
`suboptimality_convex_varying_stoch_sharp` (RHS `2799959 / 8775`) and
`suboptimality_convex_varying_stoch` hold. -/
theorem erratum_cor_cvx_vary_stoch_factor :
    let γ : ℝ := gsgdmStochStep 1 1 (125 / 9) 25
    let β : ℕ → ℝ := gsgdmGenBeta 1 0 γ
    let η : ℕ → ℝ := gsgdmGenEta 1 0 γ
    let g := rademacherVaryingStochGrad huberFour 1 β (fun _ ↦ γ) η 100 1
    γ = 1 / 3 ∧
      (∀ k, 2 ≤ k → η k ≠ 0) ∧
      IsStochasticGradOracle rademacherFiltration rademacherProb huberFour 1 1 β (fun _ ↦ γ)
        η 100 g ∧
      (∫ ω, ‖g 1 ω - gradient huberFour 100‖ ^ 2 ∂rademacherProb = 1) ∧
      (∫ ω, huberFour (gsgdmLookaheadY β (fun _ ↦ γ) η 100 (fun j ↦ g j ω) 25)
          ∂rademacherProb - huberFour 0 = 121688 / 585) ∧
      (2 * (huberFour 100 - huberFour 0 + 1 * ‖(100 : ℝ) - 0‖ ^ 2) /
            ((25 : ℝ) * ((25 : ℝ) + 1)) +
          (1 / Real.sqrt (25 : ℝ)) * (‖(100 : ℝ) - 0‖ ^ 2 / (125 / 9) + 11 * (125 / 9) / 3) =
        1633559 / 8775) ∧
      (2 * (huberFour 100 - huberFour 0 + 1 * ‖(100 : ℝ) - 0‖ ^ 2) /
            ((25 : ℝ) * ((25 : ℝ) + 1)) +
          (1 / Real.sqrt (25 : ℝ)) * (‖(100 : ℝ) - 0‖ ^ 2 / (125 / 9) + 11 * (125 / 9) / 3) <
        ∫ ω, huberFour (gsgdmLookaheadY β (fun _ ↦ γ) η 100 (fun j ↦ g j ω) 25)
            ∂rademacherProb - huberFour 0) ∧
      (∫ ω, huberFour (gsgdmLookaheadY β (fun _ ↦ γ) η 100 (fun j ↦ g j ω) 25)
            ∂rademacherProb - huberFour 0 ≤
        2 * (huberFour 100 - huberFour 0 + 1 * ‖(100 : ℝ) - 0‖ ^ 2) /
            ((25 : ℝ) * ((25 : ℝ) + 1)) +
          (1 / Real.sqrt (25 : ℝ)) *
            (2 * (25 : ℝ) / ((25 : ℝ) + 1) * ‖(100 : ℝ) - 0‖ ^ 2 / (125 / 9) +
              11 * (125 / 9) / 3)) := by
  have hpow : ((25 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = (5 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show ((25 : ℕ) : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 5 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hsqrt_num : Real.sqrt ((125 : ℝ) / 9) = (5 : ℝ) ^ (3 / 2 : ℝ) / 3 := by
    rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow,
      show (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 5 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hγ : gsgdmStochStep 1 1 (125 / 9) 25 = 1 / 3 := by
    rw [gsgdmStochStep_apply, mul_one, div_one, div_one, hpow, hsqrt_num]
    have hmul : (5 : ℝ) ^ (-(3 / 2 : ℝ)) * ((5 : ℝ) ^ (3 / 2 : ℝ) / 3) = 1 / 3 := by
      calc (5 : ℝ) ^ (-(3 / 2 : ℝ)) * ((5 : ℝ) ^ (3 / 2 : ℝ) / 3)
          = ((5 : ℝ) ^ (-(3 / 2 : ℝ)) * (5 : ℝ) ^ (3 / 2 : ℝ)) / 3 := by ring
        _ = (5 : ℝ) ^ (-(3 / 2 : ℝ) + (3 / 2 : ℝ)) / 3 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]
        _ = 1 / 3 := by simp
    rw [hmul]
    norm_num
  let γ0 : ℝ := gsgdmStochStep 1 1 (125 / 9) 25
  let β0 : ℕ → ℝ := gsgdmGenBeta 1 0 γ0
  let η0 : ℕ → ℝ := gsgdmGenEta 1 0 γ0
  let g0 := rademacherVaryingStochGrad huberFour 1 β0 (fun _ ↦ γ0) η0 100 1
  have hη : ∀ k, 2 ≤ k → η0 k ≠ 0 := fun k hk ↦ by
    dsimp only [η0, γ0]
    rw [hγ, show (1 / 3 : ℝ) = 1 / (3 * 1) by norm_num]
    exact gsgdmGenEta_ne_zero_of_eq_inv_three_mul one_pos hk
  have horacle : IsStochasticGradOracle rademacherFiltration rademacherProb huberFour 1 1 β0
      (fun _ ↦ γ0) η0 100 g0 :=
    isStochasticGradOracle_rademacherVaryingStochGrad isLSmooth_huberFour zero_le_one β0
      (fun _ ↦ γ0) η0 100 1 (by norm_num)
  have hvar : ∫ ω, ‖g0 1 ω - gradient huberFour 100‖ ^ 2 ∂rademacherProb = 1 := by
    simpa only [one_pow] using integral_norm_rademacherVaryingStochGrad_one_sub_sq huberFour 1
      β0 (fun _ ↦ γ0) η0 100 1 (by norm_num)
  obtain ⟨h24x, h24g, _, _⟩ := huber_traj_invariant 24 (by omega) le_rfl
  have h24_sum := huber_traj_sum_iter 24 (by omega) le_rfl
  have hy_gt4 : ∀ ω : Bool,
      (4 : ℝ) < gsgdmLookaheadY (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
          (gsgdmGenEta 1 0 (1 / 3)) 100
          (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
            (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) 25 := fun ω ↦ by
    rw [gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ (by omega : 1 ≤ 24)]
    have hx24 := h24x ω
    have hg24 : rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
        (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 24 ω = 4 := by
      rw [h24g ω, ite_eq_right (by omega)]
    rw [hg24]
    norm_num at hx24 ⊢
    linarith
  have hsum_eta23 : ∑ j ∈ Finset.Icc 1 23, gsgdmGenEta 1 0 (1 / 3) j = 2047 / 585 := by
    rw [thirdEta_sum_closed_form 23]
    norm_num
  have hint_third :
      ∫ ω, huberFour (gsgdmLookaheadY (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3)
          (gsgdmGenEta 1 0 (1 / 3)) 100
          (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
            (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j ω) 25)
          ∂rademacherProb - huberFour 0 =
        121688 / 585 := by
    rw [integral_rademacherProb, smul_eq_mul, huberFour_of_four_lt (hy_gt4 true),
      huberFour_of_four_lt (hy_gt4 false), huberFour_zero, sub_zero,
      gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ (by omega : 1 ≤ 24),
      gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ (by omega : 1 ≤ 24)]
    have hgt : rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
        (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 24 true = 4 := by
      rw [h24g true, ite_eq_right (by omega)]
    have hgf : rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
        (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 24 false = 4 := by
      rw [h24g false, ite_eq_right (by omega)]
    rw [hgt, hgf]
    simp only [smul_eq_mul]
    rw [show (24 - 1 : ℕ) = 23 by rfl, hsum_eta23] at h24_sum
    have halg : (1 / 2 : ℝ) *
        (4 * (gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
            (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
              (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) 24 - 1 / 3 * 4) - 8 +
          (4 * (gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
            (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
              (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) 24 - 1 / 3 * 4) - 8)) =
        2 * (gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
            (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
              (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j true) 24 +
          gsgdmIter (gsgdmGenBeta 1 0 (1 / 3)) (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100
            (fun j ↦ rademacherVaryingStochGrad huberFour 1 (gsgdmGenBeta 1 0 (1 / 3))
              (fun _ ↦ 1 / 3) (gsgdmGenEta 1 0 (1 / 3)) 100 1 j false) 24) - 40 / 3 := by
      ring
    rw [halg, h24_sum]
    norm_num
  have hint :
      ∫ ω, huberFour (gsgdmLookaheadY β0 (fun _ ↦ γ0) η0 100 (fun j ↦ g0 j ω) 25)
          ∂rademacherProb - huberFour 0 =
        121688 / 585 := by
    dsimp only [g0, β0, η0, γ0]
    simpa only [hγ] using hint_third
  have h100 : huberFour 100 = 392 := by
    rw [huberFour_of_four_lt (by norm_num)]; norm_num
  have hsqrt25 : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hrhs_unrep : 2 * (huberFour 100 - huberFour 0 + 1 * ‖(100 : ℝ) - 0‖ ^ 2) /
        ((25 : ℝ) * ((25 : ℝ) + 1)) +
      (1 / Real.sqrt (25 : ℝ)) * (‖(100 : ℝ) - 0‖ ^ 2 / (125 / 9) + 11 * (125 / 9) / 3) =
      1633559 / 8775 := by
    rw [h100, huberFour_zero, hsqrt25, sub_zero, Real.norm_eq_abs]
    norm_num
  have hrep := suboptimality_convex_varying_stoch_sharp (xStar := (0 : ℝ))
    horacle convexOn_huberFour ⟨le_rfl, zero_lt_one⟩ zero_lt_one
    (by norm_num) hη (by omega : 1 ≤ 25)
  have h25 : ((25 : ℕ) : ℝ) = 25 := by norm_num
  rw [h25] at hrep
  refine ⟨hγ, hη, horacle, hvar, hint, hrhs_unrep, ?_, hrep⟩
  rw [hint, hrhs_unrep]
  norm_num

end StochasticBoundFactorCounterexample

end Papers.arxiv_2602_23444

end
