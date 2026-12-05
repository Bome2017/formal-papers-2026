module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Laurent Condat, Peter
   Richtárik, "A Unified Primal-Dual Recipe for Accelerating Three-Operator Splitting Methods",
   arXiv:2605.26985 (arXiv:2605.26985v1), https://arxiv.org/abs/2605.26985v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2605_26985.DescentLemmas

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Smooth-Regime Convergence and Complexity of ACV-I/II and APDTR-I/II

Formalizes Section 5.1 (Theorem 2, Corollary 2, and the smooth-`h` conjugate strong-convexity
bridge) of `arXiv:2605.26985v1`, together with the Case-1 erratum counterexample showing that
Corollary 2 requires the additive `1 +` inside the iteration complexity (matching its appendix
proof) and a non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_26985.acv_apdtr_convergence_smooth`: unified Lyapunov contraction
  `Ψ_{k+1} ≤ θ * Ψ_k` and `Ψ_k ≤ θ ^ k * Ψ_0` for `ACV-I`, `ACV-II`, `APDTR-I`, and `APDTR-II`
  when `h*` is `μ_hConj`-strongly convex (`Theorem 2`).
- `Papers.arxiv_2605_26985.acv_apdtr_convergence_of_smooth_h`: specialization to convex
  `(1 / μ_hConj)`-smooth `h` via `stronglyConvex_conjugate_of_smooth`.
- `Papers.arxiv_2605_26985.acv_apdtr_unique_smooth`: uniqueness of primal-dual solutions when
  `μ_g > 0` and `μ_hConj > 0` (`Corollary 2`, part 1).
- `Papers.arxiv_2605_26985.acv_apdtr_complexity_smooth`,
  `Papers.arxiv_2605_26985.acv_apdtr_complexity_smooth_exists`: repaired iteration complexity
  of Corollary 2 with the additive `1 +` from Appendix D.2
  and tacit hypothesis `K ≠ 0`.
- `Papers.arxiv_2605_26985.not_acv_apdtr_complexity_smooth_without_one_add`: constructive
  counterexample proving no universal constant `C > 0` holds without the additive `1 +`.
- `Papers.arxiv_2605_26985.smooth_regime_finTwo_witness`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 5.1 (`lines 925–962`) & Appendix D.1–D.2 (`lines 1751–1866`):
  - Smooth `h` conjugate strong convexity (`line 926`): `acv_apdtr_convergence_of_smooth_h`.
  - Theorem 2: `acv_apdtr_convergence_smooth`.
  - Corollary 2: `acv_apdtr_unique_smooth`,
    `acv_apdtr_complexity_smooth`, `acv_apdtr_complexity_smooth_exists`,
    `not_acv_apdtr_complexity_smooth_without_one_add`.

## Formalization Notes

Corollary 2 (`main.tex:951`) states an iteration complexity bound
`O((√(L_f / μ_g) + √(‖K‖² / (μ_g * μ_{h*}))) * log(1 / ε))` omitting the additive `1 +` inside
the factor multiplying `log(1 / ε)` that is explicitly derived in its own appendix proof
(`main.tex:1853, 1863`), and tacitly assumes `K ≠ 0` so `η_y` is well-defined and positive.
`not_acv_apdtr_complexity_smooth_without_one_add` refutes the literal `1 +`-less bound when
`μ_g` grows large with fixed `L_f, μ_{h*}, ‖K‖`, while `acv_apdtr_complexity_smooth` formalizes
the sharp repaired complexity bound with `1 +` and `K ≠ 0`.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Theorem 2: Smooth-regime Lyapunov convergence -/

section SmoothConvergenceAndComplexity

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma adjoint_inner_swap (K : H₁ →L[ℝ] H₂) (y : H₂) (x : H₁) :
    ⟪ContinuousLinearMap.adjoint K y, x⟫_ℝ = ⟪y, K x⟫_ℝ := by
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

private lemma one_step_lyapunovPsi_smooth (m : SplittingMethod) {L_f μ_g μ_hConj η_x η_y η_z : ℝ}
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (hL : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hh_strong : TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ H₂) h))
    (K : H₁ →L[ℝ] H₂) (hη_x : 0 < η_x) (hη_y : 0 < η_y) (hη_z : 0 < η_z)
    (hstep : ‖K‖ ^ 2 * η_x * η_y + L_f * η_x * η_z ≤ 1)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁) (k : ℕ) :
    let s := splittingIter m gradf g h K η_x η_y η_z s₀
    lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
        (s (k + 1)).2.2 ≤
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 -
        μ_g * ‖(s (k + 1)).1 - xStar‖ ^ 2 - μ_hConj * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 -
        bregmanDivergence f (s (k + 1)).2.2 zStar := by
  intro s
  have hD_star_nonneg : 0 ≤ bregmanDivergence f zStar (s (k + 1)).2.2 :=
    le_trans (by positivity)
      (smoothness_bregman hL hf_conv hf_smooth zStar (s (k + 1)).2.2).1
  have hstep_quad :
      (‖K‖ ^ 2 * η_x * η_y) * (1 / (2 * 1 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2) +
        L_f * η_x * η_z * (1 / (2 * 1 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2) ≤
        1 / (2 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hstep
      (by positivity : 0 ≤ 1 / (2 * η_x) * ‖(s (k + 1)).1 - (s k).1‖ ^ 2)
    linarith
  cases m
  · have hx := descent_acvI_x hg_prop hg_conv hg_lsc hg_strong hη_x η_y η_z hsol (s k)
    have hy := descent_acvI_y hh_prop hh_conv hh_lsc hh_strong hη_x hη_y zero_lt_one hsol
      (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (acvIStep_y gradf g h K η_x η_y η_z (s k))
    have hz := descent_z_extrap hL hf_conv hf_smooth hη_x hη_z zero_lt_one hsol.2.2
      (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (acvIStep_z gradf g h K η_x η_y η_z (s k))
    simp only [sub_self, zero_div, zero_mul, sub_zero] at hy hz
    have hs_eq : s (k + 1) = acvIStep gradf g h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_acvI, SplittingMethod.zSign_acvI, neg_one_mul]
    linarith
  · have hx := descent_acvII_x hg_prop hg_conv hg_lsc hg_strong hη_x η_y η_z hsol (s k)
    have hy := descent_acvII_y hh_prop hh_conv hh_lsc hh_strong hη_x hη_y zero_lt_one hsol
      (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (acvIIStep_y gradf g h K η_x η_y η_z (s k))
    have hz := descent_z_extrap hL hf_conv hf_smooth hη_x hη_z zero_lt_one hsol.2.2
      (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (acvIIStep_z gradf g h K η_x η_y η_z (s k))
    simp only [sub_self, zero_div, zero_mul, sub_zero] at hy hz
    have hs_eq : s (k + 1) = acvIIStep gradf g h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_acvII, SplittingMethod.zSign_acvII,
      one_mul, neg_one_mul]
    linarith
  · have hx := descent_apdtrI_x hg_prop hg_conv hg_lsc hg_strong hη_x η_y η_z hsol (s k)
    have hy := descent_acvI_y hh_prop hh_conv hh_lsc hh_strong hη_x hη_y zero_lt_one hsol
      (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (apdtrIStep_y gradf g h K η_x η_y η_z (s k))
    have hz := descent_z_plain hL hf_conv hf_smooth hη_x hη_z zero_lt_one hsol.2.2
      (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (apdtrIStep_z gradf g h K η_x η_y η_z (s k))
    simp only [sub_self, zero_div, zero_mul, sub_zero] at hy hz
    have hs_eq : s (k + 1) = apdtrIStep gradf g h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_apdtrI, SplittingMethod.zSign_apdtrI,
      neg_one_mul, one_mul]
    linarith
  · have hx := descent_apdtrII_x hg_prop hg_conv hg_lsc hg_strong hη_x η_y η_z hsol (s k)
    have hy := descent_acvII_y hh_prop hh_conv hh_lsc hh_strong hη_x hη_y zero_lt_one hsol
      (s k).1 (s (k + 1)).1 (s k).2.1 (s (k + 1)).2.1
      (apdtrIIStep_y gradf g h K η_x η_y η_z (s k))
    have hz := descent_z_plain hL hf_conv hf_smooth hη_x hη_z zero_lt_one hsol.2.2
      (s k).1 (s (k + 1)).1 (s k).2.2 (s (k + 1)).2.2
      (apdtrIIStep_z gradf g h K η_x η_y η_z (s k))
    simp only [sub_self, zero_div, zero_mul, sub_zero] at hy hz
    have hs_eq : s (k + 1) = apdtrIIStep gradf g h K η_x η_y η_z (s k) := rfl
    rw [← hs_eq] at hx
    rw [adjoint_inner_swap, adjoint_inner_swap] at hx
    simp only [lyapunovPsi_def, SplittingMethod.ySign_apdtrII, SplittingMethod.zSign_apdtrII,
      one_mul]
    linarith

/-- **Smooth-regime Lyapunov convergence for `ACV-I`, `ACV-II`, `APDTR-I`, and `APDTR-II`
(`Theorem 2`)**: whenever `μ_g ≥ 0`, `μ_hConj > 0`, and
`‖K‖ ^ 2 * η_x * η_y + L_f * η_x * η_z ≤ 1`, the Lyapunov sequence satisfies `Ψ_{k+1} ≤ θ * Ψ_k`
and `Ψ_k ≤ θ ^ k * Ψ_0` for `θ = max (1 / (1 + μ_g * η_x)) (max (1 / (1 + μ_hConj * η_y))
(2 / (2 + η_z)))`. -/
theorem acv_apdtr_convergence_smooth (m : SplittingMethod) {L_f μ_g μ_hConj η_x η_y η_z : ℝ}
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (hL : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hμ_g : 0 ≤ μ_g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hμ_hConj : 0 < μ_hConj)
    (hh_strong : TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ H₂) h))
    (K : H₁ →L[ℝ] H₂) (hη_x : 0 < η_x) (hη_y : 0 < η_y) (hη_z : 0 < η_z)
    (hstep : ‖K‖ ^ 2 * η_x * η_y + L_f * η_x * η_z ≤ 1)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) (s₀ : H₁ × H₂ × H₁) :
    let s := splittingIter m gradf g h K η_x η_y η_z s₀
    let θ := max (1 / (1 + μ_g * η_x)) (max (1 / (1 + μ_hConj * η_y)) (2 / (2 + η_z)))
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2 ≤
        θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
          (s k).2.2) ∧
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
        θ ^ k * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
          (s 0).2.2) := by
  intro s θ
  have h1step : ∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2 ≤
        θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
          (s k).2.2 := by
    intro k
    have hdesc := one_step_lyapunovPsi_smooth m hL hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hg_strong hh_prop hh_conv hh_lsc hh_strong K hη_x hη_y hη_z hstep hsol s₀ k
    have hb_next := lyapunovPsi_bounds m hL hf_conv hf_smooth K hη_x hη_y hη_z hstep xStar yStar
      zStar (s (k + 1)).1 (s (k + 1)).2.1 (s (k + 1)).2.2
    have hb_curr := lyapunovPsi_bounds m hL hf_conv hf_smooth K hη_x hη_y hη_z hstep xStar yStar
      zStar (s k).1 (s k).2.1 (s k).2.2
    have hD_next_nonneg : 0 ≤ bregmanDivergence f (s (k + 1)).2.2 zStar :=
      le_trans (by positivity)
        (smoothness_bregman hL hf_conv hf_smooth (s (k + 1)).2.2 zStar).1
    set c := min (μ_g * η_x) (min (μ_hConj * η_y) (η_z / 2))
    have hc_nn : 0 ≤ c := le_min (by positivity) (le_min (by positivity) (by positivity))
    have hc_psi : c * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1
        (s (k + 1)).2.1 (s (k + 1)).2.2 ≤
        μ_g * ‖(s (k + 1)).1 - xStar‖ ^ 2 + μ_hConj * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
          bregmanDivergence f (s (k + 1)).2.2 zStar := by
      have hc1 : c / η_x ≤ μ_g := (div_le_iff₀ hη_x).mpr (min_le_left _ _)
      have hc2 : c / η_y ≤ μ_hConj :=
        (div_le_iff₀ hη_y).mpr ((min_le_right _ _).trans (min_le_left _ _))
      have hc3 : 2 * c / η_z ≤ 1 := by
        rw [div_le_one hη_z]
        have hle := (min_le_right (μ_g * η_x) (min (μ_hConj * η_y) (η_z / 2))).trans
          (min_le_right (μ_hConj * η_y) (η_z / 2))
        linarith
      calc c * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1
            (s (k + 1)).2.1 (s (k + 1)).2.2
          ≤ c * (1 / η_x * ‖(s (k + 1)).1 - xStar‖ ^ 2 +
            1 / η_y * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
            2 / η_z * bregmanDivergence f (s (k + 1)).2.2 zStar) :=
            mul_le_mul_of_nonneg_left hb_next.2 hc_nn
        _ = (c / η_x) * ‖(s (k + 1)).1 - xStar‖ ^ 2 +
              (c / η_y) * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
              (2 * c / η_z) * bregmanDivergence f (s (k + 1)).2.2 zStar := by ring
        _ ≤ μ_g * ‖(s (k + 1)).1 - xStar‖ ^ 2 + μ_hConj * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
              1 * bregmanDivergence f (s (k + 1)).2.2 zStar :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)))
              (mul_le_mul_of_nonneg_right hc3 hD_next_nonneg)
        _ = μ_g * ‖(s (k + 1)).1 - xStar‖ ^ 2 + μ_hConj * ‖(s (k + 1)).2.1 - yStar‖ ^ 2 +
              bregmanDivergence f (s (k + 1)).2.2 zStar := by ring
    have hdiv : lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1
        (s (k + 1)).2.1 (s (k + 1)).2.2 ≤
        1 / (1 + c) * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1
          (s k).2.1 (s k).2.2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    have hinv_le : 1 / (1 + c) ≤ θ := by
      rcases le_total (μ_g * η_x) (min (μ_hConj * η_y) (η_z / 2)) with h1 | h23
      · have hc : c = μ_g * η_x := min_eq_left h1
        rw [hc]; exact le_max_left _ _
      · have hc : c = min (μ_hConj * η_y) (η_z / 2) := min_eq_right h23
        rcases le_total (μ_hConj * η_y) (η_z / 2) with h2 | h3
        · rw [hc, min_eq_left h2]
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        · rw [hc, min_eq_right h3,
            show 1 / (1 + η_z / 2) = 2 / (2 + η_z) by field_simp [hη_z.ne']]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_le hb_curr.1)
  refine ⟨h1step, fun k ↦ ?_⟩
  have hθ_nonneg : 0 ≤ θ := le_trans (by positivity) (le_max_left _ _)
  induction k with
  | zero => simp
  | succ k ih =>
    calc lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2
        ≤ θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
            (s k).2.2 := h1step k
      _ ≤ θ * (θ ^ k * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1
            (s 0).2.1 (s 0).2.2) :=
          mul_le_mul_of_nonneg_left ih hθ_nonneg
      _ = θ ^ (k + 1) * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1
            (s 0).2.1 (s 0).2.2 := by ring

/-- Smooth-`h` specialization of Theorem 2 (`main.tex:926`): if `hReal : H₂ → ℝ` is convex and
`(1 / μ_hConj)`-smooth (`0 < μ_hConj`), then its Fenchel conjugate is `μ_hConj`-strongly convex
and `splittingIter` converges linearly with rate `θ`. -/
theorem acv_apdtr_convergence_of_smooth_h (m : SplittingMethod)
    {L_f μ_g μ_hConj η_x η_y η_z : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal}
    {hReal : H₂ → ℝ} {gradh : H₂ → H₂} (hL : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hμ_g : 0 ≤ μ_g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    (hμ_hConj : 0 < μ_hConj) (hh_conv : ConvexOn ℝ univ hReal)
    (hh_smooth : TauCeti.HasLipschitzGrad (1 / μ_hConj) hReal gradh)
    (K : H₁ →L[ℝ] H₂) (hη_x : 0 < η_x) (hη_y : 0 < η_y) (hη_z : 0 < η_z)
    (hstep : ‖K‖ ^ 2 * η_x * η_y + L_f * η_x * η_z ≤ 1)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g (fun y ↦ (hReal y : EReal)) K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁) :
    let h := fun y : H₂ ↦ (hReal y : EReal)
    let s := splittingIter m gradf g h K η_x η_y η_z s₀
    let θ := max (1 / (1 + μ_g * η_x)) (max (1 / (1 + μ_hConj * η_y)) (2 / (2 + η_z)))
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s (k + 1)).1 (s (k + 1)).2.1
          (s (k + 1)).2.2 ≤
        θ * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1
          (s k).2.2) ∧
    (∀ k : ℕ,
      lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
        θ ^ k * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
          (s 0).2.2) := by
  have hh_epi : Convex ℝ {p : H₂ × ℝ | (hReal p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hh_conv.convex_epigraph
  have hh_lsc : LowerSemicontinuous (fun y : H₂ ↦ (hReal y : EReal)) :=
    (continuous_coe_real_ereal.comp hh_smooth.continuous).lowerSemicontinuous
  have hh_sc : TauCeti.IsStrongConvexEReal μ_hConj
      (TauCeti.fenchelConjugate (innerₗ H₂) (fun y ↦ (hReal y : EReal))) := by
    simpa only [one_div_one_div] using
      stronglyConvex_conjugate_of_smooth (one_div_pos.mpr hμ_hConj) hh_conv hh_smooth
  exact acv_apdtr_convergence_smooth m hL hf_conv hf_smooth hg_prop hg_conv hg_lsc hμ_g
    hg_strong (TauCeti.isProper_coe hReal) hh_epi hh_lsc hμ_hConj hh_sc K hη_x hη_y hη_z
    hstep hsol s₀

/-! ### Corollary 2: Uniqueness and smooth-regime iteration complexity -/

/-- **Solution uniqueness (`Corollary 2`, part 1)**:
when `μ_g > 0` and `μ_hConj > 0`, the primal-dual optimality condition
`\label{eq:main_optimality_condition}` admits at most one solution `(x★, y★, z★)`. -/
theorem acv_apdtr_unique_smooth {μ_g μ_hConj : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁}
    {g : H₁ → EReal} {h : H₂ → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hμ_g : 0 < μ_g) (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    (hμ_hConj : 0 < μ_hConj)
    (hh_strong : TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ H₂) h))
    (K : H₁ →L[ℝ] H₂) {x₁ x₂ z₁ z₂ : H₁} {y₁ y₂ : H₂}
    (h₁ : IsPrimalDualSolution gradf g h K x₁ y₁ z₁)
    (h₂ : IsPrimalDualSolution gradf g h K x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  obtain ⟨hg₁, hh₁, hxz₁⟩ := h₁
  obtain ⟨hg₂, hh₂, hxz₂⟩ := h₂
  subst hxz₁; subst hxz₂
  have hmono_g := strong_convexity_subdifferential_mono hg_strong hg₁ hg₂
  have hmono_h := strong_convexity_subdifferential_mono hh_strong hh₁ hh₂
  have hf1 := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff x₁) x₂
  have hf2 := hf_conv.add_inner_le_of_hasFDerivAt (hf_diff x₂) x₁
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at hf1
  have hmono_f : 0 ≤ ⟪gradf x₁ - gradf x₂, x₁ - x₂⟫_ℝ := by rw [inner_sub_left]; linarith
  have hin_g : ⟪-(ContinuousLinearMap.adjoint K y₁ + gradf x₁) -
      -(ContinuousLinearMap.adjoint K y₂ + gradf x₂), x₁ - x₂⟫_ℝ =
      -⟪K x₁ - K x₂, y₁ - y₂⟫_ℝ - ⟪gradf x₁ - gradf x₂, x₁ - x₂⟫_ℝ := by
    rw [show -(ContinuousLinearMap.adjoint K y₁ + gradf x₁) -
        -(ContinuousLinearMap.adjoint K y₂ + gradf x₂) =
        -(ContinuousLinearMap.adjoint K (y₁ - y₂) + (gradf x₁ - gradf x₂)) by
          rw [map_sub]; abel,
      inner_neg_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, map_sub,
      real_inner_comm (y₁ - y₂)]
    ring
  rw [hin_g] at hmono_g
  have hsum : μ_g * ‖x₁ - x₂‖ ^ 2 + μ_hConj * ‖y₁ - y₂‖ ^ 2 ≤ 0 := by linarith
  have hsq_x : ‖x₁ - x₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x₁ - x₂‖, sq_nonneg ‖y₁ - y₂‖]
  have hsq_y : ‖y₁ - y₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x₁ - x₂‖, sq_nonneg ‖y₁ - y₂‖]
  have hx0 : ‖x₁ - x₂‖ = 0 := sq_eq_zero_iff.mp hsq_x
  have hy0 : ‖y₁ - y₂‖ = 0 := sq_eq_zero_iff.mp hsq_y
  have hx : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp hx0)
  have hy : y₁ = y₂ := sub_eq_zero.mp (norm_eq_zero.mp hy0)
  exact ⟨hx, hy, hx⟩

private lemma one_sub_inv_one_add_le_log {u : ℝ} (hu : 0 < u) :
    1 / (1 + 1 / u) ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by positivity
  have hl := Real.log_le_log (inv_pos.mpr hpos)
    (by simpa using Real.add_one_le_exp ((1 + u)⁻¹ - 1))
  rw [Real.log_inv, Real.log_exp] at hl
  have hid : 1 - (1 + u)⁻¹ = 1 / (1 + 1 / u) := by field_simp [hu.ne', hpos.ne']; ring
  linarith

/-- **Repaired iteration complexity of `ACV-I/II` and `APDTR-I/II` in the smooth regime
(`Corollary 2`, part 2)**: assuming `K ≠ 0` and
`0 < μ_g, 0 < μ_hConj`, with
`η_x = min (1 / √(L_f * μ_g)) (√(μ_hConj / (‖K‖^2 * μ_g)))`,
`η_y = (1 / 2) * √(μ_g / (‖K‖^2 * μ_hConj))`, and `η_z = (1 / 2) * √(μ_g / L_f)`,
every `k : ℕ` satisfying
`4 * (1 + √(L_f / μ_g) + √(‖K‖^2 / (μ_g * μ_hConj))) * log (1 / ε) ≤ k` yields
`Ψ_k ≤ ε * Ψ_0`. -/
theorem acv_apdtr_complexity_smooth (m : SplittingMethod) {L_f μ_g μ_hConj : ℝ}
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (hL : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hμ_g : 0 < μ_g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hμ_hConj : 0 < μ_hConj)
    (hh_strong : TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ H₂) h))
    (K : H₁ →L[ℝ] H₂) (hK : K ≠ 0) {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) (s₀ : H₁ × H₂ × H₁)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : 4 * (1 + Real.sqrt (L_f / μ_g) + Real.sqrt (‖K‖ ^ 2 / (μ_g * μ_hConj))) *
      Real.log (1 / ε) ≤ (k : ℝ)) :
    let η_x := min (1 / Real.sqrt (L_f * μ_g)) (Real.sqrt (μ_hConj / (‖K‖ ^ 2 * μ_g)))
    let η_y := (1 / 2 : ℝ) * Real.sqrt (μ_g / (‖K‖ ^ 2 * μ_hConj))
    let η_z := (1 / 2 : ℝ) * Real.sqrt (μ_g / L_f)
    let s := splittingIter m gradf g h K η_x η_y η_z s₀
    lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
      ε * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1 (s 0).2.2 := by
  intro η_x η_y η_z s
  have hKn : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hη_x : 0 < η_x := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hη_y : 0 < η_y := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hη_z : 0 < η_z := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hK_prod : ‖K‖ ^ 2 * η_x * η_y ≤ 1 / 2 := by
    have hη_le : η_x ≤ Real.sqrt (μ_hConj / (‖K‖ ^ 2 * μ_g)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη_le (sq_nonneg ‖K‖)) hη_y.le
    have hid : ‖K‖ ^ 2 * Real.sqrt (μ_hConj / (‖K‖ ^ 2 * μ_g)) * η_y = 1 / 2 := by
      dsimp only [η_y]
      rw [Real.sqrt_div hμ_hConj.le, Real.sqrt_div hμ_g.le,
        Real.sqrt_mul (sq_nonneg ‖K‖) μ_g, Real.sqrt_mul (sq_nonneg ‖K‖) μ_hConj,
        Real.sqrt_sq hKn.le]
      have hsμg : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
      have hsμh : Real.sqrt μ_hConj ≠ 0 := (Real.sqrt_pos.mpr hμ_hConj).ne'
      field_simp [hKn.ne', hsμg, hsμh]
    linarith
  have hL_prod : L_f * η_x * η_z ≤ 1 / 2 := by
    have hη_le : η_x ≤ 1 / Real.sqrt (L_f * μ_g) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hL.le) hη_z.le
    have hid : L_f * (1 / Real.sqrt (L_f * μ_g)) * η_z = 1 / 2 := by
      dsimp only [η_z]
      rw [Real.sqrt_mul hL.le μ_g, Real.sqrt_div hμ_g.le L_f]
      have hsL : Real.sqrt L_f ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hsμg : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
      calc L_f * (1 / (Real.sqrt L_f * Real.sqrt μ_g)) *
            ((1 / 2 : ℝ) * (Real.sqrt μ_g / Real.sqrt L_f))
          = (1 / 2 : ℝ) * (L_f / (Real.sqrt L_f * Real.sqrt L_f)) := by
              field_simp [hsL, hsμg]
        _ = 1 / 2 := by rw [Real.mul_self_sqrt hL.le, div_self hL.ne', mul_one]
    linarith
  have hstep : ‖K‖ ^ 2 * η_x * η_y + L_f * η_x * η_z ≤ 1 := by linarith
  have hconv := (acv_apdtr_convergence_smooth m hL hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hμ_g.le hg_strong hh_prop hh_conv hh_lsc hμ_hConj hh_strong K hη_x hη_y hη_z hstep
    hsol s₀).2 k
  set θ₁ := 1 / (1 + μ_g * η_x)
  set θ₂ := 1 / (1 + μ_hConj * η_y)
  set θ₃ := 2 / (2 + η_z)
  set θ := max θ₁ (max θ₂ θ₃)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set R₁ := Real.sqrt (L_f / μ_g)
  set R₂ := Real.sqrt (‖K‖ ^ 2 / (μ_g * μ_hConj))
  have hR₁_nn : 0 ≤ R₁ := Real.sqrt_nonneg _
  have hR₂_nn : 0 ≤ R₂ := Real.sqrt_nonneg _
  have hlog₁ : 1 / (4 * (1 + R₁ + R₂)) ≤ -Real.log θ₁ := by
    have hu_pos : 0 < μ_g * η_x := by positivity
    have hlog := one_sub_inv_one_add_le_log hu_pos
    have heq_log : -Real.log θ₁ = Real.log (1 + μ_g * η_x) := by
      dsimp only [θ₁]; rw [one_div, Real.log_inv, neg_neg]
    have hinv_le : 1 / (μ_g * η_x) ≤ max R₁ R₂ := by
      have hmin_eq : μ_g * η_x = min (Real.sqrt (μ_g / L_f))
          (Real.sqrt (μ_g * μ_hConj / ‖K‖ ^ 2)) := by
        dsimp only [η_x]
        rw [mul_min_of_nonneg _ _ hμ_g.le]
        congr 1
        · rw [Real.sqrt_mul hL.le μ_g, Real.sqrt_div hμ_g.le L_f]
          have hsL : Real.sqrt L_f ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
          have hsμg : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
          calc μ_g * (1 / (Real.sqrt L_f * Real.sqrt μ_g))
              = (Real.sqrt μ_g * Real.sqrt μ_g) / (Real.sqrt L_f * Real.sqrt μ_g) := by
                rw [Real.mul_self_sqrt hμ_g.le, mul_one_div]
            _ = Real.sqrt μ_g / Real.sqrt L_f := by field_simp [hsL, hsμg]
        · rw [Real.sqrt_div hμ_hConj.le, Real.sqrt_div (by positivity),
            Real.sqrt_mul (sq_nonneg ‖K‖) μ_g, Real.sqrt_mul hμ_g.le μ_hConj,
            Real.sqrt_sq hKn.le]
          have hsμg : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
          calc μ_g * (Real.sqrt μ_hConj / (‖K‖ * Real.sqrt μ_g))
              = (Real.sqrt μ_g * Real.sqrt μ_g) * Real.sqrt μ_hConj / (‖K‖ * Real.sqrt μ_g) := by
                rw [Real.mul_self_sqrt hμ_g.le]; ring
            _ = Real.sqrt μ_g * Real.sqrt μ_hConj / ‖K‖ := by field_simp [hKn.ne', hsμg]
      have h1 : 1 / Real.sqrt (μ_g / L_f) = R₁ := by
        dsimp only [R₁]; rw [Real.sqrt_div hμ_g.le L_f, Real.sqrt_div hL.le μ_g, one_div_div]
      have h2 : 1 / Real.sqrt (μ_g * μ_hConj / ‖K‖ ^ 2) = R₂ := by
        dsimp only [R₂]
        rw [Real.sqrt_div (by positivity), Real.sqrt_div (sq_nonneg ‖K‖), one_div_div]
      rw [hmin_eq]
      rcases le_total (Real.sqrt (μ_g / L_f)) (Real.sqrt (μ_g * μ_hConj / ‖K‖ ^ 2)) with hm | hm
      · rw [min_eq_left hm, h1]; exact le_max_left _ _
      · rw [min_eq_right hm, h2]; exact le_max_right _ _
    have hden_le : 1 + 1 / (μ_g * η_x) ≤ 4 * (1 + R₁ + R₂) := by
      have hm : max R₁ R₂ ≤ R₁ + R₂ := max_le (le_add_of_nonneg_right hR₂_nn)
        (le_add_of_nonneg_left hR₁_nn)
      linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le).trans
      (by rwa [heq_log])
  have hlog₂ : 1 / (4 * (1 + R₁ + R₂)) ≤ -Real.log θ₂ := by
    have hu_pos : 0 < μ_hConj * η_y := by positivity
    have hlog := one_sub_inv_one_add_le_log hu_pos
    have heq_log : -Real.log θ₂ = Real.log (1 + μ_hConj * η_y) := by
      dsimp only [θ₂]; rw [one_div, Real.log_inv, neg_neg]
    have hinv_eq : 1 / (μ_hConj * η_y) = 2 * R₂ := by
      dsimp only [η_y, R₂]
      rw [Real.sqrt_div hμ_g.le, Real.sqrt_div (sq_nonneg ‖K‖),
        Real.sqrt_mul (sq_nonneg ‖K‖) μ_hConj, Real.sqrt_mul hμ_g.le μ_hConj,
        Real.sqrt_sq hKn.le]
      have hsμg : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
      have hsμh : Real.sqrt μ_hConj ≠ 0 := (Real.sqrt_pos.mpr hμ_hConj).ne'
      calc 1 / (μ_hConj * ((1 / 2 : ℝ) * (Real.sqrt μ_g / (‖K‖ * Real.sqrt μ_hConj))))
          = 2 * ‖K‖ * Real.sqrt μ_hConj / (μ_hConj * Real.sqrt μ_g) := by
            field_simp [hKn.ne', hsμg, hsμh]
        _ = 2 * ‖K‖ * Real.sqrt μ_hConj / ((Real.sqrt μ_hConj * Real.sqrt μ_hConj) *
              Real.sqrt μ_g) := by rw [Real.mul_self_sqrt hμ_hConj.le]
        _ = 2 * (‖K‖ / (Real.sqrt μ_g * Real.sqrt μ_hConj)) := by
            field_simp [hKn.ne', hsμg, hsμh]
    have hden_le : 1 + 1 / (μ_hConj * η_y) ≤ 4 * (1 + R₁ + R₂) := by
      rw [hinv_eq]; linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le).trans
      (by rwa [heq_log])
  have hlog₃ : 1 / (4 * (1 + R₁ + R₂)) ≤ -Real.log θ₃ := by
    have hu_pos : 0 < η_z / 2 := by positivity
    have hlog := one_sub_inv_one_add_le_log hu_pos
    have heq_log : -Real.log θ₃ = Real.log (1 + η_z / 2) := by
      dsimp only [θ₃]
      rw [show 2 / (2 + η_z) = (1 + η_z / 2)⁻¹ by field_simp [hη_z.ne'], Real.log_inv, neg_neg]
    have hinv_eq : 1 / (η_z / 2) = 4 * R₁ := by
      dsimp only [η_z, R₁]
      rw [Real.sqrt_div hμ_g.le L_f, Real.sqrt_div hL.le μ_g]
      have hsL : Real.sqrt L_f ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hsμg : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
      field_simp [hsL, hsμg]; ring
    have hden_le : 1 + 1 / (η_z / 2) ≤ 4 * (1 + R₁ + R₂) := by
      rw [hinv_eq]; linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le).trans
      (by rwa [heq_log])
  have hlog_theta : 1 / (4 * (1 + R₁ + R₂)) ≤ -Real.log θ := by
    have hθ_case : θ = θ₁ ∨ θ = θ₂ ∨ θ = θ₃ := by
      rcases max_choice θ₁ (max θ₂ θ₃) with h_1 | h_23
      · exact Or.inl h_1
      · rcases max_choice θ₂ θ₃ with h_2 | h_3
        · exact Or.inr (Or.inl (h_23.trans h_2))
        · exact Or.inr (Or.inr (h_23.trans h_3))
    rcases hθ_case with h1 | h2 | h3
    · rwa [h1]
    · rwa [h2]
    · rwa [h3]
  have hk_div : Real.log (1 / ε) ≤ (k : ℝ) * (1 / (4 * (1 + R₁ + R₂))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have hk_log : (k : ℝ) * Real.log θ ≤ Real.log ε := by
    have hmul := mul_le_mul_of_nonneg_left hlog_theta (Nat.cast_nonneg k)
    have hlog_eps : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  have hpow_le : θ ^ k ≤ ε := by
    have hexp := Real.exp_le_exp.mpr hk_log
    rwa [← Real.log_pow, Real.exp_log (pow_pos hθ_pos k), Real.exp_log hε] at hexp
  have hΨ0 := (lyapunovPsi_bounds m hL hf_conv hf_smooth K hη_x hη_y hη_z hstep xStar yStar zStar
    (s 0).1 (s 0).2.1 (s 0).2.2).1
  exact hconv.trans (mul_le_mul_of_nonneg_right hpow_le hΨ0)

/-- Existence form of `Corollary 2`: for `0 < ε ≤ 1` and `K ≠ 0`, there exists
`N : ℕ` with `N ≤ 4 * (1 + √(L_f / μ_g) + √(‖K‖^2 / (μ_g * μ_hConj))) * log (1 / ε) + 1`
such that `Ψ_k ≤ ε * Ψ_0` for all `k ≥ N`. -/
theorem acv_apdtr_complexity_smooth_exists (m : SplittingMethod) {L_f μ_g μ_hConj : ℝ}
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (hL : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hμ_g : 0 < μ_g)
    (hg_strong : TauCeti.IsStrongConvexEReal μ_g g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hμ_hConj : 0 < μ_hConj)
    (hh_strong : TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ H₂) h))
    (K : H₁ →L[ℝ] H₂) (hK : K ≠ 0) {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf g h K xStar yStar zStar) (s₀ : H₁ × H₂ × H₁)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let η_x := min (1 / Real.sqrt (L_f * μ_g)) (Real.sqrt (μ_hConj / (‖K‖ ^ 2 * μ_g)))
    let η_y := (1 / 2 : ℝ) * Real.sqrt (μ_g / (‖K‖ ^ 2 * μ_hConj))
    let η_z := (1 / 2 : ℝ) * Real.sqrt (μ_g / L_f)
    let s := splittingIter m gradf g h K η_x η_y η_z s₀
    ∃ N : ℕ,
      (N : ℝ) ≤ 4 * (1 + Real.sqrt (L_f / μ_g) + Real.sqrt (‖K‖ ^ 2 / (μ_g * μ_hConj))) *
        Real.log (1 / ε) + 1 ∧
      ∀ k : ℕ, N ≤ k →
        lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
          ε * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
            (s 0).2.2 := by
  intro η_x η_y η_z s
  set B := 4 * (1 + Real.sqrt (L_f / μ_g) + Real.sqrt (‖K‖ ^ 2 / (μ_g * μ_hConj))) *
    Real.log (1 / ε)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hε_pos).mpr hε_le))
  refine ⟨⌈B⌉₊, (Nat.ceil_lt_add_one hB_nonneg).le, fun k hk ↦ ?_⟩
  exact acv_apdtr_complexity_smooth m hL hf_conv hf_smooth hg_prop hg_conv hg_lsc hμ_g hg_strong
    hh_prop hh_conv hh_lsc hμ_hConj hh_strong K hK hsol s₀ hε_pos k
    ((Nat.le_ceil B).trans (Nat.cast_le.mpr hk))

end SmoothConvergenceAndComplexity

/-! ### Case-1 erratum counterexample and `Fin 2` non-vacuity witness -/

section SmoothErratumAndWitness

private lemma scalar_half_sq_hasLipschitzGrad {c : ℝ} (hc : 0 < c) :
    TauCeti.HasLipschitzGrad c (fun x : ℝ ↦ c / 2 * x ^ 2) (fun x : ℝ ↦ c • x) := by
  refine ⟨hc.le, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun z : ℝ ↦ c / 2 * z ^ 2) (c * x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (c / 2)
      convert hp using 1; norm_num; ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext; simp [smul_eq_mul]
  · simp only [smul_eq_mul, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos hc]; rfl

private lemma scalar_half_sq_strongConvex {c : ℝ} :
    StrongConvexOn univ c (fun x : ℝ ↦ c / 2 * x ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div] using
    TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) c

private lemma proxReal_scalar_quad {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (v : ℝ) :
    proxReal (fun x : ℝ ↦ ((c / 2 * x ^ 2 : ℝ) : EReal)) η v = v / (1 + η * c) := by
  have hg_conv : ConvexOn ℝ univ (fun x : ℝ ↦ c / 2 * x ^ 2) :=
    strongConvexOn_zero.mp (scalar_half_sq_strongConvex.mono hc)
  have hg_epi : Convex ℝ {p : ℝ × ℝ | ((c / 2 * p.1 ^ 2 : ℝ) : EReal) ≤ p.2} := by
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hg_conv.convex_epigraph
  have hg_cont : Continuous (fun x : ℝ ↦ c / 2 * x ^ 2) := by fun_prop
  have hg_lsc : LowerSemicontinuous (fun x : ℝ ↦ ((c / 2 * x ^ 2 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  rw [eq_comm, eq_proxReal_iff_mem_subdifferential (TauCeti.isProper_coe _) hg_epi hg_lsc hη]
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x'
  have hden : 0 < 1 + η * c := by positivity
  have hw_eq : η⁻¹ • (v - v / (1 + η * c)) = c * (v / (1 + η * c)) := by
    simp only [smul_eq_mul]; field_simp [hη.ne', hden.ne']; ring
  rw [innerₗ_apply_apply, hw_eq, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hsq : 0 ≤ c / 2 * (x' - v / (1 + η * c)) ^ 2 := by positivity
  nlinarith

private lemma scalar_half_sq_conjugate (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal)) y =
      ((1 / 2 * y ^ 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x - y)]
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun x : ℝ ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal)) y y
    rwa [innerₗ_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      ← EReal.coe_sub, show y * y - 1 / 2 * y ^ 2 = 1 / 2 * y ^ 2 by ring] at hsub

/-- **Erratum counterexample for Corollary 2 without `1 +` (`main.tex:951`)**: for any universal
constant `C > 0`, there exist `L_f = 1`, `μ_hConj = 1`, `K = id`, strongly convex `g(x) = μ_g x²/2`,
`0 < ε < 1`, and `k = 1 ≥ C * (√(L_f / μ_g) + √(‖K‖² / (μ_g * μ_hConj))) * log(1 / ε)` such that
`APDTR-II` fails `Ψ_1 ≤ ε * Ψ_0`. -/
theorem not_acv_apdtr_complexity_smooth_without_one_add :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (L_f μ_g μ_hConj : ℝ) (f : ℝ → ℝ) (gradf : ℝ → ℝ) (g h : ℝ → EReal)
        (K : ℝ →L[ℝ] ℝ) (s₀ : ℝ × ℝ × ℝ) (ε : ℝ),
        0 < L_f → ConvexOn ℝ univ f → TauCeti.HasLipschitzGrad L_f f gradf →
        TauCeti.IsProper g → Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} → LowerSemicontinuous g →
        0 < μ_g → TauCeti.IsStrongConvexEReal μ_g g →
        TauCeti.IsProper h → Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} → LowerSemicontinuous h →
        0 < μ_hConj →
        TauCeti.IsStrongConvexEReal μ_hConj (TauCeti.fenchelConjugate (innerₗ ℝ) h) →
        K ≠ 0 → IsPrimalDualSolution gradf g h K 0 0 0 → 0 < ε → ε < 1 →
        ∀ (m : SplittingMethod) (k : ℕ),
          C * (Real.sqrt (L_f / μ_g) + Real.sqrt (‖K‖ ^ 2 / (μ_g * μ_hConj))) *
            Real.log (1 / ε) ≤ (k : ℝ) →
          let η_x := min (1 / Real.sqrt (L_f * μ_g)) (Real.sqrt (μ_hConj / (‖K‖ ^ 2 * μ_g)))
          let η_y := (1 / 2 : ℝ) * Real.sqrt (μ_g / (‖K‖ ^ 2 * μ_hConj))
          let η_z := (1 / 2 : ℝ) * Real.sqrt (μ_g / L_f)
          let s := splittingIter m gradf g h K η_x η_y η_z s₀
          lyapunovPsi m f gradf K η_x η_y η_z 0 0 0 (s k).1 (s k).2.1 (s k).2.2 ≤
            ε * lyapunovPsi m f gradf K η_x η_y η_z 0 0 0 (s 0).1 (s 0).2.1 (s 0).2.2 := by
  rintro ⟨C, hC, hbound⟩
  set u := max (2 / C) (24 * C ^ 2 + 1)
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hu_ge1 : 2 / C ≤ u := le_max_left _ _
  have hu_ge2 : 24 * C ^ 2 + 1 ≤ u := le_max_right _ _
  set rt : ℝ := 2 * C * u
  have hrt_ge4 : 4 ≤ rt := by
    have hmul := mul_le_mul_of_nonneg_left hu_ge1 (by positivity : 0 ≤ 2 * C)
    have hid : 2 * C * (2 / C) = 4 := by field_simp [hC.ne']; norm_num
    linarith
  have hrt_pos : 0 < rt := by linarith
  set μ_g : ℝ := rt ^ 2
  have hμ_g : 16 ≤ μ_g := by nlinarith
  have hμ_g_pos : 0 < μ_g := by positivity
  have hsqrt_μg : Real.sqrt μ_g = rt := Real.sqrt_sq hrt_pos.le
  let f : ℝ → ℝ := fun x ↦ 1 / 2 * x ^ 2
  let gradf : ℝ → ℝ := fun x ↦ (1 : ℝ) • x
  let g : ℝ → EReal := fun x ↦ ((μ_g / 2 * x ^ 2 : ℝ) : EReal)
  let h : ℝ → EReal := fun x ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal)
  let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hf_sc : StrongConvexOn univ 1 f := scalar_half_sq_strongConvex
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf_sc.mono zero_le_one)
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradf := scalar_half_sq_hasLipschitzGrad one_pos
  have hg_conv : ConvexOn ℝ univ (fun x : ℝ ↦ μ_g / 2 * x ^ 2) :=
    strongConvexOn_zero.mp (scalar_half_sq_strongConvex.mono hμ_g_pos.le)
  have hg_epi : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
    simpa only [g, mem_univ, true_and, EReal.coe_le_coe_iff] using hg_conv.convex_epigraph
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous (fun x : ℝ ↦ μ_g / 2 * x ^ 2))).lowerSemicontinuous
  have hh_conv : ConvexOn ℝ univ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) :=
    strongConvexOn_zero.mp (scalar_half_sq_strongConvex.mono zero_le_one)
  have hh_epi : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} := by
    simpa only [h, mem_univ, true_and, EReal.coe_le_coe_iff] using hh_conv.convex_epigraph
  have hh_lsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2))).lowerSemicontinuous
  have hh_conj_sc : TauCeti.IsStrongConvexEReal 1 (TauCeti.fenchelConjugate (innerₗ ℝ) h) := by
    have heq : TauCeti.fenchelConjugate (innerₗ ℝ) h = h := funext scalar_half_sq_conjugate
    rw [heq]
    exact TauCeti.isStrongConvexEReal_coe scalar_half_sq_strongConvex
  have hK_ne : K ≠ 0 := ContinuousLinearMap.ext_iff.not.mpr (by
    push Not; refine ⟨1, by simp [K]⟩)
  have hK_norm : ‖K‖ = 1 := ContinuousLinearMap.norm_id
  have hsol : IsPrimalDualSolution gradf g h K 0 0 0 := by
    refine ⟨?_, ?_, rfl⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro x'
      have h0 : 0 ≤ μ_g / 2 * x' ^ 2 := by positivity
      calc μ_g / 2 * (0 : ℝ) ^ 2 +
            (innerₗ ℝ) (x' - 0) (-(ContinuousLinearMap.adjoint K 0 + gradf 0))
          = 0 := by simp [gradf, K]
        _ ≤ μ_g / 2 * x' ^ 2 := h0
    · have heq : TauCeti.fenchelConjugate (innerₗ ℝ) h = h := funext scalar_half_sq_conjugate
      rw [heq, TauCeti.mem_subdifferential_coe_iff]
      intro y'
      have h0 : 0 ≤ (1 / 2 : ℝ) * y' ^ 2 := by positivity
      calc (1 / 2 : ℝ) * (0 : ℝ) ^ 2 + (innerₗ ℝ) (y' - 0) (K 0)
          = 0 := by simp
        _ ≤ (1 / 2 : ℝ) * y' ^ 2 := h0
  let ε : ℝ := Real.exp (-u)
  have hε_pos : 0 < ε := Real.exp_pos (-u)
  have hε_lt : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
  have hk_cond : C * (Real.sqrt (1 / μ_g) + Real.sqrt (‖K‖ ^ 2 / (μ_g * 1))) *
      Real.log (1 / ε) ≤ ((1 : ℕ) : ℝ) := by
    rw [hK_norm, one_pow, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrt_μg,
      Real.log_div one_ne_zero hε_pos.ne', Real.log_one, zero_sub, Real.log_exp, neg_neg,
      Nat.cast_one]
    have hid : C * (1 / rt + 1 / rt) * u = 1 := by
      dsimp only [rt]; field_simp [hC.ne', hu_pos.ne']; ring
    exact hid.le
  have hres := hbound 1 μ_g 1 f gradf g h K (0, 1, 0) ε one_pos hf_conv hf_smooth
    (TauCeti.isProper_coe _) hg_epi hg_lsc hμ_g_pos
    (TauCeti.isStrongConvexEReal_coe scalar_half_sq_strongConvex)
    (TauCeti.isProper_coe _) hh_epi hh_lsc one_pos hh_conj_sc hK_ne hsol hε_pos hε_lt
    .apdtrII 1 hk_cond
  have hη_x_eq : min (1 / Real.sqrt (1 * μ_g)) (Real.sqrt (1 / (‖K‖ ^ 2 * μ_g))) = 1 / rt := by
    rw [hK_norm, one_pow, one_mul, hsqrt_μg, Real.sqrt_div zero_le_one, Real.sqrt_one,
      hsqrt_μg, min_self]
  have hη_y_eq : (1 / 2 : ℝ) * Real.sqrt (μ_g / (‖K‖ ^ 2 * 1)) = rt / 2 := by
    rw [hK_norm, one_pow, mul_one, div_one, hsqrt_μg]; ring
  have hη_z_eq : (1 / 2 : ℝ) * Real.sqrt (μ_g / 1) = rt / 2 := by
    rw [div_one, hsqrt_μg]; ring
  dsimp only at hres
  rw [hη_x_eq, hη_y_eq, hη_z_eq] at hres
  simp only [splittingIter_zero] at hres
  set η_x := 1 / rt
  set η_yz := rt / 2
  have hη_x_pos : 0 < η_x := by positivity
  have hη_y_pos : 0 < η_yz := by positivity
  have hDf0 : bregmanDivergence f 0 0 = 0 := by
    rw [bregmanDivergence_eq_inner (hf_smooth.hasFDerivAt 0) 0, sub_self, sub_self,
      inner_zero_right, sub_zero]
  have hgrad0 : gradf 0 = 0 := by simp [gradf]
  have hψ0 : lyapunovPsi .apdtrII f gradf K η_x η_yz η_yz 0 0 0 0 1 0 = 1 / rt := by
    rw [lyapunovPsi_def, hDf0, hgrad0]
    simp only [sub_zero, norm_zero, sq, mul_zero, zero_add, map_zero, inner_zero_right,
      SplittingMethod.ySign_apdtrII, SplittingMethod.zSign_apdtrII, norm_one, mul_one,
      sub_self, add_zero]
    dsimp only [η_yz]
    field_simp [hrt_pos.ne']
  have hy1 : (splittingIter .apdtrII gradf g h K η_x η_yz η_yz (0, 1, 0) 1).2.1 =
      1 / (1 + η_yz) := by
    simp only [splittingIter_succ, splittingIter_zero, splittingStep_apdtrII, apdtrIIStep_y]
    have heq : TauCeti.fenchelConjugate (innerₗ ℝ) h = h := funext scalar_half_sq_conjugate
    have hh : h = fun x : ℝ ↦ ((1 / 2 * x ^ 2 : ℝ) : EReal) := rfl
    rw [heq, hh, map_zero, smul_zero, add_zero]
    simpa only [mul_one] using proxReal_scalar_quad zero_le_one hη_y_pos 1
  have hz1 : (splittingIter .apdtrII gradf g h K η_x η_yz η_yz (0, 1, 0) 1).2.2 = 0 := by
    simp [splittingIter_succ, splittingIter_zero, splittingStep_apdtrII, apdtrIIStep_z]
  have hx1_eq : (splittingIter .apdtrII gradf g h K η_x η_yz η_yz (0, 1, 0) 1).1 =
      (-η_x * (2 * (1 / (1 + η_yz)) - 1)) / (1 + η_x * μ_g) := by
    simp only [splittingIter_succ, splittingIter_zero, splittingStep_apdtrII, apdtrIIStep_fst]
    have hy1' : (apdtrIIStep gradf g h K η_x η_yz η_yz (0, 1, 0)).2.1 = 1 / (1 + η_yz) := hy1
    have hz1' : (apdtrIIStep gradf g h K η_x η_yz η_yz (0, 1, 0)).2.2 = 0 := hz1
    rw [hy1', hz1', hgrad0, smul_zero, sub_self, smul_zero, sub_zero, zero_sub]
    have hadj : ContinuousLinearMap.adjoint K ((2 : ℝ) • (1 / (1 + η_yz)) - 1) =
        (2 : ℝ) * (1 / (1 + η_yz)) - 1 := by
      simp [K, ContinuousLinearMap.adjoint_id, smul_eq_mul]
    rw [hadj, proxReal_scalar_quad hμ_g_pos.le hη_x_pos, smul_eq_mul]
    ring
  have hx1_nonneg : 0 ≤ (splittingIter .apdtrII gradf g h K η_x η_yz η_yz (0, 1, 0) 1).1 := by
    rw [hx1_eq]
    have hy_le : 2 * (1 / (1 + η_yz)) ≤ 1 := by
      have hge2 : 2 ≤ 1 + η_yz := by dsimp only [η_yz]; linarith
      rw [mul_one_div, div_le_one (by positivity)]; exact hge2
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη_x_pos.le)
      (sub_nonpos.mpr hy_le)) (by positivity)
  have hy1_nonneg : 0 ≤ (splittingIter .apdtrII gradf g h K η_x η_yz η_yz (0, 1, 0) 1).2.1 := by
    rw [hy1]; positivity
  set s1 := splittingIter .apdtrII gradf g h K η_x η_yz η_yz (0, 1, 0) 1
  have hψ1_lower : (1 / (2 * η_yz)) * s1.2.1 ^ 2 ≤
      lyapunovPsi .apdtrII f gradf K η_x η_yz η_yz 0 0 0 s1.1 s1.2.1 s1.2.2 := by
    rw [lyapunovPsi_def, hz1, hDf0, hgrad0]
    simp only [sub_zero, SplittingMethod.ySign_apdtrII, SplittingMethod.zSign_apdtrII, one_mul,
      sub_self, inner_zero_left, add_zero, mul_zero, Real.norm_eq_abs, sq_abs]
    have hin_y : 0 ≤ ⟪s1.2.1, K s1.1⟫_ℝ := by
      simp only [K, ContinuousLinearMap.coe_id', id_eq, RCLike.inner_apply, starRingEnd_apply,
        star_trivial]
      exact mul_nonneg hx1_nonneg hy1_nonneg
    have hsq1 : 0 ≤ 1 / (2 * η_x) * s1.1 ^ 2 := by positivity
    linarith
  have h1_plus : 1 + η_yz ≤ rt := by dsimp only [η_yz]; linarith
  have hψ1_ge : 1 / (rt * μ_g) ≤
      lyapunovPsi .apdtrII f gradf K η_x η_yz η_yz 0 0 0 s1.1 s1.2.1 s1.2.2 := by
    have hs1_sq : 1 / μ_g ≤ s1.2.1 ^ 2 := by
      change 1 / rt ^ 2 ≤ s1.2.1 ^ 2
      rw [hy1, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      exact pow_le_pow_left₀ (by positivity) h1_plus 2
    have hcoeff : 1 / (2 * η_yz) = 1 / rt := by dsimp only [η_yz]; ring
    have hmul := mul_le_mul_of_nonneg_left hs1_sq (by positivity : 0 ≤ 1 / rt)
    calc 1 / (rt * μ_g) = (1 / rt) * (1 / μ_g) := by ring
      _ ≤ (1 / rt) * s1.2.1 ^ 2 := hmul
      _ = (1 / (2 * η_yz)) * s1.2.1 ^ 2 := by rw [hcoeff]
      _ ≤ lyapunovPsi .apdtrII f gradf K η_x η_yz η_yz 0 0 0 s1.1 s1.2.1 s1.2.2 := hψ1_lower
  have hexp_gt : μ_g < Real.exp u := by
    have htay := Real.sum_le_exp_of_nonneg hu_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at htay
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac3] at htay
    have hcube : μ_g < u ^ 3 / 6 := by
      have hid : μ_g = 4 * C ^ 2 * u ^ 2 := by dsimp only [μ_g, rt]; ring
      rw [hid]
      nlinarith [sq_nonneg u]
    have hpos_terms : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
    linarith
  have heps_lt : ε < 1 / μ_g := by
    dsimp only [ε]
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos u) hμ_g_pos]
    exact hexp_gt
  have heps_mul : ε * (1 / rt) < 1 / (rt * μ_g) := by
    have hmul := mul_lt_mul_of_pos_right heps_lt (by positivity : 0 < 1 / rt)
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hmul
  rw [hψ0] at hres
  linarith

private noncomputable def smoothWitnessF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2

private noncomputable def smoothWitnessGradF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

private noncomputable def smoothWitnessGReal (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 / 2 - (3 * x 0 + 6 * x 1)

private noncomputable def smoothWitnessHReal (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (y 0) ^ 2 / 2 + (y 1) ^ 2 - (2 * y 0 + y 1)

private noncomputable def smoothWitnessGradH (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 0 - 2, 2 * y 1 - 1]

private noncomputable def smoothWitnessK :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }

private lemma smoothWitness_diag_strongConvex {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 1 / 2 ≤ a₀)
    (ha₁ : 1 / 2 ≤ a₁) :
    StrongConvexOn univ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦
      a₀ * (x 0) ^ 2 + a₁ * (x 1) ^ 2 - (b₀ * x 0 + b₁ * x 1)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hb' : b = 1 - a := by linarith
  have h0 : (a * x 0 + b * y 0) ^ 2 = a * x 0 ^ 2 + b * y 0 ^ 2 - a * b * (x 0 - y 0) ^ 2 := by
    rw [hb']; ring
  have h1 : (a * x 1 + b * y 1) ^ 2 = a * x 1 ^ 2 + b * y 1 ^ 2 - a * b * (x 1 - y 1) ^ 2 := by
    rw [hb']; ring
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  have hlin : b₀ * (a * x 0 + b * y 0) + b₁ * (a * x 1 + b * y 1) =
      a * (b₀ * x 0 + b₁ * x 1) + b * (b₀ * y 0 + b₁ * y 1) := by ring
  nlinarith [mul_le_mul_of_nonneg_left ha₀ (mul_nonneg hab_nn (sq_nonneg (x 0 - y 0))),
    mul_le_mul_of_nonneg_left ha₁ (mul_nonneg hab_nn (sq_nonneg (x 1 - y 1)))]

private lemma smoothWitness_hasFDeriv_diag {a₀ a₁ b₀ b₁ : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        a₀ * (z 0) ^ 2 + a₁ * (z 1) ^ 2 - (b₀ * z 0 + b₁ * z 1))
      (innerSL ℝ (WithLp.toLp 2 ![2 * a₀ * x 0 - b₀, 2 * a₁ * x 1 - b₁])) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a₀ * (z 0) ^ 2)
      ((2 * a₀ * x 0) • p0) x := by
    refine (((p0.hasFDerivAt (x := x)).pow 2).const_mul a₀).congr_fderiv ?_
    ext v; simp [p0, smul_eq_mul]; ring
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a₁ * (z 1) ^ 2)
      ((2 * a₁ * x 1) • p1) x := by
    refine (((p1.hasFDerivAt (x := x)).pow 2).const_mul a₁).congr_fderiv ?_
    ext v; simp [p1, smul_eq_mul]; ring
  have hdlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ b₀ * z 0 + b₁ * z 1)
      (b₀ • p0 + b₁ • p1) x := (p0.hasFDerivAt.const_mul b₀).add (p1.hasFDerivAt.const_mul b₁)
  refine ((hd0.add hd1).sub hdlin).congr_fderiv ?_
  ext v
  simp [p0, p1, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  ring

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: there exist anisotropic objectives
`f, g, h` (`h` convex and `(1 / μ_hConj)`-smooth), a non-identity linear operator `K ≠ 0`,
constants `L_f = 4`, `μ_g = 1`, `μ_hConj = 1 / 2`, a nonzero primal-dual solution `(x★, y★, z★)`,
and an initial state `s₀` satisfying all hypotheses of `acv_apdtr_convergence_of_smooth_h` and
`acv_apdtr_complexity_smooth` simultaneously with strictly positive initial Lyapunov energy
`Ψ_0 > 0` for every `m : SplittingMethod`. -/
theorem smooth_regime_finTwo_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (gReal hReal : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradh : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (L_f μ_g μ_hConj : ℝ) (xStar yStar zStar : EuclideanSpace ℝ (Fin 2))
      (s₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      0 < L_f ∧ 0 < μ_g ∧ 0 < μ_hConj ∧ K ≠ 0 ∧
      K ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f gradf ∧
      TauCeti.IsProper (fun x ↦ (gReal x : EReal)) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | (gReal p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun x ↦ (gReal x : EReal)) ∧
      TauCeti.IsStrongConvexEReal μ_g (fun x ↦ (gReal x : EReal)) ∧
      ConvexOn ℝ univ hReal ∧ TauCeti.HasLipschitzGrad (1 / μ_hConj) hReal gradh ∧
      IsPrimalDualSolution gradf (fun x ↦ (gReal x : EReal)) (fun y ↦ (hReal y : EReal))
        K xStar yStar zStar ∧
      ∀ m : SplittingMethod,
        let η_x := min (1 / Real.sqrt (L_f * μ_g)) (Real.sqrt (μ_hConj / (‖K‖ ^ 2 * μ_g)))
        let η_y := (1 / 2 : ℝ) * Real.sqrt (μ_g / (‖K‖ ^ 2 * μ_hConj))
        let η_z := (1 / 2 : ℝ) * Real.sqrt (μ_g / L_f)
        0 < lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar s₀.1 s₀.2.1 s₀.2.2 := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hf_sc : StrongConvexOn univ 1 smoothWitnessF := by
    have heq : smoothWitnessF = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 - (0 * x 0 + 0 * x 1) := by
      ext x; simp [smoothWitnessF]; ring
    rw [heq]; exact smoothWitness_diag_strongConvex (by norm_num) (by norm_num)
  have hf_smooth : TauCeti.HasLipschitzGrad 4 smoothWitnessF smoothWitnessGradF := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasFDerivAt smoothWitnessF
          (innerSL ℝ (WithLp.toLp 2 ![2 * (1 / 2) * x 0 - 0, 2 * 2 * x 1 - 0])) x :=
        (smoothWitness_hasFDeriv_diag (a₀ := 1 / 2) (a₁ := 2) (b₀ := 0)
          (b₁ := 0) x).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by dsimp [smoothWitnessF]; ring)
      refine hd.congr_fderiv ?_
      ext v
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, smoothWitnessGradF, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow]
      simp only [smoothWitnessGradF, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hg_sc : StrongConvexOn univ 1 smoothWitnessGReal := by
    have heq : smoothWitnessGReal = fun x : EuclideanSpace ℝ (Fin 2) ↦
        1 * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 - (3 * x 0 + 6 * x 1) := by
      ext x; simp [smoothWitnessGReal]; ring
    rw [heq]; exact smoothWitness_diag_strongConvex (by norm_num) (by norm_num)
  have hg_conv : ConvexOn ℝ univ smoothWitnessGReal :=
    strongConvexOn_zero.mp (hg_sc.mono zero_le_one)
  have hg_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
      (smoothWitnessGReal p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hg_conv.convex_epigraph
  have hg_cont : Continuous smoothWitnessGReal := by
    have hp0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have hp1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    unfold smoothWitnessGReal; fun_prop
  have hh_sc : StrongConvexOn univ 1 smoothWitnessHReal := by
    have heq : smoothWitnessHReal = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (y 0) ^ 2 + 1 * (y 1) ^ 2 - (2 * y 0 + 1 * y 1) := by
      ext y; simp [smoothWitnessHReal]; ring
    rw [heq]; exact smoothWitness_diag_strongConvex (by norm_num) (by norm_num)
  have hh_conv : ConvexOn ℝ univ smoothWitnessHReal :=
    strongConvexOn_zero.mp (hh_sc.mono zero_le_one)
  have hh_diff : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt smoothWitnessHReal (innerSL ℝ (smoothWitnessGradH y)) y := by
    intro y
    have hd : HasFDerivAt smoothWitnessHReal
        (innerSL ℝ (WithLp.toLp 2 ![2 * (1 / 2) * y 0 - 2, 2 * 1 * y 1 - 1])) y :=
      (smoothWitness_hasFDeriv_diag (a₀ := 1 / 2) (a₁ := 1) (b₀ := 2)
        (b₁ := 1) y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by dsimp [smoothWitnessHReal]; ring)
    refine hd.congr_fderiv ?_
    ext v
    simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial, smoothWitnessGradH, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hh_smooth :
      TauCeti.HasLipschitzGrad (1 / (1 / 2 : ℝ)) smoothWitnessHReal smoothWitnessGradH := by
    refine ⟨by norm_num, hh_diff, fun y₁ y₂ ↦ ?_⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow]
    simp only [smoothWitnessGradH, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (y₁ 0 - y₂ 0), sq_nonneg (y₁ 1 - y₂ 1)]
  have hK_ne : smoothWitnessK ≠ 0 := ContinuousLinearMap.ext_iff.not.mpr (by
    push Not; refine ⟨xStar, fun h ↦ ?_⟩
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp [smoothWitnessK, xStar] at h0)
  have hK_ne_id : smoothWitnessK ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearMap.ext_iff.not.mpr (by
      push Not; refine ⟨xStar, fun h ↦ ?_⟩
      have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
      simp [smoothWitnessK, xStar] at h0)
  have hsol : IsPrimalDualSolution smoothWitnessGradF (fun x ↦ (smoothWitnessGReal x : EReal))
      (fun y ↦ (smoothWitnessHReal y : EReal)) smoothWitnessK xStar yStar xStar := by
    refine ⟨?_, ?_, rfl⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro x'
      have hadj : ContinuousLinearMap.adjoint smoothWitnessK yStar = WithLp.toLp 2 ![0, 1] := by
        apply ext_inner_right ℝ
        intro z
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [smoothWitnessK, yStar, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two]
      rw [innerₗ_apply_apply, hadj]
      simp only [smoothWitnessGReal, smoothWitnessGradF, xStar,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.add_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x' 0 - 1), sq_nonneg (x' 1 - 1)]
    · rw [TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hh_conv
        (hh_diff (smoothWitnessK xStar))]
      ext i; fin_cases i <;> simp [smoothWitnessGradH, smoothWitnessK, xStar, yStar] <;> norm_num
  refine ⟨smoothWitnessF, smoothWitnessGradF, smoothWitnessGReal, smoothWitnessHReal,
    smoothWitnessGradH, smoothWitnessK, 4, 1, 1 / 2, xStar, yStar, xStar, (xStar, 0, xStar),
    by norm_num, by norm_num, by norm_num, hK_ne, hK_ne_id,
    strongConvexOn_zero.mp (hf_sc.mono zero_le_one), hf_smooth,
    TauCeti.isProper_coe smoothWitnessGReal, hg_epi,
    (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous,
    TauCeti.isStrongConvexEReal_coe hg_sc, hh_conv, hh_smooth, hsol, ?_⟩
  intro m η_x η_y η_z
  have hKn : 0 < ‖smoothWitnessK‖ := norm_pos_iff.mpr hK_ne
  have hη_y : 0 < η_y := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hy_norm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - yStar‖ ^ 2 = 1 := by
    simp [yStar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hDf0 : bregmanDivergence smoothWitnessF xStar xStar = 0 := by
    rw [bregmanDivergence_eq_inner (hf_smooth.hasFDerivAt xStar) xStar, sub_self, sub_self,
      inner_zero_right, sub_zero]
  dsimp only
  simp only [lyapunovPsi_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add, hDf0, add_zero, map_zero, inner_zero_right, hy_norm, mul_one]
  positivity

end SmoothErratumAndWitness

end Papers.arxiv_2605_26985
