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

public import Papers.arxiv_2605_26985.NonsmoothRegime

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Nonsmooth-Regime Iteration Complexity and Witness of ACV-I/II and APDTR-I/II

Formalizes the iteration complexity of Corollary 3 of `arXiv:2605.26985v1` in a
subspace-parameterized form shared with Corollary 4 (constant `C = 321`), its global
specialization and existence form, and a non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with
non-differentiable `h`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_26985.acv_apdtr_complexity_nonsmooth_on`: subspace-restricted iteration
  complexity (`C = 321`).
- `Papers.arxiv_2605_26985.acv_apdtr_complexity_nonsmooth`,
  `Papers.arxiv_2605_26985.acv_apdtr_complexity_nonsmooth_exists`: Corollary 3 iteration
  complexity.
- `Papers.arxiv_2605_26985.nonsmooth_regime_finTwo_witness`: non-vacuity witness with
  nonsmooth `h(y) = |y₀ - 2| + |y₁ - 1|` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 5.2 (`lines 991–1005`) & Appendix D.4 (`lines 2039–2055`):
  - Corollary 3:
    `acv_apdtr_complexity_nonsmooth`, `acv_apdtr_complexity_nonsmooth_exists`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Corollary 3: Nonsmooth-regime iteration complexity -/

section NonsmoothComplexity

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma one_sub_inv_one_add_le_log {u : ℝ} (hu : 0 < u) :
    1 / (1 + 1 / u) ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by positivity
  have hl := Real.log_le_log (inv_pos.mpr hpos)
    (by simpa using Real.add_one_le_exp ((1 + u)⁻¹ - 1))
  rw [Real.log_inv, Real.log_exp] at hl
  have hid : 1 - (1 + u)⁻¹ = 1 / (1 + 1 / u) := by field_simp [hu.ne', hpos.ne']; ring
  linarith

/-- Subspace-restricted iteration complexity (`Corollary 3` and `Corollary 4`, part 2) with
explicit universal constant `C = 321`. -/
theorem acv_apdtr_complexity_nonsmooth_on (m : SplittingMethod)
    {L_f L_g μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {h : H₂ → EReal} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : μ_g ≤ L_g) (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) (S : Submodule ℝ H₂) {lamS : ℝ}
    (hlam_pos : 0 < lamS) (hlam_le_norm : lamS ≤ ‖K‖ ^ 2)
    (hlam_bound : ∀ u ∈ S, lamS * ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁)
    (hy_mem : ∀ k : ℕ,
      (splittingIter m gradf (fun x ↦ (g x : EReal)) h K
        (min (1 / Real.sqrt (L_f * μ_g))
          (Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g))))
        (1 / (8 * ‖K‖ ^ 2 * min (1 / Real.sqrt (L_f * μ_g))
          (Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))))
        (1 / (8 * L_f * min (1 / Real.sqrt (L_f * μ_g))
          (Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g))))) s₀
        (k + 1)).2.1 - yStar ∈ S)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : 321 * (Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt lamS) + ‖K‖ ^ 2 / lamS) *
      Real.log (1 / ε) ≤ (k : ℝ)) :
    let η_x := min (1 / Real.sqrt (L_f * μ_g))
      (Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
    let η_y := 1 / (8 * ‖K‖ ^ 2 * η_x)
    let η_z := 1 / (8 * L_f * η_x)
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
      ε * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1 (s 0).2.2 := by
  intro η_x η_y η_z s
  have hL_g_pos : 0 < L_g := lt_of_lt_of_le hμ_g hL_g
  have hKn : 0 < ‖K‖ := by
    have hnorm_sq : 0 < ‖K‖ ^ 2 := lt_of_lt_of_le hlam_pos hlam_le_norm
    nlinarith [norm_nonneg K]
  have hη_x : 0 < η_x := lt_min (by positivity) (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (by positivity))
  have hη_y : 0 < η_y := by positivity
  have hη_z : 0 < η_z := by positivity
  have hstep_y : 8 * ‖K‖ ^ 2 * η_x * η_y ≤ 1 := by
    dsimp only [η_y]
    rw [mul_one_div, div_self (by positivity)]
  have hstep_z : 8 * L_f * η_x * η_z ≤ 1 := by
    dsimp only [η_z]
    rw [mul_one_div, div_self (by positivity)]
  have hstep_sum : ‖K‖ ^ 2 * η_x * η_y + L_f * η_x * η_z ≤ 1 := by linarith
  have hconv := (acv_apdtr_convergence_nonsmooth_on m hL_f hf_conv hf_smooth hL_g_pos hμ_g.le
    hg_sc hg_smooth hh_prop hh_conv hh_lsc K hη_x hη_y hη_z hstep_y hstep_z S hlam_pos
    hlam_bound hsol s₀ hy_mem).2 k
  set θ₁ := 2 / (2 + μ_g * η_x)
  set θ₂ := 40 / (40 + lamS * η_x * η_y)
  set θ₃ := 20 / (20 + (lamS / (L_g + L_f)) * η_y)
  set θ₄ := 2 / (2 + η_z)
  set θ := max θ₁ (max θ₂ (max θ₃ θ₄))
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set A := Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt lamS)
  set B := ‖K‖ ^ 2 / lamS
  have hA_ge1 : 1 ≤ A := by
    have h1 : 1 ≤ Real.sqrt ((L_f + L_g) / μ_g) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((one_le_div hμ_g).mpr (by linarith))
    have h2 : 1 ≤ ‖K‖ / Real.sqrt lamS := by
      rw [one_le_div (Real.sqrt_pos.mpr hlam_pos), ← Real.sqrt_sq hKn.le]
      exact Real.sqrt_le_sqrt hlam_le_norm
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hB_ge1 : 1 ≤ B := (one_le_div hlam_pos).mpr hlam_le_norm
  have hRf_le_A : Real.sqrt (L_f / μ_g) ≤ A := by
    have h1 : Real.sqrt (L_f / μ_g) ≤ Real.sqrt ((L_f + L_g) / μ_g) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hμ_g.le)
    have h2 : 1 ≤ ‖K‖ / Real.sqrt lamS := by
      rw [one_le_div (Real.sqrt_pos.mpr hlam_pos), ← Real.sqrt_sq hKn.le]
      exact Real.sqrt_le_sqrt hlam_le_norm
    calc Real.sqrt (L_f / μ_g) ≤ Real.sqrt ((L_f + L_g) / μ_g) * 1 := by linarith
      _ ≤ Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt lamS) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have hlog₁ : 1 / (321 * (A + B)) ≤ -Real.log θ₁ := by
    have hu_pos : 0 < μ_g * η_x / 2 := by positivity
    have hlog := one_sub_inv_one_add_le_log hu_pos
    have heq_log : -Real.log θ₁ = Real.log (1 + μ_g * η_x / 2) := by
      dsimp only [θ₁]
      rw [show (2 : ℝ) / (2 + μ_g * η_x) = (1 + μ_g * η_x / 2)⁻¹ by
          field_simp [show (2 + μ_g * η_x : ℝ) ≠ 0 by positivity], Real.log_inv, neg_neg]
    have hinv_le : 1 / (μ_g * η_x / 2) ≤ 2 * A := by
      have h1 : 1 / (μ_g * (1 / Real.sqrt (L_f * μ_g))) = Real.sqrt (L_f / μ_g) := by
        rw [Real.sqrt_mul hL_f.le μ_g, Real.sqrt_div hL_f.le μ_g]
        have hsL : Real.sqrt L_f ≠ 0 := (Real.sqrt_pos.mpr hL_f).ne'
        have hsμ : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
        calc 1 / (μ_g * (1 / (Real.sqrt L_f * Real.sqrt μ_g)))
            = (Real.sqrt L_f * Real.sqrt μ_g) / (Real.sqrt μ_g * Real.sqrt μ_g) := by
              rw [Real.mul_self_sqrt hμ_g.le]; field_simp [hsL, hsμ]
          _ = Real.sqrt L_f / Real.sqrt μ_g := by field_simp [hsL, hsμ]
      have h2 : 1 / (μ_g * (Real.sqrt (lamS / ‖K‖ ^ 2) *
          (1 / Real.sqrt ((L_g + L_f) * μ_g)))) = A := by
        dsimp only [A]
        rw [Real.sqrt_div hlam_pos.le, Real.sqrt_sq hKn.le, Real.sqrt_mul (by positivity) μ_g,
          Real.sqrt_div (by positivity) μ_g]
        have hslam : Real.sqrt lamS ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
        have hsLg : Real.sqrt (L_g + L_f) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsμ : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
        calc 1 / (μ_g * (Real.sqrt lamS / ‖K‖ * (1 / (Real.sqrt (L_g + L_f) * Real.sqrt μ_g))))
            = Real.sqrt (L_g + L_f) * ‖K‖ * Real.sqrt μ_g / (μ_g * Real.sqrt lamS) := by
              field_simp [hKn.ne', hslam, hsLg, hsμ]
          _ = Real.sqrt (L_g + L_f) * ‖K‖ * Real.sqrt μ_g /
                ((Real.sqrt μ_g * Real.sqrt μ_g) * Real.sqrt lamS) := by
              rw [Real.mul_self_sqrt hμ_g.le]
          _ = Real.sqrt (L_f + L_g) / Real.sqrt μ_g * (‖K‖ / Real.sqrt lamS) := by
              rw [add_comm L_g L_f]; field_simp [hKn.ne', hslam, hsLg, hsμ]
      have hmin : 1 / (μ_g * η_x) ≤ A := by
        dsimp only [η_x]
        rcases le_total (1 / Real.sqrt (L_f * μ_g))
            (Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g))) with hm | hm
        · rw [min_eq_left hm, h1]; exact hRf_le_A
        · rw [min_eq_right hm, h2]
      calc 1 / (μ_g * η_x / 2) = 2 * (1 / (μ_g * η_x)) := by ring
        _ ≤ 2 * A := by linarith
    have hden_le : 1 + 1 / (μ_g * η_x / 2) ≤ 321 * (A + B) := by linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le).trans
      (by rwa [heq_log])
  have hlog₂ : 1 / (321 * (A + B)) ≤ -Real.log θ₂ := by
    have hu_pos : 0 < lamS * η_x * η_y / 40 := by positivity
    have hlog := one_sub_inv_one_add_le_log hu_pos
    have heq_log : -Real.log θ₂ = Real.log (1 + lamS * η_x * η_y / 40) := by
      dsimp only [θ₂]
      rw [show (40 : ℝ) / (40 + lamS * η_x * η_y) = (1 + lamS * η_x * η_y / 40)⁻¹ by
          field_simp [show (40 + lamS * η_x * η_y : ℝ) ≠ 0 by positivity], Real.log_inv, neg_neg]
    have hinv_eq : 1 / (lamS * η_x * η_y / 40) = 320 * B := by
      dsimp only [η_y, B]
      field_simp [hη_x.ne', hKn.ne', hlam_pos.ne']
      ring
    have hden_le : 1 + 1 / (lamS * η_x * η_y / 40) ≤ 321 * (A + B) := by
      rw [hinv_eq]; linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le).trans
      (by rwa [heq_log])
  have hlog₃ : 1 / (321 * (A + B)) ≤ -Real.log θ₃ := by
    have hu_pos : 0 < (lamS / (L_g + L_f)) * η_y / 20 := by positivity
    have hlog := one_sub_inv_one_add_le_log hu_pos
    have heq_log : -Real.log θ₃ = Real.log (1 + (lamS / (L_g + L_f)) * η_y / 20) := by
      dsimp only [θ₃]
      rw [show (20 : ℝ) / (20 + (lamS / (L_g + L_f)) * η_y) =
          (1 + (lamS / (L_g + L_f)) * η_y / 20)⁻¹ by
          field_simp [show (L_g + L_f : ℝ) ≠ 0 by positivity,
            show (20 * (L_g + L_f) + lamS * η_y : ℝ) ≠ 0 by positivity], Real.log_inv, neg_neg]
    have hinv_le : 1 / ((lamS / (L_g + L_f)) * η_y / 20) ≤ 160 * A := by
      have hη_le : η_x ≤ Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)) :=
        min_le_right _ _
      have heq_rhs : 1 / ((lamS / (L_g + L_f)) * η_y / 20) =
          160 * ‖K‖ ^ 2 * (L_g + L_f) * η_x / lamS := by
        dsimp only [η_y]
        field_simp [hη_x.ne', hKn.ne', hlam_pos.ne', show (L_g + L_f : ℝ) ≠ 0 by positivity]
        ring
      have hprod : 160 * ‖K‖ ^ 2 * (L_g + L_f) *
          (Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g))) / lamS = 160 * A := by
        dsimp only [A]
        rw [Real.sqrt_div hlam_pos.le, Real.sqrt_sq hKn.le, Real.sqrt_mul (by positivity) μ_g,
          Real.sqrt_div (by positivity) μ_g]
        have hslam : Real.sqrt lamS ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
        have hsLg : Real.sqrt (L_g + L_f) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsμ : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
        calc 160 * ‖K‖ ^ 2 * (L_g + L_f) *
              (Real.sqrt lamS / ‖K‖ * (1 / (Real.sqrt (L_g + L_f) * Real.sqrt μ_g))) / lamS
            = 160 * ‖K‖ ^ 2 * (Real.sqrt (L_g + L_f) * Real.sqrt (L_g + L_f)) *
                (Real.sqrt lamS / ‖K‖ * (1 / (Real.sqrt (L_g + L_f) * Real.sqrt μ_g))) /
                (Real.sqrt lamS * Real.sqrt lamS) := by
              rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt hlam_pos.le]
          _ = 160 * (Real.sqrt (L_f + L_g) / Real.sqrt μ_g * (‖K‖ / Real.sqrt lamS)) := by
              rw [add_comm L_g L_f]; field_simp [hKn.ne', hslam, hsLg, hsμ]
      calc 1 / ((lamS / (L_g + L_f)) * η_y / 20)
          = 160 * ‖K‖ ^ 2 * (L_g + L_f) * η_x / lamS := heq_rhs
        _ ≤ 160 * ‖K‖ ^ 2 * (L_g + L_f) *
              (Real.sqrt (lamS / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g))) / lamS := by
            gcongr
        _ = 160 * A := hprod
    have hden_le : 1 + 1 / ((lamS / (L_g + L_f)) * η_y / 20) ≤ 321 * (A + B) := by linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le).trans
      (by rwa [heq_log])
  have hlog₄ : 1 / (321 * (A + B)) ≤ -Real.log θ₄ := by
    have hu_pos : 0 < η_z / 2 := by positivity
    have hlog := one_sub_inv_one_add_le_log hu_pos
    have heq_log : -Real.log θ₄ = Real.log (1 + η_z / 2) := by
      dsimp only [θ₄]
      rw [show (2 : ℝ) / (2 + η_z) = (1 + η_z / 2)⁻¹ by
          field_simp [show (2 + η_z : ℝ) ≠ 0 by positivity], Real.log_inv, neg_neg]
    have hinv_le : 1 / (η_z / 2) ≤ 16 * A := by
      have heq_rhs : 1 / (η_z / 2) = 16 * L_f * η_x := by
        dsimp only [η_z]; field_simp [hη_x.ne', hL_f.ne']; ring
      have hη_le : η_x ≤ 1 / Real.sqrt (L_f * μ_g) := min_le_left _ _
      have hprod : 16 * L_f * (1 / Real.sqrt (L_f * μ_g)) = 16 * Real.sqrt (L_f / μ_g) := by
        rw [Real.sqrt_mul hL_f.le μ_g, Real.sqrt_div hL_f.le μ_g]
        have hsL : Real.sqrt L_f ≠ 0 := (Real.sqrt_pos.mpr hL_f).ne'
        have hsμ : Real.sqrt μ_g ≠ 0 := (Real.sqrt_pos.mpr hμ_g).ne'
        calc 16 * L_f * (1 / (Real.sqrt L_f * Real.sqrt μ_g))
            = 16 * (Real.sqrt L_f * Real.sqrt L_f) *
                (1 / (Real.sqrt L_f * Real.sqrt μ_g)) := by
              rw [Real.mul_self_sqrt hL_f.le]
          _ = 16 * (Real.sqrt L_f / Real.sqrt μ_g) := by field_simp [hsL, hsμ]
      calc 1 / (η_z / 2) = 16 * L_f * η_x := heq_rhs
        _ ≤ 16 * L_f * (1 / Real.sqrt (L_f * μ_g)) := by gcongr
        _ = 16 * Real.sqrt (L_f / μ_g) := hprod
        _ ≤ 16 * A := by linarith
    have hden_le : 1 + 1 / (η_z / 2) ≤ 321 * (A + B) := by linarith
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le).trans
      (by rwa [heq_log])
  have hlog_theta : 1 / (321 * (A + B)) ≤ -Real.log θ := by
    dsimp only [θ]
    rcases max_choice θ₁ (max θ₂ (max θ₃ θ₄)) with h1 | h234
    · rwa [h1]
    · rcases max_choice θ₂ (max θ₃ θ₄) with h2 | h34
      · rwa [h234.trans h2]
      · rcases max_choice θ₃ θ₄ with h3 | h4
        · rwa [h234.trans (h34.trans h3)]
        · rwa [h234.trans (h34.trans h4)]
  have hk_div : Real.log (1 / ε) ≤ (k : ℝ) * (1 / (321 * (A + B))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have hk_log : (k : ℝ) * Real.log θ ≤ Real.log ε := by
    have hmul := mul_le_mul_of_nonneg_left hlog_theta (Nat.cast_nonneg k)
    have hlog_eps : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    linarith
  have hpow_le : θ ^ k ≤ ε := by
    have hexp := Real.exp_le_exp.mpr hk_log
    rwa [← Real.log_pow, Real.exp_log (pow_pos hθ_pos k), Real.exp_log hε] at hexp
  have hΨ0 := (lyapunovPsi_bounds m hL_f hf_conv hf_smooth K hη_x hη_y hη_z hstep_sum
    xStar yStar zStar (s 0).1 (s 0).2.1 (s 0).2.2).1
  exact hconv.trans (mul_le_mul_of_nonneg_right hpow_le hΨ0)

/-- **Iteration complexity of `ACV-I/II` and `APDTR-I/II` in the nonsmooth regime
(`Corollary 3`, part 2)**: assuming
`λ_min(K K*) > 0` and `L_g ≥ μ_g > 0`, every `k : ℕ` satisfying
`321 * (√((L_f + L_g) / μ_g) * (‖K‖ / √(λ_min(K K*))) + ‖K‖² / λ_min(K K*)) * log (1 / ε) ≤ k`
yields `Ψ_k ≤ ε * Ψ_0`. -/
theorem acv_apdtr_complexity_nonsmooth (m : SplittingMethod)
    {L_f L_g μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {h : H₂ → EReal} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : μ_g ≤ L_g) (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) (hlam : 0 < lambdaMinAdj K)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : 321 * (Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt (lambdaMinAdj K)) +
      ‖K‖ ^ 2 / lambdaMinAdj K) * Real.log (1 / ε) ≤ (k : ℝ)) :
    let η_x := min (1 / Real.sqrt (L_f * μ_g))
      (Real.sqrt (lambdaMinAdj K / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
    let η_y := 1 / (8 * ‖K‖ ^ 2 * η_x)
    let η_z := 1 / (8 * L_f * η_x)
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
      ε * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1 (s 0).2.2 :=
  have : Nontrivial H₂ := nontrivial_of_lambdaMinAdj_pos hlam
  acv_apdtr_complexity_nonsmooth_on m hL_f hf_conv hf_smooth hL_g hμ_g hg_sc hg_smooth hh_prop
    hh_conv hh_lsc K ⊤ hlam (lambdaMinAdj_le_opNorm_sq K)
    (fun u _ ↦ lambdaMinAdj_mul_norm_sq_le K u) hsol s₀ (fun _ ↦ Submodule.mem_top) hε k hk

/-- Existence form of `Corollary 3`: for `0 < ε ≤ 1`, there exists `N : ℕ` within the
`Corollary 3` iteration bound such that `Ψ_k ≤ ε * Ψ_0` for all `k ≥ N`. -/
theorem acv_apdtr_complexity_nonsmooth_exists (m : SplittingMethod)
    {L_f L_g μ_g : ℝ} {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → ℝ} {gradg : H₁ → H₁}
    {h : H₂ → EReal} (hL_f : 0 < L_f) (hf_conv : ConvexOn ℝ univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L_f f gradf)
    (hL_g : μ_g ≤ L_g) (hμ_g : 0 < μ_g) (hg_sc : StrongConvexOn univ μ_g g)
    (hg_smooth : TauCeti.HasLipschitzGrad L_g g gradg)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (K : H₁ →L[ℝ] H₂) (hlam : 0 < lambdaMinAdj K)
    {xStar : H₁} {yStar : H₂} {zStar : H₁}
    (hsol : IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) h K xStar yStar zStar)
    (s₀ : H₁ × H₂ × H₁) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let η_x := min (1 / Real.sqrt (L_f * μ_g))
      (Real.sqrt (lambdaMinAdj K / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
    let η_y := 1 / (8 * ‖K‖ ^ 2 * η_x)
    let η_z := 1 / (8 * L_f * η_x)
    let s := splittingIter m gradf (fun x ↦ (g x : EReal)) h K η_x η_y η_z s₀
    ∃ N : ℕ,
      (N : ℝ) ≤ 321 * (Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt (lambdaMinAdj K)) +
        ‖K‖ ^ 2 / lambdaMinAdj K) * Real.log (1 / ε) + 1 ∧
      ∀ k : ℕ, N ≤ k →
        lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s k).1 (s k).2.1 (s k).2.2 ≤
          ε * lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar (s 0).1 (s 0).2.1
            (s 0).2.2 := by
  intro η_x η_y η_z s
  set B := 321 * (Real.sqrt ((L_f + L_g) / μ_g) * (‖K‖ / Real.sqrt (lambdaMinAdj K)) +
    ‖K‖ ^ 2 / lambdaMinAdj K) * Real.log (1 / ε)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hε_pos).mpr hε_le))
  refine ⟨⌈B⌉₊, (Nat.ceil_lt_add_one hB_nonneg).le, fun k hk ↦ ?_⟩
  exact acv_apdtr_complexity_nonsmooth m hL_f hf_conv hf_smooth hL_g hμ_g hg_sc hg_smooth hh_prop
    hh_conv hh_lsc K hlam hsol s₀ hε_pos k ((Nat.le_ceil B).trans (Nat.cast_le.mpr hk))

end NonsmoothComplexity

/-! ### Non-vacuity witness with nonsmooth `h` on `EuclideanSpace ℝ (Fin 2)` -/

section NonsmoothWitness

private noncomputable def nsWitnessF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2

private noncomputable def nsWitnessGradF (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

private noncomputable def nsWitnessG (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 / 2 - (4 * x 0 + 5 * x 1)

private noncomputable def nsWitnessGradG (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * x 0 - 4, x 1 - 5]

private noncomputable def nsWitnessHReal (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |y 0 - 2| + |y 1 - 1|

private noncomputable def nsWitnessK :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }

private lemma nsWitness_diag_strongConvex {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 1 / 2 ≤ a₀)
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

private lemma nsWitness_hasFDeriv_diag {a₀ a₁ b₀ b₁ : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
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

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with nonsmooth `h`**: there exist
anisotropic objectives `f, g` (`L_f = 4`, `μ_g = 1 ≤ L_g = 2`), a non-differentiable convex
regularizer `h(y) = |y₀ - 2| + |y₁ - 1|`, a non-identity operator `K` with `λ_min(K K*) > 0`, a
nonzero primal-dual solution `(x★, y★, z★)`, and an initial state `s₀` satisfying all hypotheses of
`acv_apdtr_convergence_nonsmooth` and `acv_apdtr_complexity_nonsmooth` simultaneously with `Ψ_0 > 0`
for all four methods. -/
theorem nonsmooth_regime_finTwo_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hReal : EuclideanSpace ℝ (Fin 2) → ℝ)
      (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (L_f L_g μ_g : ℝ) (xStar yStar zStar : EuclideanSpace ℝ (Fin 2))
      (s₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      0 < L_f ∧ μ_g ≤ L_g ∧ 0 < μ_g ∧ 0 < lambdaMinAdj K ∧
      (¬ DifferentiableAt ℝ hReal (K xStar)) ∧
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L_f f gradf ∧
      StrongConvexOn univ μ_g g ∧ TauCeti.HasLipschitzGrad L_g g gradg ∧
      TauCeti.IsProper (fun y ↦ (hReal y : EReal)) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | (hReal p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun y ↦ (hReal y : EReal)) ∧
      IsPrimalDualSolution gradf (fun x ↦ (g x : EReal)) (fun y ↦ (hReal y : EReal))
        K xStar yStar zStar ∧
      ∀ m : SplittingMethod,
        let η_x := min (1 / Real.sqrt (L_f * μ_g))
          (Real.sqrt (lambdaMinAdj K / ‖K‖ ^ 2) * (1 / Real.sqrt ((L_g + L_f) * μ_g)))
        let η_y := 1 / (8 * ‖K‖ ^ 2 * η_x)
        let η_z := 1 / (8 * L_f * η_x)
        0 < lyapunovPsi m f gradf K η_x η_y η_z xStar yStar zStar s₀.1 s₀.2.1 s₀.2.2 := by
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hf_sc : StrongConvexOn univ 1 nsWitnessF := by
    have heq : nsWitnessF = fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 - (0 * x 0 + 0 * x 1) := by
      ext x; simp [nsWitnessF]; ring
    rw [heq]; exact nsWitness_diag_strongConvex (by norm_num) (by norm_num)
  have hf_smooth : TauCeti.HasLipschitzGrad 4 nsWitnessF nsWitnessGradF := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasFDerivAt nsWitnessF
          (innerSL ℝ (WithLp.toLp 2 ![2 * (1 / 2) * x 0 - 0, 2 * 2 * x 1 - 0])) x :=
        (nsWitness_hasFDeriv_diag (a₀ := 1 / 2) (a₁ := 2) (b₀ := 0)
          (b₁ := 0) x).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by dsimp [nsWitnessF]; ring)
      refine hd.congr_fderiv ?_
      ext v
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, nsWitnessGradF, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow]
      simp only [nsWitnessGradF, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hg_sc : StrongConvexOn univ 1 nsWitnessG := by
    have heq : nsWitnessG = fun x : EuclideanSpace ℝ (Fin 2) ↦
        1 * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 - (4 * x 0 + 5 * x 1) := by
      ext x; simp [nsWitnessG]; ring
    rw [heq]; exact nsWitness_diag_strongConvex (by norm_num) (by norm_num)
  have hg_smooth : TauCeti.HasLipschitzGrad 2 nsWitnessG nsWitnessGradG := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasFDerivAt nsWitnessG
          (innerSL ℝ (WithLp.toLp 2 ![2 * 1 * x 0 - 4, 2 * (1 / 2) * x 1 - 5])) x :=
        (nsWitness_hasFDeriv_diag (a₀ := 1) (a₁ := 1 / 2) (b₀ := 4)
          (b₁ := 5) x).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z ↦ by dsimp [nsWitnessG]; ring)
      refine hd.congr_fderiv ?_
      ext v
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, nsWitnessGradG, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow]
      simp only [nsWitnessGradG, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have hh_conv : ConvexOn ℝ univ nsWitnessHReal := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have h0 : |a * y₁ 0 + b * y₂ 0 - 2| ≤ a * |y₁ 0 - 2| + b * |y₂ 0 - 2| := by
      have hid : a * y₁ 0 + b * y₂ 0 - 2 = a * (y₁ 0 - 2) + b * (y₂ 0 - 2) := by
        calc a * y₁ 0 + b * y₂ 0 - 2 = a * y₁ 0 + b * y₂ 0 - (a + b) * 2 := by rw [hab, one_mul]
          _ = _ := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have h1 : |a * y₁ 1 + b * y₂ 1 - 1| ≤ a * |y₁ 1 - 1| + b * |y₂ 1 - 1| := by
      have hid : a * y₁ 1 + b * y₂ 1 - 1 = a * (y₁ 1 - 1) + b * (y₂ 1 - 1) := by
        calc a * y₁ 1 + b * y₂ 1 - 1 = a * y₁ 1 + b * y₂ 1 - (a + b) * 1 := by rw [hab, one_mul]
          _ = _ := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    simp only [nsWitnessHReal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hh_epi : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
      (nsWitnessHReal p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hh_conv.convex_epigraph
  have hh_cont : Continuous nsWitnessHReal := by
    have hp0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have hp1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    unfold nsWitnessHReal; fun_prop
  have hh_nondiff : ¬ DifferentiableAt ℝ nsWitnessHReal (nsWitnessK xStar) := by
    intro hdiff
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ nsWitnessK xStar + t • WithLp.toLp 2 ![1, 0]
    have hγ : DifferentiableAt ℝ γ 0 :=
      (((differentiableAt_id).smul_const (WithLp.toLp 2 ![1, 0])).const_add
        (nsWitnessK xStar))
    have hγ0 : γ 0 = nsWitnessK xStar := by simp [γ]
    have hcomp : DifferentiableAt ℝ (nsWitnessHReal ∘ γ) 0 :=
      DifferentiableAt.comp 0 (g := nsWitnessHReal) (hγ0 ▸ hdiff) hγ
    have heq : (nsWitnessHReal ∘ γ) = abs := by
      ext t
      simp [γ, nsWitnessHReal, nsWitnessK, xStar]
      norm_num
    rw [heq] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  have hadj_val (u : EuclideanSpace ℝ (Fin 2)) :
      ContinuousLinearMap.adjoint nsWitnessK u = WithLp.toLp 2 ![u 0, u 0 + u 1] := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [nsWitnessK, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hlam_pos : 0 < lambdaMinAdj nsWitnessK := by
    let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hu0 : u0 ≠ 0 := fun h0 ↦ by
      have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
      simp [u0] at hi
    have hne :
        {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
          r = ‖ContinuousLinearMap.adjoint nsWitnessK u‖ ^ 2 / ‖u‖ ^ 2}.Nonempty :=
      ⟨_, ⟨u0, hu0, rfl⟩⟩
    have hlow : (1 / 4 : ℝ) ≤ lambdaMinAdj nsWitnessK := by
      refine le_csInf hne ?_
      rintro _ ⟨u, hu_ne, rfl⟩
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      rw [le_div_iff₀ hu_pos, hadj_val]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (2 * u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 1)]
    linarith
  have hsol : IsPrimalDualSolution nsWitnessGradF (fun x ↦ (nsWitnessG x : EReal))
      (fun y ↦ (nsWitnessHReal y : EReal)) nsWitnessK xStar yStar xStar := by
    refine ⟨?_, ?_, rfl⟩
    · rw [TauCeti.mem_subdifferential_coe_iff]
      intro x'
      rw [innerₗ_apply_apply, hadj_val]
      simp only [nsWitnessG, nsWitnessGradF, xStar, yStar,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.add_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x' 0 - 1), sq_nonneg (x' 1 - 1)]
    · rw [← TauCeti.mem_subdifferential_iff_mem_subdifferential_fenchelConjugate
        (TauCeti.isProper_coe nsWitnessHReal) hh_epi
        (continuous_coe_real_ereal.comp hh_cont).lowerSemicontinuous,
        TauCeti.mem_subdifferential_coe_iff]
      intro y'
      rw [innerₗ_apply_apply]
      simp only [nsWitnessHReal, nsWitnessK, xStar, yStar,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha0 : (1 : ℝ) * (y' 0 - (1 + 1)) ≤ |y' 0 - 2| := by
        simpa [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using le_abs_self (y' 0 - 2)
      have ha1 : (-1 : ℝ) * (y' 1 - 1) ≤ |y' 1 - 1| := by
        simpa [neg_one_mul] using neg_le_abs (y' 1 - 1)
      norm_num at ha0 ha1 ⊢
      linarith
  refine ⟨nsWitnessF, nsWitnessGradF, nsWitnessG, nsWitnessGradG, nsWitnessHReal, nsWitnessK,
    4, 2, 1, xStar, yStar, xStar, (xStar, 0, xStar),
    by norm_num, by norm_num, by norm_num, hlam_pos, hh_nondiff,
    strongConvexOn_zero.mp (hf_sc.mono zero_le_one), hf_smooth, hg_sc, hg_smooth,
    TauCeti.isProper_coe nsWitnessHReal, hh_epi,
    (continuous_coe_real_ereal.comp hh_cont).lowerSemicontinuous, hsol, ?_⟩
  intro m η_x η_y η_z
  have hKn : 0 < ‖nsWitnessK‖ := by
    have hk_ne := ne_zero_of_lambdaMinAdj_pos hlam_pos
    exact norm_pos_iff.mpr hk_ne
  have hη_x : 0 < η_x := lt_min (by positivity) (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (by positivity))
  have hη_y : 0 < η_y := by positivity
  have hy_norm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - yStar‖ ^ 2 = 2 := by
    simp [yStar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hDf0 : bregmanDivergence nsWitnessF xStar xStar = 0 := by
    rw [bregmanDivergence_eq_inner (hf_smooth.hasFDerivAt xStar) xStar, sub_self, sub_self,
      inner_zero_right, sub_zero]
  dsimp only
  simp only [lyapunovPsi_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add, hDf0, add_zero, map_zero, inner_zero_right, hy_norm]
  positivity

end NonsmoothWitness

end Papers.arxiv_2605_26985
