module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohini Bariya, "Duality in Optimization: A
   Visual Tutorial", arXiv:2609.23751v1, https://arxiv.org/abs/2609.23751v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23751.FenchelDuality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Envelope Theorem, Primal-Dual Optimal Point Dichotomy, and Shadow Price

Formalization of Subsection 3.1 ("Optimal point"), Subsection 3.2 ("$\lambda^*$ is the
'shadow price'"), and Appendix A ("Derivation of $\frac{d}{d\lambda}g(\lambda) = -x^*(\lambda)$")
of Mohini Bariya, *Duality in Optimization: A Visual Tutorial* (`arXiv:2609.23751`).

## Main declarations

- `Papers.«arxiv-2609.23751».envelope_deriv_smooth`,
  `Papers.«arxiv-2609.23751».envelope_deriv_general_smooth`: smooth chain-rule envelope theorem
  derivation `g'(λ) = -x*(λ)` (and `g'(λ) = -c(x*(λ))` for a general constraint `c(x) ≤ 0`).
- `Papers.«arxiv-2609.23751».envelope_deriv_of_isMinOn_continuousAt`,
  `Papers.«arxiv-2609.23751».envelope_deriv_general_of_isMinOn_continuousAt`: analytic sandwich
  envelope theorem requiring only global optimality and continuity of `x*(λ)` at `λ₀`.
- `Papers.«arxiv-2609.23751».concaveOn_isMaxOn_of_hasDerivAt_zero`,
  `Papers.«arxiv-2609.23751».concaveOn_monotoneOn_Iic_of_isMaxOn`,
  `Papers.«arxiv-2609.23751».concaveOn_dual_maximizer_dichotomy`: maximization dichotomy of a
  concave dual function `g` on `(-∞, 0]` according to the sign of its unconstrained maximizer `λ̂`.
- `Papers.«arxiv-2609.23751».primal_dual_optimal_point_dichotomy`,
  `Papers.«arxiv-2609.23751».general_unconstrained_dual_critical_active`: complete primal-dual
  optimality dichotomy, complementary slackness `λ* * x* = 0`, and gradient relation `f'(x*) = λ*`.
- `Papers.«arxiv-2609.23751».perturbedPrimalValue`,
  `Papers.«arxiv-2609.23751».perturbedPrimalValue_ge_shadow_price_bound`,
  `Papers.«arxiv-2609.23751».shadow_price_hasDerivAt_of_active_branch`: perturbation sensitivity
  and shadow-price derivative `v'(0) = λ* = f'(x*)`.
- `Papers.«arxiv-2609.23751».constrained_quadratic_witness`,
  `Papers.«arxiv-2609.23751».unconstrained_quadratic_witness`: concrete quadratic examples
  realizing both the constrained (`x* = 0, λ* < 0`) and unconstrained (`x* < 0, λ* = 0`)
  primal-dual regimes.

## Source correspondence

- Appendix A (`\label{app:envelope}`): `envelope_deriv_smooth`,
  `envelope_deriv_of_isMinOn_continuousAt`.
- Subsection 3.1 (lines 306–343, `\label{fig:cvsuc}`, including footnote 3 on general `c(x) ≤ 0`):
  `envelope_deriv_general_smooth`, `envelope_deriv_general_of_isMinOn_continuousAt`,
  `general_unconstrained_dual_critical_active`, `concaveOn_isMaxOn_of_hasDerivAt_zero`,
  `concaveOn_monotoneOn_Iic_of_isMaxOn`, `concaveOn_dual_maximizer_dichotomy`,
  `convexOn_global_min_nonpos_of_pos_deriv_zero`, `primal_dual_optimal_point_dichotomy`.
- Subsection 3.2 (lines 345–348, shadow price): `perturbedPrimalValue`,
  `perturbedPrimalValue_zero`, `perturbedPrimalValue_ge_shadow_price_bound`,
  `shadow_price_hasDerivAt_of_active_branch`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Papers.arxiv_2609_23751

/-! ### Envelope theorem (`g'(λ) = -x*(λ)`) -/

/-- **Smooth envelope theorem**: if `x* : ℝ → ℝ` is differentiable at `λ₀`, `f : ℝ → ℝ` is
differentiable at `x*(λ₀)` with first-order optimality `f'(x*(λ₀)) - λ₀ = 0`, and
`g(λ) = f(x*(λ)) - λ * x*(λ)`, then `g` is differentiable at `λ₀` with derivative `-x*(λ₀)`. -/
theorem envelope_deriv_smooth {f xStar : ℝ → ℝ} {lam₀ dx df : ℝ}
    (hx : HasDerivAt xStar dx lam₀)
    (hf : HasDerivAt f df (xStar lam₀))
    (hfoc : df - lam₀ = 0) :
    HasDerivAt (fun lam ↦ lagrangian f (xStar lam) lam) (-xStar lam₀) lam₀ := by
  have hcomp : HasDerivAt (fun lam ↦ f (xStar lam)) (df * dx) lam₀ := hf.comp lam₀ hx
  have hprod : HasDerivAt (fun lam ↦ lam * xStar lam) (1 * xStar lam₀ + lam₀ * dx) lam₀ :=
    (hasDerivAt_id lam₀).mul hx
  have hsub := hcomp.sub hprod
  have hval : df * dx - (1 * xStar lam₀ + lam₀ * dx) = -xStar lam₀ := by
    calc
      df * dx - (1 * xStar lam₀ + lam₀ * dx) = (df - lam₀) * dx - xStar lam₀ := by ring
      _ = 0 * dx - xStar lam₀ := by rw [hfoc]
      _ = -xStar lam₀ := by ring
  rw [hval] at hsub
  have hsub' : HasDerivAt (fun lam ↦ f (xStar lam) - lam * xStar lam) (-xStar lam₀) lam₀ := hsub
  simpa only [lagrangian_apply] using hsub'

/-- **Smooth envelope theorem for a general scalar constraint `c(x) ≤ 0`**: if `x*` is
differentiable at `λ₀`, `f` and `c` are differentiable at `x*(λ₀)` with stationarity
`f'(x*(λ₀)) - λ₀ * c'(x*(λ₀)) = 0`, and `g(λ) = f(x*(λ)) - λ * c(x*(λ))`, then `g` has
derivative `-c(x*(λ₀))` at `λ₀`. -/
theorem envelope_deriv_general_smooth {f c xStar : ℝ → ℝ} {lam₀ dx df dc : ℝ}
    (hx : HasDerivAt xStar dx lam₀)
    (hf : HasDerivAt f df (xStar lam₀))
    (hc : HasDerivAt c dc (xStar lam₀))
    (hfoc : df - lam₀ * dc = 0) :
    HasDerivAt (fun lam ↦ generalLagrangian f c (xStar lam) lam) (-c (xStar lam₀)) lam₀ := by
  have hcomp_f : HasDerivAt (fun lam ↦ f (xStar lam)) (df * dx) lam₀ := hf.comp lam₀ hx
  have hcomp_c : HasDerivAt (fun lam ↦ c (xStar lam)) (dc * dx) lam₀ := hc.comp lam₀ hx
  have hprod : HasDerivAt (fun lam ↦ lam * c (xStar lam))
      (1 * c (xStar lam₀) + lam₀ * (dc * dx)) lam₀ :=
    (hasDerivAt_id lam₀).mul hcomp_c
  have hsub := hcomp_f.sub hprod
  have hval : df * dx - (1 * c (xStar lam₀) + lam₀ * (dc * dx)) = -c (xStar lam₀) := by
    calc
      df * dx - (1 * c (xStar lam₀) + lam₀ * (dc * dx))
          = (df - lam₀ * dc) * dx - c (xStar lam₀) := by ring
      _ = 0 * dx - c (xStar lam₀) := by rw [hfoc]
      _ = -c (xStar lam₀) := by ring
  rw [hval] at hsub
  have hsub' : HasDerivAt (fun lam ↦ f (xStar lam) - lam * c (xStar lam)) (-c (xStar lam₀)) lam₀ :=
    hsub
  simpa only [generalLagrangian_apply] using hsub'

/-- **Analytic envelope theorem without differentiability of `x*`**: if for every `λ : ℝ`,
`x*(λ)` globally minimizes `x ↦ f(x) - λ * x` and `x*` is continuous at `λ₀`, then
`dualValue f` is differentiable at `λ₀` with derivative `-x*(λ₀)`. -/
theorem envelope_deriv_of_isMinOn_continuousAt {f xStar : ℝ → ℝ} {lam₀ : ℝ}
    (hmin : ∀ lam : ℝ, IsMinOn (fun x ↦ lagrangian f x lam) Set.univ (xStar lam))
    (hcont : ContinuousAt xStar lam₀) :
    HasDerivAt (dualValue f) (-xStar lam₀) lam₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds lam₀ hδ),
    self_mem_nhdsWithin] with lam hmem hne
  have hdist : dist (xStar lam) (xStar lam₀) < ε := hball (Metric.mem_ball.1 hmem)
  have hne' : lam ≠ lam₀ := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hne
  have hg₀ : dualValue f lam₀ = f (xStar lam₀) - lam₀ * xStar lam₀ := by
    rw [dualValue_eq_of_isMinOn (hmin lam₀), lagrangian_apply]
  have hg : dualValue f lam = f (xStar lam) - lam * xStar lam := by
    rw [dualValue_eq_of_isMinOn (hmin lam), lagrangian_apply]
  have hle_top : dualValue f lam ≤ f (xStar lam₀) - lam * xStar lam₀ := by
    have hbdd : BddBelow (Set.range fun x ↦ lagrangian f x lam) :=
      ⟨lagrangian f (xStar lam) lam, Set.forall_mem_range.2 fun x ↦ hmin lam (Set.mem_univ x)⟩
    simpa only [lagrangian_apply] using dualValue_le hbdd (xStar lam₀)
  have hle_bot : dualValue f lam₀ ≤ f (xStar lam) - lam₀ * xStar lam := by
    have hbdd : BddBelow (Set.range fun x ↦ lagrangian f x lam₀) :=
      ⟨lagrangian f (xStar lam₀) lam₀, Set.forall_mem_range.2 fun x ↦ hmin lam₀ (Set.mem_univ x)⟩
    simpa only [lagrangian_apply] using dualValue_le hbdd (xStar lam)
  have hdiff_upper : dualValue f lam - dualValue f lam₀ ≤ -xStar lam₀ * (lam - lam₀) := by
    linarith
  have hdiff_lower : -xStar lam * (lam - lam₀) ≤ dualValue f lam - dualValue f lam₀ := by
    linarith
  have hsub_ne : lam - lam₀ ≠ 0 := sub_ne_zero.2 hne'
  have hsl : slope (dualValue f) lam₀ lam =
      (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) := by
    rw [slope_def_field, div_eq_inv_mul]
  rw [Real.dist_eq, hsl]
  have habs_bound : |(lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) - (-xStar lam₀)| ≤
      |xStar lam - xStar lam₀| := by
    have habs_neg := neg_abs_le (xStar lam - xStar lam₀)
    have habs_pos := le_abs_self (xStar lam - xStar lam₀)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hneg : lam - lam₀ < 0 := sub_neg.2 hlt
      have hinv : (lam - lam₀)⁻¹ < 0 := inv_lt_zero.2 hneg
      have h1 : (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) ≤ -xStar lam := by
        calc
          (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀)
              ≤ (lam - lam₀)⁻¹ * (-xStar lam * (lam - lam₀)) :=
                mul_le_mul_of_nonpos_left hdiff_lower hinv.le
          _ = -xStar lam := by field_simp [hsub_ne]
      have h2 : -xStar lam₀ ≤ (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) := by
        calc
          -xStar lam₀ = (lam - lam₀)⁻¹ * (-xStar lam₀ * (lam - lam₀)) := by
              field_simp [hsub_ne]
          _ ≤ (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) :=
              mul_le_mul_of_nonpos_left hdiff_upper hinv.le
      rw [abs_le]
      constructor <;> linarith
    · have hpos : 0 < lam - lam₀ := sub_pos.2 hgt
      have hinv : 0 < (lam - lam₀)⁻¹ := inv_pos.2 hpos
      have h1 : -xStar lam ≤ (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) := by
        calc
          -xStar lam = (lam - lam₀)⁻¹ * (-xStar lam * (lam - lam₀)) := by
              field_simp [hsub_ne]
          _ ≤ (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) :=
              mul_le_mul_of_nonneg_left hdiff_lower hinv.le
      have h2 : (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀) ≤ -xStar lam₀ := by
        calc
          (lam - lam₀)⁻¹ * (dualValue f lam - dualValue f lam₀)
              ≤ (lam - lam₀)⁻¹ * (-xStar lam₀ * (lam - lam₀)) :=
                mul_le_mul_of_nonneg_left hdiff_upper hinv.le
          _ = -xStar lam₀ := by field_simp [hsub_ne]
      rw [abs_le]
      constructor <;> linarith
  rw [Real.dist_eq] at hdist
  exact lt_of_le_of_lt habs_bound hdist

/-- **Analytic envelope theorem for a general scalar constraint `c(x) ≤ 0`**: if for every
`λ : ℝ`, `x*(λ)` globally minimizes `x ↦ f(x) - λ * c(x)` on a nonempty space `E` and
`c ∘ x*` is continuous at `λ₀`, then `generalDualValue f c` has derivative `-c(x*(λ₀))` at `λ₀`. -/
theorem envelope_deriv_general_of_isMinOn_continuousAt {E : Type*} [Nonempty E]
    {f c : E → ℝ} {xStar : ℝ → E} {lam₀ : ℝ}
    (hmin : ∀ lam : ℝ, IsMinOn (fun x ↦ generalLagrangian f c x lam) Set.univ (xStar lam))
    (hcont : ContinuousAt (fun lam ↦ c (xStar lam)) lam₀) :
    HasDerivAt (generalDualValue f c) (-c (xStar lam₀)) lam₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds lam₀ hδ),
    self_mem_nhdsWithin] with lam hmem hne
  have hdist : dist (c (xStar lam)) (c (xStar lam₀)) < ε := hball (Metric.mem_ball.1 hmem)
  have hne' : lam ≠ lam₀ := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hne
  have hg₀ : generalDualValue f c lam₀ = f (xStar lam₀) - lam₀ * c (xStar lam₀) := by
    rw [generalDualValue_eq_of_isMinOn (hmin lam₀), generalLagrangian_apply]
  have hg : generalDualValue f c lam = f (xStar lam) - lam * c (xStar lam) := by
    rw [generalDualValue_eq_of_isMinOn (hmin lam), generalLagrangian_apply]
  have hle_top : generalDualValue f c lam ≤ f (xStar lam₀) - lam * c (xStar lam₀) := by
    have hbdd : BddBelow (Set.range fun x ↦ generalLagrangian f c x lam) :=
      ⟨generalLagrangian f c (xStar lam) lam,
        Set.forall_mem_range.2 fun x ↦ hmin lam (Set.mem_univ x)⟩
    simpa only [generalLagrangian_apply] using generalDualValue_le hbdd (xStar lam₀)
  have hle_bot : generalDualValue f c lam₀ ≤ f (xStar lam) - lam₀ * c (xStar lam) := by
    have hbdd : BddBelow (Set.range fun x ↦ generalLagrangian f c x lam₀) :=
      ⟨generalLagrangian f c (xStar lam₀) lam₀,
        Set.forall_mem_range.2 fun x ↦ hmin lam₀ (Set.mem_univ x)⟩
    simpa only [generalLagrangian_apply] using generalDualValue_le hbdd (xStar lam)
  have hdiff_upper : generalDualValue f c lam - generalDualValue f c lam₀ ≤
      -c (xStar lam₀) * (lam - lam₀) := by
    linarith
  have hdiff_lower : -c (xStar lam) * (lam - lam₀) ≤
      generalDualValue f c lam - generalDualValue f c lam₀ := by
    linarith
  have hsub_ne : lam - lam₀ ≠ 0 := sub_ne_zero.2 hne'
  have hsl : slope (generalDualValue f c) lam₀ lam =
      (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀) := by
    rw [slope_def_field, div_eq_inv_mul]
  rw [Real.dist_eq, hsl]
  have habs_bound : |(lam - lam₀)⁻¹ *
      (generalDualValue f c lam - generalDualValue f c lam₀) - (-c (xStar lam₀))| ≤
      |c (xStar lam) - c (xStar lam₀)| := by
    have habs_neg := neg_abs_le (c (xStar lam) - c (xStar lam₀))
    have habs_pos := le_abs_self (c (xStar lam) - c (xStar lam₀))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hneg : lam - lam₀ < 0 := sub_neg.2 hlt
      have hinv : (lam - lam₀)⁻¹ < 0 := inv_lt_zero.2 hneg
      have h1 : (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀) ≤
          -c (xStar lam) := by
        calc
          (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀)
              ≤ (lam - lam₀)⁻¹ * (-c (xStar lam) * (lam - lam₀)) :=
                mul_le_mul_of_nonpos_left hdiff_lower hinv.le
          _ = -c (xStar lam) := by field_simp [hsub_ne]
      have h2 : -c (xStar lam₀) ≤
          (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀) := by
        calc
          -c (xStar lam₀) = (lam - lam₀)⁻¹ * (-c (xStar lam₀) * (lam - lam₀)) := by
              field_simp [hsub_ne]
          _ ≤ (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀) :=
              mul_le_mul_of_nonpos_left hdiff_upper hinv.le
      rw [abs_le]
      constructor <;> linarith
    · have hpos : 0 < lam - lam₀ := sub_pos.2 hgt
      have hinv : 0 < (lam - lam₀)⁻¹ := inv_pos.2 hpos
      have h1 : -c (xStar lam) ≤
          (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀) := by
        calc
          -c (xStar lam) = (lam - lam₀)⁻¹ * (-c (xStar lam) * (lam - lam₀)) := by
              field_simp [hsub_ne]
          _ ≤ (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀) :=
              mul_le_mul_of_nonneg_left hdiff_lower hinv.le
      have h2 : (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀) ≤
          -c (xStar lam₀) := by
        calc
          (lam - lam₀)⁻¹ * (generalDualValue f c lam - generalDualValue f c lam₀)
              ≤ (lam - lam₀)⁻¹ * (-c (xStar lam₀) * (lam - lam₀)) :=
                mul_le_mul_of_nonneg_left hdiff_upper hinv.le
          _ = -c (xStar lam₀) := by field_simp [hsub_ne]
      rw [abs_le]
      constructor <;> linarith
  rw [Real.dist_eq] at hdist
  exact lt_of_le_of_lt habs_bound hdist

/-- At an unconstrained critical point `λ̂` of the general dual function `g(λ)` where
`g'(λ̂) = -c(x*(λ̂))` and `g'(λ̂) = 0`, the constraint is active: `c(x*(λ̂)) = 0`. -/
theorem general_unconstrained_dual_critical_active {E : Type*} {c : E → ℝ}
    {xStar : ℝ → E} {g : ℝ → ℝ} {hatLam : ℝ}
    (hderiv : HasDerivAt g (-c (xStar hatLam)) hatLam)
    (hcrit : deriv g hatLam = 0) :
    c (xStar hatLam) = 0 := by
  have h1 : deriv g hatLam = -c (xStar hatLam) := hderiv.deriv
  linarith

/-! ### Concave dual maximization dichotomy and primal-dual optimality -/

/-- A concave function `g : ℝ → ℝ` with zero derivative at `λ̂` attains its global maximum on
`ℝ` at `λ̂`. -/
theorem concaveOn_isMaxOn_of_hasDerivAt_zero {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    {hatLam : ℝ} (hderiv : HasDerivAt g 0 hatLam) :
    IsMaxOn g Set.univ hatLam := by
  intro lam _
  simp only [Set.mem_ofPred_eq]
  rcases eq_or_ne lam hatLam with rfl | _
  · exact le_rfl
  · set d : ℝ := lam - hatLam
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (hatLam + t * d)) (0 * d) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ hatLam + t * d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add hatLam
      have hderiv' : HasDerivAt g 0 (hatLam + (0 : ℝ) * d) := by simpa using hderiv
      exact hderiv'.comp (0 : ℝ) hlin
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (hatLam + t * d) - g hatLam))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      have hslope := hcomp.tendsto_slope_zero
      simpa only [zero_mul, add_zero, zero_add] using
        hslope.mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) (t := ({0} : Set ℝ)ᶜ)
            fun _ ht ↦ ne_of_gt ht)
    have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        g lam - g hatLam ≤ t⁻¹ • (g (hatLam + t * d) - g hatLam) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hconc := hg.2 (Set.mem_univ hatLam) (Set.mem_univ lam)
        (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • hatLam + t • lam = hatLam + t * d := by
        simp only [smul_eq_mul, d]
        ring
      rw [hpt] at hconc
      simp only [smul_eq_mul] at hconc ⊢
      have hdiff : t * (g lam - g hatLam) ≤ g (hatLam + t * d) - g hatLam := by linarith
      calc
        g lam - g hatLam = t⁻¹ * (t * (g lam - g hatLam)) :=
          (inv_mul_cancel_left₀ ht0.ne' _).symm
        _ ≤ t⁻¹ * (g (hatLam + t * d) - g hatLam) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 ht0.le)
    have hlim := ge_of_tendsto htend hev
    linarith

/-- A concave function `g : ℝ → ℝ` attaining a global maximum at `λ̂` is monotone nondecreasing
on `(-∞, λ̂]`. -/
theorem concaveOn_monotoneOn_Iic_of_isMaxOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    {hatLam : ℝ} (hmax : IsMaxOn g Set.univ hatLam) :
    MonotoneOn g (Set.Iic hatLam) := by
  intro lam₁ h1 lam₂ h2 hle
  rcases eq_or_lt_of_le (Set.mem_Iic.1 h2) with rfl | hlt
  · exact hmax (Set.mem_univ lam₁)
  · have h1' : lam₁ ≤ hatLam := Set.mem_Iic.1 h1
    have hden_pos : 0 < hatLam - lam₁ := by linarith
    set t : ℝ := (hatLam - lam₂) / (hatLam - lam₁)
    have ht_nonneg : 0 ≤ t := div_nonneg (by linarith) hden_pos.le
    have ht_le_one : t ≤ 1 := (div_le_one hden_pos).2 (by linarith)
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.2 ht_le_one
    have hcomb : t * lam₁ + (1 - t) * hatLam = lam₂ := by
      dsimp only [t]
      field_simp [hden_pos.ne']
      ring
    have hconc := hg.2 (Set.mem_univ lam₁) (Set.mem_univ hatLam) ht_nonneg h1t_nonneg
      (add_sub_cancel t 1)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hmax1 : g lam₁ ≤ g hatLam := hmax (Set.mem_univ lam₁)
    have hmul : (1 - t) * g lam₁ ≤ (1 - t) * g hatLam :=
      mul_le_mul_of_nonneg_left hmax1 h1t_nonneg
    linarith

/-- **Constrained vs. unconstrained dual maximizer dichotomy**: if `g : ℝ → ℝ` is concave on `ℝ`
and attains its global maximum at `λ̂`, then:
1. When `λ̂ ≤ 0`, `λ̂` maximizes `g` over the dual-feasible region `(-∞, 0]`.
2. When `0 < λ̂`, `g` is monotone nondecreasing on `(-∞, 0]` and attains its maximum over
   `(-∞, 0]` at the boundary `λ* = 0`. -/
theorem concaveOn_dual_maximizer_dichotomy {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    {hatLam : ℝ} (hmax : IsMaxOn g Set.univ hatLam) :
    (hatLam ≤ 0 → IsMaxOn g (Set.Iic 0) hatLam) ∧
      (0 < hatLam → MonotoneOn g (Set.Iic 0) ∧ IsMaxOn g (Set.Iic 0) 0) := by
  refine ⟨fun hle _ _ ↦ hmax (Set.mem_univ _), fun hpos ↦ ?_⟩
  have hmono_hat : MonotoneOn g (Set.Iic hatLam) := concaveOn_monotoneOn_Iic_of_isMaxOn hg hmax
  have hmono_zero : MonotoneOn g (Set.Iic 0) :=
    hmono_hat.mono (Set.Iic_subset_Iic.2 hpos.le)
  refine ⟨hmono_zero, fun lam hlam ↦ ?_⟩
  exact hmono_zero hlam (Set.mem_Iic.2 le_rfl) (Set.mem_Iic.1 hlam)

/-- For a convex function `f : ℝ → ℝ` with positive derivative `f'(0) > 0` at the boundary `0`,
any global minimizer `x₀` of `f` satisfies `x₀ ≤ 0` (so the unconstrained primal optimum lies
inside the feasible region `(-∞, 0]`). -/
theorem convexOn_global_min_nonpos_of_pos_deriv_zero {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {d₀ x₀ : ℝ}
    (hderiv : HasDerivAt f d₀ 0) (hd₀ : 0 < d₀)
    (hmin : IsMinOn f Set.univ x₀) :
    x₀ ≤ 0 := by
  by_contra hxpos
  have hx' : 0 < x₀ := lt_of_not_ge hxpos
  have hsub := (hasDerivAt_convexOn_supporting_line hf hderiv).2.2.2 x₀
  rw [(hasDerivAt_convexOn_supporting_line hf hderiv).2.1] at hsub
  have hle0 : f x₀ ≤ f 0 := hmin (Set.mem_univ 0)
  nlinarith

/-- **Primal-dual optimal point dichotomy and complementary slackness**: let `x*(λ)` be a family
of global minimizers of `x ↦ f(x) - λ * x` (so `g(λ) = dualValue f λ = f(x*(λ)) - λ * x*(λ)` is
concave on `ℝ`), and suppose `λ̂` is an unconstrained stationary point of `g` (`g'(λ̂) = -x*(λ̂)`
and `deriv g λ̂ = 0`). Then:
1. `x*(λ̂) = 0` and `λ̂` maximizes `g` globally on `ℝ`.
2. **Constrained primal regime (`λ̂ ≤ 0`)**: `λ* = λ̂ ≤ 0` and `x* = 0` solve the dual and
   constrained primal problems respectively, close the duality gap (`g(λ̂) = f(0)`), satisfy
   complementary slackness (`λ̂ * 0 = 0`), and `f'(0) = λ̂` whenever `f` is differentiable at `0`.
3. **Unconstrained primal regime (`0 < λ̂`)**: `λ* = 0` maximizes `g` over `(-∞, 0]` with
   `g(0) = f(x*(0)) = inf_{x : ℝ} f(x)` and `f'(x*(0)) = 0 = λ*` whenever `f` is differentiable
   at `x*(0)`; moreover, `x*(0) ≤ 0` follows unconditionally from `hmin 0`, `hmin hatLam`,
   `x*(λ̂) = 0`, and `0 < λ̂`, so `x* = x*(0)` solves the constrained primal problem with zero
   duality gap and complementary slackness `0 * x*(0) = 0`. -/
theorem primal_dual_optimal_point_dichotomy {f xStar : ℝ → ℝ} {hatLam : ℝ}
    (hmin : ∀ lam : ℝ, IsMinOn (fun x ↦ lagrangian f x lam) Set.univ (xStar lam))
    (hderiv : HasDerivAt (dualValue f) (-xStar hatLam) hatLam)
    (hcrit : deriv (dualValue f) hatLam = 0) :
    xStar hatLam = 0 ∧
      IsMaxOn (dualValue f) Set.univ hatLam ∧
      (hatLam ≤ 0 →
        IsMaxOn (dualValue f) (Set.Iic 0) hatLam ∧
        IsMaxOn (dualFun f) (Set.Iic 0) hatLam ∧
        IsMinOn f (Set.Iic 0) 0 ∧
        dualValue f hatLam = f 0 ∧
        dualFun f hatLam = (f 0 : EReal) ∧
        hatLam * 0 = 0 ∧
        (DifferentiableAt ℝ f 0 → deriv f 0 = hatLam)) ∧
      (0 < hatLam →
        IsMaxOn (dualValue f) (Set.Iic 0) 0 ∧
        IsMaxOn (dualFun f) (Set.Iic 0) 0 ∧
        IsMinOn f Set.univ (xStar 0) ∧
        dualValue f 0 = f (xStar 0) ∧
        (DifferentiableAt ℝ f (xStar 0) → deriv f (xStar 0) = 0) ∧
        xStar 0 ≤ 0 ∧
        IsMinOn f (Set.Iic 0) (xStar 0) ∧
        dualFun f 0 = (f (xStar 0) : EReal) ∧
        (0 : ℝ) * xStar 0 = 0) := by
  have hx_hat : xStar hatLam = 0 := by
    have h1 : deriv (dualValue f) hatLam = -xStar hatLam := hderiv.deriv
    linarith
  have hderiv₀ : HasDerivAt (dualValue f) 0 hatLam := by
    have hzero : -xStar hatLam = 0 := by linarith
    rwa [hzero] at hderiv
  have hbdd_all : ∀ lam ∈ (Set.univ : Set ℝ),
      BddBelow (Set.range fun x ↦ lagrangian f x lam) := fun lam _ ↦
    ⟨lagrangian f (xStar lam) lam, Set.forall_mem_range.2 fun x ↦ hmin lam (Set.mem_univ x)⟩
  have hconc : ConcaveOn ℝ Set.univ (dualValue f) := concaveOn_dualValue convex_univ hbdd_all
  have hmax_all : IsMaxOn (dualValue f) Set.univ hatLam :=
    concaveOn_isMaxOn_of_hasDerivAt_zero hconc hderiv₀
  have hdich := concaveOn_dual_maximizer_dichotomy hconc hmax_all
  refine ⟨hx_hat, hmax_all, ?_, ?_⟩
  · intro hle
    have hmax_Iic : IsMaxOn (dualValue f) (Set.Iic 0) hatLam := hdich.1 hle
    have hval_hat : dualValue f hatLam = f 0 := by
      rw [dualValue_eq_of_isMinOn (hmin hatLam), hx_hat, lagrangian_zero_left]
    have hfun_hat : dualFun f hatLam = (f 0 : EReal) := by
      rw [← coe_dualValue_eq_dualFun (hbdd_all hatLam (Set.mem_univ hatLam)), hval_hat]
    have hfun_max : IsMaxOn (dualFun f) (Set.Iic 0) hatLam := by
      intro lam hlam
      simp only [Set.mem_ofPred_eq]
      rw [hfun_hat]
      exact dualFun_le_f_of_nonpos le_rfl (Set.mem_Iic.1 hlam)
    have hpmin : IsMinOn f (Set.Iic 0) 0 := by
      intro x hx
      have h1 := hmin hatLam (Set.mem_univ x)
      simp only [Set.mem_ofPred_eq] at h1 ⊢
      rw [hx_hat, lagrangian_zero_left, lagrangian_apply] at h1
      have hmul : 0 ≤ hatLam * x := mul_nonneg_of_nonpos_of_nonpos hle (Set.mem_Iic.1 hx)
      linarith
    refine ⟨hmax_Iic, hfun_max, hpmin, hval_hat, hfun_hat, mul_zero hatLam, fun hdiff ↦ ?_⟩
    have hsub_min : IsMinOn (fun x ↦ f x - hatLam * x) Set.univ 0 := by
      rw [← hx_hat]
      simpa only [lagrangian_apply] using hmin hatLam
    have hsub_deriv : deriv (fun x ↦ f x - hatLam * x) 0 = 0 :=
      IsLocalMin.deriv_eq_zero (hsub_min.isLocalMin Filter.univ_mem)
    have hcalc : deriv (fun x ↦ f x - hatLam * x) 0 = deriv f 0 - hatLam := by
      have h1 : HasDerivAt (fun x ↦ f x - hatLam * x) (deriv f 0 - hatLam * 1) 0 :=
        hdiff.hasDerivAt.sub ((hasDerivAt_id (0 : ℝ)).const_mul hatLam)
      rw [mul_one] at h1
      exact h1.deriv
    linarith
  · intro hpos
    have hmax_Iic : IsMaxOn (dualValue f) (Set.Iic 0) 0 := (hdich.2 hpos).2
    have hval_zero : dualValue f 0 = f (xStar 0) := by
      rw [dualValue_eq_of_isMinOn (hmin 0), lagrangian_zero_right]
    have hfun_zero : dualFun f 0 = (f (xStar 0) : EReal) := by
      rw [← coe_dualValue_eq_dualFun (hbdd_all 0 (Set.mem_univ 0)), hval_zero]
    have hpmin_univ : IsMinOn f Set.univ (xStar 0) := by
      simpa only [lagrangian_zero_right] using hmin 0
    have hfun_max : IsMaxOn (dualFun f) (Set.Iic 0) 0 := by
      intro lam hlam
      simp only [Set.mem_ofPred_eq]
      rw [← coe_dualValue_eq_dualFun (hbdd_all lam (Set.mem_univ lam)), hfun_zero]
      exact EReal.coe_le_coe_iff.2 ((hmax_Iic hlam).trans_eq hval_zero)
    have hx_zero_nonpos : xStar 0 ≤ 0 := by
      have h0 : f (xStar 0) ≤ f 0 := by
        have h1 := hmin 0 (Set.mem_univ 0)
        simp only [Set.mem_ofPred_eq, lagrangian_zero_right] at h1
        exact h1
      have hhat : f 0 ≤ f (xStar 0) - hatLam * xStar 0 := by
        have h1 := hmin hatLam (Set.mem_univ (xStar 0))
        simp only [Set.mem_ofPred_eq] at h1
        rw [hx_hat, lagrangian_zero_left, lagrangian_apply] at h1
        exact h1
      by_contra hxpos
      have hmul : 0 < hatLam * xStar 0 := mul_pos hpos (lt_of_not_ge hxpos)
      linarith
    refine ⟨hmax_Iic, hfun_max, hpmin_univ, hval_zero, fun _ ↦ ?_,
      hx_zero_nonpos, fun x _ ↦ hpmin_univ (Set.mem_univ x), hfun_zero, zero_mul _⟩
    exact IsLocalMin.deriv_eq_zero (hpmin_univ.isLocalMin Filter.univ_mem)

/-! ### Shadow price and constraint perturbation sensitivity -/

/-- Extended-real perturbed primal optimal value `v(ε) = inf { f(x) | x ≤ ε }` obtained by
loosening or tightening the constraint boundary from `0` to `ε`. -/
def perturbedPrimalValue (f : ℝ → ℝ) (eps : ℝ) : EReal :=
  ⨅ x ∈ Set.Iic eps, (f x : EReal)

/-- Definitional unfolding of `perturbedPrimalValue`. -/
theorem perturbedPrimalValue_def (f : ℝ → ℝ) (eps : ℝ) :
    perturbedPrimalValue f eps = ⨅ x ∈ Set.Iic eps, (f x : EReal) := rfl

/-- At `ε = 0`, `perturbedPrimalValue f 0` coincides with `primalValue f`. -/
@[simp]
theorem perturbedPrimalValue_zero (f : ℝ → ℝ) :
    perturbedPrimalValue f 0 = primalValue f := by
  rw [perturbedPrimalValue_def, iInf_penalizedObjective_eq_iInf_Iic]

/-- **Global shadow-price perturbation lower bound**: for any dual-feasible multiplier `λ ≤ 0`
and any constraint perturbation `ε : ℝ`, `g(λ) + λ * ε ≤ v(ε)`. In particular, at an optimal
primal-dual pair `(x*, λ*)` closing the duality gap (`g(λ*) = f(x*)`),
`f(x*) + λ* * ε ≤ v(ε)` for all `ε : ℝ`. -/
theorem perturbedPrimalValue_ge_shadow_price_bound (f : ℝ → ℝ) {lam : ℝ} (hlam : lam ≤ 0)
    (eps : ℝ) :
    dualFun f lam + ((lam * eps : ℝ) : EReal) ≤ perturbedPrimalValue f eps := by
  rw [perturbedPrimalValue_def]
  refine le_iInf₂ fun x hx ↦ ?_
  have hle := dualFun_le f x lam
  have hmul : lam * eps ≤ lam * x := mul_le_mul_of_nonpos_left (Set.mem_Iic.1 hx) hlam
  have hadd : (lagrangian f x lam : EReal) + ((lam * eps : ℝ) : EReal) ≤ (f x : EReal) := by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, lagrangian_apply]
    linarith
  exact (add_le_add_left hle _).trans hadd

/-- **Marginal shadow-price derivative**: when `f'(x*) = λ*` and the perturbed optimal
solution branch `xPert(ε)` stays on the active constraint `xPert(ε) = ε` near `ε = 0` with
`xPert(0) = x* = 0`, the derivative of the perturbed objective value `ε ↦ f(xPert(ε))` at
`ε = 0` equals `λ*`. -/
theorem shadow_price_hasDerivAt_of_active_branch {f xPert : ℝ → ℝ} {lamStar : ℝ}
    (hderiv : HasDerivAt f lamStar 0)
    (hactive : ∀ᶠ eps : ℝ in 𝓝 (0 : ℝ), xPert eps = eps) :
    HasDerivAt (fun eps ↦ f (xPert eps)) lamStar 0 := by
  have hid : HasDerivAt xPert 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hactive
  have h0 : xPert 0 = 0 := hactive.self_of_nhds
  rw [← h0] at hderiv
  have hcomp : HasDerivAt (fun eps ↦ f (xPert eps)) (lamStar * 1) 0 := hderiv.comp (0 : ℝ) hid
  rwa [mul_one] at hcomp

/-! ### Concrete quadratic witnesses for both regimes -/

/-- **Constrained primal regime witness** (`f(x) = (x - 1)^2` subject to `x ≤ 0`):
the unconstrained dual maximizer is `λ̂ = -2 < 0`, so `λ* = -2`, `x* = 0`, `f(0) = 1 = g(-2)`,
`f*(-2) = -1`, `λ* * x* = 0`, `f'(0) = -2 = λ*`, and the perturbed active branch `xPert(ε) = ε`
has shadow-price derivative `-2` at `ε = 0`. -/
theorem constrained_quadratic_witness :
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let xStar : ℝ → ℝ := fun lam ↦ 1 + lam / 2
    (∀ lam : ℝ, IsMinOn (fun x ↦ lagrangian f x lam) Set.univ (xStar lam)) ∧
      (∀ lam : ℝ, dualValue f lam = -lam ^ 2 / 4 - lam) ∧
      (∀ lam : ℝ, fenchelDualValue f lam = lam ^ 2 / 4 + lam) ∧
      IsMinOn f (Set.Iic 0) 0 ∧
      IsMaxOn (dualValue f) (Set.Iic 0) (-2) ∧
      dualValue f (-2) = f 0 ∧
      HasDerivAt f (-2) 0 ∧
      HasDerivAt (fun eps : ℝ ↦ f eps) (-2) 0 := by
  dsimp only
  have hmin : ∀ lam : ℝ,
      IsMinOn (fun x ↦ lagrangian (fun x ↦ (x - 1) ^ 2) x lam) Set.univ (1 + lam / 2) := by
    intro lam x _
    simp only [Set.mem_ofPred_eq, lagrangian_apply]
    nlinarith [sq_nonneg (x - (1 + lam / 2))]
  have hdual : ∀ lam : ℝ, dualValue (fun x ↦ (x - 1) ^ 2) lam = -lam ^ 2 / 4 - lam := by
    intro lam
    rw [dualValue_eq_of_isMinOn (hmin lam), lagrangian_apply]
    ring
  have hfenchel : ∀ lam : ℝ, fenchelDualValue (fun x ↦ (x - 1) ^ 2) lam = lam ^ 2 / 4 + lam := by
    intro lam
    have hbdd : BddBelow (Set.range fun x ↦ lagrangian (fun x ↦ (x - 1) ^ 2) x lam) :=
      ⟨lagrangian (fun x ↦ (x - 1) ^ 2) (1 + lam / 2) lam,
        Set.forall_mem_range.2 fun x ↦ hmin lam (Set.mem_univ x)⟩
    rw [← neg_dualValue_eq_fenchelDualValue hbdd, hdual]
    ring
  have hd0 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2)
      ((2 : ℕ) * ((0 : ℝ) - 1) ^ (2 - 1) * 1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub_const 1).pow 2
  have hd0' : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (-2) 0 := by
    convert hd0 using 1
    norm_num
  refine ⟨hmin, hdual, hfenchel, ?_, ?_, ?_, hd0', hd0'⟩
  · intro x hx
    have hx' : x ≤ 0 := Set.mem_Iic.1 hx
    simp only [Set.mem_ofPred_eq]
    nlinarith [sq_nonneg x]
  · intro lam _
    simp only [Set.mem_ofPred_eq]
    rw [hdual lam, hdual (-2)]
    nlinarith [sq_nonneg (lam + 2)]
  · rw [hdual (-2)]
    norm_num

/-- **Unconstrained primal regime witness** (`f(x) = (x + 1)^2` subject to `x ≤ 0`):
the unconstrained dual maximizer is `λ̂ = 2 > 0`, so `λ* = 0`, `x* = -1 < 0`,
`f(-1) = 0 = g(0)`, `f*(0) = 0`, `λ* * x* = 0`, and `f'(-1) = 0 = λ*`. -/
theorem unconstrained_quadratic_witness :
    let f : ℝ → ℝ := fun x ↦ (x + 1) ^ 2
    let xStar : ℝ → ℝ := fun lam ↦ -1 + lam / 2
    (∀ lam : ℝ, IsMinOn (fun x ↦ lagrangian f x lam) Set.univ (xStar lam)) ∧
      (∀ lam : ℝ, dualValue f lam = -lam ^ 2 / 4 + lam) ∧
      (∀ lam : ℝ, fenchelDualValue f lam = lam ^ 2 / 4 - lam) ∧
      IsMinOn f (Set.Iic 0) (-1) ∧
      IsMaxOn (dualValue f) (Set.Iic 0) 0 ∧
      dualValue f 0 = f (-1) ∧
      HasDerivAt f 0 (-1) := by
  dsimp only
  have hmin : ∀ lam : ℝ,
      IsMinOn (fun x ↦ lagrangian (fun x ↦ (x + 1) ^ 2) x lam) Set.univ (-1 + lam / 2) := by
    intro lam x _
    simp only [Set.mem_ofPred_eq, lagrangian_apply]
    nlinarith [sq_nonneg (x - (-1 + lam / 2))]
  have hdual : ∀ lam : ℝ, dualValue (fun x ↦ (x + 1) ^ 2) lam = -lam ^ 2 / 4 + lam := by
    intro lam
    rw [dualValue_eq_of_isMinOn (hmin lam), lagrangian_apply]
    ring
  have hfenchel : ∀ lam : ℝ, fenchelDualValue (fun x ↦ (x + 1) ^ 2) lam = lam ^ 2 / 4 - lam := by
    intro lam
    have hbdd : BddBelow (Set.range fun x ↦ lagrangian (fun x ↦ (x + 1) ^ 2) x lam) :=
      ⟨lagrangian (fun x ↦ (x + 1) ^ 2) (-1 + lam / 2) lam,
        Set.forall_mem_range.2 fun x ↦ hmin lam (Set.mem_univ x)⟩
    rw [← neg_dualValue_eq_fenchelDualValue hbdd, hdual]
    ring
  refine ⟨hmin, hdual, hfenchel, ?_, ?_, ?_, ?_⟩
  · intro x _
    simp only [Set.mem_ofPred_eq]
    nlinarith [sq_nonneg (x + 1)]
  · intro lam hlam
    have hlam' : lam ≤ 0 := Set.mem_Iic.1 hlam
    simp only [Set.mem_ofPred_eq]
    rw [hdual lam, hdual 0]
    nlinarith [sq_nonneg lam]
  · rw [hdual 0]
    norm_num
  · have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 2)
        ((2 : ℕ) * ((-1 : ℝ) + 1) ^ (2 - 1) * 1) (-1) :=
      ((hasDerivAt_id (-1 : ℝ)).add_const 1).pow 2
    convert h1 using 1
    norm_num

end Papers.arxiv_2609_23751
