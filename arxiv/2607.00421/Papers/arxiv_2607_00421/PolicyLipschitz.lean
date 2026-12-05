module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.AdaptiveSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local Regularity of Transition Probabilities and Marginal Addiction Risk Near Equilibrium

This module establishes local Lipschitz estimates for the coordinate projections, deterrence
function, proportional-mixing kernel, transition probability `addictionProb`, and marginal
transition sensitivity `addictionProbIntervalLipschitz` on closed balls around
`afeState = (1, 0, 0)` for Fabio Sanchez, *"When Self-Protection Backfires: Adaptive Contact
Behavior Expands the Endemic Basin in an Addiction Model with Nonlinear Relapse"*
(`arXiv:2607.00421v1`).

## Main declarations

- `Papers.arxiv_2607_00421.coordCLM`
- `Papers.arxiv_2607_00421.coord_sub_abs_le`
- `Papers.arxiv_2607_00421.max_zero_sub_abs_le`
- `Papers.arxiv_2607_00421.closedBall_coords_bounds`
- `Papers.arxiv_2607_00421.reducingFn_sub_abs_le`
- `Papers.arxiv_2607_00421.addictionProb_x_sub_abs_le`
- `Papers.arxiv_2607_00421.addictionProbIntervalLipschitz_x_sub_abs_le`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Section `\label{sec:analysis}`, proof of Theorem `\label{thm:R0}`: local Lipschitz estimates
    for the addiction probability and its contact derivative around `(1, 0, 0)`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Metric Set Topology

noncomputable section

namespace Papers.arxiv_2607_00421

/-- Nonnegative-clamped susceptible coordinate `max (x 0) 0`. -/
def sPos (x : EuclideanSpace ℝ (Fin 3)) : ℝ := max (x 0) 0

/-- Nonnegative-clamped addicted coordinate `max (x 1) 0`. -/
def aPos (x : EuclideanSpace ℝ (Fin 3)) : ℝ := max (x 1) 0

/-- Nonnegative-clamped reformed coordinate `max (x 2) 0`. -/
def stPos (x : EuclideanSpace ℝ (Fin 3)) : ℝ := max (x 2) 0

@[simp, grind =]
lemma sPos_def (x : EuclideanSpace ℝ (Fin 3)) : sPos x = max (x 0) 0 := rfl

@[simp, grind =]
lemma aPos_def (x : EuclideanSpace ℝ (Fin 3)) : aPos x = max (x 1) 0 := rfl

@[simp, grind =]
lemma stPos_def (x : EuclideanSpace ℝ (Fin 3)) : stPos x = max (x 2) 0 := rfl

/-- Coordinate projection on `EuclideanSpace ℝ (Fin 3)` as a continuous linear map of norm `1`. -/
def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact PiLp.norm_apply_le x i)

lemma coord_sub_abs_le (x y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

lemma max_zero_sub_abs_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| := by
  simpa using abs_max_sub_max_le_abs u v 0

lemma closedBall_coords_bounds {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hr : r ≤ 1 / 4) (hx : x ∈ Metric.closedBall afeState r) :
    3 / 4 ≤ sPos x ∧ sPos x ≤ 5 / 4 ∧
      0 ≤ aPos x ∧ aPos x ≤ r ∧ 0 ≤ stPos x ∧ stPos x ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have h0 : |x 0 - 1| ≤ r := by
    simpa [afeState_zero] using coord_sub_abs_le x afeState 0 |>.trans hx
  have h1 : |x 1| ≤ r := by simpa [afeState_one] using coord_sub_abs_le x afeState 1 |>.trans hx
  have h2 : |x 2| ≤ r := by simpa [afeState_two] using coord_sub_abs_le x afeState 2 |>.trans hx
  rw [abs_le] at h0 h1 h2
  have hs_eq : sPos x = x 0 := max_eq_left (by linarith)
  refine ⟨by linarith, by linarith, le_max_right _ _, max_le h1.2 (by linarith),
    le_max_right _ _, max_le h2.2 (by linarith)⟩

lemma reducingFn_sub_abs_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |reducingFn p u - reducingFn p v| ≤ p.κ * p.ν * |u - v| := by
  have h1 : 0 < 1 + p.ν * u := by nlinarith [hp.nu_nonneg]
  have h2 : 0 < 1 + p.ν * v := by nlinarith [hp.nu_nonneg]
  have heq : reducingFn p u - reducingFn p v =
      p.κ * p.ν * (v - u) / ((1 + p.ν * u) * (1 + p.ν * v)) := by
    rw [reducingFn_def, reducingFn_def, div_sub_div _ _ h1.ne' h2.ne']
    congr 1; ring
  have hden : 1 ≤ |(1 + p.ν * u) * (1 + p.ν * v)| := by
    rw [abs_of_pos (mul_pos h1 h2)]
    have h1' : 0 ≤ p.ν * u := mul_nonneg hp.nu_nonneg hu
    have h2' : 0 ≤ p.ν * v := mul_nonneg hp.nu_nonneg hv
    nlinarith
  rw [heq, abs_div]
  calc
    |p.κ * p.ν * (v - u)| / |(1 + p.ν * u) * (1 + p.ν * v)|
        ≤ |p.κ * p.ν * (v - u)| := div_le_self (abs_nonneg _) hden
    _ = p.κ * p.ν * |u - v| := by
        rw [abs_mul, abs_mul, abs_of_pos hp.kappa_pos, abs_of_nonneg hp.nu_nonneg, abs_sub_comm]

lemma exp_neg_sub_abs_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.exp (-t))
      (fun t : ℝ ↦ -Real.exp (-t)) huv (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    have hle1 : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
    have hslope' : (Real.exp (-v) - Real.exp (-u)) / (v - u) = -Real.exp (-ξ) := hslope.symm
    have heq : Real.exp (-v) - Real.exp (-u) = -Real.exp (-ξ) * (v - u) := by
      rw [← hslope', div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')]
    rw [abs_sub_comm, heq, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sub_pos.mpr huv), abs_sub_comm u v, abs_of_pos (sub_pos.mpr huv)]
    exact mul_le_of_le_one_left (sub_pos.mpr huv).le hle1
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.exp (-t))
      (fun t : ℝ ↦ -Real.exp (-t)) hvu (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    have hle1 : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
    have hslope' : (Real.exp (-u) - Real.exp (-v)) / (u - v) = -Real.exp (-ξ) := hslope.symm
    have heq : Real.exp (-u) - Real.exp (-v) = -Real.exp (-ξ) * (u - v) := by
      rw [← hslope', div_mul_cancel₀ _ (sub_ne_zero.mpr hvu.ne')]
    rw [heq, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (sub_pos.mpr hvu)]
    exact mul_le_of_le_one_left (sub_pos.mpr hvu).le hle1

lemma psi_bounds_and_lip {q : BehavioralParams} (hq : q.IsAdmissible)
    {s₁ a₁ st₁ s₂ a₂ st₂ C : ℝ} (hs₁ : 1 / 2 ≤ s₁) (ha₁ : 0 ≤ a₁) (hst₁ : 0 ≤ st₁)
    (hs₂ : 1 / 2 ≤ s₂) (ha₂ : 0 ≤ a₂) (hst₂ : 0 ≤ st₂)
    (hC0 : 0 ≤ C) (hC1 : C ≤ staticSusceptibleContact q) :
    0 ≤ a₁ * C / meanContact q s₁ a₁ st₁ C ∧
      a₁ * C / meanContact q s₁ a₁ st₁ C ≤
        staticSusceptibleContact q / staticAddictedContact q ∧
      |a₁ * C / meanContact q s₁ a₁ st₁ C - a₂ * C / meanContact q s₂ a₂ st₂ C| ≤
        2 * |a₁ - a₂| +
          (2 * staticSusceptibleContact q / staticAddictedContact q) * |s₁ - s₂| +
          (2 * staticReformedContact q / staticAddictedContact q) * |st₁ - st₂| := by
  set c0 := staticSusceptibleContact q
  set ca := staticAddictedContact q
  set cr := staticReformedContact q
  have hca_pos : 0 < ca := staticAddictedContact_pos hq
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hcr_pos : 0 < cr := by
    change 0 < staticReformedContact q
    rw [staticReformedContact_eq hq]
    exact hc0_pos
  rcases hC0.eq_or_lt with rfl | hC_pos
  · simp only [mul_zero, zero_div, le_refl, sub_self, abs_zero, true_and]
    refine ⟨div_nonneg hc0_pos.le hca_pos.le, ?_⟩
    have h1 : 0 ≤ 2 * |a₁ - a₂| := by positivity
    have h2 : 0 ≤ 2 * c0 / ca * |s₁ - s₂| := by positivity
    have h3 : 0 ≤ 2 * cr / ca * |st₁ - st₂| := by positivity
    linarith
  · set D₁ := meanContact q s₁ a₁ st₁ C
    set D₂ := meanContact q s₂ a₂ st₂ C
    have hD1_ge : C / 2 ≤ D₁ := by
      dsimp [D₁]; rw [meanContact_def]
      nlinarith [mul_nonneg ha₁ hca_pos.le, mul_nonneg hst₁ hcr_pos.le]
    have hD2_ge : C / 2 ≤ D₂ := by
      dsimp [D₂]; rw [meanContact_def]
      nlinarith [mul_nonneg ha₂ hca_pos.le, mul_nonneg hst₂ hcr_pos.le]
    have hD1_pos : 0 < D₁ := by linarith
    have hD2_pos : 0 < D₂ := by linarith
    have ha1_le_D1 : a₁ * ca ≤ D₁ := by
      dsimp [D₁]; rw [meanContact_def]
      nlinarith [mul_nonneg (by linarith : 0 ≤ s₁) hC_pos.le, mul_nonneg hst₁ hcr_pos.le]
    have ha2_le_D2 : a₂ * ca ≤ D₂ := by
      dsimp [D₂]; rw [meanContact_def]
      nlinarith [mul_nonneg (by linarith : 0 ≤ s₂) hC_pos.le, mul_nonneg hst₂ hcr_pos.le]
    have hpsi1_le : a₁ * C / D₁ ≤ c0 / ca := by
      rw [div_le_div_iff₀ hD1_pos hca_pos]
      calc
        a₁ * C * ca = (a₁ * ca) * C := by ring
        _ ≤ D₁ * c0 := mul_le_mul ha1_le_D1 hC1 hC_pos.le hD1_pos.le
        _ = c0 * D₁ := by ring
    refine ⟨div_nonneg (mul_nonneg ha₁ hC_pos.le) hD1_pos.le, hpsi1_le, ?_⟩
    have heq : a₁ * C / D₁ - a₂ * C / D₂ =
        (a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
        (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂)) +
        (st₂ - st₁) * (a₂ * C * cr / (D₁ * D₂)) := by
      rw [div_sub_div _ _ hD1_pos.ne' hD2_pos.ne']
      dsimp [D₁, D₂]; rw [meanContact_def, meanContact_def]; ring
    have hCD1 : C / D₁ ≤ 2 := by rw [div_le_iff₀ hD1_pos]; linarith
    have ha2C : a₂ * C ≤ D₂ * (C / ca) := by
      rw [← mul_div_assoc, le_div_iff₀ hca_pos]
      calc
        a₂ * C * ca = (a₂ * ca) * C := by ring
        _ ≤ D₂ * C := mul_le_mul_of_nonneg_right ha2_le_D2 hC_pos.le
    have h1 : C * (s₂ * C + st₂ * cr) / (D₁ * D₂) ≤ 2 := by
      have hs2D : s₂ * C + st₂ * cr ≤ D₂ := by
        dsimp [D₂]; rw [meanContact_def]; linarith [mul_nonneg ha₂ hca_pos.le]
      calc
        C * (s₂ * C + st₂ * cr) / (D₁ * D₂) ≤ C * D₂ / (D₁ * D₂) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2D hC_pos.le)
            (mul_pos hD1_pos hD2_pos).le
        _ = C / D₁ := mul_div_mul_right C D₁ hD2_pos.ne'
        _ ≤ 2 := hCD1
    have h2 : a₂ * C ^ 2 / (D₁ * D₂) ≤ 2 * c0 / ca := by
      calc
        a₂ * C ^ 2 / (D₁ * D₂) = (a₂ * C) * C / (D₁ * D₂) := by ring
        _ ≤ (D₂ * (C / ca)) * C / (D₁ * D₂) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha2C hC_pos.le)
            (mul_pos hD1_pos hD2_pos).le
        _ = (C / D₁) * (C / ca) := by field_simp [hD1_pos.ne', hD2_pos.ne', hca_pos.ne']
        _ ≤ 2 * (c0 / ca) := mul_le_mul hCD1 (div_le_div_of_nonneg_right hC1 hca_pos.le)
            (div_nonneg hC_pos.le hca_pos.le) zero_le_two
        _ = 2 * c0 / ca := by ring
    have h3 : a₂ * C * cr / (D₁ * D₂) ≤ 2 * cr / ca := by
      calc
        a₂ * C * cr / (D₁ * D₂) ≤ (D₂ * (C / ca)) * cr / (D₁ * D₂) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha2C hcr_pos.le)
            (mul_pos hD1_pos hD2_pos).le
        _ = (C / D₁) * (cr / ca) := by field_simp [hD1_pos.ne', hD2_pos.ne', hca_pos.ne']
        _ ≤ 2 * (cr / ca) := mul_le_mul_of_nonneg_right hCD1 (div_nonneg hcr_pos.le hca_pos.le)
        _ = 2 * cr / ca := by ring
    have h1_nn : 0 ≤ C * (s₂ * C + st₂ * cr) / (D₁ * D₂) :=
      div_nonneg (mul_nonneg hC_pos.le (add_nonneg (mul_nonneg (by linarith) hC_pos.le)
        (mul_nonneg hst₂ hcr_pos.le))) (mul_pos hD1_pos hD2_pos).le
    have h2_nn : 0 ≤ a₂ * C ^ 2 / (D₁ * D₂) :=
      div_nonneg (mul_nonneg ha₂ (sq_nonneg C)) (mul_pos hD1_pos hD2_pos).le
    have h3_nn : 0 ≤ a₂ * C * cr / (D₁ * D₂) :=
      div_nonneg (mul_nonneg (mul_nonneg ha₂ hC_pos.le) hcr_pos.le) (mul_pos hD1_pos hD2_pos).le
    rw [heq]
    have habs1 : |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
        (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂))| ≤
        |a₁ - a₂| * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
          |s₁ - s₂| * (a₂ * C ^ 2 / (D₁ * D₂)) := by
      calc
        |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
            (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂))|
            ≤ |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂))| +
                |(s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂))| := abs_add_le _ _
        _ = |a₁ - a₂| * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
              |s₁ - s₂| * (a₂ * C ^ 2 / (D₁ * D₂)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1_nn, abs_of_nonneg h2_nn, abs_sub_comm s₂ s₁]
    have habs : |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
        (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂)) +
        (st₂ - st₁) * (a₂ * C * cr / (D₁ * D₂))| ≤
        |a₁ - a₂| * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
          |s₁ - s₂| * (a₂ * C ^ 2 / (D₁ * D₂)) +
          |st₁ - st₂| * (a₂ * C * cr / (D₁ * D₂)) := by
      calc
        |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
            (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂)) +
            (st₂ - st₁) * (a₂ * C * cr / (D₁ * D₂))|
            ≤ |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
                (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂))| +
                |(st₂ - st₁) * (a₂ * C * cr / (D₁ * D₂))| := abs_add_le _ _
        _ = |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
              (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂))| +
              |st₁ - st₂| * (a₂ * C * cr / (D₁ * D₂)) := by
              rw [abs_mul, abs_of_nonneg h3_nn, abs_sub_comm st₂ st₁]
        _ ≤ |a₁ - a₂| * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
              |s₁ - s₂| * (a₂ * C ^ 2 / (D₁ * D₂)) +
              |st₁ - st₂| * (a₂ * C * cr / (D₁ * D₂)) := add_le_add habs1 le_rfl
    have ha' : |a₁ - a₂| * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) ≤ |a₁ - a₂| * 2 :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hs' : |s₁ - s₂| * (a₂ * C ^ 2 / (D₁ * D₂)) ≤ |s₁ - s₂| * (2 * c0 / ca) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have hst' : |st₁ - st₂| * (a₂ * C * cr / (D₁ * D₂)) ≤ |st₁ - st₂| * (2 * cr / ca) :=
      mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    calc
      |(a₁ - a₂) * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
          (s₂ - s₁) * (a₂ * C ^ 2 / (D₁ * D₂)) +
          (st₂ - st₁) * (a₂ * C * cr / (D₁ * D₂))|
          ≤ |a₁ - a₂| * (C * (s₂ * C + st₂ * cr) / (D₁ * D₂)) +
              |s₁ - s₂| * (a₂ * C ^ 2 / (D₁ * D₂)) +
              |st₁ - st₂| * (a₂ * C * cr / (D₁ * D₂)) := habs
      _ ≤ |a₁ - a₂| * 2 + |s₁ - s₂| * (2 * c0 / ca) + |st₁ - st₂| * (2 * cr / ca) :=
          add_le_add (add_le_add ha' hs') hst'
      _ = 2 * |a₁ - a₂| + (2 * c0 / ca) * |s₁ - s₂| + (2 * cr / ca) * |st₁ - st₂| := by ring

lemma addictionProb_x_sub_abs_le {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ L_pa : ℝ, 0 ≤ L_pa ∧ ∀ {r : ℝ}, r ≤ 1 / 4 →
      ∀ {x y : EuclideanSpace ℝ (Fin 3)},
        x ∈ Metric.closedBall afeState r → y ∈ Metric.closedBall afeState r →
        ∀ C ∈ Set.Icc 0 (staticSusceptibleContact q),
          |addictionProb p q C (sPos x) (aPos x) (stPos x) -
            addictionProb p q C (sPos y) (aPos y) (stPos y)| ≤ L_pa * ‖x - y‖ := by
  set c0 := staticSusceptibleContact q
  set ca := staticAddictedContact q
  set cr := staticReformedContact q
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hca_pos : 0 < ca := staticAddictedContact_pos hq
  have hcr_pos : 0 < cr := by rw [show cr = c0 from staticReformedContact_eq hq]; exact hc0_pos
  have hL_nn : 0 ≤ p.β * p.κ * (2 + 2 * c0 / ca + 2 * cr / ca) + p.β * p.κ * p.ν * (c0 / ca) := by
    have := hp.beta_pos; have := hp.kappa_pos; have := hp.nu_nonneg; positivity
  refine ⟨p.β * p.κ * (2 + 2 * c0 / ca + 2 * cr / ca) + p.β * p.κ * p.ν * (c0 / ca),
    hL_nn, fun hr x y hx hy C hC ↦ ?_⟩
  obtain ⟨hsx1, _, hax0, _, hstx0, _⟩ := closedBall_coords_bounds hr hx
  obtain ⟨hsy1, _, hay0, _, hsty0, _⟩ := closedBall_coords_bounds hr hy
  have hsx : 1 / 2 ≤ sPos x := by linarith
  have hsy : 1 / 2 ≤ sPos y := by linarith
  have hsx0 : 0 ≤ sPos x := by linarith
  have hsy0 : 0 ≤ sPos y := by linarith
  have hlam_x_nn : 0 ≤ forceOfAddiction p q C (sPos x) (aPos x) (stPos x) :=
    forceOfAddiction_nonneg hp hq hC.1 hsx0 hax0 hstx0
  have hlam_y_nn : 0 ≤ forceOfAddiction p q C (sPos y) (aPos y) (stPos y) :=
    forceOfAddiction_nonneg hp hq hC.1 hsy0 hay0 hsty0
  rw [addictionProb_def, addictionProb_def]
  have hexp : |1 - Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
      (1 - Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)))| ≤
      |forceOfAddiction p q C (sPos x) (aPos x) (stPos x) -
        forceOfAddiction p q C (sPos y) (aPos y) (stPos y)| := by
    have heq : 1 - Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
        (1 - Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))) =
        Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) -
          Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) := by ring
    rw [heq, abs_sub_comm]
    exact exp_neg_sub_abs_le hlam_x_nn hlam_y_nn
  obtain ⟨hpsi_nn, hpsi_le, hpsi_lip⟩ :=
    psi_bounds_and_lip hq hsx hax0 hstx0 hsy hay0 hsty0 hC.1 hC.2
  have hg_lip := reducingFn_sub_abs_le hp hstx0 hsty0
  have hg_le := reducingFn_le_kappa hp hsty0
  have hg_nn := (reducingFn_pos hp hsty0).le
  have hlam_eq : ∀ s a st : ℝ, forceOfAddiction p q C s a st =
      p.β * reducingFn p st * (a * C / meanContact q s a st C) := fun s a st ↦ by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq C s a st, mixingFactor_def]
    ring
  have hds : |sPos x - sPos y| ≤ ‖x - y‖ :=
    (max_zero_sub_abs_le (x 0) (y 0)).trans (coord_sub_abs_le x y 0)
  have hda : |aPos x - aPos y| ≤ ‖x - y‖ :=
    (max_zero_sub_abs_le (x 1) (y 1)).trans (coord_sub_abs_le x y 1)
  have hdst : |stPos x - stPos y| ≤ ‖x - y‖ :=
    (max_zero_sub_abs_le (x 2) (y 2)).trans (coord_sub_abs_le x y 2)
  have hsplit : p.β * reducingFn p (stPos x) *
      (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C) -
      p.β * reducingFn p (stPos y) *
      (aPos y * C / meanContact q (sPos y) (aPos y) (stPos y) C) =
      p.β * reducingFn p (stPos y) *
        (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C -
          aPos y * C / meanContact q (sPos y) (aPos y) (stPos y) C) +
      p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
        (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C) := by ring
  refine hexp.trans ?_
  rw [hlam_eq, hlam_eq, hsplit]
  calc
    |p.β * reducingFn p (stPos y) *
          (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C -
            aPos y * C / meanContact q (sPos y) (aPos y) (stPos y) C) +
        p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
          (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C)|
        ≤ |p.β * reducingFn p (stPos y) *
              (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C -
                aPos y * C / meanContact q (sPos y) (aPos y) (stPos y) C)| +
            |p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
              (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C)| := abs_add_le _ _
    _ = p.β * reducingFn p (stPos y) *
          |aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C -
            aPos y * C / meanContact q (sPos y) (aPos y) (stPos y) C| +
          p.β * |reducingFn p (stPos x) - reducingFn p (stPos y)| *
            (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos hp.beta_pos, abs_of_nonneg hg_nn, abs_of_nonneg hpsi_nn]
    _ ≤ p.β * p.κ * ((2 + 2 * c0 / ca + 2 * cr / ca) * ‖x - y‖) +
          p.β * (p.κ * p.ν * ‖x - y‖) * (c0 / ca) := by
        have hpsi_n : |aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C -
            aPos y * C / meanContact q (sPos y) (aPos y) (stPos y) C| ≤
            (2 + 2 * c0 / ca + 2 * cr / ca) * ‖x - y‖ := by
          have ha' : (2 : ℝ) * |aPos x - aPos y| ≤ 2 * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left hda zero_le_two
          have hs' : (2 * c0 / ca) * |sPos x - sPos y| ≤ (2 * c0 / ca) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left hds (div_nonneg (mul_nonneg zero_le_two hc0_pos.le)
              hca_pos.le)
          have hst' : (2 * cr / ca) * |stPos x - stPos y| ≤ (2 * cr / ca) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left hdst (div_nonneg (mul_nonneg zero_le_two hcr_pos.le)
              hca_pos.le)
          exact (hpsi_lip.trans (add_le_add (add_le_add ha' hs') hst')).trans_eq (by ring)
        have h1 : p.β * reducingFn p (stPos y) *
            |aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C -
              aPos y * C / meanContact q (sPos y) (aPos y) (stPos y) C| ≤
            p.β * p.κ * ((2 + 2 * c0 / ca + 2 * cr / ca) * ‖x - y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_le hp.beta_pos.le) hpsi_n (abs_nonneg _)
            (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
        have h2 : p.β * |reducingFn p (stPos x) - reducingFn p (stPos y)| *
            (aPos x * C / meanContact q (sPos x) (aPos x) (stPos x) C) ≤
            p.β * (p.κ * p.ν * ‖x - y‖) * (c0 / ca) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg_lip.trans (mul_le_mul_of_nonneg_left hdst
            (mul_nonneg hp.kappa_pos.le hp.nu_nonneg))) hp.beta_pos.le)
            hpsi_le hpsi_nn (mul_nonneg hp.beta_pos.le
              (mul_nonneg (mul_nonneg hp.kappa_pos.le hp.nu_nonneg) (norm_nonneg _)))
        exact add_le_add h1 h2
    _ = (p.β * p.κ * (2 + 2 * c0 / ca + 2 * cr / ca) + p.β * p.κ * p.ν * (c0 / ca)) *
          ‖x - y‖ := by ring

lemma addictionProbIntervalLipschitz_x_sub_abs_le {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) :
    ∃ L_lip M_lip : ℝ, 0 ≤ L_lip ∧ 0 ≤ M_lip ∧ ∀ {r : ℝ}, r ≤ 1 / 4 →
      ∀ {x y : EuclideanSpace ℝ (Fin 3)},
        x ∈ Metric.closedBall afeState r → y ∈ Metric.closedBall afeState r →
        ∀ C ∈ Set.Icc (staticSusceptibleContact q / 2) (staticSusceptibleContact q),
          |addictionProbIntervalLipschitz p q C (sPos x) (aPos x) (stPos x)| ≤ M_lip ∧
          |addictionProbIntervalLipschitz p q C (sPos x) (aPos x) (stPos x) -
            addictionProbIntervalLipschitz p q C (sPos y) (aPos y) (stPos y)| ≤
              L_lip * ‖x - y‖ := by
  set c0 := staticSusceptibleContact q
  set ca := staticAddictedContact q
  set cr := staticReformedContact q
  have hca_pos : 0 < ca := staticAddictedContact_pos hq
  have hc0_pos : 0 < c0 := staticSusceptibleContact_pos hq
  have hcr_pos : 0 < cr := by rw [show cr = c0 from staticReformedContact_eq hq]; exact hc0_pos
  obtain ⟨L_pa, hL_pa_nn, hL_pa⟩ := addictionProb_x_sub_abs_le hp hq
  set dMin : ℝ := 3 * c0 / 8
  set dMax : ℝ := 2 * c0 + ca + cr
  set nMax : ℝ := p.β * p.κ * (ca + cr)
  set L_N : ℝ := p.β * p.κ * (2 * ca + 2 * cr) + p.β * p.κ * p.ν * (ca + cr)
  set L_D2 : ℝ := 2 * dMax * (c0 + ca + cr)
  set L_frac : ℝ := (L_N * dMax ^ 2 + nMax * L_D2) / dMin ^ 4
  set M_frac : ℝ := nMax / dMin ^ 2
  have hdMin_pos : 0 < dMin := by dsimp [dMin]; linarith
  have hdMax_pos : 0 < dMax := by dsimp [dMax]; linarith
  have hnMax_pos : 0 < nMax := by
    dsimp [nMax]; have := hp.beta_pos; have := hp.kappa_pos; positivity
  have hLN_pos : 0 < L_N := by
    dsimp [L_N]; have := hp.beta_pos; have := hp.kappa_pos; have := hp.nu_nonneg; positivity
  have hLD2_pos : 0 < L_D2 := by dsimp [L_D2]; positivity
  have hL_frac_nn : 0 ≤ L_frac := by dsimp [L_frac]; positivity
  have hM_frac_nn : 0 ≤ M_frac := by dsimp [M_frac]; positivity
  refine ⟨L_frac + L_pa * M_frac, M_frac, by positivity, hM_frac_nn, fun hr x y hx hy C hC ↦ ?_⟩
  obtain ⟨hsx0, hsx1, hax0, hax1, hstx0, hstx1⟩ := closedBall_coords_bounds hr hx
  obtain ⟨hsy0, hsy1, hay0, hay1, hsty0, hsty1⟩ := closedBall_coords_bounds hr hy
  have hax_le : aPos x ≤ 1 / 4 := hax1.trans hr
  have hay_le : aPos y ≤ 1 / 4 := hay1.trans hr
  have hstx_le : stPos x ≤ 1 / 4 := hstx1.trans hr
  have hsty_le : stPos y ≤ 1 / 4 := hsty1.trans hr
  have hDx_ge : dMin ≤ meanContact q (sPos x) (aPos x) (stPos x) C := by
    rw [meanContact_def]
    have h1 : 3 * c0 / 8 ≤ sPos x * C := by nlinarith [hC.1]
    have h2 : 0 ≤ aPos x * ca := mul_nonneg hax0 hca_pos.le
    have h3 : 0 ≤ stPos x * cr := mul_nonneg hstx0 hcr_pos.le
    dsimp only [dMin, sPos, aPos, stPos] at *
    linarith
  have hDy_ge : dMin ≤ meanContact q (sPos y) (aPos y) (stPos y) C := by
    rw [meanContact_def]
    have h1 : 3 * c0 / 8 ≤ sPos y * C := by nlinarith [hC.1]
    have h2 : 0 ≤ aPos y * ca := mul_nonneg hay0 hca_pos.le
    have h3 : 0 ≤ stPos y * cr := mul_nonneg hsty0 hcr_pos.le
    dsimp only [dMin, sPos, aPos, stPos] at *
    linarith
  have hDx_le : meanContact q (sPos x) (aPos x) (stPos x) C ≤ dMax := by
    dsimp [dMax, sPos, aPos, stPos] at *; rw [meanContact_def]; nlinarith [hC.2]
  have hDy_le : meanContact q (sPos y) (aPos y) (stPos y) C ≤ dMax := by
    dsimp [dMax, sPos, aPos, stPos] at *; rw [meanContact_def]; nlinarith [hC.2]
  have hDx_pos : 0 < meanContact q (sPos x) (aPos x) (stPos x) C :=
    lt_of_lt_of_le hdMin_pos hDx_ge
  have hDy_pos : 0 < meanContact q (sPos y) (aPos y) (stPos y) C :=
    lt_of_lt_of_le hdMin_pos hDy_ge
  set Nx := p.β * reducingFn p (stPos x) * aPos x * (aPos x * ca + stPos x * cr)
  set Ny := p.β * reducingFn p (stPos y) * aPos y * (aPos y * ca + stPos y * cr)
  have hAx_nn : 0 ≤ aPos x * ca + stPos x * cr :=
    add_nonneg (mul_nonneg hax0 hca_pos.le) (mul_nonneg hstx0 hcr_pos.le)
  have hAy_nn : 0 ≤ aPos y * ca + stPos y * cr :=
    add_nonneg (mul_nonneg hay0 hca_pos.le) (mul_nonneg hsty0 hcr_pos.le)
  have hNx_nn : 0 ≤ Nx := mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le
    (reducingFn_pos hp hstx0).le) hax0) hAx_nn
  have hNy_nn : 0 ≤ Ny := mul_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le
    (reducingFn_pos hp hsty0).le) hay0) hAy_nn
  have hNx_le : Nx ≤ nMax := by
    have hg := reducingFn_le_kappa hp hstx0
    have hA : aPos x * ca + stPos x * cr ≤ ca + cr :=
      add_le_add (mul_le_of_le_one_left hca_pos.le (by linarith))
        (mul_le_of_le_one_left hcr_pos.le (by linarith))
    have h1 : p.β * reducingFn p (stPos x) * aPos x ≤ p.β * p.κ := by
      have : p.β * reducingFn p (stPos x) * aPos x ≤ p.β * p.κ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg hp.beta_pos.le) (by linarith) hax0
          (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
      linarith
    dsimp [Nx, nMax]
    exact mul_le_mul h1 hA hAx_nn (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
  have hNy_le : Ny ≤ nMax := by
    have hg := reducingFn_le_kappa hp hsty0
    have hA : aPos y * ca + stPos y * cr ≤ ca + cr :=
      add_le_add (mul_le_of_le_one_left hca_pos.le (by linarith))
        (mul_le_of_le_one_left hcr_pos.le (by linarith))
    have h1 : p.β * reducingFn p (stPos y) * aPos y ≤ p.β * p.κ := by
      have : p.β * reducingFn p (stPos y) * aPos y ≤ p.β * p.κ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg hp.beta_pos.le) (by linarith) hay0
          (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
      linarith
    dsimp [Ny, nMax]
    exact mul_le_mul h1 hA hAy_nn (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
  have hds : |sPos x - sPos y| ≤ ‖x - y‖ :=
    (max_zero_sub_abs_le (x 0) (y 0)).trans (coord_sub_abs_le x y 0)
  have hda : |aPos x - aPos y| ≤ ‖x - y‖ :=
    (max_zero_sub_abs_le (x 1) (y 1)).trans (coord_sub_abs_le x y 1)
  have hdst : |stPos x - stPos y| ≤ ‖x - y‖ :=
    (max_zero_sub_abs_le (x 2) (y 2)).trans (coord_sub_abs_le x y 2)
  have hN_lip : |Nx - Ny| ≤ L_N * ‖x - y‖ := by
    have hg_lip := reducingFn_sub_abs_le hp hstx0 hsty0
    have hg_x := reducingFn_le_kappa hp hstx0
    have hsplit : Nx - Ny =
        p.β * reducingFn p (stPos x) *
          ((aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
            aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)) +
        p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
          (aPos y * (aPos y * ca + stPos y * cr)) := by
      dsimp [Nx, Ny]; ring
    rw [hsplit]
    have h1 : |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
        aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)| ≤
        (2 * ca + 2 * cr) * ‖x - y‖ := by
      have habs_inner : |(aPos x - aPos y) * ca + (stPos x - stPos y) * cr| ≤
          |aPos x - aPos y| * ca + |stPos x - stPos y| * cr := by
        calc
          |(aPos x - aPos y) * ca + (stPos x - stPos y) * cr|
              ≤ |(aPos x - aPos y) * ca| + |(stPos x - stPos y) * cr| := abs_add_le _ _
          _ = |aPos x - aPos y| * ca + |stPos x - stPos y| * cr := by
                rw [abs_mul, abs_mul, abs_of_pos hca_pos, abs_of_pos hcr_pos]
      have habs_outer : |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
          aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)| ≤
          |aPos x - aPos y| * (aPos x * ca + stPos x * cr) +
            aPos y * |(aPos x - aPos y) * ca + (stPos x - stPos y) * cr| := by
        calc
          |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
              aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)|
              ≤ |(aPos x - aPos y) * (aPos x * ca + stPos x * cr)| +
                  |aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)| := abs_add_le _ _
          _ = |aPos x - aPos y| * (aPos x * ca + stPos x * cr) +
                aPos y * |(aPos x - aPos y) * ca + (stPos x - stPos y) * cr| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hAx_nn, abs_of_nonneg hay0]
      have hA : aPos x * ca + stPos x * cr ≤ ca + cr :=
        add_le_add (mul_le_of_le_one_left hca_pos.le (by linarith))
          (mul_le_of_le_one_left hcr_pos.le (by linarith))
      have hay1' : aPos y ≤ 1 := by linarith
      have h1a : |aPos x - aPos y| * (aPos x * ca + stPos x * cr) ≤ ‖x - y‖ * (ca + cr) :=
        mul_le_mul hda hA hAx_nn (norm_nonneg _)
      have h1b : aPos y * |(aPos x - aPos y) * ca + (stPos x - stPos y) * cr| ≤
          1 * (‖x - y‖ * ca + ‖x - y‖ * cr) :=
        mul_le_mul hay1' (habs_inner.trans (add_le_add
          (mul_le_mul_of_nonneg_right hda hca_pos.le)
          (mul_le_mul_of_nonneg_right hdst hcr_pos.le))) (abs_nonneg _) zero_le_one
      calc
        |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
            aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)|
            ≤ |aPos x - aPos y| * (aPos x * ca + stPos x * cr) +
                aPos y * |(aPos x - aPos y) * ca + (stPos x - stPos y) * cr| := habs_outer
        _ ≤ ‖x - y‖ * (ca + cr) + 1 * (‖x - y‖ * ca + ‖x - y‖ * cr) := add_le_add h1a h1b
        _ = (2 * ca + 2 * cr) * ‖x - y‖ := by ring
    have h2 : |p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
        (aPos y * (aPos y * ca + stPos y * cr))| ≤
        (p.β * p.κ * p.ν * (ca + cr)) * ‖x - y‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hp.beta_pos,
        abs_of_nonneg (mul_nonneg hay0 hAy_nn)]
      have hA1 : aPos y * ca + stPos y * cr ≤ ca + cr :=
        add_le_add (mul_le_of_le_one_left hca_pos.le (by linarith))
          (mul_le_of_le_one_left hcr_pos.le (by linarith))
      have hA : aPos y * (aPos y * ca + stPos y * cr) ≤ ca + cr :=
        (mul_le_mul_of_nonneg_left hA1 hay0).trans
          (mul_le_of_le_one_left (add_pos hca_pos hcr_pos).le (by linarith))
      have hg_lip' : |reducingFn p (stPos x) - reducingFn p (stPos y)| ≤ p.κ * p.ν * ‖x - y‖ :=
        hg_lip.trans (mul_le_mul_of_nonneg_left hdst (mul_nonneg hp.kappa_pos.le hp.nu_nonneg))
      have h2a : p.β * |reducingFn p (stPos x) - reducingFn p (stPos y)| ≤
          p.β * (p.κ * p.ν * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hg_lip' hp.beta_pos.le
      have h2b : p.β * |reducingFn p (stPos x) - reducingFn p (stPos y)| *
          (aPos y * (aPos y * ca + stPos y * cr)) ≤
          p.β * (p.κ * p.ν * ‖x - y‖) * (ca + cr) :=
        mul_le_mul h2a hA (mul_nonneg hay0 hAy_nn)
          (mul_nonneg hp.beta_pos.le
            (mul_nonneg (mul_nonneg hp.kappa_pos.le hp.nu_nonneg) (norm_nonneg _)))
      calc
        p.β * |reducingFn p (stPos x) - reducingFn p (stPos y)| *
            (aPos y * (aPos y * ca + stPos y * cr))
            ≤ p.β * (p.κ * p.ν * ‖x - y‖) * (ca + cr) := h2b
        _ = (p.β * p.κ * p.ν * (ca + cr)) * ‖x - y‖ := by ring
    have habs_all : |p.β * reducingFn p (stPos x) *
          ((aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
            aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)) +
        p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
          (aPos y * (aPos y * ca + stPos y * cr))| ≤
        p.β * reducingFn p (stPos x) *
          |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
            aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)| +
        |p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
          (aPos y * (aPos y * ca + stPos y * cr))| := by
      calc
        |p.β * reducingFn p (stPos x) *
              ((aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
                aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)) +
            p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
              (aPos y * (aPos y * ca + stPos y * cr))|
            ≤ |p.β * reducingFn p (stPos x) *
                  ((aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
                    aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr))| +
                |p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
                  (aPos y * (aPos y * ca + stPos y * cr))| := abs_add_le _ _
        _ = p.β * reducingFn p (stPos x) *
              |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
                aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)| +
            |p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
              (aPos y * (aPos y * ca + stPos y * cr))| := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hstx0).le)]
    have hterm1 : p.β * reducingFn p (stPos x) *
        |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
          aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)| ≤
        p.β * p.κ * ((2 * ca + 2 * cr) * ‖x - y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg_x hp.beta_pos.le) h1 (abs_nonneg _)
        (mul_nonneg hp.beta_pos.le hp.kappa_pos.le)
    calc
      |p.β * reducingFn p (stPos x) *
            ((aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
              aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)) +
          p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
            (aPos y * (aPos y * ca + stPos y * cr))|
          ≤ p.β * reducingFn p (stPos x) *
              |(aPos x - aPos y) * (aPos x * ca + stPos x * cr) +
                aPos y * ((aPos x - aPos y) * ca + (stPos x - stPos y) * cr)| +
            |p.β * (reducingFn p (stPos x) - reducingFn p (stPos y)) *
              (aPos y * (aPos y * ca + stPos y * cr))| := habs_all
      _ ≤ p.β * p.κ * ((2 * ca + 2 * cr) * ‖x - y‖) + (p.β * p.κ * p.ν * (ca + cr)) * ‖x - y‖ :=
          add_le_add hterm1 h2
      _ = L_N * ‖x - y‖ := by dsimp [L_N]; ring
  have hD_lip : |meanContact q (sPos x) (aPos x) (stPos x) C -
      meanContact q (sPos y) (aPos y) (stPos y) C| ≤ (c0 + ca + cr) * ‖x - y‖ := by
    rw [meanContact_def, meanContact_def]
    have heq : sPos x * C + aPos x * ca + stPos x * cr -
        (sPos y * C + aPos y * ca + stPos y * cr) =
        (sPos x - sPos y) * C + (aPos x - aPos y) * ca + (stPos x - stPos y) * cr := by ring
    rw [heq]
    have hC_nn : 0 ≤ C := by linarith [hC.1]
    have habs1 : |(sPos x - sPos y) * C + (aPos x - aPos y) * ca| ≤
        |sPos x - sPos y| * C + |aPos x - aPos y| * ca := by
      calc
        |(sPos x - sPos y) * C + (aPos x - aPos y) * ca|
            ≤ |(sPos x - sPos y) * C| + |(aPos x - aPos y) * ca| := abs_add_le _ _
        _ = |sPos x - sPos y| * C + |aPos x - aPos y| * ca := by
              rw [abs_mul, abs_mul, abs_of_nonneg hC_nn, abs_of_pos hca_pos]
    have habs : |(sPos x - sPos y) * C + (aPos x - aPos y) * ca + (stPos x - stPos y) * cr| ≤
        |sPos x - sPos y| * C + |aPos x - aPos y| * ca + |stPos x - stPos y| * cr := by
      calc
        |(sPos x - sPos y) * C + (aPos x - aPos y) * ca + (stPos x - stPos y) * cr|
            ≤ |(sPos x - sPos y) * C + (aPos x - aPos y) * ca| + |(stPos x - stPos y) * cr| :=
              abs_add_le _ _
        _ = |(sPos x - sPos y) * C + (aPos x - aPos y) * ca| + |stPos x - stPos y| * cr := by
              rw [abs_mul, abs_of_pos hcr_pos]
        _ ≤ |sPos x - sPos y| * C + |aPos x - aPos y| * ca + |stPos x - stPos y| * cr :=
              add_le_add habs1 le_rfl
    have h1 : |sPos x - sPos y| * C ≤ ‖x - y‖ * c0 :=
      mul_le_mul hds hC.2 hC_nn (norm_nonneg _)
    have h2 : |aPos x - aPos y| * ca ≤ ‖x - y‖ * ca :=
      mul_le_mul_of_nonneg_right hda hca_pos.le
    have h3 : |stPos x - stPos y| * cr ≤ ‖x - y‖ * cr :=
      mul_le_mul_of_nonneg_right hdst hcr_pos.le
    calc
      |(sPos x - sPos y) * C + (aPos x - aPos y) * ca + (stPos x - stPos y) * cr|
          ≤ |sPos x - sPos y| * C + |aPos x - aPos y| * ca + |stPos x - stPos y| * cr := habs
      _ ≤ ‖x - y‖ * c0 + ‖x - y‖ * ca + ‖x - y‖ * cr := add_le_add (add_le_add h1 h2) h3
      _ = (c0 + ca + cr) * ‖x - y‖ := by ring
  have hD2_lip : |(meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
      (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| ≤ L_D2 * ‖x - y‖ := by
    have heq : (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
        (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 =
        (meanContact q (sPos x) (aPos x) (stPos x) C -
          meanContact q (sPos y) (aPos y) (stPos y) C) *
        (meanContact q (sPos x) (aPos x) (stPos x) C +
          meanContact q (sPos y) (aPos y) (stPos y) C) := by ring
    rw [heq, abs_mul, abs_of_pos (add_pos hDx_pos hDy_pos)]
    have hsum_le : meanContact q (sPos x) (aPos x) (stPos x) C +
        meanContact q (sPos y) (aPos y) (stPos y) C ≤ 2 * dMax :=
      (add_le_add hDx_le hDy_le).trans_eq (by ring)
    have hc_sum_nn : 0 ≤ c0 + ca + cr := add_nonneg (add_nonneg hc0_pos.le hca_pos.le) hcr_pos.le
    calc
      |meanContact q (sPos x) (aPos x) (stPos x) C -
            meanContact q (sPos y) (aPos y) (stPos y) C| *
          (meanContact q (sPos x) (aPos x) (stPos x) C +
            meanContact q (sPos y) (aPos y) (stPos y) C)
          ≤ ((c0 + ca + cr) * ‖x - y‖) * (2 * dMax) :=
            mul_le_mul hD_lip hsum_le (add_pos hDx_pos hDy_pos).le
              (mul_nonneg hc_sum_nn (norm_nonneg _))
      _ = L_D2 * ‖x - y‖ := by dsimp [L_D2]; ring
  have hfrac_le : Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 ≤ M_frac :=
    div_le_div₀ hnMax_pos.le hNx_le (sq_pos_of_pos hdMin_pos) (sq_le_sq' (by linarith) hDx_ge)
  have hfrac_lip : |Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
      Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| ≤ L_frac * ‖x - y‖ := by
    rw [div_sub_div _ _ (pow_ne_zero 2 hDx_pos.ne') (pow_ne_zero 2 hDy_pos.ne')]
    have hden_ge : dMin ^ 4 ≤ (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 *
        (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 := by
      have hmul : dMin ^ 2 * dMin ^ 2 ≤ (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 *
          (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 :=
        mul_le_mul (sq_le_sq' (by linarith) hDx_ge) (sq_le_sq' (by linarith) hDy_ge)
          (sq_nonneg dMin) (sq_nonneg _)
      calc
        dMin ^ 4 = dMin ^ 2 * dMin ^ 2 := by ring
        _ ≤ (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 *
            (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 := hmul
    have hnum_le : |Nx * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
        (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 * Ny| ≤
        (L_N * dMax ^ 2 + nMax * L_D2) * ‖x - y‖ := by
      have heq : Nx * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
          (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 * Ny =
          (Nx - Ny) * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 +
          Ny * ((meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
            (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) := by ring
      rw [heq]
      have hD2y_nn : 0 ≤ (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 := sq_nonneg _
      have habs : |(Nx - Ny) * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 +
          Ny * ((meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
            (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)| ≤
          |Nx - Ny| * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 +
            Ny * |(meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
              (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| := by
        calc
          |(Nx - Ny) * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 +
              Ny * ((meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
                (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)|
              ≤ |(Nx - Ny) * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| +
                  |Ny * ((meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
                    (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)| := abs_add_le _ _
          _ = |Nx - Ny| * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 +
                Ny * |(meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
                  (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| := by
                rw [abs_mul, abs_of_nonneg hD2y_nn, abs_mul, abs_of_nonneg hNy_nn,
                  abs_sub_comm (meanContact q (sPos y) (aPos y) (stPos y) C ^ 2)]
      have h1 : |Nx - Ny| * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 ≤
          (L_N * ‖x - y‖) * dMax ^ 2 :=
        mul_le_mul hN_lip (sq_le_sq' (by linarith) hDy_le) (sq_nonneg _)
          (mul_nonneg hLN_pos.le (norm_nonneg _))
      have h2 : Ny * |(meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
          (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| ≤ nMax * (L_D2 * ‖x - y‖) :=
        mul_le_mul hNy_le hD2_lip (abs_nonneg _) hnMax_pos.le
      calc
        |(Nx - Ny) * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 +
            Ny * ((meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
              (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)|
            ≤ |Nx - Ny| * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 +
                Ny * |(meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
                  (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| := habs
        _ ≤ (L_N * ‖x - y‖) * dMax ^ 2 + nMax * (L_D2 * ‖x - y‖) := add_le_add h1 h2
        _ = (L_N * dMax ^ 2 + nMax * L_D2) * ‖x - y‖ := by ring
    have hb_num : 0 ≤ (L_N * dMax ^ 2 + nMax * L_D2) * ‖x - y‖ :=
      mul_nonneg (add_nonneg (mul_nonneg hLN_pos.le (sq_nonneg dMax))
        (mul_nonneg hnMax_pos.le hLD2_pos.le)) (norm_nonneg _)
    rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hDx_pos) (sq_pos_of_pos hDy_pos))]
    calc
      |Nx * (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2 -
          (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 * Ny| /
          ((meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 *
            (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2)
          ≤ (L_N * dMax ^ 2 + nMax * L_D2) * ‖x - y‖ / dMin ^ 4 :=
            div_le_div₀ hb_num hnum_le (pow_pos hdMin_pos 4) hden_ge
      _ = L_frac * ‖x - y‖ := by dsimp [L_frac]; ring
  have hC_icc0 : C ∈ Set.Icc 0 c0 := ⟨by linarith [hC.1], hC.2⟩
  have hexp_x_le : Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (forceOfAddiction_nonneg hp hq hC_icc0.1 (by linarith) hax0 hstx0))
  have hexp_y_le : Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (forceOfAddiction_nonneg hp hq hC_icc0.1 (by linarith) hay0 hsty0))
  have hexp_lip : |Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
      Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))| ≤ L_pa * ‖x - y‖ := by
    have h1 := hL_pa hr hx hy C hC_icc0
    rw [addictionProb_def, addictionProb_def] at h1
    have heq : 1 - Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
        (1 - Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))) =
        Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) -
          Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) := by ring
    rwa [heq, abs_sub_comm] at h1
  have hLx_eq : addictionProbIntervalLipschitz p q C (sPos x) (aPos x) (stPos x) =
      Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) *
        (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) := by
    rw [addictionProbIntervalLipschitz_def]
  have hLy_eq : addictionProbIntervalLipschitz p q C (sPos y) (aPos y) (stPos y) =
      Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
        (Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2) := by
    rw [addictionProbIntervalLipschitz_def]
  refine ⟨?_, ?_⟩
  · rw [hLx_eq, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hNx_nn (sq_nonneg _)))]
    calc
      Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) *
          (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)
          ≤ 1 * M_frac :=
            mul_le_mul hexp_x_le hfrac_le (div_nonneg hNx_nn (sq_nonneg _)) zero_le_one
      _ = M_frac := one_mul _
  · rw [hLx_eq, hLy_eq]
    have hsplit : Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) *
          (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) -
        Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
          (Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2) =
        Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
          (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
            Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2) +
        (Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
          Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))) *
          (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) := by ring
    rw [hsplit]
    have habs : |Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
          (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
            Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2) +
        (Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
          Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))) *
          (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)| ≤
        Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
          |Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
            Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| +
        |Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
          Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))| *
          (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) := by
      calc
        |Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
              (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
                Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2) +
            (Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
              Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))) *
              (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)|
            ≤ |Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
                  (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
                    Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2)| +
                |(Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
                  Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))) *
                  (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)| := abs_add_le _ _
        _ = Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
              |Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
                Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| +
            |Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
              Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))| *
              (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                abs_of_nonneg (div_nonneg hNx_nn (sq_nonneg _))]
    have h1 : Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
        |Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
          Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| ≤ 1 * (L_frac * ‖x - y‖) :=
      mul_le_mul hexp_y_le hfrac_lip (abs_nonneg _) zero_le_one
    have h2 : |Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
        Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))| *
        (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) ≤
        (L_pa * ‖x - y‖) * M_frac :=
      mul_le_mul hexp_lip hfrac_le (div_nonneg hNx_nn (sq_nonneg _))
        (mul_nonneg hL_pa_nn (norm_nonneg _))
    calc
      |Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
            (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
              Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2) +
          (Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
            Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))) *
            (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2)|
          ≤ Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y)) *
              |Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2 -
                Ny / (meanContact q (sPos y) (aPos y) (stPos y) C) ^ 2| +
            |Real.exp (-forceOfAddiction p q C (sPos x) (aPos x) (stPos x)) -
              Real.exp (-forceOfAddiction p q C (sPos y) (aPos y) (stPos y))| *
              (Nx / (meanContact q (sPos x) (aPos x) (stPos x) C) ^ 2) := habs
      _ ≤ 1 * (L_frac * ‖x - y‖) + (L_pa * ‖x - y‖) * M_frac := add_le_add h1 h2
      _ = (L_frac + L_pa * M_frac) * ‖x - y‖ := by ring


end Papers.arxiv_2607_00421

end
