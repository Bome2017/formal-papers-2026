module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Hayat, Nathan Lichtlé, "Exponential
   stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov
   function", arXiv:2603.06411 (v1), https://arxiv.org/abs/2603.06411v1, DOI:
   https://doi.org/10.1109/TAC.2025.3644127. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06411.System

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise Positivity of `Q(x)` and `L²` Norm Equivalence of `W(y)`

This module formalizes Proposition 4.1 (1) of Hayat and Lichtlé
(`arXiv:2603.06411v1`), proving uniform upper and lower diagonal bounds for the Lyapunov weight
matrix `Q(x)` for small viscosity `μ` and the resulting equivalence of the quadratic Lyapunov
functional `W(y) = ∫₀ᴸ y(x)ᵀ Q(x) y(x) dx` with the squared `L²((0, L); ℝ²)` norm.

## Main declarations

* `lyapWeightQ_bounds`, `lyapWeightQ_bounds_of_deriv_nonneg`: uniform positive-definiteness bounds
  `g / 2 ≤ Q(x) 0 0 ≤ 2 g` and `H₀ / 2 ≤ Q(x) 1 1 ≤ 4 H₀` on `[0, L]` for small viscosity `μ`.
* `lyapWeightQ_quad_bounds`: pointwise quadratic form bounds `c₁ ‖w‖² ≤ wᵀ Q(x) w ≤ c₂ ‖w‖²`.
* `lyapFunctional_l2_equiv`, `lyapFunctional_lp_equiv`: equivalence of the quadratic Lyapunov
  functional `W(y)` with the squared `L²((0, L); ℝ²)` norm (Proposition 4.1 (1)).

## Source correspondence

* Section 4, Proposition 4.1 (1): `lyapWeightQ_bounds`,
  `lyapWeightQ_bounds_of_deriv_nonneg`, `lyapFunctional_l2_equiv`, `lyapFunctional_lp_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Interval Topology

namespace Papers.arxiv_2603_06411

/-! ## Proposition 4.1 (1): Pointwise Positivity of `Q(x)` and `L²` Norm Equivalence -/

private lemma lyapWeightQ_diag_eq (g μ : ℝ) (Hstar Vstar : ℝ → ℝ) (x : ℝ) :
    (lyapWeightQ g μ Hstar Vstar x) 0 0 =
        g + g * μ - 4 * μ * (1 + μ) * deriv Vstar x / Hstar x ∧
      (lyapWeightQ g μ Hstar Vstar x) 1 1 = (1 + μ) * Hstar x := by
  refine ⟨?_, ?_⟩
  · simp only [lyapWeightQ_def, lyapTildeQ1_def, Matrix.of_apply, Matrix.cons_val_zero]; ring
  · simp only [lyapWeightQ_def, lyapTildeQ2_def, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

private lemma lyapWeightQ_pert_bound {g H₀ μ C_Vx1 Hx dV : ℝ}
    (hH₀ : 0 < H₀) (hμ : 0 < μ) (hC : 0 < C_Vx1)
    (hH_lo : H₀ / 2 ≤ Hx) (hdV_nn : 0 ≤ dV) (hdV : dV ≤ C_Vx1 * μ)
    (hμ_one : μ ≤ 1) (hμ_gH : μ ≤ g * H₀ / (16 * (C_Vx1 + 1))) :
    4 * μ * (1 + μ) * dV / Hx ≤ g * μ := by
  have h1 : 4 * μ * (1 + μ) * dV / Hx ≤ 4 * μ * 2 * (C_Vx1 * μ) / (H₀ / 2) :=
    div_le_div₀ (by positivity)
      (mul_le_mul (by nlinarith only [hμ, hμ_one]) hdV hdV_nn (by positivity))
      (by positivity) hH_lo
  have h2 : μ * (16 * (C_Vx1 + 1)) ≤ g * H₀ := (le_div_iff₀ (by positivity)).mp hμ_gH
  have h4 : 16 * C_Vx1 * μ / H₀ ≤ g := (div_le_iff₀ hH₀).mpr (by nlinarith only [h2, hμ])
  calc 4 * μ * (1 + μ) * dV / Hx ≤ 4 * μ * 2 * (C_Vx1 * μ) / (H₀ / 2) := h1
    _ = (16 * C_Vx1 * μ / H₀) * μ := by ring
    _ ≤ g * μ := mul_le_mul_of_nonneg_right h4 hμ.le

/-- Pointwise upper and lower diagonal bounds for `lyapWeightQ` when `μ ≤ min (1 / 2)
(g H₀ / (16 (C_Vx1 + 1)))` and `|V*_x(x)| ≤ C_Vx1 μ`. -/
theorem lyapWeightQ_bounds {g H₀ μ C_Vx1 : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hg : 0 < g) (hH₀ : 0 < H₀) (hμ : 0 < μ) (hC : 0 < C_Vx1)
    (hH_lo : H₀ / 2 ≤ Hstar x) (hH_hi : Hstar x ≤ 2 * H₀)
    (hdV : |deriv Vstar x| ≤ C_Vx1 * μ)
    (hμ_ub : μ ≤ min (1 / 2) (g * H₀ / (16 * (C_Vx1 + 1)))) :
    g / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 0 0 ∧
      (lyapWeightQ g μ Hstar Vstar x) 0 0 ≤ 2 * g ∧
      H₀ / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 1 1 ∧
      (lyapWeightQ g μ Hstar Vstar x) 1 1 ≤ 4 * H₀ := by
  have hμ_half : μ ≤ 1 / 2 := le_trans hμ_ub (min_le_left _ _)
  have hH_pos : 0 < Hstar x := by linarith only [hH₀, hH_lo]
  obtain ⟨hq00, hq11⟩ := lyapWeightQ_diag_eq g μ Hstar Vstar x
  have hpert_abs : |4 * μ * (1 + μ) * deriv Vstar x / Hstar x| ≤ g * μ := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos hμ, abs_of_pos (by linarith only [hμ]), abs_of_pos hH_pos]
    exact lyapWeightQ_pert_bound hH₀ hμ hC hH_lo (abs_nonneg _) hdV
      (by linarith only [hμ_half]) (le_trans hμ_ub (min_le_right _ _))
  have hpert := abs_le.mp hpert_abs
  refine ⟨by linarith only [hq00, hpert.2, hg], by nlinarith only [hq00, hpert.1, hg, hμ, hμ_half],
    by nlinarith only [hq11, hH_lo, hH₀, hμ], by nlinarith only [hq11, hH_hi, hH₀, hμ, hμ_half]⟩

/-- Pointwise upper and lower diagonal bounds for `lyapWeightQ` when `0 ≤ V*_x(x)`,
`|V*_x(x)| ≤ C_Vx1 μ`, and `μ ≤ min 1 (g H₀ / (16 (C_Vx1 + 1)))`. -/
theorem lyapWeightQ_bounds_of_deriv_nonneg {g H₀ μ C_Vx1 : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hg : 0 < g) (hH₀ : 0 < H₀) (hμ : 0 < μ) (hC : 0 < C_Vx1)
    (hH_lo : H₀ / 2 ≤ Hstar x) (hH_hi : Hstar x ≤ 2 * H₀)
    (hdV_nn : 0 ≤ deriv Vstar x) (hdV : |deriv Vstar x| ≤ C_Vx1 * μ)
    (hμ_ub : μ ≤ min 1 (g * H₀ / (16 * (C_Vx1 + 1)))) :
    g / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 0 0 ∧
      (lyapWeightQ g μ Hstar Vstar x) 0 0 ≤ 2 * g ∧
      H₀ / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 1 1 ∧
      (lyapWeightQ g μ Hstar Vstar x) 1 1 ≤ 4 * H₀ := by
  have hμ_one : μ ≤ 1 := le_trans hμ_ub (min_le_left _ _)
  have hH_pos : 0 < Hstar x := by linarith only [hH₀, hH_lo]
  obtain ⟨hq00, hq11⟩ := lyapWeightQ_diag_eq g μ Hstar Vstar x
  have hpert_nn : 0 ≤ 4 * μ * (1 + μ) * deriv Vstar x / Hstar x := by positivity
  have hpert_ub := lyapWeightQ_pert_bound hH₀ hμ hC hH_lo hdV_nn (abs_le.mp hdV).2
    hμ_one (le_trans hμ_ub (min_le_right _ _))
  refine ⟨by linarith only [hq00, hpert_ub, hg], by nlinarith only [hq00, hpert_nn, hg, hμ, hμ_one],
    by nlinarith only [hq11, hH_lo, hH₀, hμ], by nlinarith only [hq11, hH_hi, hH₀, hμ, hμ_one]⟩

/-- Pointwise quadratic form bounds `c₁ ‖w‖² ≤ wᵀ Q(x) w ≤ c₂ ‖w‖²` from diagonal entry bounds. -/
theorem lyapWeightQ_quad_bounds {g H₀ μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hq00_lo : g / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 0 0)
    (hq00_hi : (lyapWeightQ g μ Hstar Vstar x) 0 0 ≤ 2 * g)
    (hq11_lo : H₀ / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 1 1)
    (hq11_hi : (lyapWeightQ g μ Hstar Vstar x) 1 1 ≤ 4 * H₀)
    (w : EuclideanSpace ℝ (Fin 2)) :
    let c₁ := min (g / 2) (H₀ / 2)
    let c₂ := max (2 * g) (4 * H₀)
    c₁ * ‖w‖ ^ 2 ≤ dotProduct w.ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec w.ofLp) ∧
      dotProduct w.ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec w.ofLp) ≤ c₂ * ‖w‖ ^ 2 := by
  dsimp only
  have hnorm : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hquad : dotProduct w.ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec w.ofLp) =
      (lyapWeightQ g μ Hstar Vstar x) 0 0 * w 0 ^ 2 +
        (lyapWeightQ g μ Hstar Vstar x) 1 1 * w 1 ^ 2 := by
    simp only [lyapWeightQ_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hnorm, hquad]
  have hc1_0 := le_trans (min_le_left (g / 2) (H₀ / 2)) hq00_lo
  have hc1_1 := le_trans (min_le_right (g / 2) (H₀ / 2)) hq11_lo
  have hc2_0 := le_trans hq00_hi (le_max_left (2 * g) (4 * H₀))
  have hc2_1 := le_trans hq11_hi (le_max_right (2 * g) (4 * H₀))
  have hw0 : 0 ≤ w 0 ^ 2 := sq_nonneg _
  have hw1 : 0 ≤ w 1 ^ 2 := sq_nonneg _
  exact ⟨by nlinarith only [hc1_0, hc1_1, hw0, hw1], by nlinarith only [hc2_0, hc2_1, hw0, hw1]⟩

private lemma lyapWeightQ_diag_continuousOn {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {s : Set ℝ}
    (hH_cont : ContinuousOn Hstar s) (hH_ne : ∀ x ∈ s, Hstar x ≠ 0)
    (hdV_cont : ContinuousOn (deriv Vstar) s) :
    ContinuousOn (fun x ↦ (lyapWeightQ g μ Hstar Vstar x) 0 0) s ∧
      ContinuousOn (fun x ↦ (lyapWeightQ g μ Hstar Vstar x) 1 1) s := by
  refine ⟨?_, ?_⟩
  · have : (fun x ↦ (lyapWeightQ g μ Hstar Vstar x) 0 0) =
        fun x ↦ g + μ * (g - 4 * (1 + μ) * deriv Vstar x / Hstar x) := by
      ext x; simp [lyapWeightQ_def, lyapTildeQ1_def]
    rw [this]
    exact continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.sub
        ((continuousOn_const.mul hdV_cont).div hH_cont hH_ne)))
  · have : (fun x ↦ (lyapWeightQ g μ Hstar Vstar x) 1 1) = fun x ↦ Hstar x + μ * Hstar x := by
      ext x; simp [lyapWeightQ_def, lyapTildeQ2_def]
    rw [this]; exact hH_cont.add (continuousOn_const.mul hH_cont)

private lemma lyapWeightQ_quad_eq_diag (g μ : ℝ) (Hstar Vstar : ℝ → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (fun x ↦ dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp)) =
      fun x ↦ (lyapWeightQ g μ Hstar Vstar x) 0 0 * y x 0 ^ 2 +
        (lyapWeightQ g μ Hstar Vstar x) 1 1 * y x 1 ^ 2 := by
  ext x
  simp only [lyapWeightQ_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma intervalIntegral_pos_of_continuousOn_Icc {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 L))
    (hf_nn : ∀ x ∈ Icc 0 L, 0 ≤ f x) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 L) (hfx₀ : 0 < f x₀) :
    0 < ∫ x in (0 : ℝ)..L, f x := by
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp ((hf_cont x₀ hx₀).eventually (lt_mem_nhds hfx₀))
  let r := min (L / 2) (δ / 2)
  have hr_pos : 0 < r := by positivity
  let a := max 0 (x₀ - r)
  let b := min L (x₀ + r)
  have ha_ge : 0 ≤ a := le_max_left _ _
  have hb_le : b ≤ L := min_le_left _ _
  have hab : a < b := by
    dsimp [a, b]
    exact max_lt (lt_min hL (by linarith only [hx₀.1, hr_pos]))
      (lt_min (by linarith only [hx₀.2, hr_pos]) (by linarith only [hr_pos]))
  have hIoo_pos : ∀ x ∈ Ioo a b, 0 < f x := by
    intro x hx
    refine hball ⟨?_, ⟨le_trans ha_ge hx.1.le, le_trans hx.2.le hb_le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hx1 : x₀ - r < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    have hx2 : x < x₀ + r := lt_of_lt_of_le hx.2 (min_le_right _ _)
    have hr_le : r ≤ δ / 2 := min_le_right _ _
    constructor <;> linarith only [hx1, hx2, hr_le, hδ_pos]
  let m := (a + b) / 2
  have hm_lo : a < m := by dsimp [m]; linarith only [hab]
  have hm_hi : m < b := by dsimp [m]; linarith only [hab]
  have hm_mem : m ∈ Ioo a b := ⟨hm_lo, hm_hi⟩
  have hfm_pos : 0 < f m := hIoo_pos m hm_mem
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp
      ((hf_cont m ⟨le_trans ha_ge hm_lo.le, le_trans hm_hi.le hb_le⟩).eventually
        (lt_mem_nhds (half_lt_self hfm_pos)))
  let ρ := min ((b - a) / 4) (δ₁ / 2)
  have hρ_pos : 0 < ρ := by positivity
  let a' := m - ρ
  let b' := m + ρ
  have ha'_ge : 0 ≤ a' := by
    have : ρ ≤ (b - a) / 4 := min_le_left _ _
    dsimp [a', m]; linarith only [ha_ge, hab, this]
  have hb'_le : b' ≤ L := by
    have : ρ ≤ (b - a) / 4 := min_le_left _ _
    dsimp [b', m]; linarith only [hb_le, hab, this]
  have ha'b' : a' < b' := by dsimp [a', b']; linarith only [hρ_pos]
  have hf_ge_on : ∀ x ∈ Icc a' b', f m / 2 ≤ f x := by
    intro x hx
    have hx_sub : x ∈ Icc a b := by
      have : ρ ≤ (b - a) / 4 := min_le_left _ _
      dsimp [a', b', m] at hx; constructor <;> linarith only [hx.1, hx.2, hab, this]
    have hlt := hball₁ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : ρ ≤ δ₁ / 2 := min_le_right _ _
      dsimp [a', b'] at hx; constructor <;> linarith only [hx.1, hx.2, this, hδ₁_pos],
      ⟨le_trans ha_ge hx_sub.1, le_trans hx_sub.2 hb_le⟩⟩
    exact hlt.le
  have hint_f : IntervalIntegrable f volume 0 L := hf_cont.intervalIntegrable_of_Icc hL.le
  have h0_a' : 0 ≤ ∫ x in (0 : ℝ)..a', f x :=
    intervalIntegral.integral_nonneg ha'_ge fun x hx ↦
      hf_nn x ⟨hx.1, le_trans hx.2 (le_trans ha'b'.le hb'_le)⟩
  have hb'_L : 0 ≤ ∫ x in b'..L, f x :=
    intervalIntegral.integral_nonneg hb'_le fun x hx ↦
      hf_nn x ⟨le_trans ha'_ge (le_trans ha'b'.le hx.1), hx.2⟩
  have ha'_b' : (f m / 2) * (b' - a') ≤ ∫ x in a'..b', f x := by
    have hconst : ∫ _ in a'..b', (f m / 2) = (f m / 2) * (b' - a') := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    have hsub_ab : [[a', b']] ⊆ [[(0 : ℝ), L]] := by
      rw [uIcc_of_le ha'b'.le, uIcc_of_le hL.le]
      exact Icc_subset_Icc ha'_ge hb'_le
    exact intervalIntegral.integral_mono_on ha'b'.le
      (continuous_const.intervalIntegrable a' b') (hint_f.mono_set hsub_ab) hf_ge_on
  have hsub_0a' : [[(0 : ℝ), a']] ⊆ [[(0 : ℝ), L]] := by
    rw [uIcc_of_le ha'_ge, uIcc_of_le hL.le]
    exact Icc_subset_Icc le_rfl (le_trans ha'b'.le hb'_le)
  have hsub_a'L : [[a', L]] ⊆ [[(0 : ℝ), L]] := by
    rw [uIcc_of_le (le_trans ha'b'.le hb'_le), uIcc_of_le hL.le]
    exact Icc_subset_Icc ha'_ge le_rfl
  have hsub_a'b' : [[a', b']] ⊆ [[(0 : ℝ), L]] := by
    rw [uIcc_of_le ha'b'.le, uIcc_of_le hL.le]
    exact Icc_subset_Icc ha'_ge hb'_le
  have hsub_b'L : [[b', L]] ⊆ [[(0 : ℝ), L]] := by
    rw [uIcc_of_le hb'_le, uIcc_of_le hL.le]
    exact Icc_subset_Icc (le_trans ha'_ge ha'b'.le) le_rfl
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_f.mono_set hsub_0a') (hint_f.mono_set hsub_a'L)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_f.mono_set hsub_a'b') (hint_f.mono_set hsub_b'L)
  have hpos_mid : 0 < (f m / 2) * (b' - a') := mul_pos (half_pos hfm_pos) (sub_pos.mpr ha'b')
  linarith only [hsplit1, hsplit2, h0_a', hb'_L, ha'_b', hpos_mid]

/-- Equivalence of the quadratic Lyapunov functional `W(y)` with the squared `L²((0, L); ℝ²)`
norm on continuous states (Proposition 4.1 (1)). -/
theorem lyapFunctional_l2_equiv {L g H₀ μ C_Vx1 : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hH₀ : 0 < H₀) (hμ : 0 < μ) (hC : 0 < C_Vx1)
    (hH_cont : ContinuousOn Hstar (Icc 0 L)) (hdV_cont : ContinuousOn (deriv Vstar) (Icc 0 L))
    (hH_lo : ∀ x ∈ Icc 0 L, H₀ / 2 ≤ Hstar x)
    (hH_hi : ∀ x ∈ Icc 0 L, Hstar x ≤ 2 * H₀)
    (hdV_nn : ∀ x ∈ Icc 0 L, 0 ≤ deriv Vstar x)
    (hdV : ∀ x ∈ Icc 0 L, |deriv Vstar x| ≤ C_Vx1 * μ)
    (hμ_ub : μ ≤ min 1 (g * H₀ / (16 * (C_Vx1 + 1)))) :
    let c₁ := min (g / 2) (H₀ / 2)
    let c₂ := max (2 * g) (4 * H₀)
    0 < c₁ ∧ 0 < c₂ ∧
      (∀ x ∈ Icc 0 L,
        g / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 0 0 ∧
        (lyapWeightQ g μ Hstar Vstar x) 0 0 ≤ 2 * g ∧
        H₀ / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 1 1 ∧
        (lyapWeightQ g μ Hstar Vstar x) 1 1 ≤ 4 * H₀) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn y (Icc 0 L) →
        c₁ * ∫ x in (0 : ℝ)..L, ‖y x‖ ^ 2 ≤ lyapFunctional L g μ Hstar Vstar y ∧
        lyapFunctional L g μ Hstar Vstar y ≤ c₂ * ∫ x in (0 : ℝ)..L, ‖y x‖ ^ 2 ∧
        ((∃ x₀ ∈ Icc 0 L, y x₀ ≠ 0) → 0 < lyapFunctional L g μ Hstar Vstar y)) := by
  dsimp only
  set c₁ := min (g / 2) (H₀ / 2)
  set c₂ := max (2 * g) (4 * H₀)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hQ_bds : ∀ x ∈ Icc 0 L,
      g / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 0 0 ∧
      (lyapWeightQ g μ Hstar Vstar x) 0 0 ≤ 2 * g ∧
      H₀ / 2 ≤ (lyapWeightQ g μ Hstar Vstar x) 1 1 ∧
      (lyapWeightQ g μ Hstar Vstar x) 1 1 ≤ 4 * H₀ := fun x hx ↦
    lyapWeightQ_bounds_of_deriv_nonneg hg hH₀ hμ hC (hH_lo x hx) (hH_hi x hx)
      (hdV_nn x hx) (hdV x hx) hμ_ub
  obtain ⟨hq00_c, hq11_c⟩ := lyapWeightQ_diag_continuousOn (g := g) (μ := μ) hH_cont
    (fun x hx ↦ by have := hH_lo x hx; linarith only [hH₀, this]) hdV_cont
  refine ⟨hc₁, hc₂, hQ_bds, fun y hy_cont ↦ ?_⟩
  have hint_norm : IntervalIntegrable (fun x ↦ ‖y x‖ ^ 2) volume 0 L :=
    (hy_cont.norm.pow 2).intervalIntegrable_of_Icc hL.le
  have hy0 : ContinuousOn (fun x ↦ y x 0) (Icc 0 L) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hy_cont
  have hy1 : ContinuousOn (fun x ↦ y x 1) (Icc 0 L) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hy_cont
  have hlyap_cont : ContinuousOn
      (fun x ↦ dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp))
      (Icc 0 L) := by
    rw [lyapWeightQ_quad_eq_diag]; exact (hq00_c.mul (hy0.pow 2)).add (hq11_c.mul (hy1.pow 2))
  have hint_lyap : IntervalIntegrable
      (fun x ↦ dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp))
      volume 0 L := hlyap_cont.intervalIntegrable_of_Icc hL.le
  have hpt : ∀ x ∈ Icc 0 L,
      c₁ * ‖y x‖ ^ 2 ≤
          dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp) ∧
        dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp) ≤
          c₂ * ‖y x‖ ^ 2 := fun x hx ↦ by
    obtain ⟨h00_lo, h00_hi, h11_lo, h11_hi⟩ := hQ_bds x hx
    exact lyapWeightQ_quad_bounds h00_lo h00_hi h11_lo h11_hi (y x)
  have h_lo : c₁ * ∫ x in (0 : ℝ)..L, ‖y x‖ ^ 2 ≤ lyapFunctional L g μ Hstar Vstar y := by
    rw [lyapFunctional_def, ← intervalIntegral.integral_const_mul (μ := volume)]
    exact intervalIntegral.integral_mono_on hL.le (hint_norm.const_mul c₁) hint_lyap
      fun x hx ↦ (hpt x hx).1
  have h_hi : lyapFunctional L g μ Hstar Vstar y ≤ c₂ * ∫ x in (0 : ℝ)..L, ‖y x‖ ^ 2 := by
    rw [lyapFunctional_def, ← intervalIntegral.integral_const_mul (μ := volume)]
    exact intervalIntegral.integral_mono_on hL.le hint_lyap (hint_norm.const_mul c₂)
      fun x hx ↦ (hpt x hx).2
  refine ⟨h_lo, h_hi, fun ⟨x₀, hx₀, hyx₀⟩ ↦ ?_⟩
  exact intervalIntegral_pos_of_continuousOn_Icc hL hlyap_cont
    (fun x hx ↦ le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hpt x hx).1) hx₀
    (lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr hyx₀))) (hpt x₀ hx₀).1)

/-- Equivalence of the quadratic Lyapunov functional with the squared `L²((0, L); ℝ²)` norm on
`L2StateSpace L` (Proposition 4.1 (1)). -/
theorem lyapFunctional_lp_equiv {L g H₀ μ C_Vx1 : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hH₀ : 0 < H₀) (hμ : 0 < μ) (hC : 0 < C_Vx1)
    (hH_cont : ContinuousOn Hstar (Icc 0 L)) (hdV_cont : ContinuousOn (deriv Vstar) (Icc 0 L))
    (hH_lo : ∀ x ∈ Icc 0 L, H₀ / 2 ≤ Hstar x)
    (hH_hi : ∀ x ∈ Icc 0 L, Hstar x ≤ 2 * H₀)
    (hdV_nn : ∀ x ∈ Icc 0 L, 0 ≤ deriv Vstar x)
    (hdV : ∀ x ∈ Icc 0 L, |deriv Vstar x| ≤ C_Vx1 * μ)
    (hμ_ub : μ ≤ min 1 (g * H₀ / (16 * (C_Vx1 + 1))))
    (y : L2StateSpace L) :
    let c₁ := min (g / 2) (H₀ / 2)
    let c₂ := max (2 * g) (4 * H₀)
    c₁ * ‖y‖ ^ 2 ≤
        ∫ x in (0 : ℝ)..L,
          dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp) ∧
      (∫ x in (0 : ℝ)..L,
          dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp)) ≤
        c₂ * ‖y‖ ^ 2 ∧
      (y ≠ 0 →
        0 < ∫ x in (0 : ℝ)..L,
          dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp)) := by
  dsimp only
  set c₁ := min (g / 2) (H₀ / 2)
  set c₂ := max (2 * g) (4 * H₀)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let ν : Measure ℝ := volume.restrict (Ioo 0 L)
  have hnorm_eq : ‖y‖ ^ 2 = ∫ x in (0 : ℝ)..L, ‖y x‖ ^ 2 := by
    have h1 : ‖y‖ ^ 2 = ∫ x, ‖y x‖ ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def (f := y) (g := y)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq (y x))
    rw [h1, intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  have hint_norm : Integrable (fun x ↦ ‖y x‖ ^ 2) ν := by
    simpa using (Lp.memLp y).integrable_norm_rpow (by norm_num) (by norm_num)
  have hint_norm_ii : IntervalIntegrable (fun x ↦ ‖y x‖ ^ 2) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hint_norm
  have hpt : ∀ x ∈ Icc 0 L,
      c₁ * ‖y x‖ ^ 2 ≤
          dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp) ∧
        dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp) ≤
          c₂ * ‖y x‖ ^ 2 := fun x hx ↦ by
    obtain ⟨h00_lo, h00_hi, h11_lo, h11_hi⟩ :=
      lyapWeightQ_bounds_of_deriv_nonneg hg hH₀ hμ hC (hH_lo x hx) (hH_hi x hx)
        (hdV_nn x hx) (hdV x hx) hμ_ub
    exact lyapWeightQ_quad_bounds h00_lo h00_hi h11_lo h11_hi (y x)
  obtain ⟨hq00_c, hq11_c⟩ := lyapWeightQ_diag_continuousOn (g := g) (μ := μ) hH_cont
    (fun x hx ↦ by have := hH_lo x hx; linarith only [hH₀, this]) hdV_cont
  have hmeas_lyap : AEStronglyMeasurable
      (fun x ↦ dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp)) ν := by
    rw [lyapWeightQ_quad_eq_diag]
    have hy0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable y)
    have hy1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable y)
    exact ((hq00_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.mul
      (hy0.pow 2)).add
      ((hq11_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.mul (hy1.pow 2))
  have hint_lyap_ii : IntervalIntegrable
      (fun x ↦ dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp))
      volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    refine Integrable.mono' (hint_norm.const_mul c₂) hmeas_lyap
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    have hbx := hpt x (Ioo_subset_Icc_self hx)
    rw [Real.norm_of_nonneg (le_trans (mul_nonneg hc₁.le (sq_nonneg _)) hbx.1)]
    exact hbx.2
  have h_lo : c₁ * ‖y‖ ^ 2 ≤
      ∫ x in (0 : ℝ)..L,
        dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp) := by
    rw [hnorm_eq, ← intervalIntegral.integral_const_mul (μ := volume)]
    exact intervalIntegral.integral_mono_on hL.le (hint_norm_ii.const_mul c₁) hint_lyap_ii
      fun x hx ↦ (hpt x hx).1
  have h_hi :
      (∫ x in (0 : ℝ)..L,
        dotProduct (y x).ofLp ((lyapWeightQ g μ Hstar Vstar x).mulVec (y x).ofLp)) ≤
      c₂ * ‖y‖ ^ 2 := by
    rw [hnorm_eq, ← intervalIntegral.integral_const_mul (μ := volume)]
    exact intervalIntegral.integral_mono_on hL.le hint_lyap_ii (hint_norm_ii.const_mul c₂)
      fun x hx ↦ (hpt x hx).2
  exact ⟨h_lo, h_hi, fun hy_ne ↦
    lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr hy_ne))) h_lo⟩

end Papers.arxiv_2603_06411

end
