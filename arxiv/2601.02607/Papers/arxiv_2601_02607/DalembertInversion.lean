module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.RiemannInvariants

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Backstepping D'Alembert Inversion and Constructive Sobolev Solution

Constructs the weak closed-loop solution $(\vartheta, u, v) \in \mathbb{R} \times H^1(0, D) \times
L^2(0, D)$ of `\eqref{eq:20}`–`\eqref{eq:23}` and `\eqref{eq:30}`–`\eqref{eq:31}` from zero-order
compatible initial data via the characteristic wave profile `invWaveJ` (`RiemannInvariants.lean`)
and explicit d'Alembert inversion.

## Main declarations

- `Papers.arxiv_2601_02607.dalembertW0'`, `Papers.arxiv_2601_02607.dalembertW1`,
  `Papers.arxiv_2601_02607.dalembertPhi`, `Papers.arxiv_2601_02607.dalembertU`,
  `Papers.arxiv_2601_02607.dalembertUx`, `Papers.arxiv_2601_02607.dalembertV`:
  target characteristic initial derivatives and explicit d'Alembert solution fields.
- `Papers.arxiv_2601_02607.targetW_integral_eq_backstepping_diff`:
  algebraic-integral backstepping inversion identity matching `dalembertU` and `riemannP`.
- `Papers.arxiv_2601_02607.exists_dalembert_weakClosedLoopErrorSolution`:
  constructive existence of `IsWeakClosedLoopErrorSolution` with explicit d'Alembert
  representation formulas for `u`, `TauCeti.W1p.gradient u`, `v`, and `sobolevBacksteppingZ`.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1 (`\label{Lema:2}`, lines 481–514, `\eqref{eq:30}`–`\eqref{eq:40}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

noncomputable section

/-! ### Explicit D'Alembert Characteristic Fields -/

/-- Target spatial derivative profile $w_0'(x) = u_0'(x) - \gamma'(x) Z_0 + c_0 v_0(x)$ on
$(0, D)$. -/
def dalembertW0' (D c₀ KBar Z₀ : ℝ) (u₀' v₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u₀' x - deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * v₀ x

theorem dalembertW0'_def (D c₀ KBar Z₀ : ℝ) (u₀' v₀ : ℝ → ℝ) :
    dalembertW0' D c₀ KBar Z₀ u₀' v₀ = fun x ↦
      u₀' x - deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * v₀ x := by rfl

@[simp, grind =] theorem dalembertW0'_apply (D c₀ KBar Z₀ : ℝ) (u₀' v₀ : ℝ → ℝ) (x : ℝ) :
    dalembertW0' D c₀ KBar Z₀ u₀' v₀ x =
      u₀' x - deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * v₀ x := by rfl

/-- Target time derivative profile $w_1(x) = v_0(x) + \lambda\gamma(x) Z_0 + c_0 u_0'(x)$ on
$(0, D)$ with $\lambda = -D\overline{K}$. -/
def dalembertW1 (D c₀ KBar Z₀ : ℝ) (u₀' v₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  v₀ x + (-D * KBar) * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * u₀' x

theorem dalembertW1_def (D c₀ KBar Z₀ : ℝ) (u₀' v₀ : ℝ → ℝ) :
    dalembertW1 D c₀ KBar Z₀ u₀' v₀ = fun x ↦
      v₀ x + (-D * KBar) * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * u₀' x := by rfl

@[simp, grind =] theorem dalembertW1_apply (D c₀ KBar Z₀ : ℝ) (u₀' v₀ : ℝ → ℝ) (x : ℝ) :
    dalembertW1 D c₀ KBar Z₀ u₀' v₀ x =
      v₀ x + (-D * KBar) * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * u₀' x := by rfl

/-- Traveling wave primitive $\Phi(s) = \frac{1}{2}u_0(0) + \frac{1}{2}\int_0^s J(r)\,dr$. -/
def dalembertPhi (D c₀ KBar u₀0 Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * u₀0 + (1 / 2) * ∫ r in (0 : ℝ)..s, invWaveJ D c₀ KBar Z₀ w₀' w₁ r

theorem dalembertPhi_def (D c₀ KBar u₀0 Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) :
    dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ = fun s ↦
      (1 / 2) * u₀0 + (1 / 2) * ∫ r in (0 : ℝ)..s, invWaveJ D c₀ KBar Z₀ w₀' w₁ r := by rfl

@[simp, grind =] theorem dalembertPhi_apply (D c₀ KBar u₀0 Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (s : ℝ) :
    dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ s =
      (1 / 2) * u₀0 + (1 / 2) * ∫ r in (0 : ℝ)..s, invWaveJ D c₀ KBar Z₀ w₀' w₁ r := by rfl

/-- Explicit d'Alembert displacement $u(x, t) = \Phi(t + x) + \Phi(t - x)$. -/
def dalembertU (D c₀ KBar u₀0 Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t + x) + dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t - x)

theorem dalembertU_def (D c₀ KBar u₀0 Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) :
    dalembertU D c₀ KBar u₀0 Z₀ w₀' w₁ = fun x t ↦
      dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t + x) +
        dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t - x) := by rfl

@[simp, grind =] theorem dalembertU_apply (D c₀ KBar u₀0 Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (x t : ℝ) :
    dalembertU D c₀ KBar u₀0 Z₀ w₀' w₁ x t =
      dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t + x) +
        dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t - x) := by rfl

/-- Explicit d'Alembert spatial derivative $\partial_x u(x, t) = \frac{1}{2}(J(t+x) - J(t-x))$. -/
def dalembertUx (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2) * (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) - invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x))

theorem dalembertUx_def (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) :
    dalembertUx D c₀ KBar Z₀ w₀' w₁ = fun x t ↦
      (1 / 2) *
        (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) - invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x)) := by rfl

@[simp, grind =] theorem dalembertUx_apply (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (x t : ℝ) :
    dalembertUx D c₀ KBar Z₀ w₀' w₁ x t =
      (1 / 2) *
        (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) - invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x)) := by rfl

/-- Explicit d'Alembert velocity $v(x, t) = \frac{1}{2}(J(t+x) + J(t-x))$. -/
def dalembertV (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2) * (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) + invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x))

theorem dalembertV_def (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) :
    dalembertV D c₀ KBar Z₀ w₀' w₁ = fun x t ↦
      (1 / 2) *
        (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) + invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x)) := by rfl

@[simp, grind =] theorem dalembertV_apply (D c₀ KBar Z₀ : ℝ) (w₀' w₁ : ℝ → ℝ) (x t : ℝ) :
    dalembertV D c₀ KBar Z₀ w₀' w₁ x t =
      (1 / 2) *
        (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) + invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x)) := by rfl

/-- Computing `‖v‖²` for `v : L2Ioo D` via an almost-everywhere representative `f`. -/
theorem norm_lp_sq_eq_intervalIntegral_ae {D : ℝ} (hD : 0 ≤ D) {v : L2Ioo D}
    {f : ℝ → ℝ} (hf : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] f) :
    ‖v‖ ^ 2 = ∫ y in (0 : ℝ)..D, f y ^ 2 := by
  rw [norm_lp_sq_eq_intervalIntegral_Ioo hD v, intervalIntegral_zero_eq_setIntegral_Ioo hD,
    intervalIntegral_zero_eq_setIntegral_Ioo hD]
  exact integral_congr_ae (hf.mono fun y hy ↦ by dsimp only; rw [hy])

/-- `L²(0, D)` membership of `dalembertW0'`. -/
theorem dalembertW0'_memLp {D c₀ KBar Z₀ : ℝ} {u₀' v₀ : ℝ → ℝ}
    (hu₀' : MemLp u₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hv₀ : MemLp v₀ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    MemLp (dalembertW0' D c₀ KBar Z₀ u₀' v₀) 2 (volume.restrict (Ioo (0 : ℝ) D)) := by
  have hGamma' : Continuous (deriv (backsteppingGamma D c₀ KBar)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt
  exact (hu₀'.sub ((memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    hGamma'.continuousOn).mul_const Z₀)).add (hv₀.const_mul c₀)

/-- `L²(0, D)` membership of `dalembertW1`. -/
theorem dalembertW1_memLp {D c₀ KBar Z₀ : ℝ} {u₀' v₀ : ℝ → ℝ}
    (hu₀' : MemLp u₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hv₀ : MemLp v₀ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    MemLp (dalembertW1 D c₀ KBar Z₀ u₀' v₀) 2 (volume.restrict (Ioo (0 : ℝ) D)) := by
  have hGamma : Continuous (backsteppingGamma D c₀ KBar) := by rw [backsteppingGamma_def]; fun_prop
  exact ((hv₀.add ((memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    hGamma.continuousOn).const_mul ((-D * KBar) * Z₀))).add (hu₀'.const_mul c₀)).ae_eq
    (.of_forall fun y ↦ by rw [dalembertW1_apply]; dsimp only [Pi.add_apply]; ring)

/-! ### Interval Integral Splitting and Backstepping Integral Identity -/

private theorem intervalIntegral_split_add {f : ℝ → ℝ} {s y : ℝ}
    (h1 : IntervalIntegrable f volume 0 s) (h2 : IntervalIntegrable f volume s (s + y)) :
    (∫ r in (0 : ℝ)..(s + y), f r) - ∫ r in (0 : ℝ)..s, f r = ∫ z in (0 : ℝ)..y, f (s + z) := by
  have hS := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hC := intervalIntegral.integral_comp_add_left (f := f) (a := (0 : ℝ)) (b := y) s
  rw [add_zero] at hC; linarith

private theorem intervalIntegral_split_sub {f : ℝ → ℝ} {s y : ℝ}
    (h1 : IntervalIntegrable f volume 0 s) (h2 : IntervalIntegrable f volume s (s - y)) :
    (∫ r in (0 : ℝ)..(s - y), f r) - ∫ r in (0 : ℝ)..s, f r = -∫ z in (0 : ℝ)..y, f (s - z) := by
  have hS := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hC := intervalIntegral.integral_comp_sub_left (f := f) (a := (0 : ℝ)) (b := y) s
  rw [sub_zero, intervalIntegral.integral_symm s (s - y)] at hC; linarith

private theorem intervalIntegral_shift_add_right {f : ℝ → ℝ} {y t : ℝ}
    (h1 : IntervalIntegrable f volume 0 y) (h2 : IntervalIntegrable f volume y (t + y)) :
    (∫ s in (0 : ℝ)..t, f (s + y)) = (∫ r in (0 : ℝ)..(t + y), f r) - ∫ r in (0 : ℝ)..y, f r := by
  have h0 := intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := t) y
  have hS := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [zero_add] at h0; linarith

private theorem intervalIntegral_shift_sub_right {f : ℝ → ℝ} {y t : ℝ}
    (h1 : IntervalIntegrable f volume 0 (-y)) (h2 : IntervalIntegrable f volume (-y) (t - y)) :
    (∫ s in (0 : ℝ)..t, f (s - y)) =
      (∫ r in (0 : ℝ)..(t - y), f r) - ∫ r in (0 : ℝ)..(-y), f r := by
  have h0 := intervalIntegral.integral_comp_sub_right (f := f) (a := (0 : ℝ)) (b := t) y
  have hS := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [zero_sub] at h0; linarith

/-- Algebraic-integral backstepping inversion identity linking `dalembertU` and `riemannP`. -/
theorem targetW_integral_eq_backstepping_diff {D c₀ KBar Z₀ : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    {w₀_rep w₀' w₁ : ℝ → ℝ} (hw₀_rep_D : w₀_rep D = 0)
    (hw₀_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀_rep x - w₀_rep 0 = ∫ y in (0 : ℝ)..x, w₀' y)
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)))
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) D) (ht : 0 ≤ t) :
    (1 / 2) * ((∫ r in (0 : ℝ)..(t + x), invWaveJ D c₀ KBar Z₀ w₀' w₁ r) +
        ∫ r in (0 : ℝ)..(t - x), invWaveJ D c₀ KBar Z₀ w₀' w₁ r) +
      (w₀_rep 0 + backsteppingGamma D c₀ KBar 0 * Z₀) =
      ((∫ τ in (0 : ℝ)..(t + x), riemannP D c₀ w₀' w₁ τ) -
          ∫ τ in (0 : ℝ)..(t + 2 * D - x), riemannP D c₀ w₀' w₁ τ) +
        backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-(-D * KBar) * t)) -
        c₀ * ((1 / 2) * ∫ y in (0 : ℝ)..x,
          (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + y) + invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - y))) := by
  rcases hParams with ⟨hD, hc₀, hc1, _, _⟩
  set lam := -D * KBar; set J := invWaveJ D c₀ KBar Z₀ w₀' w₁; set P := riemannP D c₀ w₀' w₁
  set u₀0 := w₀_rep 0 + backsteppingGamma D c₀ KBar 0 * Z₀
  set Φ : ℝ → ℝ := fun s ↦ (1 / 2) * u₀0 + (1 / 2) * ∫ r in (0 : ℝ)..s, J r
  set u_rep : ℝ → ℝ → ℝ := fun y s ↦ Φ (s + y) + Φ (s - y)
  set v_fn : ℝ → ℝ → ℝ := fun y s ↦ (1 / 2) * (J (s + y) + J (s - y))
  set ux_fn : ℝ → ℝ → ℝ := fun y s ↦ (1 / 2) * (J (s + y) - J (s - y))
  set w_rep : ℝ → ℝ → ℝ := fun y s ↦ (∫ τ in (0 : ℝ)..(s + y), P τ) -
    ∫ τ in (0 : ℝ)..(s + 2 * D - y), P τ
  have hD0 : -D ≤ 0 := neg_nonpos.mpr hD.le
  have h0t := invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ 0 t hD0
    (by linarith)
  have hIntP := (invWaveJ_add_left_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ t
    0 x (by linarith) (by linarith [hx.1])).const_mul (1 / 2)
  have hIntM := (invWaveJ_sub_left_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ t
    0 x (by linarith) (by linarith [hx.2])).const_mul (1 / 2)
  have hU_ftc : u_rep x t = u_rep 0 t + ∫ y in (0 : ℝ)..x, ux_fn y t := by
    have hA1 := intervalIntegral_split_add h0t (invWaveJ_intervalIntegrable (Z₀ := Z₀)
      (KBar := KBar) hD hc1 hw₀' hw₁ t (t + x) (by linarith) (by linarith [hx.1]))
    have hA2 := intervalIntegral_split_sub h0t (invWaveJ_intervalIntegrable (Z₀ := Z₀)
      (KBar := KBar) hD hc1 hw₀' hw₁ t (t - x) (by linarith) (by linarith [hx.2]))
    have hSubInt := intervalIntegral.integral_sub hIntP hIntM
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hSubInt
    have hEq : (fun z ↦ (1 / 2 : ℝ) * J (t + z) - (1 / 2 : ℝ) * J (t - z)) =
        fun z ↦ ux_fn z t := funext fun z ↦ by dsimp [ux_fn]; ring
    rw [hEq] at hSubInt; dsimp only [u_rep, Φ]; rw [add_zero, sub_zero]; linarith
  have hPadd_int : IntervalIntegrable (fun y ↦ P (t + y)) volume 0 x := by
    have h := (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ ht
      (by linarith [hx.1] : 0 ≤ t + x)).comp_add_left t
    rw [sub_self, add_sub_cancel_left] at h; exact h
  have hPsub_int : IntervalIntegrable (fun y ↦ P (t + 2 * D - y)) volume 0 x := by
    have h := (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁
      (by linarith : 0 ≤ t + 2 * D) (by linarith [hx.2] : 0 ≤ t + 2 * D - x)).comp_sub_left
      (t + 2 * D)
    rw [sub_self, sub_sub_cancel] at h; exact h
  have hw_x_ftc : w_rep x t = w_rep 0 t + ∫ y in (0 : ℝ)..x, (P (t + y) + P (t + 2 * D - y)) := by
    have hA1 := intervalIntegral_split_add
      (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ le_rfl ht)
      (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ ht (by linarith [hx.1] : 0 ≤ t + x))
    have hA2 := intervalIntegral_split_sub
      (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ le_rfl (by linarith : 0 ≤ t + 2 * D))
      (riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ (by linarith : 0 ≤ t + 2 * D)
        (by linarith [hx.2] : 0 ≤ t + 2 * D - x))
    rw [intervalIntegral.integral_add hPadd_int hPsub_int]
    dsimp only [w_rep]; rw [add_zero, sub_zero]; linarith
  have hGamma_ftc : backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-lam * t)) -
      backsteppingGamma D c₀ KBar 0 * (Z₀ * Real.exp (-lam * t)) =
      ∫ y in (0 : ℝ)..x, deriv (backsteppingGamma D c₀ KBar) y * (Z₀ * Real.exp (-lam * t)) := by
    have hCont : Continuous fun y ↦
        deriv (backsteppingGamma D c₀ KBar) y * (Z₀ * Real.exp (-lam * t)) :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt).mul continuous_const
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ ((hasDerivAt_backsteppingGamma D c₀ KBar y).congr_deriv
        (deriv_backsteppingGamma D c₀ KBar y).symm).mul_const (Z₀ * Real.exp (-lam * t)))
      (hCont.intervalIntegrable 0 x)).symm
  have hDerivsIntegrand : ∀ y ∈ [[(0 : ℝ), x]],
      ux_fn y t = (P (t + y) + P (t + 2 * D - y)) +
        deriv (backsteppingGamma D c₀ KBar) y * (Z₀ * Real.exp (-lam * t)) - c₀ * v_fn y t := by
    intro y hy; rw [uIcc_of_le hx.1] at hy
    have hJp := invWaveJ_add_eq_target_plus (D := D) hc₀ hc1 w₀' w₁ (Z₀ := Z₀) (KBar := KBar)
      hy.1 ht
    have hJm := invWaveJ_sub_eq_target_minus hD hc₀ hc1 w₀' w₁ (Z₀ := Z₀) (KBar := KBar)
      (hy.2.trans hx.2) ht
    have h1c2 : 1 - c₀ ^ 2 ≠ 0 := by
      rw [show 1 - c₀ ^ 2 = (1 - c₀) * (1 + c₀) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by linarith)
    dsimp only [ux_fn, v_fn, J]; rw [hJp, hJm]
    set wt := P (t + y) - P (t + 2 * D - y) -
      lam * backsteppingGamma D c₀ KBar y * (Z₀ * Real.exp (-lam * t))
    set wx := P (t + y) + P (t + 2 * D - y) +
      deriv (backsteppingGamma D c₀ KBar) y * (Z₀ * Real.exp (-lam * t))
    change (1 / 2) * ((((wt - c₀ * wx) + (wx - c₀ * wt)) / (1 - c₀ ^ 2)) -
        (((wt - c₀ * wx) - (wx - c₀ * wt)) / (1 - c₀ ^ 2))) =
      wx - c₀ * ((1 / 2) * ((((wt - c₀ * wx) + (wx - c₀ * wt)) / (1 - c₀ ^ 2)) +
        (((wt - c₀ * wx) - (wx - c₀ * wt)) / (1 - c₀ ^ 2))))
    field_simp [h1c2]; ring
  have hSpaceMatch : u_rep x t - u_rep 0 t = (w_rep x t - w_rep 0 t) +
      (backsteppingGamma D c₀ KBar x * (Z₀ * Real.exp (-lam * t)) -
        backsteppingGamma D c₀ KBar 0 * (Z₀ * Real.exp (-lam * t))) -
      c₀ * ∫ y in (0 : ℝ)..x, v_fn y t := by
    have hIg : IntervalIntegrable
        (fun y ↦ deriv (backsteppingGamma D c₀ KBar) y * (Z₀ * Real.exp (-lam * t))) volume 0 x :=
      ((continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt).mul
        continuous_const).intervalIntegrable 0 x
    have hIv : IntervalIntegrable (fun y ↦ c₀ * v_fn y t) volume 0 x := by
      have hEq : (fun y ↦ c₀ * v_fn y t) =
          fun y ↦ c₀ * ((1 / 2 : ℝ) * J (t + y) + (1 / 2 : ℝ) * J (t - y)) :=
        funext fun y ↦ by dsimp [v_fn]; ring
      rw [hEq]; exact (hIntP.add hIntM).const_mul c₀
    rw [hU_ftc, hw_x_ftc, hGamma_ftc, intervalIntegral.integral_congr hDerivsIntegrand,
      intervalIntegral.integral_sub ((hPadd_int.add hPsub_int).add hIg) hIv,
      intervalIntegral.integral_add (hPadd_int.add hPsub_int) hIg,
      intervalIntegral.integral_const_mul]
    ring
  have hBaseAtZero : u_rep 0 t =
      w_rep 0 t + backsteppingGamma D c₀ KBar 0 * (Z₀ * Real.exp (-lam * t)) := by
    have hExp0_int : IntervalIntegrable
        (fun τ ↦ lam * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-lam * τ)) volume 0 t :=
      (by fun_prop : Continuous fun τ : ℝ ↦
        lam * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-lam * τ)).intervalIntegrable 0 t
    have hJ0_eq : (∫ τ in (0 : ℝ)..t, J τ) = (2 / (c₀ + 1)) * (∫ τ in (0 : ℝ)..t, P τ) -
        ∫ τ in (0 : ℝ)..t, lam * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-lam * τ) := by
      have hCong : (∫ τ in (0 : ℝ)..t, J τ) = ∫ τ in (0 : ℝ)..t,
          ((2 / (c₀ + 1)) * P τ - lam * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-lam * τ)) :=
        intervalIntegral.integral_congr fun τ hτ ↦ invWaveJ_nonneg (uIcc_of_le ht ▸ hτ).1
      rw [hCong, intervalIntegral.integral_sub
        ((riemannP_intervalIntegrable (c₀ := c₀) hD hw₀' hw₁ le_rfl ht).const_mul _) hExp0_int,
        intervalIntegral.integral_const_mul]
    have hExpInt : (∫ τ in (0 : ℝ)..t,
          lam * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-lam * τ)) =
        backsteppingGamma D c₀ KBar 0 * Z₀ -
          backsteppingGamma D c₀ KBar 0 * (Z₀ * Real.exp (-lam * t)) := by
      have hd : ∀ τ, HasDerivAt
          (fun s ↦ -backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-lam * s))
          (lam * backsteppingGamma D c₀ KBar 0 * Z₀ * Real.exp (-lam * τ)) τ := fun τ ↦
        (((Real.hasDerivAt_exp (-lam * τ)).comp τ (hasDerivAt_const_mul (-lam))).const_mul
          (-backsteppingGamma D c₀ KBar 0 * Z₀)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) hExp0_int,
        mul_zero, Real.exp_zero]; ring
    have hShiftW0 := riemannP_integral_base_sub_add_twoD hD hc₀ hw₀' hw₁ ht
    have hFullB := riemannBase_integral_full hD hw₀' hw₁
    have hW0D : w₀_rep 0 = -∫ y in (0 : ℝ)..D, w₀' y := by
      have hF := hw₀_ftc D (right_mem_Icc.mpr hD.le); linarith
    dsimp only [u_rep, Φ, w_rep]; rw [add_zero, sub_zero, sub_zero, hJ0_eq, hExpInt]
    dsimp only [u₀0, P]; linarith [hShiftW0, hFullB, hW0D]
  have hUeq : (1 / 2) * ((∫ r in (0 : ℝ)..(t + x), J r) + ∫ r in (0 : ℝ)..(t - x), J r) +
      u₀0 = u_rep x t := by dsimp only [u_rep, Φ, u₀0]; ring
  have hVeq : c₀ * ((1 / 2) * ∫ y in (0 : ℝ)..x, J (t + y) + J (t - y)) =
      c₀ * ∫ y in (0 : ℝ)..x, v_fn y t := by
    dsimp only [v_fn]; rw [intervalIntegral.integral_const_mul]
  rw [hUeq, hVeq, show u_rep x t = (u_rep x t - u_rep 0 t) + u_rep 0 t by ring, hSpaceMatch,
    hBaseAtZero]
  dsimp only [w_rep]; ring

/-! ### Weak Derivatives, Continuity, and Weak Wave Formulation -/

/-- Spatial weak derivative of `x ↦ c + (1/2)(∫ 0..(s+x) J + ε ∫ 0..(s-x) J)` for `ε = ±1`. -/
theorem hasWeakLineDerivOn_dalembert_signed {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    (ε c : ℝ) (hε : ε = 1 ∨ ε = -1) {w₀' w₁ : ℝ → ℝ}
    (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {s : ℝ} (hs : 0 ≤ s) :
    let J := invWaveJ D c₀ KBar Z₀ w₀' w₁
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (fun x ↦ c + (1 / 2) * ((∫ r in (0 : ℝ)..(s + x), J r) +
        ε * ∫ r in (0 : ℝ)..(s - x), J r))
      (fun x ↦ (1 / 2) * (J (s + x) - ε * J (s - x))) 1 := by
  intro J
  have hIooP : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * J (s + x)) (Ioo (0 : ℝ) D) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hD.le).mp
      ((invWaveJ_add_left_intervalIntegrable hD hc1 hw₀' hw₁ s 0 D
        (by linarith) (by linarith)).const_mul (1 / 2))
  have hIooM : IntegrableOn (fun x ↦ -(ε / 2) * J (s - x)) (Ioo (0 : ℝ) D) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hD.le).mp
      ((invWaveJ_sub_left_intervalIntegrable hD hc1 hw₀' hw₁ s 0 D
        (by linarith) (by linarith)).const_mul (-(ε / 2)))
  have h0s := invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ 0 s
    (neg_nonpos.mpr hD.le) (by linarith)
  have hW1 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩)
    (v := (1 : ℝ)) (c + (1 / 2) * ∫ r in (0 : ℝ)..s, J r)).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hIooP)
  have hW2 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩)
    (v := (1 : ℝ)) ((ε / 2) * ∫ r in (0 : ℝ)..s, J r)).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hIooM)
  have hEq1 : (fun x ↦ (c + (1 / 2) * ∫ r in (0 : ℝ)..s, J r) +
        ∫ z in (0 : ℝ)..x, (1 / 2 : ℝ) * J (s + z)) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ c + (1 / 2) * ∫ r in (0 : ℝ)..(s + x), J r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hS := intervalIntegral_split_add h0s (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar)
      hD hc1 hw₀' hw₁ s (s + x) (by linarith) (by linarith [hx.1]))
    rw [intervalIntegral.integral_const_mul]; linarith
  have hEq2 : (fun x ↦ (ε / 2) * (∫ r in (0 : ℝ)..s, J r) +
        ∫ z in (0 : ℝ)..x, -(ε / 2) * J (s - z)) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (ε / 2) * ∫ r in (0 : ℝ)..(s - x), J r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hS := intervalIntegral_split_sub h0s (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar)
      hD hc1 hw₀' hw₁ s (s - x) (by linarith) (by linarith [hx.2]))
    rw [intervalIntegral.integral_const_mul]
    have hM := congrArg (fun u ↦ (ε / 2) * u) hS
    change (ε / 2) * ((∫ r in (0 : ℝ)..(s - x), J r) - ∫ r in (0 : ℝ)..s, J r) =
      (ε / 2) * (-∫ z in (0 : ℝ)..x, J (s - z)) at hM
    linarith
  have hW :=
    ((hW1.congr_ae hEq1).congr_ae_deriv (.of_forall fun _ ↦ zero_add _)).add
      ((hW2.congr_ae hEq2).congr_ae_deriv (.of_forall fun _ ↦ zero_add _))
  have hAeSum : (fun x ↦ (c + (1 / 2) * ∫ r in (0 : ℝ)..(s + x), J r) +
      (ε / 2) * ∫ r in (0 : ℝ)..(s - x), J r) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] fun x ↦
      c + (1 / 2) * ((∫ r in (0 : ℝ)..(s + x), J r) + ε * ∫ r in (0 : ℝ)..(s - x), J r) :=
    .of_forall fun _ ↦ by ring
  refine (hW.congr_ae hAeSum).congr_ae_deriv (.of_forall fun x ↦ ?_)
  rcases hε with rfl | rfl <;> (simp only [Pi.add_apply]; ring)

private theorem continuousOn_toLp_shift_signed {D : ℝ} (hD : 0 < D) {T : ℝ}
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {J : ℝ → ℝ} (hJ : MemLp J 2 (volume.restrict (Ioo (-D) (T + D + 1))))
    (hSlice : ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (fun x ↦ J (t + σ * x)) 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    ContinuousOn (fun t : ℝ ↦
      if ht : t ∈ Icc (0 : ℝ) T then (hSlice t ht).toLp (fun x ↦ J (t + σ * x)) else 0)
      (Icc 0 T) := by
  have hDom : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) D, t + σ * x ∈ Icc (-D) (T + D + 1) := by
    intro t ht x hx
    rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.1, hx.1, hx.2],
      by linarith [ht.2, hx.1, hx.2, hD]⟩
  have hMp : ∀ t ∈ Icc (0 : ℝ) T, ∃ S : Set ℝ, S ⊆ Ioo (-D) (T + D + 1) ∧
      MeasurePreserving (fun x : ℝ ↦ t + σ * x)
        (volume.restrict (Ioo (0 : ℝ) D)) (volume.restrict S) := fun t ht ↦ by
    rcases hσ with rfl | rfl
    · refine ⟨Ioo t (t + D), fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩, ?_⟩
      simpa [one_mul, add_zero] using
        measurePreserving_add_left_restrict (d := t) (a := 0) (b := D)
    · refine ⟨Ioo (t - D) t,
        fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2, hD]⟩, ?_⟩
      simpa [neg_one_mul, sub_eq_add_neg, sub_sub_cancel, sub_self] using
        measurePreserving_sub_left_restrict (c := t) (a := t - D) (b := t)
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, div_pos hε (by norm_num : (0 : ℝ) < 4)]
  obtain ⟨g, hgNorm, hgMem⟩ :=
    hJ.exists_boundedContinuous_eLpNorm_sub_le (by decide : (2 : ℝ≥0∞) ≠ ⊤) hε4
  let Cvol : ℝ := volume.real (Ioo (0 : ℝ) D) ^ (2 : ℝ)⁻¹ + 1
  have hCvol : 0 < Cvol := by positivity
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (g.continuous.continuousOn (s := Icc (-D) (T + D + 1)))
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδpos, hδ⟩ := hUC (ε / (4 * Cvol)) (div_pos hε (by positivity))
  refine ⟨δ, hδpos, fun {t} ht hdist ↦ ?_⟩
  have hdt : |t - t₀| < δ := by simpa [Real.dist_eq] using hdist
  simp only [ht, ht₀, ↓reduceDIte, dist_eq_norm]
  have hgSliceMem : ∀ s ∈ Icc (0 : ℝ) T,
      MemLp (fun x ↦ g (s + σ * x)) 2 (volume.restrict (Ioo (0 : ℝ) D)) := fun s _ ↦
    memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (g.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hBound_g : ‖(hgSliceMem t ht).toLp (fun x ↦ g (t + σ * x)) -
      (hgSliceMem t₀ ht₀).toLp (fun x ↦ g (t₀ + σ * x))‖ ≤ ε / 4 := by
    rw [← MemLp.toLp_sub (hgSliceMem t ht) (hgSliceMem t₀ ht₀)]
    have hAe : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) D),
        ‖((fun x ↦ g (t + σ * x)) - fun x ↦ g (t₀ + σ * x)) x‖ ≤ ε / (4 * Cvol) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hdg := hδ _ (hDom t ht x hx) _ (hDom t₀ ht₀ x hx) <| by
        simpa [Real.dist_eq, add_sub_add_right_eq_sub] using hdt
      simpa [Real.dist_eq, Real.norm_eq_abs] using hdg.le
    have hLe := MemLp.norm_toLp_le_measureReal_rpow_mul (p := 2) (by norm_num)
      measure_Ioo_lt_top.ne ((hgSliceMem t ht).sub (hgSliceMem t₀ ht₀)) hAe
    simp only [ENNReal.toReal_ofNat] at hLe
    have hEqC : Cvol * (ε / (4 * Cvol)) = ε / 4 := by field_simp [hCvol.ne']
    exact hLe.trans ((mul_le_mul_of_nonneg_right (by dsimp [Cvol]; linarith)
      (by positivity)).trans_eq hEqC)
  have hTail : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T),
      ‖(hSlice s hs).toLp (fun x ↦ J (s + σ * x)) -
        (hgSliceMem s hs).toLp (fun x ↦ g (s + σ * x))‖ ≤ ε / 4 := fun s hs ↦ by
    obtain ⟨S, hSsub, hSmp⟩ := hMp s hs
    rw [← MemLp.toLp_sub (hSlice s hs) (hgSliceMem s hs), Lp.norm_toLp]
    have hSubAe := (hJ.aestronglyMeasurable.sub hgMem.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hSsub le_rfl)
    have hComp := eLpNorm_comp_measurePreserving (p := 2) (f := fun x ↦ s + σ * x)
      (g := fun y ↦ J y - g y) hSubAe hSmp
    have hMono := eLpNorm_mono_measure (p := 2) (fun y ↦ J y - g y)
      (@Measure.restrict_mono ℝ _ S (Ioo (-D) (T + D + 1)) hSsub volume volume le_rfl)
    have h1 : (eLpNorm (fun x ↦ J (s + σ * x) - g (s + σ * x)) 2
        (volume.restrict (Ioo (0 : ℝ) D))).toReal ≤ (ENNReal.ofReal (ε / 4)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hComp ▸ hMono.trans hgNorm)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have h1 := norm_sub_le_norm_sub_add_norm_sub ((hSlice t ht).toLp (fun x ↦ J (t + σ * x)))
    ((hgSliceMem t ht).toLp (fun x ↦ g (t + σ * x)))
    ((hSlice t₀ ht₀).toLp (fun x ↦ J (t₀ + σ * x)))
  have h2 := norm_sub_le_norm_sub_add_norm_sub
    ((hgSliceMem t ht).toLp (fun x ↦ g (t + σ * x)))
    ((hgSliceMem t₀ ht₀).toLp (fun x ↦ g (t₀ + σ * x)))
    ((hSlice t₀ ht₀).toLp (fun x ↦ J (t₀ + σ * x)))
  rw [norm_sub_rev ((hgSliceMem t₀ ht₀).toLp _) ((hSlice t₀ ht₀).toLp _)] at h2
  linarith [hTail t ht, hBound_g, hTail t₀ ht₀]

/-- `L²(0, D)` continuity of `t ↦ invWaveJ (t ± ·)` on `[0, ∞)`. -/
theorem invWaveJ_continuous_shift_Lp {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    ContinuousOn (fun t : ℝ ↦
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀' hw₁ (le_max_right t 0)).1.toLp
          (fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (max t 0 + x))) (Ici 0) ∧
    ContinuousOn (fun t : ℝ ↦
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀' hw₁ (le_max_right t 0)).2.toLp
          (fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (max t 0 - x))) (Ici 0) := by
  let J := invWaveJ D c₀ KBar Z₀ w₀' w₁
  have hAux : ∀ {T : ℝ}, 0 < T →
      ContinuousOn (fun t : ℝ ↦
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀' hw₁ (le_max_right t 0)).1.toLp
          (fun x ↦ J (max t 0 + x))) (Iio T ∩ Ici 0) ∧
      ContinuousOn (fun t : ℝ ↦
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀' hw₁ (le_max_right t 0)).2.toLp
          (fun x ↦ J (max t 0 - x))) (Iio T ∩ Ici 0) := fun {T} _ ↦ by
    have hJbig := invWaveJ_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ (T + D + 1)
    let hSP : ∀ t ∈ Icc (0 : ℝ) T, MemLp (fun x ↦ J (t + 1 * x)) 2
        (volume.restrict (Ioo (0 : ℝ) D)) :=
      fun t ht ↦ by simpa [one_mul] using (invWaveJ_slice_memLp_Ioo hD hc1 hw₀' hw₁ ht.1).1
    let hSM : ∀ t ∈ Icc (0 : ℝ) T, MemLp (fun x ↦ J (t + (-1) * x)) 2
        (volume.restrict (Ioo (0 : ℝ) D)) :=
      fun t ht ↦ by simpa [neg_one_mul, sub_eq_add_neg] using
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀' hw₁ ht.1).2
    have hSub : Iio T ∩ Ici 0 ⊆ Icc 0 T := fun t ht ↦ ⟨ht.2, ht.1.le⟩
    refine ⟨((continuousOn_toLp_shift_signed hD 1 (Or.inl rfl) hJbig hSP).mono hSub).congr
        fun t ht ↦ ?_,
      ((continuousOn_toLp_shift_signed hD (-1) (Or.inr rfl) hJbig hSM).mono hSub).congr
        fun t ht ↦ ?_⟩
    · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.2, ht.1.le⟩
      simp only [htIcc, ↓reduceDIte]; refine Lp.ext ?_
      filter_upwards [(hSP t htIcc).coeFn_toLp,
        (invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁
          (le_max_right t 0)).1.coeFn_toLp] with x h1 h2
      rw [h1, h2, one_mul, max_eq_left ht.2]
    · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.2, ht.1.le⟩
      simp only [htIcc, ↓reduceDIte]; refine Lp.ext ?_
      filter_upwards [(hSM t htIcc).coeFn_toLp,
        (invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁
          (le_max_right t 0)).2.coeFn_toLp] with x h1 h2
      rw [h1, h2, neg_one_mul, ← sub_eq_add_neg, max_eq_left ht.2]
  exact ⟨fun t₀ (ht₀ : 0 ≤ t₀) ↦ ((hAux (T := t₀ + 1) (by linarith)).1 t₀
      ⟨lt_add_one t₀, ht₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀))) self_mem_nhdsWithin),
    fun t₀ (ht₀ : 0 ≤ t₀) ↦ ((hAux (T := t₀ + 1) (by linarith)).2 t₀
      ⟨lt_add_one t₀, ht₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀))) self_mem_nhdsWithin)⟩

/-- Continuity of the primitive `s ↦ ∫ 0..s, invWaveJ r` on `[-D, b]` (`b ≥ 0`). -/
theorem continuousOn_primitive_invWaveJ {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D))) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, invWaveJ D c₀ KBar Z₀ w₀' w₁ r) (Icc (-D) b) := by
  have hInt := invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁
    (-D) b le_rfl (by linarith)
  have hcont := intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hInt
    (by rw [uIcc_of_le (by linarith)]; exact ⟨neg_nonpos.mpr hD.le, hb⟩)
  rwa [uIcc_of_le (by linarith)] at hcont

private theorem integrableOn_shift_prod_signed {D : ℝ} (hD : 0 < D) {t : ℝ}
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {J : ℝ → ℝ} (hJ : MemLp J 2 (volume.restrict (Ioo (-D) (t + D + 1)))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ J (p.1 + σ * p.2)) (Ioc (0 : ℝ) t ×ˢ Ioo (0 : ℝ) D) := by
  let J₀ : ℝ → ℝ := (Ioo (-D) (t + D + 1)).indicator J
  have hProd : Integrable (fun q : ℝ × ℝ ↦
      ((Ioc (0 : ℝ) t).indicator (fun _ ↦ (1 : ℝ)) q.1) * J₀ q.2) volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrableOn_const (by simp : volume (Ioc (0 : ℝ) t) ≠ ⊤)).integrable_indicator
      measurableSet_Ioc).mul_prod
      ((integrable_indicator_iff measurableSet_Ioo).mpr (hJ.integrable one_le_two))
  have hAddMp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) volume volume := by
    simpa [Measure.volume_eq_prod] using
      measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have hShear : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.1 + σ * p.2)) volume volume := by
    rcases hσ with rfl | rfl
    · simpa [one_mul] using hAddMp
    · have h1 : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.2)) volume volume := by
        rw [Measure.volume_eq_prod]
        exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, neg_one_mul, sub_eq_add_neg] using hAddMp.comp h1
  refine (hShear.integrable_comp_of_integrable hProd).integrableOn.congr_fun ?_
    (measurableSet_Ioc.prod measurableSet_Ioo)
  intro p hp
  have h2 : p.1 + σ * p.2 ∈ Ioo (-D) (t + D + 1) := by
    rcases hσ with rfl | rfl <;> exact ⟨by linarith [hp.1.1, hp.2.1, hp.2.2],
      by linarith [hp.1.2, hp.2.1, hp.2.2, hD]⟩
  simp [hp.1, h2, J₀]

private theorem integrableOn_prod_mul_continuous {D t : ℝ}
    {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F (Ioc (0 : ℝ) t ×ˢ Ioo (0 : ℝ) D))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ F p * φ p.2) (Ioc (0 : ℝ) t ×ˢ Ioo (0 : ℝ) D) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  have hMul : Integrable (fun p : ℝ × ℝ ↦ φ p.2 * F p)
      (volume.restrict (Ioc (0 : ℝ) t ×ˢ Ioo (0 : ℝ) D)) := by
    refine hF.integrable.bdd_mul (c := max M 0) ((hφ.comp continuous_snd).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    exact (hM p.2 (Ioo_subset_Icc_self hp.2)).trans (le_max_left M 0)
  simpa [IntegrableOn, mul_comm] using hMul

private theorem integrableOn_Ioc_prod_uIoc {D : ℝ} (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t)
    {G : ℝ → ℝ → ℝ}
    (hG : IntegrableOn (Function.uncurry G) (Ioc (0 : ℝ) t ×ˢ Ioo (0 : ℝ) D)) :
    IntegrableOn (Function.uncurry G) (Ι (0 : ℝ) t ×ˢ Ι (0 : ℝ) D) := by
  rw [uIoc_of_le ht, uIoc_of_le hD.le, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hG
  have hEq : volume.restrict (Ioo (0 : ℝ) D) = volume.restrict (Ioc (0 : ℝ) D) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rwa [hEq] at hG

private theorem intervalIntegral_shift_pm_mul {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (ε c : ℝ) (hε : ε = 1 ∨ ε = -1) {y t : ℝ} (hy : y ∈ Icc (0 : ℝ) D) (ht : 0 ≤ t) :
    let J := invWaveJ D c₀ KBar Z₀ w₀' w₁
    (∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * (J (s + y) + ε * J (s - y))) * c) =
      (((1 / 2 : ℝ) * ((∫ r in (0 : ℝ)..(t + y), J r) + ε * ∫ r in (0 : ℝ)..(t - y), J r)) -
       ((1 / 2 : ℝ) * ((∫ r in (0 : ℝ)..(0 + y), J r) +
         ε * ∫ r in (0 : ℝ)..(0 - y), J r))) * c := by
  intro J
  have hD0 : -D ≤ 0 := neg_nonpos.mpr hD.le
  have hInt1 : IntervalIntegrable (fun s ↦ J (s + y)) volume 0 t := by
    simpa [add_sub_cancel_right] using (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1
      hw₀' hw₁ (0 + y) (t + y) (by linarith [hy.1]) (by linarith [hy.1])).comp_add_right y
  have hInt2 : IntervalIntegrable (fun s ↦ ε * J (s - y)) volume 0 t := by
    simpa [sub_add_cancel] using ((invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1
      hw₀' hw₁ (0 - y) (t - y) (by linarith [hy.2])
      (by linarith [hy.2])).comp_sub_right y).const_mul ε
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_const_mul]
  have hC1 := intervalIntegral_shift_add_right (f := J) (t := t) (y := y)
    (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ 0 y hD0
      (by linarith [hy.1]))
    (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ y (t + y)
      (by linarith [hy.1]) (by linarith [hy.1]))
  have hC2 := intervalIntegral_shift_sub_right (f := J) (t := t) (y := y)
    (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ 0 (-y) hD0
      (by linarith [hy.2]))
    (invWaveJ_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ (-y) (t - y)
      (by linarith [hy.2]) (by linarith [hy.2]))
  rcases hε with rfl | rfl <;> (rw [hC1, hC2, zero_add, zero_sub]; ring)

/-- Weak kinematic identity `∂_t u = v` for the d'Alembert representation. -/
theorem weak_dt_u_dalembert {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    (u₀0 : ℝ) {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (φ : ℝ → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : 0 ≤ t) :
    let J := invWaveJ D c₀ KBar Z₀ w₀' w₁
    let Φ : ℝ → ℝ := fun s ↦ (1 / 2) * u₀0 + (1 / 2) * ∫ r in (0 : ℝ)..s, J r
    (∫ y in Ioo (0 : ℝ) D, ((Φ (t + y) + Φ (t - y)) - (Φ (0 + y) + Φ (0 - y))) * φ y) =
      ∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, ((1 / 2) * (J (s + y) + J (s - y))) * φ y := by
  intro J Φ
  have hJbig := invWaveJ_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ (t + D + 1)
  have hP := integrableOn_shift_prod_signed hD 1 (Or.inl rfl) hJbig
  have hM := integrableOn_shift_prod_signed hD (-1) (Or.inr rfl) hJbig
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hP hM
  have hProd : IntegrableOn
      (Function.uncurry fun s y ↦ ((1 / 2 : ℝ) * (J (s + y) + J (s - y))) * φ y)
      (Ioc (0 : ℝ) t ×ˢ Ioo (0 : ℝ) D) := by
    have hEq : (Function.uncurry fun s y ↦ ((1 / 2 : ℝ) * (J (s + y) + J (s - y))) * φ y) =
        fun p : ℝ × ℝ ↦ ((1 / 2 : ℝ) * (J (p.1 + p.2) + J (p.1 - p.2))) * φ p.2 := rfl
    rw [hEq]; exact integrableOn_prod_mul_continuous ((hP.add hM).const_mul (1 / 2)) hφ
  have hSwap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (integrableOn_Ioc_prod_uIoc hD ht hProd)
  have hLHS : (∫ y in Ioo (0 : ℝ) D,
        ((Φ (t + y) + Φ (t - y)) - (Φ (0 + y) + Φ (0 - y))) * φ y) =
      ∫ y in (0 : ℝ)..D, ∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * (J (s + y) + J (s - y))) * φ y := by
    rw [← intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hI := intervalIntegral_shift_pm_mul hD hc1 hw₀' hw₁ 1 (φ y) (Or.inl rfl)
      (uIcc_of_le hD.le ▸ hy) ht (Z₀ := Z₀) (KBar := KBar)
    simp only [one_mul] at hI; dsimp only [Φ]; rw [hI]; ring
  rw [hLHS, ← hSwap]
  exact intervalIntegral.integral_congr fun s _ ↦ intervalIntegral_zero_eq_setIntegral_Ioo hD.le _

/-- Weak wave equation with homogeneous Neumann boundary condition at `x = 0` for `dalembertV`
and `dalembertUx`. -/
theorem weak_wave_neumann_dalembert {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀' w₁ : ℝ → ℝ} (hw₀' : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψD : ψ D = 0) {t : ℝ} (ht : 0 ≤ t) :
    let J := invWaveJ D c₀ KBar Z₀ w₀' w₁
    (∫ y in Ioo (0 : ℝ) D,
        ((1 / 2) * (J (t + y) + J (t - y)) - (1 / 2) * (J (0 + y) + J (0 - y))) * ψ y) =
      -∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D,
        ((1 / 2) * (J (s + y) - J (s - y))) * deriv ψ y := by
  intro J
  have hJbig := invWaveJ_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ (t + D + 1)
  have hP := integrableOn_shift_prod_signed hD 1 (Or.inl rfl) hJbig
  have hM := integrableOn_shift_prod_signed hD (-1) (Or.inr rfl) hJbig
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hP hM
  have hψ' : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hProd : IntegrableOn
      (Function.uncurry fun s y ↦ ((1 / 2 : ℝ) * (J (s + y) - J (s - y))) * deriv ψ y)
      (Ioc (0 : ℝ) t ×ˢ Ioo (0 : ℝ) D) := by
    have hEq : (Function.uncurry fun s y ↦ ((1 / 2 : ℝ) * (J (s + y) - J (s - y))) * deriv ψ y) =
        fun p : ℝ × ℝ ↦ ((1 / 2 : ℝ) * (J (p.1 + p.2) - J (p.1 - p.2))) * deriv ψ p.2 := rfl
    rw [hEq]; exact integrableOn_prod_mul_continuous ((hP.sub hM).const_mul (1 / 2)) hψ'
  have hSwap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (integrableOn_Ioc_prod_uIoc hD ht hProd)
  let A : ℝ → ℝ → ℝ := fun y s ↦ (1 / 2 : ℝ) *
    ((∫ r in (0 : ℝ)..(s + y), J r) + (-1) * ∫ r in (0 : ℝ)..(s - y), J r)
  have hSwapEq : (∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D,
        ((1 / 2 : ℝ) * (J (s + y) - J (s - y))) * deriv ψ y) =
      ∫ y in (0 : ℝ)..D, (A y t - A y 0) * deriv ψ y := by
    have h1 : (∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D,
          ((1 / 2 : ℝ) * (J (s + y) - J (s - y))) * deriv ψ y) =
        ∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..D,
          ((1 / 2 : ℝ) * (J (s + y) - J (s - y))) * deriv ψ y :=
      intervalIntegral.integral_congr fun s _ ↦
        (intervalIntegral_zero_eq_setIntegral_Ioo hD.le _).symm
    rw [h1, hSwap]; refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hI := intervalIntegral_shift_pm_mul hD hc1 hw₀' hw₁ (-1) (deriv ψ y) (Or.inr rfl)
      (uIcc_of_le hD.le ▸ hy) ht (Z₀ := Z₀) (KBar := KBar)
    simp only [neg_one_mul, ← sub_eq_add_neg] at hI
    change (∫ s in (0 : ℝ)..t, (1 / 2 : ℝ) * (J (s + y) - J (s - y)) * deriv ψ y) = _
    rw [hI]; dsimp only [A, J]; ring
  have hContA : ∀ s ≥ 0, ContinuousOn (fun y ↦ A y s) (Icc 0 D) := fun s hs ↦ by
    have hPrim := continuousOn_primitive_invWaveJ (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁
      (b := s + D + 1) (by linarith)
    have hCp : ContinuousOn (fun y ↦ ∫ r in (0 : ℝ)..(s + y), J r) (Icc 0 D) :=
      hPrim.comp (continuous_const.add continuous_id).continuousOn
        (fun y hy ↦ ⟨by linarith [hs, hy.1], by linarith [hy.2]⟩)
    have hCm : ContinuousOn (fun y ↦ ∫ r in (0 : ℝ)..(s - y), J r) (Icc 0 D) :=
      hPrim.comp (continuous_const.sub continuous_id).continuousOn
        (fun y hy ↦ ⟨by linarith [hs, hy.2], by linarith [hy.1, hD]⟩)
    exact ((hCp.sub hCm).const_mul (1 / 2)).congr fun y _ ↦ by
      simp only [Pi.sub_apply, A]; ring
  have hIBP : ∀ s ≥ 0, (∫ y in (0 : ℝ)..D, A y s * deriv ψ y) =
      -∫ y in Ioo (0 : ℝ) D, ((1 / 2 : ℝ) * (J (s + y) + J (s - y))) * ψ y := fun s hs ↦ by
    have hW := (hasWeakLineDerivOn_dalembert_signed (Z₀ := Z₀) (KBar := KBar) hD hc1 (-1) 0
      (Or.inr rfl) hw₀' hw₁ hs).congr_ae (.of_forall fun _ ↦ zero_add _)
    have hW' : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
        (fun y ↦ A y s) (fun y ↦ (1 / 2 : ℝ) * (J (s + y) + J (s - y))) 1 :=
      hW.congr_ae_deriv (.of_forall fun y ↦ by dsimp only; ring)
    have hMemV : MemLp (fun y ↦ (1 / 2 : ℝ) * (J (s + y) + J (s - y))) 2
        (volume.restrict (Ioo (0 : ℝ) D)) :=
      ((invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ hs).1.add
        (invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ hs).2).const_mul
          (1 / 2)
    have hibp := hW'.integral_deriv_smul_eq_sub (hMemV.integrable one_le_two)
      (hContA s hs) (ae_of_all _ fun _ ↦ rfl) hD.le hψ
    have hA0 : A 0 s = 0 := by simp [A]
    simp only [smul_eq_mul, hψD, hA0, zero_mul, mul_zero, sub_self, zero_sub] at hibp
    rw [intervalIntegral.integral_congr fun y _ ↦ mul_comm (A y s) (deriv ψ y), hibp,
      intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
    exact congrArg Neg.neg (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))
  have hIntA : ∀ s ≥ 0, IntervalIntegrable (fun y ↦ A y s * deriv ψ y) volume 0 D := fun s hs ↦
    ((uIcc_of_le hD.le ▸ hContA s hs).mul hψ'.continuousOn).intervalIntegrable
  rw [hSwapEq]
  have hSubA : (∫ y in (0 : ℝ)..D, (A y t - A y 0) * deriv ψ y) =
      (∫ y in (0 : ℝ)..D, A y t * deriv ψ y) - ∫ y in (0 : ℝ)..D, A y 0 * deriv ψ y := by
    rw [← intervalIntegral.integral_sub (hIntA t ht) (hIntA 0 le_rfl)]
    exact intervalIntegral.integral_congr fun _ _ ↦ sub_mul _ _ _
  rw [hSubA, hIBP t ht, hIBP 0 le_rfl]
  have hIntV : ∀ s ≥ 0, Integrable (fun y ↦ (1 / 2 : ℝ) * (J (s + y) + J (s - y)) * ψ y)
      (volume.restrict (Ioo (0 : ℝ) D)) := fun s hs ↦
    ((invWaveJ_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀' hw₁ hs).1.add
      (invWaveJ_slice_memLp_Ioo hD hc1 hw₀' hw₁ hs).2).const_mul (1 / 2) |>.integrable_mul
      (memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
        hψ.continuous.continuousOn)
  rw [show (∫ y in Ioo (0 : ℝ) D,
        ((1 / 2) * (J (t + y) + J (t - y)) - (1 / 2) * (J (0 + y) + J (0 - y))) * ψ y) =
      (∫ y in Ioo (0 : ℝ) D, (1 / 2 : ℝ) * (J (t + y) + J (t - y)) * ψ y) -
        ∫ y in Ioo (0 : ℝ) D, (1 / 2 : ℝ) * (J (0 + y) + J (0 - y)) * ψ y by
    rw [← integral_sub (hIntV t ht) (hIntV 0 le_rfl)]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)]
  ring

/-! ### Constructive Global Weak Closed-Loop Solution -/

/-- Constructs a global weak solution `(ϑ, u, v)` of `IsWeakClosedLoopErrorSolution` from any
zero-order compatible initial state `(ϑ₀, u₀, v₀) ∈ ℝ × H¹(0, D) × L²(0, D)` and exports its exact
d'Alembert representation formulas. -/
theorem exists_dalembert_weakClosedLoopErrorSolution {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    (ϑ₀ : ℝ) (u₀ : H1Ioo D) (v₀ : L2Ioo D)
    (hCompat : IsCompatibleH1InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀) :
    let Z₀ := sobolevBacksteppingZ D c₀ ϑ₀ u₀ v₀
    let u₀0 := TauCeti.W1p.intervalRepresentativeL hParams.1 u₀ ⟨0, left_mem_Icc.mpr hParams.1.le⟩
    let w₀' := dalembertW0' D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
    let w₁ := dalembertW1 D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
    ∃ (ϑ : ℝ → ℝ) (u : ℝ → H1Ioo D) (v : ℝ → L2Ioo D),
      IsWeakClosedLoopErrorSolution D c₀ KBar hParams.1 ϑ u v ∧
      ϑ 0 = ϑ₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
      (∀ t ≥ 0, sobolevBacksteppingZ D c₀ (ϑ t) (u t) (v t) =
        Z₀ * Real.exp (-(-D * KBar) * t)) ∧
      (∀ t ≥ 0, TauCeti.W1p.intervalRepresentativeL hParams.1 (u t)
          ⟨D, right_mem_Icc.mpr hParams.1.le⟩ =
        sobolevIdealControlLaw D c₀ KBar (ϑ t) (u t) (v t)) ∧
      (∀ t ≥ 0, ∀ x : Icc (0 : ℝ) D,
        TauCeti.W1p.intervalRepresentativeL hParams.1 (u t) x =
          dalembertU D c₀ KBar u₀0 Z₀ w₀' w₁ x.1 t) ∧
      (∀ t ≥ 0, (TauCeti.W1p.gradient (u t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
        fun x ↦ dalembertUx D c₀ KBar Z₀ w₀' w₁ x t) ∧
      (∀ t ≥ 0, (v t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
        fun x ↦ dalembertV D c₀ KBar Z₀ w₀' w₁ x t) := by
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  have hParams' : IsAdmissibleBacksteppingParams D c₀ KBar := ⟨hD, hc₀, hc1, hK, hDenom⟩
  set lam := -D * KBar
  set Z₀ : ℝ := sobolevBacksteppingZ D c₀ ϑ₀ u₀ v₀
  set u₀_rep : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL hD u₀ (projIcc 0 D hD.le x)
  set w₀_rep : ℝ → ℝ := fun x ↦ u₀_rep x - backsteppingGamma D c₀ KBar x * Z₀ +
    c₀ * ∫ y in (0 : ℝ)..x, v₀ y
  set w₀' : ℝ → ℝ := dalembertW0' D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
  set w₁ : ℝ → ℝ := dalembertW1 D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀) v₀
  set u₀0 : ℝ := TauCeti.W1p.intervalRepresentativeL hD u₀ ⟨0, left_mem_Icc.mpr hD.le⟩
  have hu₀0_eq : u₀0 = w₀_rep 0 + backsteppingGamma D c₀ KBar 0 * Z₀ := by
    dsimp only [u₀0, w₀_rep, u₀_rep]
    rw [projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le), intervalIntegral.integral_same, mul_zero]
    ring
  have hu₀'_mem : MemLp (TauCeti.W1p.gradient u₀) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    Lp.memLp _
  have hv₀_mem : MemLp v₀ 2 (volume.restrict (Ioo (0 : ℝ) D)) := Lp.memLp _
  have hw₀'_mem : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    dalembertW0'_memLp hu₀'_mem hv₀_mem
  have hw₁_mem : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    dalembertW1_memLp hu₀'_mem hv₀_mem
  have hGCont : Continuous (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
  have hGammaCont : Continuous (backsteppingGamma D c₀ KBar) := by
    rw [backsteppingGamma_def]; fun_prop
  have hGamma'Cont : Continuous (deriv (backsteppingGamma D c₀ KBar)) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).continuousAt
  have hw₀_rep_D : w₀_rep D = 0 := by
    have hRepD : u₀_rep D =
        TauCeti.W1p.intervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩ := by
      dsimp only [u₀_rep]; rw [projIcc_of_mem hD.le (right_mem_Icc.mpr hD.le)]
    have hC := hCompat
    rw [isCompatibleH1InitialData_iff, sobolevIdealControlLaw_apply] at hC
    dsimp only [w₀_rep]
    rw [hRepD, hC, backsteppingGamma_self (by simpa [lam] using hDenom),
      intervalIntegral_zero_eq_setIntegral_Ioo hD.le (v₀ : ℝ → ℝ)]
    dsimp only [Z₀]; ring
  have hw₀_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀_rep x - w₀_rep 0 = ∫ y in (0 : ℝ)..x, w₀' y :=
    fun x hx ↦ by
      have hu_ftc : u₀_rep x - u₀_rep 0 = ∫ y in (0 : ℝ)..x, TauCeti.W1p.gradient u₀ y := by
        have h1 := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hD u₀
          ⟨0, left_mem_Icc.mpr hD.le⟩ ⟨x, hx⟩
        dsimp only [u₀_rep]
        rw [projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le), projIcc_of_mem hD.le hx]
        exact h1.symm
      have hg_ftc : backsteppingGamma D c₀ KBar x * Z₀ - backsteppingGamma D c₀ KBar 0 * Z₀ =
          ∫ y in (0 : ℝ)..x, deriv (backsteppingGamma D c₀ KBar) y * Z₀ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ ((hasDerivAt_backsteppingGamma D c₀ KBar y).congr_deriv
            (deriv_backsteppingGamma D c₀ KBar y).symm).mul_const Z₀)
          ((hGamma'Cont.mul_const Z₀).intervalIntegrable 0 x)).symm
      have hv_int : IntervalIntegrable (v₀ : ℝ → ℝ) volume 0 x :=
        (intervalIntegrable_of_memLp_Ioo hD.le hv₀_mem).mono_set
          (by rw [uIcc_of_le hD.le, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
      have hu'_int : IntervalIntegrable (TauCeti.W1p.gradient u₀ : ℝ → ℝ) volume 0 x :=
        (intervalIntegrable_of_memLp_Ioo hD.le hu₀'_mem).mono_set
          (by rw [uIcc_of_le hD.le, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
      have hg_int : IntervalIntegrable (fun y ↦ deriv (backsteppingGamma D c₀ KBar) y * Z₀)
          volume 0 x := (hGamma'Cont.mul_const Z₀).intervalIntegrable 0 x
      dsimp only [w₀_rep]
      rw [show (fun y ↦ w₀' y) = fun y ↦ TauCeti.W1p.gradient u₀ y -
          deriv (backsteppingGamma D c₀ KBar) y * Z₀ + c₀ * v₀ y from rfl,
        intervalIntegral.integral_same, mul_zero, add_zero,
        intervalIntegral.integral_add (hu'_int.sub hg_int) (hv_int.const_mul c₀),
        intervalIntegral.integral_sub hu'_int hg_int, intervalIntegral.integral_const_mul,
        ← hu_ftc, ← hg_ftc]
      ring
  set J : ℝ → ℝ := invWaveJ D c₀ KBar Z₀ w₀' w₁
  set u_rep : ℝ → ℝ → ℝ := dalembertU D c₀ KBar u₀0 Z₀ w₀' w₁
  set v_fn : ℝ → ℝ → ℝ := dalembertV D c₀ KBar Z₀ w₀' w₁
  set ux_fn : ℝ → ℝ → ℝ := dalembertUx D c₀ KBar Z₀ w₀' w₁
  have hU_contOn_Icc : ∀ t ≥ 0, ContinuousOn (fun y ↦ u_rep y t) (Icc 0 D) := fun t ht ↦ by
    have hCont := continuousOn_primitive_invWaveJ (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'_mem
      hw₁_mem (b := t + D) (by linarith)
    exact ((hCont.comp (continuous_const.add continuous_id).continuousOn
      (fun x hx ↦ ⟨by dsimp; linarith [ht, hx.1, hD], by dsimp; linarith [hx.2]⟩)).const_mul
        (1 / 2) |>.const_add ((1 / 2) * u₀0)).add
      ((hCont.comp (continuous_const.sub continuous_id).continuousOn
        (fun x hx ↦ ⟨by dsimp; linarith [ht, hx.2], by dsimp; linarith [hx.1, hD]⟩)).const_mul
          (1 / 2) |>.const_add ((1 / 2) * u₀0))
  have hU_mem : ∀ t ≥ 0, MemLp (fun x ↦ u_rep x t) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    fun t ht ↦ memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (hU_contOn_Icc t ht)
  have hUx_mem : ∀ t ≥ 0, MemLp (fun x ↦ ux_fn x t) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    fun t ht ↦
      ((invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem ht).1.sub
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem ht).2).const_mul (1 / 2)
  have hV_mem : ∀ t ≥ 0, MemLp (fun x ↦ v_fn x t) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    fun t ht ↦
      ((invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem ht).1.add
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem ht).2).const_mul (1 / 2)
  have hWeakU : ∀ t ≥ 0, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (fun x ↦ u_rep x t) (fun x ↦ ux_fn x t) 1 := fun t ht ↦ by
    have hW := hasWeakLineDerivOn_dalembert_signed (Z₀ := Z₀) (KBar := KBar) hD hc1 1 u₀0
      (Or.inl rfl) hw₀'_mem hw₁_mem ht
    refine (hW.congr_ae (.of_forall fun x ↦ ?_)).congr_ae_deriv (.of_forall fun x ↦ ?_)
    · dsimp only [u_rep, dalembertU, dalembertPhi, J]; ring
    · dsimp only [ux_fn, dalembertUx, J]; ring
  let u : ℝ → H1Ioo D := fun t ↦
    if ht : 0 ≤ t then
      TauCeti.W1p.mk ((hU_mem t ht).toLp (fun x ↦ u_rep x t))
        ((hUx_mem t ht).toLp (fun x ↦ ux_fn x t)) <| by
        refine TauCeti.hasWeakFDerivOn_iff.2 fun dir ↦ ?_
        have hsm := (hWeakU t ht).smul_direction dir
        simp only [smul_eq_mul, mul_one] at hsm
        refine (hsm.congr_ae (hU_mem t ht).coeFn_toLp.symm).congr_ae_deriv ?_
        filter_upwards [(hUx_mem t ht).coeFn_toLp] with x hx
        simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
          conj_trivial]
    else 0
  let v : ℝ → L2Ioo D := fun t ↦
    if ht : 0 ≤ t then (hV_mem t ht).toLp (fun x ↦ v_fn x t) else 0
  let Z_fn : ℝ → ℝ := fun t ↦ Z₀ * Real.exp (-lam * t)
  let ϑ : ℝ → ℝ := fun t ↦
    Z_fn t + deriv (backsteppingG D) D * c₀ * (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) -
      ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y
  have hu_val : ∀ t (ht : 0 ≤ t),
      TauCeti.W1p.value (u t) = (hU_mem t ht).toLp (fun x ↦ u_rep x t) :=
    fun t ht ↦ by simp only [u, ht, ↓reduceDIte, TauCeti.W1p.value_mk]
  have hu_grad : ∀ t (ht : 0 ≤ t),
      TauCeti.W1p.gradient (u t) = (hUx_mem t ht).toLp (fun x ↦ ux_fn x t) :=
    fun t ht ↦ by simp only [u, ht, ↓reduceDIte, TauCeti.W1p.gradient_mk]
  have hv_eq : ∀ t (ht : 0 ≤ t), v t = (hV_mem t ht).toLp (fun x ↦ v_fn x t) :=
    fun t ht ↦ by simp only [v, ht, ↓reduceDIte]
  have hu_rep_eq : ∀ t (ht : 0 ≤ t) (x : Icc (0 : ℝ) D),
      TauCeti.W1p.intervalRepresentativeL hD (u t) x = u_rep x.1 t := fun t ht x ↦ by
    have hRep : TauCeti.W1p.intervalRepresentativeL hD (u t) =
        ⟨fun z : Icc (0 : ℝ) D ↦ u_rep z.1 t,
          (hU_contOn_Icc t ht).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, hu_val t ht]
      filter_upwards [(hU_mem t ht).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y hy hyI
      rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyI)]
    exact DFunLike.congr_fun hRep x
  have hv0_eq : v 0 = v₀ := by
    apply Lp.ext; rw [hv_eq 0 le_rfl]
    filter_upwards [(hV_mem 0 le_rfl).coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [hy]; exact invWaveJ_v_zero_pt hD hc₀ hc1 (TauCeti.W1p.gradient u₀) v₀ hyI
  have hu0_eq : u 0 = u₀ := by
    apply TauCeti.W1p.intervalRepresentativeL_injective hD; ext x
    rw [hu_rep_eq 0 le_rfl x]
    have h0D := targetW_integral_eq_backstepping_diff (Z₀ := Z₀) hParams' hw₀_rep_D hw₀_ftc
      hw₀'_mem hw₁_mem x.2 le_rfl
    have hW00 : (∫ τ in (0 : ℝ)..(0 + x.1), riemannP D c₀ w₀' w₁ τ) -
        ∫ τ in (0 : ℝ)..(0 + 2 * D - x.1), riemannP D c₀ w₀' w₁ τ = w₀_rep x.1 := by
      rw [zero_add, zero_add]
      exact riemannP_zero_diff_eq hD hw₀_ftc hw₀_rep_D hw₀'_mem hw₁_mem x.2
    have hV0_match : (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x.1, (J (0 + y) + J (0 - y)) =
        ∫ y in (0 : ℝ)..x.1, v₀ y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne x.1] with y hne hyI
      rw [uIoc_of_le x.2.1] at hyI
      exact invWaveJ_v_zero_pt hD hc₀ hc1 (TauCeti.W1p.gradient u₀) v₀
        ⟨hyI.1, (lt_of_le_of_ne hyI.2 hne).trans_le x.2.2⟩
    rw [mul_zero, Real.exp_zero, mul_one, hW00, hV0_match, ← hu₀0_eq] at h0D
    have hu_eq : u_rep x.1 0 =
        (1 / 2) * ((∫ r in (0 : ℝ)..(0 + x.1), J r) + ∫ r in (0 : ℝ)..(0 - x.1), J r) + u₀0 := by
      dsimp only [u_rep, dalembertU, dalembertPhi, J]; ring
    rw [hu_eq, h0D]; dsimp only [w₀_rep, u₀_rep]; rw [projIcc_of_mem hD.le x.2]; ring
  have hϑ0_eq : ϑ 0 = ϑ₀ := by
    dsimp only [ϑ, Z_fn]; rw [mul_zero, Real.exp_zero, mul_one, hu0_eq, hv0_eq]
    dsimp only [Z₀]; rw [sobolevBacksteppingZ_apply]; ring
  have hShiftCont := invWaveJ_continuous_shift_Lp (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'_mem
    hw₁_mem
  have hCont_v : ContinuousOn v (Ici 0) := by
    let fp : ℝ → L2Ioo D := fun t ↦
      (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem (le_max_right t 0)).1.toLp
        (fun x ↦ J (max t 0 + x))
    let fm : ℝ → L2Ioo D := fun t ↦
      (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem (le_max_right t 0)).2.toLp
        (fun x ↦ J (max t 0 - x))
    have hV_eqOn : EqOn (fun t ↦ (1 / 2 : ℝ) • (fp t + fm t)) v (Ici 0) := fun t ht ↦ by
      rw [hv_eq t ht]; apply Lp.ext
      filter_upwards [(hV_mem t ht).coeFn_toLp, Lp.coeFn_smul (1 / 2 : ℝ) (fp t + fm t),
        Lp.coeFn_add (fp t) (fm t),
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem
          (le_max_right t 0)).1.coeFn_toLp,
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem
          (le_max_right t 0)).2.coeFn_toLp] with x h0 h1 h2 h3 h4
      rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4, max_eq_left ht]; rfl
    exact ((hShiftCont.1.add hShiftCont.2).const_smul (1 / 2 : ℝ)).congr hV_eqOn.symm
  have hCont_grad : ContinuousOn (fun t ↦ TauCeti.W1p.gradient (u t)) (Ici 0) := by
    let fp : ℝ → L2Ioo D := fun t ↦
      (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem (le_max_right t 0)).1.toLp
        (fun x ↦ J (max t 0 + x))
    let fm : ℝ → L2Ioo D := fun t ↦
      (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem (le_max_right t 0)).2.toLp
        (fun x ↦ J (max t 0 - x))
    have hG_eqOn : EqOn (fun t ↦ (1 / 2 : ℝ) • (fp t - fm t))
        (fun t ↦ TauCeti.W1p.gradient (u t)) (Ici 0) := fun t ht ↦ by
      dsimp only; rw [hu_grad t ht]; apply Lp.ext
      filter_upwards [(hUx_mem t ht).coeFn_toLp, Lp.coeFn_smul (1 / 2 : ℝ) (fp t - fm t),
        Lp.coeFn_sub (fp t) (fm t),
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem
          (le_max_right t 0)).1.coeFn_toLp,
        (invWaveJ_slice_memLp_Ioo hD hc1 hw₀'_mem hw₁_mem
          (le_max_right t 0)).2.coeFn_toLp] with x h0 h1 h2 h3 h4
      rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4, max_eq_left ht]; rfl
    exact ((hShiftCont.1.sub hShiftCont.2).const_smul (1 / 2 : ℝ)).congr hG_eqOn.symm
  have hCont_val : ContinuousOn (fun t ↦ TauCeti.W1p.value (u t)) (Ici 0) := by
    intro t₀ (ht₀ : 0 ≤ t₀); rw [Metric.continuousWithinAt_iff]; intro ε hε
    let Cvol : ℝ := volume.real (Ioo (0 : ℝ) D) ^ (2 : ℝ)⁻¹ + 1
    have hCvol : 0 < Cvol := by positivity
    let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, J r
    have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_primitive_invWaveJ (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'_mem hw₁_mem
        (b := t₀ + 1 + D) (by linarith))
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ, hδpos, hδ⟩ := hUC (ε / Cvol) (div_pos hε hCvol)
    refine ⟨min δ 1, lt_min hδpos one_pos, fun {t} (ht : 0 ≤ t) hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    have ht_lt_d : |t - t₀| < δ := hdist.trans_le (min_le_left _ _)
    have ht_le_1 : t ≤ t₀ + 1 := by linarith [(abs_lt.mp (hdist.trans_le (min_le_right _ _))).2]
    rw [dist_eq_norm, hu_val t ht, hu_val t₀ ht₀, ← MemLp.toLp_sub (hU_mem t ht) (hU_mem t₀ ht₀)]
    have hBound : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) D),
        ‖((fun x ↦ u_rep x t) - fun x ↦ u_rep x t₀) y‖ ≤ ε / Cvol := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hdp : |F (t + y) - F (t₀ + y)| < ε / Cvol := by
        simpa only [Real.dist_eq] using hδ (t + y)
          ⟨by linarith [ht, hy.1, hD], by linarith [hy.2, ht_le_1]⟩
          (t₀ + y) ⟨by linarith [ht₀, hy.1, hD], by linarith [hy.2]⟩
          (by simpa [Real.dist_eq, add_sub_add_right_eq_sub] using ht_lt_d)
      have hdm : |F (t - y) - F (t₀ - y)| < ε / Cvol := by
        simpa only [Real.dist_eq] using hδ (t - y)
          ⟨by linarith [ht, hy.2], by linarith [hy.1, hD, ht_le_1]⟩
          (t₀ - y) ⟨by linarith [ht₀, hy.2], by linarith [hy.1, hD]⟩
          (by simpa [Real.dist_eq, sub_sub_sub_cancel_right] using ht_lt_d)
      have hSub : ((fun x ↦ u_rep x t) - fun x ↦ u_rep x t₀) y =
          (1 / 2) * (F (t + y) - F (t₀ + y)) + (1 / 2) * (F (t - y) - F (t₀ - y)) := by
        dsimp only [Pi.sub_apply, u_rep, dalembertU, dalembertPhi, F]; ring
      rw [hSub, Real.norm_eq_abs]
      calc |(1 / 2) * (F (t + y) - F (t₀ + y)) + (1 / 2) * (F (t - y) - F (t₀ - y))|
          ≤ |(1 / 2) * (F (t + y) - F (t₀ + y))| + |(1 / 2) * (F (t - y) - F (t₀ - y))| :=
            abs_add_le _ _
        _ = (1 / 2) * |F (t + y) - F (t₀ + y)| + (1 / 2) * |F (t - y) - F (t₀ - y)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2) * (ε / Cvol) + (1 / 2) * (ε / Cvol) := by linarith [hdp.le, hdm.le]
        _ = ε / Cvol := by ring
    have hLpLe := MemLp.norm_toLp_le_measureReal_rpow_mul (p := 2) (by norm_num)
      measure_Ioo_lt_top.ne ((hU_mem t ht).sub (hU_mem t₀ ht₀)) hBound
    simp only [ENNReal.toReal_ofNat] at hLpLe
    have hlt1 : volume.real (Ioo (0 : ℝ) D) ^ (2 : ℝ)⁻¹ < Cvol := by dsimp only [Cvol]; linarith
    exact hLpLe.trans_lt (by simpa [mul_div_cancel₀ _ hCvol.ne'] using
      mul_lt_mul_of_pos_right hlt1 (div_pos hε hCvol))
  have hCont_u : ContinuousOn u (Ici 0) := fun t₀ ht₀ ↦ by
    rw [ContinuousWithinAt, TauCeti.W1p.tendsto_iff_value_gradient]
    exact ⟨hCont_val t₀ ht₀, hCont_grad t₀ ht₀⟩
  have hCont_intU : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y)
      (Ici 0) := by
    have hEq : (fun s ↦ ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) =
        fun s ↦ ∫ y in Ioo (0 : ℝ) D, (TauCeti.W1p.value (u s)) y * (1 : ℝ) := by
      ext s; simp only [mul_one]
    rw [hEq]; exact (continuous_integral_mul_lp continuous_const).comp_continuousOn hCont_val
  have hCont_intGV : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v s y)
      (Ici 0) := by
    have hEq : (fun s ↦ ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v s y) =
        fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y * backsteppingG D y := by
      ext s; exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    rw [hEq]; exact (continuous_integral_mul_lp hGCont).comp_continuousOn hCont_v
  have hCont_ϑ : ContinuousOn ϑ (Ici 0) :=
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn).add (hCont_intU.const_mul _)).sub
      hCont_intGV
  have hWeakDtU : ∀ (φ : ℝ → ℝ), Continuous φ → ∀ t ≥ 0,
      (∫ y in Ioo (0 : ℝ) D,
        (TauCeti.W1p.value (u t) y - TauCeti.W1p.value (u 0) y) * φ y) =
      ∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, v s y * φ y := fun φ hφ t ht ↦ by
    have hSub : (∫ y in Ioo (0 : ℝ) D,
          (TauCeti.W1p.value (u t) y - TauCeti.W1p.value (u 0) y) * φ y) =
        ∫ y in Ioo (0 : ℝ) D, (dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t + y) +
          dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (t - y) -
          (dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (0 + y) +
            dalembertPhi D c₀ KBar u₀0 Z₀ w₀' w₁ (0 - y))) * φ y := by
      refine integral_congr_ae ?_; rw [hu_val t ht, hu_val 0 le_rfl]
      filter_upwards [(hU_mem t ht).coeFn_toLp, (hU_mem 0 le_rfl).coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2]; rfl
    have hRHS : (∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, v s y * φ y) =
        ∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, ((1 / 2) * (J (s + y) + J (s - y))) * φ y := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [hv_eq s (uIcc_of_le ht ▸ hs).1, setIntegral_lp_mul_toLp]; rfl
    rw [hSub, hRHS]; exact weak_dt_u_dalembert hD hc1 u₀0 hw₀'_mem hw₁_mem φ hφ ht
  have hWeakWave : ∀ (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ → ψ D = 0 → ∀ t ≥ 0,
      (∫ y in Ioo (0 : ℝ) D, (v t y - v 0 y) * ψ y) =
      -∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.gradient (u s) y * deriv ψ y :=
    fun ψ hψ hψD t ht ↦ by
      have hLHS : (∫ y in Ioo (0 : ℝ) D, (v t y - v 0 y) * ψ y) =
          ∫ y in Ioo (0 : ℝ) D,
            ((1 / 2) * (J (t + y) + J (t - y)) - (1 / 2) * (J (0 + y) + J (0 - y))) * ψ y := by
        refine integral_congr_ae ?_; rw [hv_eq t ht, hv_eq 0 le_rfl]
        filter_upwards [(hV_mem t ht).coeFn_toLp, (hV_mem 0 le_rfl).coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2]; rfl
      have hRHS : (-∫ s in (0 : ℝ)..t,
            ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.gradient (u s) y * deriv ψ y) =
          -∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D,
            ((1 / 2) * (J (s + y) - J (s - y))) * deriv ψ y := by
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hu_grad s (uIcc_of_le ht ▸ hs).1, setIntegral_lp_mul_toLp]; rfl
      rw [hLHS, hRHS]; exact weak_wave_neumann_dalembert hD hc1 hw₀'_mem hw₁_mem ψ hψ hψD ht
  have hZ_eq : ∀ t ≥ 0, sobolevBacksteppingZ D c₀ (ϑ t) (u t) (v t) = Z_fn t := fun t _ ↦ by
    rw [sobolevBacksteppingZ_apply]; dsimp only [ϑ]; ring
  have hDirD : ∀ t ≥ 0,
      TauCeti.W1p.intervalRepresentativeL hD (u t) ⟨D, right_mem_Icc.mpr hD.le⟩ =
        sobolevIdealControlLaw D c₀ KBar (ϑ t) (u t) (v t) := fun t ht ↦ by
    have hDMatch := targetW_integral_eq_backstepping_diff (Z₀ := Z₀) hParams' hw₀_rep_D hw₀_ftc
      hw₀'_mem hw₁_mem (right_mem_Icc.mpr hD.le) ht
    have hP0 : (∫ τ in (0 : ℝ)..(t + D), riemannP D c₀ w₀' w₁ τ) -
        ∫ τ in (0 : ℝ)..(t + 2 * D - D), riemannP D c₀ w₀' w₁ τ = 0 := by
      rw [show t + 2 * D - D = t + D by ring, sub_self]
    have hVInt : (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..D, (J (t + y) + J (t - y)) =
        ∫ y in Ioo (0 : ℝ) D, v t y := by
      rw [hv_eq t ht, setIntegral_toLp_eq, ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le,
        ← intervalIntegral.integral_const_mul]; rfl
    rw [hu_rep_eq t ht ⟨D, right_mem_Icc.mpr hD.le⟩, sobolevIdealControlLaw_apply, hZ_eq t ht]
    have hUeq : u_rep D t =
        (1 / 2) * ((∫ r in (0 : ℝ)..(t + D), J r) + ∫ r in (0 : ℝ)..(t - D), J r) + u₀0 := by
      dsimp only [u_rep, dalembertU, dalembertPhi, J]; ring
    change u_rep D t = KBar * Z_fn t - c₀ * ∫ y in Ioo (0 : ℝ) D, v t y
    rw [← hu₀0_eq] at hDMatch
    rw [hUeq, hDMatch, hP0, zero_add, hVInt, backsteppingGamma_self (by simpa [lam] using hDenom)]
  have hDotTheta : ∀ t ≥ 0,
      HasDerivWithinAt ϑ (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) (Ici 0) t := by
    have hIntEq : ∀ t ≥ 0, ϑ t - ϑ 0 =
        ∫ s in (0 : ℝ)..t, ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y := fun t ht ↦ by
      have hSubIci : [[(0 : ℝ), t]] ⊆ Ici 0 := fun s hs ↦ (uIcc_of_le ht ▸ hs).1
      have hZ_ftc : Z_fn t - Z_fn 0 = ∫ s in (0 : ℝ)..t, (D * KBar) * Z_fn s := by
        have hContZ : Continuous fun s ↦ (D * KBar) * Z_fn s :=
          continuous_const.mul (continuous_const.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
        have hd : ∀ s, HasDerivAt Z_fn ((D * KBar) * Z_fn s) s := fun s ↦
          (((Real.hasDerivAt_exp (-lam * s)).comp s (hasDerivAt_const_mul (-lam))).const_mul
            Z₀).congr_deriv (by dsimp only [Z_fn, lam]; ring)
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          (hContZ.intervalIntegrable 0 t)).symm
      have hU_int := hWeakDtU (fun _ ↦ 1) continuous_const t ht
      simp only [mul_one] at hU_int
      have hSubU : (∫ y in Ioo (0 : ℝ) D,
            TauCeti.W1p.value (u t) y - TauCeti.W1p.value (u 0) y) =
          (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) -
            ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u 0) y := by
        have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) D)) :=
          isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
        exact integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)
      rw [hSubU] at hU_int
      have hSmoothG : ContDiff ℝ 1 (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
      have hV_wave := hWeakWave (backsteppingG D) hSmoothG (backsteppingG_self D) t ht
      have hSubV : (∫ y in Ioo (0 : ℝ) D, (v t y - v 0 y) * backsteppingG D y) =
          (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) -
            ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v 0 y := by
        have hi : ∀ s, Integrable (fun y ↦ v s y * backsteppingG D y)
            (volume.restrict (Ioo (0 : ℝ) D)) := fun s ↦
          (Lp.memLp _).integrable_mul (memLp_of_continuousOn_bounded measurableSet_Ioo
            Ioo_subset_Icc_self (hGCont.continuousOn (s := Icc 0 D)))
        rw [show (∫ y in Ioo (0 : ℝ) D, (v t y - v 0 y) * backsteppingG D y) =
            (∫ y in Ioo (0 : ℝ) D, v t y * backsteppingG D y) -
              ∫ y in Ioo (0 : ℝ) D, v 0 y * backsteppingG D y by
          rw [← integral_sub (hi t) (hi 0)]
          exact integral_congr_ae (.of_forall fun _ ↦ sub_mul _ _ _)]
        simp_rw [integral_congr_ae (.of_forall fun y ↦ mul_comm (v _ y) _)]
      rw [hSubV] at hV_wave
      have hIBP : ∀ s ≥ 0, -(∫ y in Ioo (0 : ℝ) D,
            TauCeti.W1p.gradient (u s) y * deriv (backsteppingG D) y) =
          D * TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨D, right_mem_Icc.mpr hD.le⟩ -
            ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y := fun s _ ↦ by
        have hEq1 : -(∫ y in Ioo (0 : ℝ) D,
              TauCeti.W1p.gradient (u s) y * deriv (backsteppingG D) y) =
            ∫ y in Ioo (0 : ℝ) D, id y * TauCeti.W1p.gradient (u s) y := by
          rw [← integral_neg]
          exact integral_congr_ae (.of_forall fun y ↦ by
            simp only [id_eq, deriv_backsteppingG]; ring)
        rw [hEq1, integral_contDiff_mul_grad_eq_sub hD (u s) contDiff_id]
        simp [integral_congr_ae (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD (u s))]
      rw [← intervalIntegral.integral_neg] at hV_wave
      have hV_eq' : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) -
            (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v 0 y) =
          ∫ s in (0 : ℝ)..t,
            (D * (KBar * Z_fn s - c₀ * ∫ y in Ioo (0 : ℝ) D, v s y) -
              ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) := by
        rw [hV_wave]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
        rw [hIBP s hs0, hDirD s hs0, sobolevIdealControlLaw_apply, hZ_eq s hs0]
      have hContIntV : ContinuousOn (fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y) (Ici 0) := by
        have hEq : (fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y) =
            fun s ↦ ∫ y in Ioo (0 : ℝ) D, v s y * (1 : ℝ) := by ext s; simp
        rw [hEq]; exact (continuous_integral_mul_lp continuous_const).comp_continuousOn hCont_v
      have hContZ : ContinuousOn Z_fn (Ici 0) :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hiZ : IntervalIntegrable (fun s ↦ (D * KBar) * Z_fn s) volume 0 t :=
        ((hContZ.const_mul (D * KBar)).mono hSubIci).intervalIntegrable
      have hiV : IntervalIntegrable (fun s ↦ (-D * c₀) * ∫ y in Ioo (0 : ℝ) D, v s y) volume 0 t :=
        ((hContIntV.const_mul (-D * c₀)).mono hSubIci).intervalIntegrable
      have hiVU : IntervalIntegrable (fun s ↦
          D * (KBar * Z_fn s - c₀ * ∫ y in Ioo (0 : ℝ) D, v s y) -
            ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u s) y) volume 0 t :=
        ((((hContZ.const_mul KBar).sub (hContIntV.const_mul c₀)).const_mul D).sub
          hCont_intU |>.mono hSubIci).intervalIntegrable
      have hComb1 : ϑ t - ϑ 0 = (Z_fn t - Z_fn 0) +
          deriv (backsteppingG D) D * c₀ * ((∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u t) y) -
            ∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value (u 0) y) -
          ((∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v t y) -
            ∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v 0 y) := by dsimp only [ϑ]; ring
      rw [hComb1, hZ_ftc, hU_int, hV_eq', deriv_backsteppingG_self,
        ← intervalIntegral.integral_const_mul (-D * c₀),
        ← intervalIntegral.integral_add hiZ hiV, ← intervalIntegral.integral_sub (hiZ.add hiV) hiVU]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
    intro t ht
    have hd := (hasDerivWithinAt_const t (Ici 0) (ϑ 0)).add
      (hasDerivWithinAt_Ici_integral_contOn hCont_intU ht)
    simp only [zero_add] at hd
    refine hd.congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    simp only [Pi.add_apply]; linarith [hIntEq s hs]
  refine ⟨ϑ, u, v,
    { continuousOn_vartheta := hCont_ϑ
      continuousOn_u := hCont_u
      continuousOn_v := hCont_v
      dot_vartheta := hDotTheta
      weak_dt_u := hWeakDtU
      weak_wave_neumann := hWeakWave
      dirichlet_D := hDirD },
    hϑ0_eq, hu0_eq, hv0_eq, hZ_eq, hDirD, hu_rep_eq,
    fun t ht ↦ by rw [hu_grad t ht]; exact (hUx_mem t ht).coeFn_toLp,
    fun t ht ↦ by rw [hv_eq t ht]; exact (hV_mem t ht).coeFn_toLp⟩

end

end Papers.arxiv_2601_02607
