module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.PopulationBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Infection Lyapunov Functional and Grönwall Decay Machinery (`arXiv:2601.07403`, Section 3.2)

This module defines the weighted infection Lyapunov functional `infectionLyapunov` and proves the
linear-inhomogeneous Grönwall decay estimate `exp_decay_combined`, the box-dissipation inequality
`lyapunov_ineq_at_box`, and the first-exit-time trapping principle
`first_exit_time_contradiction` used to establish nonlinear local asymptotic stability of `p.dfe`
when $\mathcal{R}_0 < 1$.

## Main declarations

- `Papers.arxiv_2601_07403.infectionLyapunov`: weighted infection Lyapunov functional
  $W(x) = (I_1 + I_2 + I_{12} + I_{21}) + c (V_1 + V_2 + 2 V_{12})$.
- `Papers.arxiv_2601_07403.hasDerivAt_infectionLyapunov`: exact time derivative of
  `infectionLyapunov` along any differentiable solution of `vectorField p`.
- `Papers.arxiv_2601_07403.exp_decay_combined`: explicit exponential decay bound for
  scalar functions satisfying $g'(s) \le C e^{-\eta s} - a g(s)$.
- `Papers.arxiv_2601_07403.first_exit_time_contradiction`: bootstrap exit-time argument
  upgrading `|γ t i - p.dfe i| ≤ (B / 2) * exp (-η * t)` inside a box to global box invariance.
- `Papers.arxiv_2601_07403.lyapunov_ineq_at_box`: exponential dissipation of
  `infectionLyapunov` inside a sufficiently small admissible neighborhood of `p.dfe`.

## Source correspondence

Technical core for the local asymptotic stability theorem in
`twostrainbg.tex` (Section `\label{Subsec:R0}`, lines 546–552).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

/-- Weighted infection Lyapunov functional
$W(x) = (I_1 + I_2 + I_{12} + I_{21}) + c (V_1 + V_2 + 2 V_{12})$. -/
noncomputable def infectionLyapunov (c : ℝ) (x : DengueState) : ℝ :=
  (x 1 + x 2 + x 7 + x 8) + c * (x 11 + x 12 + 2 * x 13)

/-- Definitional unfolding of `infectionLyapunov`. -/
lemma infectionLyapunov_def (c : ℝ) (x : DengueState) :
    infectionLyapunov c x = (x 1 + x 2 + x 7 + x 8) + c * (x 11 + x 12 + 2 * x 13) := by rfl

/-- Exact time derivative of `infectionLyapunov c` along a differentiable solution `γ`. -/
lemma hasDerivAt_infectionLyapunov {p : ModelParams} (c : ℝ) {γ : ℝ → DengueState}
    {t : ℝ} (hγ : HasDerivAt γ (vectorField p (γ t)) t) :
    HasDerivAt (fun s ↦ infectionLyapunov c (γ s))
      ((vectorField p (γ t) 1 + vectorField p (γ t) 2 +
          vectorField p (γ t) 7 + vectorField p (γ t) 8) +
        c * (vectorField p (γ t) 11 + vectorField p (γ t) 12 +
          2 * vectorField p (γ t) 13)) t := by
  have hc : ∀ j : Fin 14, HasDerivAt (fun s ↦ γ s j) (vectorField p (γ t) j) t := fun j ↦ by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hγ
  have hd : HasDerivAt
      (fun s ↦ (γ s 1 + γ s 2 + γ s 7 + γ s 8) + c * (γ s 11 + γ s 12 + 2 * γ s 13))
      ((vectorField p (γ t) 1 + vectorField p (γ t) 2 +
          vectorField p (γ t) 7 + vectorField p (γ t) 8) +
        c * (vectorField p (γ t) 11 + vectorField p (γ t) 12 +
          2 * vectorField p (γ t) 13)) t := by
    convert ((((hc 1).add (hc 2)).add (hc 7)).add (hc 8)).add
      ((((hc 11).add (hc 12)).add ((hc 13).const_mul 2)).const_mul c) using 1
  simpa only [infectionLyapunov_def] using hd

/-- Each coordinate deviation from `p.dfe` is bounded above by the Euclidean distance to
`p.dfe`. -/
lemma dist_dfe_ge_coord (p : ModelParams) (x : DengueState) (i : Fin 14) :
    |x i - p.dfe i| ≤ ‖x - p.dfe‖ := by
  simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - p.dfe) i

private lemma sum_sq_le_fourteen_mul_max (v : Fin 14 → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, |v i| ≤ B) : ‖ofPi v‖ ≤ 4 * B := by
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∀ i : Fin 14, ‖ofPi v i‖ ^ 2 ≤ B ^ 2 := fun i ↦ by
    rw [ofPi_apply, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  have hsum : ∑ i : Fin 14, ‖ofPi v i‖ ^ 2 ≤ (4 * B) ^ 2 := by
    calc ∑ i : Fin 14, ‖ofPi v i‖ ^ 2
        ≤ ∑ _ : Fin 14, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq i
      _ = 14 * B ^ 2 := by simp
      _ ≤ (4 * B) ^ 2 := by nlinarith [sq_nonneg B]
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsum⟩

/-- Coordinatewise `ℓ^∞` bound of radius `B` implies Euclidean distance at most `4 * B`. -/
lemma norm_sub_dfe_le_four_mul {p : ModelParams} {x : DengueState} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i : Fin 14, |x i - p.dfe i| ≤ B) : ‖x - p.dfe‖ ≤ 4 * B := by
  have heq : x - p.dfe = ofPi (fun i ↦ x i - p.dfe i) := by ext i; rfl
  rw [heq]
  exact sum_sq_le_fourteen_mul_max _ hB hx

private lemma linear_decay_step {g : ℝ → ℝ} {a C η : ℝ} (hneq : a ≠ η) {t : ℝ} (ht : 0 ≤ t)
    (hg_cont : ContinuousOn g (Icc 0 t))
    (hg' : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt g d s ∧ d ≤ C * Real.exp (-η * s) - a * g s) :
    g t ≤ g 0 * Real.exp (-a * t) +
      (C / |a - η|) * (Real.exp (-min a η * t) - Real.exp (-max a η * t)) := by
  let f : ℝ → ℝ := fun s ↦ g s * Real.exp (a * s) -
    (C / (a - η)) * (Real.exp ((a - η) * s) - 1)
  have hf0 : f 0 = g 0 := by simp [f]
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    refine (hg_cont.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub ?_
    exact continuousOn_const.mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn)
  have hf' : ∀ s ∈ Ioo 0 t, ∃ df, HasDerivAt f df s ∧ df ≤ 0 := fun s hs ↦ by
    obtain ⟨dg, hdg, hle⟩ := hg' s hs
    have hexpa : HasDerivAt (fun r ↦ Real.exp (a * r)) (a * Real.exp (a * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp
    have hexp_diff : HasDerivAt (fun r ↦ (C / (a - η)) * (Real.exp ((a - η) * r) - 1))
        (C * Real.exp ((a - η) * s)) s := by
      have h1 : HasDerivAt (fun r ↦ Real.exp ((a - η) * r) - 1)
          ((a - η) * Real.exp ((a - η) * s)) s := by
        simpa [mul_comm] using (((hasDerivAt_id s).const_mul (a - η)).exp).sub_const 1
      convert h1.const_mul (C / (a - η)) using 1
      have hsub_ne : a - η ≠ 0 := sub_ne_zero.2 hneq
      field_simp [hsub_ne]
    refine ⟨_, (hdg.mul hexpa).sub hexp_diff, ?_⟩
    have hexp_split : Real.exp ((a - η) * s) = Real.exp (-η * s) * Real.exp (a * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hpos : 0 < Real.exp (a * s) := Real.exp_pos _
    nlinarith
  classical
  let df : ℝ → ℝ := fun s ↦ if hs : s ∈ Ioo 0 t then (hf' s hs).choose else 0
  have hdf1 : ∀ s ∈ Ioo 0 t, HasDerivAt f (df s) s := fun s hs ↦ by
    dsimp only [df]; rw [dite_eq_left hs]; exact (hf' s hs).choose_spec.1
  have hdf2 : ∀ s ∈ Ioo 0 t, df s ≤ (0 : ℝ) * f s := fun s hs ↦ by
    dsimp only [df]; rw [dite_eq_left hs, zero_mul]
    exact (hf' s hs).choose_spec.2
  have hgron := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ (0 : ℝ)) ht hf_cont
    continuousOn_const intervalIntegrable_const hdf1 hdf2
  simp only [intervalIntegral.integral_zero, Real.exp_zero, mul_one] at hgron
  rw [hf0] at hgron
  have hmul := mul_le_mul_of_nonneg_right hgron (Real.exp_pos (-a * t)).le
  have hexp_cancel : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_eta : Real.exp ((a - η) * t) * Real.exp (-a * t) = Real.exp (-η * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlhs : f t * Real.exp (-a * t) =
      g t - (C / (a - η)) * (Real.exp (-η * t) - Real.exp (-a * t)) := by
    dsimp only [f]
    calc (g t * Real.exp (a * t) - C / (a - η) * (Real.exp ((a - η) * t) - 1)) * Real.exp (-a * t)
        = g t * (Real.exp (a * t) * Real.exp (-a * t)) -
            (C / (a - η)) * (Real.exp ((a - η) * t) * Real.exp (-a * t) - Real.exp (-a * t)) := by
            ring
      _ = g t - (C / (a - η)) * (Real.exp (-η * t) - Real.exp (-a * t)) := by
            rw [hexp_cancel, hexp_eta, mul_one]
  rw [hlhs] at hmul
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have habs : |a - η| = η - a := by rw [abs_of_neg (sub_neg.2 hlt)]; ring
    have hmin : min a η = a := min_eq_left hlt.le
    have hmax : max a η = η := max_eq_right hlt.le
    rw [habs, hmin, hmax]
    have hterm : (C / (a - η)) * (Real.exp (-η * t) - Real.exp (-a * t)) =
        (C / (η - a)) * (Real.exp (-a * t) - Real.exp (-η * t)) := by
      have h1 : a - η ≠ 0 := sub_ne_zero.2 hlt.ne
      have h2 : η - a ≠ 0 := sub_ne_zero.2 hlt.ne'
      field_simp [h1, h2]; ring
    linarith
  · have habs : |a - η| = a - η := abs_of_pos (sub_pos.2 hgt)
    have hmin : min a η = η := min_eq_right hgt.le
    have hmax : max a η = a := max_eq_left hgt.le
    rw [habs, hmin, hmax]
    linarith

private lemma exp_decay_of_linear_inhomog {g : ℝ → ℝ} {a C η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hC : 0 ≤ C) {t : ℝ} (ht : 0 ≤ t)
    (hg_cont : ContinuousOn g (Icc 0 t))
    (hg' : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt g d s ∧ d ≤ C * Real.exp (-η * s) - a * g s) :
    g t ≤ g 0 * Real.exp (-a * t) +
      (2 * C / min a η) * Real.exp (-(min a η / 2) * t) := by
  let η' : ℝ := min a η / 2
  have hη'_pos : 0 < η' := half_pos (lt_min ha hη)
  have hη'_lt_a : η' < a := by
    have hle : min a η ≤ a := min_le_left a η
    dsimp only [η']; linarith
  have hg'' : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt g d s ∧ d ≤ C * Real.exp (-η' * s) - a * g s := by
    intro s hs
    obtain ⟨d, hd, hle⟩ := hg' s hs
    have hexp_le : Real.exp (-η * s) ≤ Real.exp (-η' * s) := by
      apply Real.exp_le_exp.2
      have hle' : η' ≤ η := by
        have hle2 : min a η ≤ η := min_le_right a η
        dsimp only [η']; linarith
      nlinarith [hs.1]
    exact ⟨d, hd, hle.trans (by nlinarith)⟩
  have hstep := linear_decay_step hη'_lt_a.ne' ht hg_cont hg''
  have habs : |a - η'| = a - η' := abs_of_pos (sub_pos.2 hη'_lt_a)
  have hmin : min a η' = η' := min_eq_right hη'_lt_a.le
  rw [habs, hmin] at hstep
  have hsub_ge : min a η / 2 ≤ a - η' := by
    have hle : min a η ≤ a := min_le_left a η
    dsimp only [η']; linarith
  have hdiv_le : C / (a - η') ≤ 2 * C / min a η := by
    have hm_pos : 0 < min a η := lt_min ha hη
    have hpos_half : 0 < min a η / 2 := half_pos hm_pos
    calc C / (a - η') ≤ C / (min a η / 2) := by
          rcases eq_or_lt_of_le hC with rfl | hC_pos
          · simp
          · exact div_le_div_of_nonneg_left hC_pos.le hpos_half hsub_ge
      _ = 2 * C / min a η := by field_simp [hm_pos.ne']
  have hdiff_le : Real.exp (-η' * t) - Real.exp (-max a η' * t) ≤ Real.exp (-η' * t) := by
    linarith [Real.exp_pos (-max a η' * t)]
  have hprod_le : (C / (a - η')) * (Real.exp (-η' * t) - Real.exp (-max a η' * t)) ≤
      (2 * C / min a η) * Real.exp (-η' * t) := by
    have h1 : (C / (a - η')) * (Real.exp (-η' * t) - Real.exp (-max a η' * t)) ≤
        (C / (a - η')) * Real.exp (-η' * t) :=
      mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hC (sub_pos.2 hη'_lt_a).le)
    have h2 : (C / (a - η')) * Real.exp (-η' * t) ≤ (2 * C / min a η) * Real.exp (-η' * t) :=
      mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
    exact h1.trans h2
  dsimp only [η'] at hstep hprod_le
  linarith

/-- Explicit exponential decay estimate for scalar functions satisfying a linear-inhomogeneous
differential inequality $g'(s) \le C e^{-\eta s} - a g(s)$ on $(0, t)$. -/
lemma exp_decay_combined {g : ℝ → ℝ} {a C η g0 : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hC : 0 ≤ C) (hg0_nn : 0 ≤ g0) {t : ℝ} (ht : 0 ≤ t) (hg0 : g 0 ≤ g0)
    (hg_cont : ContinuousOn g (Icc 0 t))
    (hg' : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt g d s ∧ d ≤ C * Real.exp (-η * s) - a * g s) :
    g t ≤ (g0 + 2 * C / min a η) * Real.exp (-(min a η / 2) * t) := by
  have hdec := exp_decay_of_linear_inhomog ha hη hC ht hg_cont hg'
  have hexp_a : Real.exp (-a * t) ≤ Real.exp (-(min a η / 2) * t) := by
    apply Real.exp_le_exp.2
    have hm : min a η ≤ a := min_le_left a η
    have hm_pos : 0 < min a η := lt_min ha hη
    nlinarith
  have h0_le : g 0 * Real.exp (-a * t) ≤ g0 * Real.exp (-(min a η / 2) * t) := by
    rcases le_total (g 0) 0 with hle0 | hge0
    · exact (mul_nonpos_of_nonpos_of_nonneg hle0 (Real.exp_pos _).le).trans
        (mul_nonneg hg0_nn (Real.exp_pos _).le)
    · exact (mul_le_mul_of_nonneg_right hg0 (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hexp_a hg0_nn)
  calc g t ≤ g 0 * Real.exp (-a * t) + (2 * C / min a η) * Real.exp (-(min a η / 2) * t) := hdec
    _ ≤ g0 * Real.exp (-(min a η / 2) * t) +
          (2 * C / min a η) * Real.exp (-(min a η / 2) * t) := by linarith
    _ = (g0 + 2 * C / min a η) * Real.exp (-(min a η / 2) * t) := by ring

private lemma coeff_V_upper_bound {α σ S U B rV gapV : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hS : 0 < S) (hU : 0 < U) (hB : 0 < B) (hB2 : B ≤ U / 2) (hgapV : 0 < gapV)
    (hrV : rV = gapV * U ^ 2 / (4 * (α * (S + U) + 2 * σ * U))) (hBrV : B ≤ rV) :
    (α * (S + B) + 2 * σ * B) / (U - B) ≤ α * S / U + gapV / 2 := by
  have hsubU : U / 2 ≤ U - B := by linarith
  have hsubU_pos : 0 < U - B := by linarith
  have hK_pos : 0 < α * (S + U) + 2 * σ * U := by positivity
  have hdiff : (α * (S + B) + 2 * σ * B) / (U - B) - α * S / U =
      ((α * (S + U) + 2 * σ * U) * B) / (U * (U - B)) := by
    field_simp [hU.ne', hsubU_pos.ne']; ring
  have hden : U ^ 2 / 2 ≤ U * (U - B) := by nlinarith
  have hnum_pos : 0 < (α * (S + U) + 2 * σ * U) * B := mul_pos hK_pos hB
  have hquot : ((α * (S + U) + 2 * σ * U) * B) / (U * (U - B)) ≤
      ((α * (S + U) + 2 * σ * U) * rV) / (U ^ 2 / 2) := by
    have h1 : ((α * (S + U) + 2 * σ * U) * B) / (U * (U - B)) ≤
        ((α * (S + U) + 2 * σ * U) * B) / (U ^ 2 / 2) :=
      div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden
    have h2 : ((α * (S + U) + 2 * σ * U) * B) / (U ^ 2 / 2) ≤
        ((α * (S + U) + 2 * σ * U) * rV) / (U ^ 2 / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBrV hK_pos.le) (by positivity)
    exact h1.trans h2
  have hrV_eval : ((α * (S + U) + 2 * σ * U) * rV) / (U ^ 2 / 2) = gapV / 2 := by
    rw [hrV]; field_simp [hU.ne', hK_pos.ne']; norm_num
  linarith

private lemma coeff_I_upper_bound {c β S U B rI gapI : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hS : 0 < S) (hU : 0 < U) (hB : 0 < B) (hB2 : B ≤ S / 2) (hgapI : 0 < gapI)
    (hrI : rI = gapI * S ^ 2 / (4 * c * β * (2 * S + U))) (hBrI : B ≤ rI) :
    c * (β * (U + 2 * B) / (S - B)) ≤ c * β * U / S + gapI / 2 := by
  have hsubS : S / 2 ≤ S - B := by linarith
  have hsubS_pos : 0 < S - B := by linarith
  have hK_pos : 0 < c * β * (2 * S + U) := by positivity
  have hdiff : c * (β * (U + 2 * B) / (S - B)) - c * β * U / S =
      (c * β * (2 * S + U) * B) / (S * (S - B)) := by
    field_simp [hS.ne', hsubS_pos.ne']; ring
  have hden : S ^ 2 / 2 ≤ S * (S - B) := by nlinarith
  have hnum_pos : 0 < c * β * (2 * S + U) * B := mul_pos hK_pos hB
  have hquot : (c * β * (2 * S + U) * B) / (S * (S - B)) ≤
      (c * β * (2 * S + U) * rI) / (S ^ 2 / 2) := by
    have h1 : (c * β * (2 * S + U) * B) / (S * (S - B)) ≤
        (c * β * (2 * S + U) * B) / (S ^ 2 / 2) :=
      div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden
    have h2 : (c * β * (2 * S + U) * B) / (S ^ 2 / 2) ≤
        (c * β * (2 * S + U) * rI) / (S ^ 2 / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBrI hK_pos.le) (by positivity)
    exact h1.trans h2
  have hrI_eval : (c * β * (2 * S + U) * rI) / (S ^ 2 / 2) = gapI / 2 := by
    rw [hrI]; field_simp [hS.ne', hK_pos.ne']; norm_num
  linarith

/-- First-exit-time bootstrap principle: if a continuous curve `γ : ℝ → DengueState` starts inside
the `B / 8`-box around `p.dfe` and any stay inside the `B`-box on `[0, T]` forces tightening to
`B / 2 * exp (-ηAll * t)`, then `γ` stays inside the `B`-box for all `t ≥ 0`. -/
lemma first_exit_time_contradiction {p : ModelParams} {γ : ℝ → DengueState} {B ηAll : ℝ}
    (hB : 0 < B) (hηAll : 0 < ηAll)
    (hcoord0 : ∀ i : Fin 14, |γ 0 i - p.dfe i| < B / 8)
    (hcont : ContinuousOn γ (Ici 0))
    (hprop : ∀ {T : ℝ}, 0 ≤ T → (∀ s ∈ Icc 0 T, ∀ i : Fin 14, |γ s i - p.dfe i| ≤ B) →
      ∀ t ∈ Icc 0 T, ∀ i : Fin 14, |γ t i - p.dfe i| ≤ (B / 2) * Real.exp (-ηAll * t)) :
    ∀ t ≥ 0, ∀ i : Fin 14, |γ t i - p.dfe i| ≤ B := by
  intro T hT
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁⟩ := hnot
  let E : Set ℝ := {s ∈ Icc 0 T | ∃ i : Fin 14, B ≤ |γ s i - p.dfe i|}
  have hEne : E.Nonempty := ⟨T, right_mem_Icc.2 hT, i₁, hi₁.le⟩
  have hEbdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hEclosed : IsClosed E := by
    have hEach : ∀ i : Fin 14, IsClosed {s ∈ Icc 0 T | B ≤ |γ s i - p.dfe i|} := fun i ↦ by
      have hci : ContinuousOn (fun s ↦ γ s i) (Icc 0 T) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (hcont.mono Icc_subset_Ici_self)
      have hcont' : ContinuousOn (fun r ↦ |γ r i - p.dfe i|) (Icc 0 T) :=
        (hci.sub continuousOn_const).abs
      exact hcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have heqE : E = ⋃ i : Fin 14, {s ∈ Icc 0 T | B ≤ |γ s i - p.dfe i|} := by
      ext s; simp [E]
    rw [heqE]
    exact isClosed_iUnion_of_finite hEach
  let t₀ : ℝ := sInf E
  have ht₀_mem : t₀ ∈ E := hEclosed.csInf_mem hEne hEbdd
  obtain ⟨i₀, hi₀_ge⟩ := ht₀_mem.2
  have hbefore : ∀ s ∈ Ico 0 t₀, ∀ i : Fin 14, |γ s i - p.dfe i| ≤ B := by
    intro s hs i
    by_contra hgt
    push Not at hgt
    have hsE : s ∈ E := ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, i, hgt.le⟩
    exact (csInf_le hEbdd hsE).not_gt hs.2
  have hbox_t₀ : ∀ s ∈ Icc 0 t₀, ∀ i : Fin 14, |γ s i - p.dfe i| ≤ B := by
    intro s hs i
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · rcases eq_or_lt_of_le ht₀_mem.1.1 with h0eq | ht₀_pos
      · rw [← h0eq]
        exact (hcoord0 i).le.trans (by linarith)
      · have hc_at : ContinuousWithinAt (fun r ↦ |γ r i - p.dfe i|) (Ici 0) t₀ := by
          have hc_coord : ContinuousWithinAt (fun r ↦ γ r i) (Ici 0) t₀ :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousWithinAt.comp
              (hcont t₀ (mem_Ici.2 ht₀_mem.1.1)) (mapsTo_univ _ _)
          exact (hc_coord.sub continuousWithinAt_const).abs
        have hle_nhds : 𝓝[<] t₀ ≤ 𝓝[Ici 0] t₀ :=
          nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun _ hr ↦ hr.1.le)
        have htend : Tendsto (fun r ↦ |γ r i - p.dfe i|) (𝓝[<] t₀) (𝓝 |γ t₀ i - p.dfe i|) :=
          hc_at.tendsto.mono_left hle_nhds
        have hev : ∀ᶠ r in 𝓝[<] t₀, |γ r i - p.dfe i| ≤ B := by
          filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with r hr
          exact hbefore r ⟨hr.1.le, hr.2⟩ i
        exact le_of_tendsto htend hev
    · exact hbefore s ⟨hs.1, hslt⟩ i
  have htight := hprop ht₀_mem.1.1 hbox_t₀ t₀ (right_mem_Icc.2 ht₀_mem.1.1) i₀
  have hexp1 : Real.exp (-ηAll * t₀) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [hηAll, ht₀_mem.1.1]
  have hle_half : |γ t₀ i₀ - p.dfe i₀| ≤ B / 2 :=
    htight.trans (by nlinarith [Real.exp_pos (-ηAll * t₀)])
  linarith

/-- Box dissipation inequality for `infectionLyapunov` inside an admissible `B`-neighborhood of
`p.dfe` when $\mathcal{R}_0 < 1$. -/
lemma lyapunov_ineq_at_box {p : ModelParams} {c gapI gapV rI rV B ηW : ℝ}
    (hc_pos : 0 < c) (hgapI : gapI = p.γbar - c * p.β * p.dfeU / p.dfeS)
    (hgapV : gapV = c * p.κ - p.α * p.dfeS / p.dfeU)
    (hrI : rI = gapI * p.dfeS ^ 2 / (4 * c * p.β * (2 * p.dfeS + p.dfeU)))
    (hrV : rV = gapV * p.dfeU ^ 2 / (4 * (p.α * (p.dfeS + p.dfeU) + 2 * p.σ * p.dfeU)))
    (hgapI_pos : 0 < gapI) (hgapV_pos : 0 < gapV)
    (hB : 0 < B) (hB_le_S2 : B ≤ p.dfeS / 2) (hB_le_U2 : B ≤ p.dfeU / 2)
    (hB_le_rI : B ≤ rI) (hB_le_rV : B ≤ rV) (hηW : ηW = min (gapI / 2) (gapV / (2 * c)))
    {x : DengueState} (hAdm : IsAdmissibleState x)
    (hbox : ∀ i : Fin 14, |x i - p.dfe i| ≤ B) :
    (vectorField p x 1 + vectorField p x 2 + vectorField p x 7 + vectorField p x 8) +
      c * (vectorField p x 11 + vectorField p x 12 + 2 * vectorField p x 13) ≤
      -ηW * infectionLyapunov c x := by
  have hS_pos : 0 < p.dfeS := p.dfeS_pos
  have hU_pos : 0 < p.dfeU := p.dfeU_pos
  have hα_pos : 0 < p.α := p.α_pos
  have hβ_pos : 0 < p.β := p.β_pos
  have hσ_pos : 0 < p.σ := p.σ_pos
  have hB_lt_S : B < p.dfeS := by linarith
  have hB_lt_U : B < p.dfeU := by linarith
  have hnn := hAdm.1
  have h0_ge : p.dfeS - B ≤ x 0 := by
    have h1 := (abs_le.1 (hbox 0)).1; simp only [ModelParams.dfe_0] at h1; linarith
  have h0_le : x 0 ≤ p.dfeS + B := by
    have h1 := (abs_le.1 (hbox 0)).2; simp only [ModelParams.dfe_0] at h1; linarith
  have h5_le : x 5 ≤ B := by
    have h1 := (abs_le.1 (hbox 5)).2; simp only [ModelParams.dfe_5] at h1; linarith
  have h6_le : x 6 ≤ B := by
    have h1 := (abs_le.1 (hbox 6)).2; simp only [ModelParams.dfe_6] at h1; linarith
  have h10_ge : p.dfeU - B ≤ x 10 := by
    have h1 := (abs_le.1 (hbox 10)).1; simp only [ModelParams.dfe_10] at h1; linarith
  have h10_le : x 10 ≤ p.dfeU + B := by
    have h1 := (abs_le.1 (hbox 10)).2; simp only [ModelParams.dfe_10] at h1; linarith
  have hNs_ge : p.dfeS - B ≤ humanPop x := by
    rw [humanPop_def]
    linarith [h0_ge, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7, hnn 8, hnn 9]
  have hMs_ge : p.dfeU - B ≤ vectorPop x := by
    rw [vectorPop_def]
    linarith [h10_ge, hnn 11, hnn 12, hnn 13]
  have hNs_pos : 0 < humanPop x := lt_of_lt_of_le (sub_pos.2 hB_lt_S) hNs_ge
  have hMs_pos : 0 < vectorPop x := lt_of_lt_of_le (sub_pos.2 hB_lt_U) hMs_ge
  let IH : ℝ := x 1 + x 2 + x 7 + x 8
  let VH : ℝ := x 11 + x 12 + 2 * x 13
  have hIH_nonneg : 0 ≤ IH := by dsimp only [IH]; linarith [hnn 1, hnn 2, hnn 7, hnn 8]
  have hVH_nonneg : 0 ≤ VH := by dsimp only [VH]; linarith [hnn 11, hnn 12, hnn 13]
  have hH_gain : vectorField p x 1 + vectorField p x 2 +
      vectorField p x 7 + vectorField p x 8 ≤
      ((p.α * (p.dfeS + B) + 2 * p.σ * B) / (p.dfeU - B)) * VH - p.γbar * IH := by
    simp only [vectorField_1, vectorField_2, vectorField_7, vectorField_8]
    have hnum : p.α * x 0 * (x 11 + x 13) + p.α * x 0 * (x 12 + x 13) +
        p.σ * x 5 * (x 12 + x 13) + p.σ * x 6 * (x 11 + x 13) ≤
        (p.α * (p.dfeS + B) + 2 * p.σ * B) * VH := by
      dsimp only [VH]
      have h11 := hnn 11; have h12 := hnn 12; have h13 := hnn 13
      have ht0 : p.α * x 0 * (x 11 + x 13) + p.α * x 0 * (x 12 + x 13) =
          p.α * x 0 * (x 11 + x 12 + 2 * x 13) := by ring
      have ht0_le : p.α * x 0 * (x 11 + x 12 + 2 * x 13) ≤
          p.α * (p.dfeS + B) * (x 11 + x 12 + 2 * x 13) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0_le hα_pos.le) (by linarith)
      have ht5_le : p.σ * x 5 * (x 12 + x 13) ≤ p.σ * B * (x 12 + x 13) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5_le hσ_pos.le) (by linarith)
      have ht6_le : p.σ * x 6 * (x 11 + x 13) ≤ p.σ * B * (x 11 + x 13) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6_le hσ_pos.le) (by linarith)
      have ht56_le : p.σ * B * (x 12 + x 13) + p.σ * B * (x 11 + x 13) ≤
          2 * p.σ * B * (x 11 + x 12 + 2 * x 13) := by
        have hσB : 0 ≤ p.σ * B := mul_nonneg hσ_pos.le hB.le
        have hle_sum : (x 12 + x 13) + (x 11 + x 13) ≤
            2 * (x 11 + x 12 + 2 * x 13) := by linarith
        calc p.σ * B * (x 12 + x 13) + p.σ * B * (x 11 + x 13)
            = p.σ * B * ((x 12 + x 13) + (x 11 + x 13)) := by ring
          _ ≤ p.σ * B * (2 * (x 11 + x 12 + 2 * x 13)) :=
              mul_le_mul_of_nonneg_left hle_sum hσB
          _ = 2 * p.σ * B * (x 11 + x 12 + 2 * x 13) := by ring
      linarith
    have hdiv1 : (p.α / vectorPop x) * x 0 * (x 11 + x 13) +
        (p.α / vectorPop x) * x 0 * (x 12 + x 13) +
        (p.σ / vectorPop x) * x 5 * (x 12 + x 13) +
        (p.σ / vectorPop x) * x 6 * (x 11 + x 13) =
        (p.α * x 0 * (x 11 + x 13) + p.α * x 0 * (x 12 + x 13) +
          p.σ * x 5 * (x 12 + x 13) + p.σ * x 6 * (x 11 + x 13)) / vectorPop x := by ring
    have hdiv2 : (p.α * x 0 * (x 11 + x 13) + p.α * x 0 * (x 12 + x 13) +
        p.σ * x 5 * (x 12 + x 13) + p.σ * x 6 * (x 11 + x 13)) / vectorPop x ≤
        (p.α * (p.dfeS + B) + 2 * p.σ * B) * VH / (p.dfeU - B) := by
      have h1 : (p.α * x 0 * (x 11 + x 13) + p.α * x 0 * (x 12 + x 13) +
          p.σ * x 5 * (x 12 + x 13) + p.σ * x 6 * (x 11 + x 13)) / vectorPop x ≤
          (p.α * (p.dfeS + B) + 2 * p.σ * B) * VH / vectorPop x :=
        div_le_div_of_nonneg_right hnum hMs_pos.le
      have h2 : (p.α * (p.dfeS + B) + 2 * p.σ * B) * VH / vectorPop x ≤
          (p.α * (p.dfeS + B) + 2 * p.σ * B) * VH / (p.dfeU - B) := by
        have hnonneg : 0 ≤ (p.α * (p.dfeS + B) + 2 * p.σ * B) * VH :=
          mul_nonneg (by positivity) hVH_nonneg
        rcases eq_or_lt_of_le hnonneg with heq0 | hpos0
        · rw [← heq0]; simp
        · exact div_le_div_of_nonneg_left hpos0.le (sub_pos.2 hB_lt_U) hMs_ge
      exact h1.trans h2
    have hmul_div : ((p.α * (p.dfeS + B) + 2 * p.σ * B) / (p.dfeU - B)) * VH =
        (p.α * (p.dfeS + B) + 2 * p.σ * B) * VH / (p.dfeU - B) :=
      div_mul_eq_mul_div _ _ _
    have hδ_ge : p.γbar * (x 7 + x 8) ≤ p.δbar * (x 7 + x 8) := by
      have hle : p.γbar ≤ p.δbar := by rw [p.γbar_def, p.δbar_def]; linarith [p.δ_nonneg]
      exact mul_le_mul_of_nonneg_right hle (add_nonneg (hnn 7) (hnn 8))
    dsimp only [IH]
    linarith
  have hV_gain : vectorField p x 11 + vectorField p x 12 + 2 * vectorField p x 13 ≤
      (p.β * (p.dfeU + 2 * B) / (p.dfeS - B)) * IH - p.κ * VH := by
    simp only [vectorField_11, vectorField_12, vectorField_13]
    have hident : ((p.β / humanPop x) * x 10 * (x 1 + x 8) -
        (p.β / humanPop x) * x 11 * (x 2 + x 7) - p.κ * x 11) +
      ((p.β / humanPop x) * x 10 * (x 2 + x 7) -
        (p.β / humanPop x) * x 12 * (x 1 + x 8) - p.κ * x 12) +
      2 * ((p.β / humanPop x) * x 11 * (x 2 + x 7) +
        (p.β / humanPop x) * x 12 * (x 1 + x 8) - p.κ * x 13) =
      (p.β * ((x 10 + x 12) * (x 1 + x 8) +
        (x 10 + x 11) * (x 2 + x 7))) / humanPop x - p.κ * VH := by
      dsimp only [VH]; ring
    rw [hident]
    have hnum : p.β * ((x 10 + x 12) * (x 1 + x 8) + (x 10 + x 11) * (x 2 + x 7)) ≤
        p.β * (p.dfeU + 2 * B) * IH := by
      dsimp only [IH]
      have h1 := hnn 1; have h2 := hnn 2; have h7 := hnn 7; have h8 := hnn 8
      have ht1 : (x 10 + x 12) * (x 1 + x 8) ≤ (p.dfeU + 2 * B) * (x 1 + x 8) :=
        mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hbox 12)).2, ModelParams.dfe_12 p])
          (by linarith)
      have ht2 : (x 10 + x 11) * (x 2 + x 7) ≤ (p.dfeU + 2 * B) * (x 2 + x 7) :=
        mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hbox 11)).2, ModelParams.dfe_11 p])
          (by linarith)
      have hsum_le : (x 10 + x 12) * (x 1 + x 8) + (x 10 + x 11) * (x 2 + x 7) ≤
          (p.dfeU + 2 * B) * (x 1 + x 2 + x 7 + x 8) := by linarith
      calc p.β * ((x 10 + x 12) * (x 1 + x 8) + (x 10 + x 11) * (x 2 + x 7))
          ≤ p.β * ((p.dfeU + 2 * B) * (x 1 + x 2 + x 7 + x 8)) :=
            mul_le_mul_of_nonneg_left hsum_le hβ_pos.le
        _ = p.β * (p.dfeU + 2 * B) * (x 1 + x 2 + x 7 + x 8) := by ring
    have hdiv : (p.β * ((x 10 + x 12) * (x 1 + x 8) + (x 10 + x 11) * (x 2 + x 7))) /
        humanPop x ≤ (p.β * (p.dfeU + 2 * B) / (p.dfeS - B)) * IH := by
      rw [div_mul_eq_mul_div]
      have h1 : (p.β * ((x 10 + x 12) * (x 1 + x 8) +
          (x 10 + x 11) * (x 2 + x 7))) / humanPop x ≤
          (p.β * (p.dfeU + 2 * B) * IH) / humanPop x :=
        div_le_div_of_nonneg_right hnum hNs_pos.le
      have h2 : (p.β * (p.dfeU + 2 * B) * IH) / humanPop x ≤
          (p.β * (p.dfeU + 2 * B) * IH) / (p.dfeS - B) := by
        have hnonneg : 0 ≤ p.β * (p.dfeU + 2 * B) * IH := mul_nonneg (by positivity) hIH_nonneg
        rcases eq_or_lt_of_le hnonneg with heq0 | hpos0
        · rw [← heq0]; simp
        · exact div_le_div_of_nonneg_left hpos0.le (sub_pos.2 hB_lt_S) hNs_ge
      exact h1.trans h2
    linarith
  have hcoeff_V := coeff_V_upper_bound hα_pos hσ_pos hS_pos hU_pos hB hB_le_U2 hgapV_pos hrV
    hB_le_rV
  have hcoeff_I := coeff_I_upper_bound hc_pos hβ_pos hS_pos hU_pos hB hB_le_S2 hgapI_pos hrI
    hB_le_rI
  have hηI : ηW ≤ gapI / 2 := by rw [hηW]; exact min_le_left _ _
  have hηV : c * ηW ≤ gapV / 2 := by
    have h1 : ηW ≤ gapV / (2 * c) := by rw [hηW]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    have h3 : c * (gapV / (2 * c)) = gapV / 2 := by field_simp [hc_pos.ne']
    linarith
  have hV_scaled := mul_le_mul_of_nonneg_left hV_gain hc_pos.le
  have hIH_mul := mul_le_mul_of_nonneg_right hcoeff_I hIH_nonneg
  have hVH_mul := mul_le_mul_of_nonneg_right hcoeff_V hVH_nonneg
  have hηI_mul : ηW * IH ≤ (gapI / 2) * IH := mul_le_mul_of_nonneg_right hηI hIH_nonneg
  have hηV_mul : (c * ηW) * VH ≤ (gapV / 2) * VH := mul_le_mul_of_nonneg_right hηV hVH_nonneg
  rw [infectionLyapunov_def]
  change (vectorField p x 1 + vectorField p x 2 + vectorField p x 7 + vectorField p x 8) +
      c * (vectorField p x 11 + vectorField p x 12 + 2 * vectorField p x 13) ≤ -ηW * (IH + c * VH)
  rw [hgapI] at hIH_mul hηI_mul
  rw [hgapV] at hVH_mul hηV_mul
  linarith

end Papers.arxiv_2601_07403
