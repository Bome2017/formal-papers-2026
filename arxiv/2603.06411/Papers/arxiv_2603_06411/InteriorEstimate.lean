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

public import Papers.arxiv_2603_06411.Diagonality
public import Papers.arxiv_2603_06411.InteriorMatrix

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Negative Definiteness of `ϕ(μ, γ)` and Interior Dissipation Estimate

This module formalizes Proposition 4.2 (`\label{prop:inner}`, Section 4.1 `\label{ssec:int}`) and
the nonpositivity of the interior dissipation integral `ℐ` (Equation (34)) of Hayat and Lichtlé
(`arXiv:2603.06411v1`).

## Main declarations

* `interior_matrix_negDef_of_steadyState`, `interior_matrix_negDef`: uniform negative
  definiteness of `ϕ(μ, γ)` on `[0, L]` for `μ ∈ (0, μ_a)` and sufficiently small `γ > 0` in the
  regime `V₀² < g H₀ < (2 + √2) V₀²` (Proposition 4.2).
* `lyapWeightQ_mul_linMatrixA_nonpos`: negative semidefiniteness of `Q(x) A`.
* `lyapIntegralTerm_nonpos_of_interiorMatrixPhi_nonpos`, `lyapIntegralTerm_nonpos_of_steadyState`,
  `lyapIntegralTerm_nonpos`: nonpositivity of the interior dissipation integral `ℐ` (Equation (34)).

## Source correspondence

* Section 4, Proposition 4.2 and Section 4.1,
  Equations (29)–(47): `interior_matrix_negDef_of_steadyState`, `interior_matrix_negDef`.
* Section 4.1, Equation (34): `lyapIntegralTerm_nonpos_of_steadyState`, `lyapIntegralTerm_nonpos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Interval Topology Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_06411

/-! ## Uniform Negative Definiteness of `ϕ(μ, γ)` (Proposition 4.2) -/

private lemma interiorMatrixD_det_exact_lb_aux
    {g μ V₀ u_max c_poly δ_u c_A c_lead C_δX C_Y C_Z0 C_δZ C_rem H V A₁ A₂ Ftilde rf u : ℝ}
    (hV₀ : 0 < V₀) (hu_max_hi : u_max < 2 + Real.sqrt 2)
    (hc_poly_pos : 0 < c_poly) (hδ_u_pos : 0 < δ_u) (hc_A_pos : 0 < c_A)
    (hc_lead_pos : 0 < c_lead) (hC_δZ_pos : 0 < C_δZ) (hC_rem_pos : 0 < C_rem)
    (hc_poly_def : c_poly = min 2 (-2 * u_max ^ 2 + 8 * u_max - 4))
    (hc_lead_def : c_lead = (V₀ / 2) ^ 2 * (min c_poly (δ_u ^ 2) / 2) * c_A ^ 2)
    (hC_rem_def : C_rem = C_δX * C_Y + (2 * C_Z0 + C_δZ) * C_δZ)
    (hμ_pos : 0 < μ) (hμ_half : μ ≤ 1 / 2) (hμ_rem' : μ ≤ c_lead / (2 * C_rem))
    (hH_pos : 0 < H) (hV_pos : 0 < V) (hV_lo : V₀ / 2 ≤ V) (hsub_x : 0 < g * H - V ^ 2)
    (hu_def : u = g * H / V ^ 2) (hu_gt_one : 1 < u) (hu_le_max : u ≤ u_max)
    (hu_sub_lo : δ_u ≤ u - 1) (hA1_nn : 0 ≤ A₁) (hA2_nn : 0 ≤ A₂)
    (hsum_lo : c_A ≤ A₁ + A₂)
    (hsum_eq : A₁ + A₂ = V * Ftilde / (H * (g * H - V ^ 2)))
    (hδX_nn : 0 ≤ 4 * μ ^ 2 * A₁ ^ 2 / H)
    (hδX_hi : 4 * μ ^ 2 * A₁ ^ 2 / H ≤ C_δX * μ)
    (hY_nn : 0 ≤ 2 * (H * A₁ + Ftilde / V))
    (hY_hi : 2 * (H * A₁ + Ftilde / V) ≤ C_Y)
    (hZ0_abs : |-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H| ≤ C_Z0)
    (hδZ_nn : 0 ≤ rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)
    (hδZ_hi : rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V ≤ C_δZ * μ) :
    (c_lead / 2) * μ ^ 2 ≤
      (-μ * (1 + μ) * (g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H)) *
        (-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V)) -
      (μ * (1 + μ) * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H -
        (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V))) ^ 2 := by
  rw [interiorMatrixD_det_exact_formula g μ H V A₁ A₂ Ftilde rf
    hH_pos.ne' hV_pos.ne' hsum_eq hsub_x.ne', ← hu_def]
  have hpoly_x := (poly_pos_on_subcritical_interval hu_gt_one.le hu_le_max hu_max_hi).2
  have hquad_A :
      (-2 * u ^ 2 + 8 * u - 4) * A₁ ^ 2 + 4 * (u - 1) * A₁ * A₂ + (u - 1) ^ 2 * A₂ ^ 2 ≥
        (min c_poly (δ_u ^ 2) / 2) * c_A ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hpoly_x (sq_nonneg A₁)
    have h2 : 0 ≤ 4 * (u - 1) * A₁ * A₂ := by
      have : 0 ≤ u - 1 := by linarith only [hu_gt_one]
      positivity
    have h3 : δ_u ^ 2 * A₂ ^ 2 ≤ (u - 1) ^ 2 * A₂ ^ 2 :=
      mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)
    have hm1 : min c_poly (δ_u ^ 2) * A₁ ^ 2 ≤ (-2 * u ^ 2 + 8 * u - 4) * A₁ ^ 2 := by
      rw [← hc_poly_def] at h1
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg A₁)) h1
    have hm2 : min c_poly (δ_u ^ 2) * A₂ ^ 2 ≤ (u - 1) ^ 2 * A₂ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg A₂)) h3
    have hsq_half : (A₁ + A₂) ^ 2 ≤ 2 * (A₁ ^ 2 + A₂ ^ 2) := by
      nlinarith only [sq_nonneg (A₁ - A₂)]
    have hcA_sq : c_A ^ 2 ≤ (A₁ + A₂) ^ 2 := by gcongr
    have hmin_pos : 0 < min c_poly (δ_u ^ 2) := lt_min hc_poly_pos (sq_pos_of_pos hδ_u_pos)
    have hm3 : min c_poly (δ_u ^ 2) * c_A ^ 2 ≤
        2 * (min c_poly (δ_u ^ 2) * A₁ ^ 2 + min c_poly (δ_u ^ 2) * A₂ ^ 2) := by
      nlinarith only [hsq_half, hcA_sq, hmin_pos]
    linarith only [hm1, hm2, hm3, h2]
  have hlead_ge : c_lead ≤
      V ^ 2 * ((-2 * u ^ 2 + 8 * u - 4) * A₁ ^ 2 + 4 * (u - 1) * A₁ * A₂ +
        (u - 1) ^ 2 * A₂ ^ 2) := by
    rw [hc_lead_def, mul_assoc]
    exact mul_le_mul (by gcongr) hquad_A (by positivity) (sq_nonneg _)
  have hrem_abs :
      |(4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V)) +
        (2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) *
        (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)| ≤ C_rem * μ := by
    have ht1 : |(4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V))| ≤ (C_δX * C_Y) * μ := by
      rw [abs_mul, abs_of_nonneg hδX_nn, abs_of_nonneg hY_nn]
      calc (4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V))
          ≤ (C_δX * μ) * C_Y := mul_le_mul hδX_hi hY_hi hY_nn (le_trans hδX_nn hδX_hi)
        _ = (C_δX * C_Y) * μ := mul_right_comm C_δX μ C_Y
    have ht2 :
        |(2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) *
        (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)| ≤ ((2 * C_Z0 + C_δZ) * C_δZ) * μ := by
      rw [abs_mul, abs_of_nonneg hδZ_nn]
      have hfac1 : |2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)| ≤ 2 * C_Z0 + C_δZ := by
        have htri := abs_sub (2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H))
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)
        have h2z : |2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H)| ≤ 2 * C_Z0 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hZ0_abs]
        have hdz1 : |rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V| ≤ C_δZ := by
          rw [abs_of_nonneg hδZ_nn]; nlinarith only [hδZ_hi, hμ_half, hC_δZ_pos]
        linarith only [htri, h2z, hdz1]
      calc |2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
            (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)| *
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)
          ≤ (2 * C_Z0 + C_δZ) * (C_δZ * μ) :=
              mul_le_mul hfac1 hδZ_hi hδZ_nn (le_trans (abs_nonneg _) hfac1)
        _ = ((2 * C_Z0 + C_δZ) * C_δZ) * μ := (mul_assoc _ _ _).symm
    calc |(4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V)) +
          (2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
            (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) *
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)|
        ≤ |(4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V))| +
          |(2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
            (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) *
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)| := abs_add_le _ _
      _ ≤ (C_δX * C_Y) * μ + ((2 * C_Z0 + C_δZ) * C_δZ) * μ := add_le_add ht1 ht2
      _ = C_rem * μ := by rw [hC_rem_def]; exact (add_mul _ _ _).symm
  have hrem_ge : -(c_lead / 2) ≤
      (4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V)) +
        (2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) *
        (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V) := by
    have h1 := (abs_le.mp hrem_abs).1
    have h2 : C_rem * μ ≤ c_lead / 2 := by
      rw [le_div_iff₀ (by norm_num), mul_comm (C_rem * μ) 2, ← mul_assoc,
        mul_comm (2 * C_rem) μ]
      exact (le_div_iff₀ (mul_pos (by norm_num) hC_rem_pos)).mp hμ_rem'
    linarith only [h1, h2]
  have hsum_inner : c_lead / 2 ≤
      V ^ 2 * ((-2 * u ^ 2 + 8 * u - 4) * A₁ ^ 2 + 4 * (u - 1) * A₁ * A₂ +
        (u - 1) ^ 2 * A₂ ^ 2) +
      ((4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V)) +
        (2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) *
        (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) := by
    have hhalf : c_lead / 2 = c_lead + -(c_lead / 2) := by linarith only []
    rw [hhalf]
    exact add_le_add hlead_ge hrem_ge
  have h1p : 1 ≤ (1 + μ) ^ 2 := by nlinarith only [hμ_pos]
  calc (c_lead / 2) * μ ^ 2
      = μ ^ 2 * 1 * (c_lead / 2) := by ring
    _ ≤ μ ^ 2 * (1 + μ) ^ 2 *
        (V ^ 2 * ((-2 * u ^ 2 + 8 * u - 4) * A₁ ^ 2 + 4 * (u - 1) * A₁ * A₂ +
          (u - 1) ^ 2 * A₂ ^ 2) +
        ((4 * μ ^ 2 * A₁ ^ 2 / H) * (2 * (H * A₁ + Ftilde / V)) +
          (2 * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H) -
            (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) *
          (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1p (sq_nonneg μ)) hsum_inner
          (div_nonneg hc_lead_pos.le (by norm_num)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma interiorMatrixD_entry_00_01_and_det_lead
    {L g κ H₀ V₀ C_Vx1 C_Vxx1 C_Γ_lo μ x : ℝ}
    {Q₀ u_max c_poly δ_u c_F C_F C_rf c_sub c_A C_A c_D00 c_lead C_δX C_Y C_Z0 C_δZ
      C_rem C_D00 C_D01 C_VxxL C_HxxL C_D11 C_D c_det0 c_det : ℝ}
    {Hstar Vstar : ℝ → ℝ → ℝ} {H_ext : ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hsub₀ : IsSubcritical g H₀ V₀) (hthresh : HasSteadyStateThreshold g H₀ V₀)
    (hCVx1 : 0 < C_Vx1) (hCVxx1 : 0 < C_Vxx1) (hCΓlo : 0 < C_Γ_lo)
    (hQ₀ : 0 < Q₀) (hu_max_lo : 1 ≤ u_max) (hu_max_hi : u_max < 2 + Real.sqrt 2)
    (hc_poly_pos : 0 < c_poly) (hδ_u_pos : 0 < δ_u)
    (hc_F_pos : 0 < c_F) (hC_F_pos : 0 < C_F) (hC_rf_pos : 0 < C_rf)
    (hc_sub_pos : 0 < c_sub) (hc_A_pos : 0 < c_A) (hC_A_pos : 0 < C_A)
    (hc_D00_pos : 0 < c_D00) (hc_lead_pos : 0 < c_lead)
    (hC_δX_pos : 0 < C_δX) (hC_Y_pos : 0 < C_Y) (hC_Z0_pos : 0 < C_Z0) (hC_δZ_pos : 0 < C_δZ)
    (hC_rem_pos : 0 < C_rem) (hC_D00_pos : 0 < C_D00) (hC_D01_pos : 0 < C_D01)
    (hC_VxxL_pos : 0 < C_VxxL) (hC_HxxL_pos : 0 < C_HxxL) (hC_D11_pos : 0 < C_D11)
    (hC_D_pos : 0 < C_D) (hc_det0_pos : 0 < c_det0) (hc_det_pos : 0 < c_det)
    (hQ₀_def : Q₀ = H₀ * V₀)
    (hu_max_def : u_max = g * H₀ / V₀ ^ 2)
    (hc_poly_def : c_poly = min 2 (-2 * u_max ^ 2 + 8 * u_max - 4))
    (hδ_u_def : δ_u = C_Γ_lo / (2 * V₀))
    (hc_F_def : c_F = 3 * κ * (V₀ / 2) / (3 + 2 * κ * H₀))
    (hC_F_def : C_F = 12 * V₀ / H₀)
    (hC_rf_def : C_rf = 6 / (κ * H₀))
    (hc_sub_def : c_sub = (V₀ / 2) ^ 2 * δ_u / (2 * H₀))
    (hc_A_def : c_A = (V₀ / 2) * c_F / ((2 * H₀) * (g * (2 * H₀))))
    (hC_A_def : C_A = (2 * V₀) * C_F / ((H₀ / 2) * ((V₀ / 2) ^ 2 * δ_u)))
    (hc_D00_def : c_D00 = min g c_sub * c_A)
    (hc_lead_def : c_lead = (V₀ / 2) ^ 2 * (min c_poly (δ_u ^ 2) / 2) * c_A ^ 2)
    (hC_δX_def : C_δX = 4 * C_Vx1 ^ 2 / (H₀ / 2))
    (hC_Y_def : C_Y = 2 * ((2 * H₀) * C_Vx1 + C_F / (V₀ / 2)))
    (hC_Z0_def : C_Z0 = (g * (2 * H₀) / (V₀ / 2)) * C_A + 2 * C_F / (H₀ / 2))
    (hC_δZ_def : C_δZ = C_rf * C_F / (H₀ / 2) + 4 * C_Vx1 ^ 2 / (V₀ / 2))
    (hC_rem_def : C_rem = C_δX * C_Y + (2 * C_Z0 + C_δZ) * C_δZ)
    (hC_D00_def : C_D00 = 2 * (g * C_Vx1 + (g * (2 * H₀) / (H₀ / 2)) * C_A + C_δX))
    (hC_D01_def : C_D01 = 2 * (C_Z0 + C_δZ))
    (hC_VxxL_def : C_VxxL = C_A / (4 * (V₀ / 2)) * (g * (2 * H₀)) * (4 / (C_Γ_lo * L)) + C_Vxx1)
    (hC_HxxL_def : C_HxxL = Q₀ * C_VxxL / (V₀ / 2) ^ 2 + 2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3)
    (hC_D11_def : C_D11 = 2 * C_Y + 8 * C_HxxL)
    (hC_D_def : C_D = max C_D00 (max C_D01 C_D11))
    (hc_det_def : c_det = min (c_lead / 4) c_det0)
    (hμ_pos : 0 < μ) (hμ_half : μ ≤ 1 / 2) (hμ_κH : μ ≤ κ * H₀ / 3)
    (hμ_rem' : μ ≤ c_lead / (2 * C_rem))
    (hSteady : IsSteadyState L g κ μ (Hstar μ) (Vstar μ))
    (hsub_all : ∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x))
    (hH0 : Hstar μ 0 = H₀) (hV0 : Vstar μ 0 = V₀) (hdV0 : deriv (Vstar μ) 0 = 0)
    (hprop : ∀ x ∈ Icc (0 : ℝ) L,
      0 ≤ deriv (Vstar μ) x ∧
      Hstar μ x * Vstar μ x = H₀ * V₀ ∧
      V₀ / 2 ≤ Vstar μ x ∧ Vstar μ x ≤ 2 * V₀ ∧
      H₀ / 2 ≤ Hstar μ x ∧ Hstar μ x ≤ 2 * H₀ ∧
      C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (Vstar μ x) ∧
      |deriv (Vstar μ) x| ≤ C_Vx1 * μ ∧
      |deriv (deriv (Vstar μ)) x -
        (steadyStateC0 g κ μ H₀ V₀ / (4 * Vstar μ x) *
          (g * Hstar μ x - Vstar μ x ^ 2) *
          Real.exp (-(1 / (4 * μ)) *
            ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))| ≤
        C_Vxx1 * μ)
    (hHV_all : ∀ x ∈ Icc (0 : ℝ) L, Hstar μ x * Vstar μ x = H₀ * V₀)
    (hres_nn : ∀ x ∈ Icc (0 : ℝ) L,
      0 ≤ Vstar μ x * frictionTerm κ μ (Hstar μ x) (Vstar μ x) /
        (Hstar μ x * (g * Hstar μ x - Vstar μ x ^ 2)) - deriv (Vstar μ) x)
    (hH_ext_cd2 : ContDiff ℝ 2 H_ext)
    (hH_ext_eq : EqOn H_ext (Hstar μ) (Icc 0 L))
    (hH_ext_pos : ∀ t : ℝ, 0 < H_ext t)
    (hdH_on : EqOn (deriv (Hstar μ)) (deriv H_ext) (Icc 0 L))
    (hH_ext_steady : IsSteadyState L g κ μ H_ext (Vstar μ))
    (hHV_ext_all : ∀ x ∈ Icc (0 : ℝ) L, H_ext x * Vstar μ x = H₀ * V₀)
    (hV_mono : ∀ x ∈ Icc (0 : ℝ) L, V₀ ≤ Vstar μ x)
    (hx : x ∈ Icc (0 : ℝ) L) :
    (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 0 =
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ∧
      (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 ≤ -c_D00 * μ ∧
      |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0| ≤ C_D00 * μ ∧
      |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0| ≤ C_D * μ ∧
      |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1| ≤ C_D * μ ∧
      (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 =
        -2 * μ * (1 + μ) * (Hstar μ x * (deriv (Vstar μ) x / μ) +
          frictionTerm κ μ (Hstar μ x) (Vstar μ x) / μ / Vstar μ x) -
        4 * μ * (1 + μ) * deriv (deriv H_ext) x +
        4 * μ * (deriv (deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ))) x) 1 1 ∧
      (c_lead / 2) * μ ^ 2 ≤
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
          (-2 * μ * (1 + μ) * (Hstar μ x * (deriv (Vstar μ) x / μ) +
            frictionTerm κ μ (Hstar μ x) (Vstar μ x) / μ / Vstar μ x)) -
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ^ 2 := by
  have _ := hthresh; have _ := hCVxx1; have _ := hC_D00_pos; have _ := hC_D01_pos
  have _ := hC_VxxL_pos; have _ := hC_D11_pos; have _ := hC_D_pos; have _ := hc_det0_pos
  have _ := hC_rem_pos; have _ := hc_poly_def; have _ := hsub₀; have _ := hCΓlo
  have _ := hQ₀; have _ := hu_max_lo; have _ := hC_Y_pos; have _ := hC_Z0_pos
  have _ := hC_HxxL_pos; have _ := hc_det_pos; have _ := hQ₀_def; have _ := hC_VxxL_def
  have _ := hC_HxxL_def; have _ := hC_D11_def; have _ := hc_det_def; have _ := hμ_κH
  have _ := hH0; have _ := hV0; have _ := hdV0; have _ := hHV_all
  have hddH_x : deriv (deriv (Hstar μ)) x = deriv (deriv H_ext) x :=
    deriv_eq_of_eqOn_Icc hL hdH_on hx
      (((contDiff_succ_iff_deriv (n := 1)).mp hSteady.1).2.2.differentiable one_ne_zero x)
      (((contDiff_succ_iff_deriv (n := 1)).mp hH_ext_cd2).2.2.differentiable one_ne_zero x)
  have hHx : Hstar μ x = H_ext x := (hH_ext_eq hx).symm
  have hdHx : deriv (Hstar μ) x = deriv H_ext x := hdH_on hx
  have hQB_on : EqOn
      (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
        linMatrixB g μ (Hstar μ) (Vstar μ) t)
      (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
        linMatrixB g μ H_ext (Vstar μ) t) (Icc 0 L) := fun t ht ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lyapWeightQ_def, lyapTildeQ1_def, lyapTildeQ2_def, linMatrixB_def,
        hH_ext_eq ht, hdH_on ht]
  have hdQB1 : DifferentiableAt ℝ
      (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
        linMatrixB g μ (Hstar μ) (Vstar μ) t) x := by
    have h1 := differentiableAt_lyapWeightQ (g := g) (μ := μ) hSteady.1 hSteady.2.1
      (by rw [hHx]; exact (hH_ext_pos x).ne')
    have h2 := differentiableAt_linMatrixB (g := g) (μ := μ) hSteady.1 hSteady.2.1
      (by rw [hHx]; exact (hH_ext_pos x).ne')
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 0).mul
      (differentiableAt_pi.mp (differentiableAt_pi.mp h2 0) j)).add
      ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 1).mul
      (differentiableAt_pi.mp (differentiableAt_pi.mp h2 1) j))
  have hdQB2 : DifferentiableAt ℝ
      (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
        linMatrixB g μ H_ext (Vstar μ) t) x := by
    have h1 := differentiableAt_lyapWeightQ (g := g) (μ := μ) hH_ext_cd2 hSteady.2.1
      (hH_ext_pos x).ne'
    have h2 := differentiableAt_linMatrixB (g := g) (μ := μ) hH_ext_cd2 hSteady.2.1
      (hH_ext_pos x).ne'
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 0).mul
      (differentiableAt_pi.mp (differentiableAt_pi.mp h2 0) j)).add
      ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 1).mul
      (differentiableAt_pi.mp (differentiableAt_pi.mp h2 1) j))
  have hdQB_x := deriv_eq_of_eqOn_Icc hL hQB_on hx hdQB1 hdQB2
  obtain ⟨hD00_ext, hD01_ext, hD10_ext, hD11_ext_raw⟩ :=
    interiorMatrixD_raw_entries hL hg hκ hμ_pos hH_ext_steady hHV_ext_all hH_ext_pos hx
      (by
        have hsub0_x := hsub_all x hx
        rw [isSubcritical_iff, hHx] at hsub0_x
        linarith only [hsub0_x])
  have hQC_eq : lyapWeightQ g μ (Hstar μ) (Vstar μ) x *
      linMatrixC κ μ (Hstar μ) (Vstar μ) x =
      lyapWeightQ g μ H_ext (Vstar μ) x * linMatrixC κ μ H_ext (Vstar μ) x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lyapWeightQ_def, lyapTildeQ1_def, lyapTildeQ2_def, linMatrixC_def, hHx, hdHx]
  have hddQ01_orig := deriv2_lyapWeightQ_zero_one g μ (Hstar μ) (Vstar μ) x
  have hddQ01_ext := deriv2_lyapWeightQ_zero_one g μ H_ext (Vstar μ) x
  have hD00_same : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 =
      (interiorMatrixD g κ μ H_ext (Vstar μ) x) 0 0 := by
    have hQB00 : (deriv (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
        linMatrixB g μ (Hstar μ) (Vstar μ) t) x) 0 0 =
        (deriv (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
        linMatrixB g μ H_ext (Vstar μ) t) x) 0 0 :=
      congr_fun₂ hdQB_x 0 0
    simp only [interiorMatrixD_def, hQC_eq, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
    exact congr_arg₂ (· + ·) rfl hQB00
  have hD01_same : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 =
      (interiorMatrixD g κ μ H_ext (Vstar μ) x) 0 1 := by
    have hQB01 : (deriv (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
        linMatrixB g μ (Hstar μ) (Vstar μ) t) x) 0 1 =
        (deriv (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
        linMatrixB g μ H_ext (Vstar μ) t) x) 0 1 :=
      congr_fun₂ hdQB_x 0 1
    simp only [interiorMatrixD_def, hQC_eq, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, mul_zero, add_zero,
      hddQ01_orig, hddQ01_ext]
    exact congr_arg₂ (· + ·) rfl hQB01
  have hD10_same : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 0 =
      (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 := by
    have h1 : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 0 =
        (interiorMatrixD g κ μ H_ext (Vstar μ) x) 1 0 := by
      have hQB10 : (deriv (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
          linMatrixB g μ (Hstar μ) (Vstar μ) t) x) 1 0 =
          (deriv (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
          linMatrixB g μ H_ext (Vstar μ) t) x) 1 0 :=
        congr_fun₂ hdQB_x 1 0
      simp only [interiorMatrixD_def, hQC_eq, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      exact congr_arg₂ (· + ·) rfl hQB10
    rw [h1, hD10_ext, hD01_same]
  have hD11_orig : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 =
      -2 * μ * (1 + μ) * (Hstar μ x * (deriv (Vstar μ) x / μ) +
        frictionTerm κ μ (Hstar μ x) (Vstar μ x) / μ / Vstar μ x) -
      4 * μ * (1 + μ) * deriv (deriv H_ext) x +
      4 * μ * (deriv (deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ))) x) 1 1 := by
    have h1 : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 =
        (interiorMatrixD g κ μ H_ext (Vstar μ) x) 1 1 -
        4 * μ * (deriv (deriv (lyapWeightQ g μ H_ext (Vstar μ))) x) 1 1 +
        4 * μ * (deriv (deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ))) x) 1 1 := by
      have hQB11 : (deriv (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
          linMatrixB g μ (Hstar μ) (Vstar μ) t) x) 1 1 =
          (deriv (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
          linMatrixB g μ H_ext (Vstar μ) t) x) 1 1 :=
        congr_fun₂ hdQB_x 1 1
      simp only [interiorMatrixD_def, hQC_eq, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_two, linMatrixA_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hQB11]
      ring
    rw [h1, hD11_ext_raw, hHx]; ring
  obtain ⟨hdV_nn, hHV_x, hV_lo, hV_hi, hH_lo, hH_hi, hΓ_lo, hdV_abs, heq8⟩ := hprop x hx
  have hH_pos : 0 < Hstar μ x := by linarith only [hH₀, hH_lo]
  have hV_pos : 0 < Vstar μ x := by linarith only [hV₀, hV_lo]
  have hsub_x : 0 < g * Hstar μ x - Vstar μ x ^ 2 := sub_pos.mpr (hsub_all x hx)
  set H := Hstar μ x
  set V := Vstar μ x
  set A₁ := deriv (Vstar μ) x / μ
  set S := V * frictionTerm κ μ H V / (H * (g * H - V ^ 2)) - deriv (Vstar μ) x
  set A₂ := S / μ
  set Ftilde := frictionTerm κ μ H V / μ
  set rf := 3 * μ / (3 * μ + κ * H)
  set u := g * H / V ^ 2
  have hA1_nn : 0 ≤ A₁ := div_nonneg hdV_nn hμ_pos.le
  have hA1_hi : A₁ ≤ C_Vx1 := (div_le_iff₀ hμ_pos).mpr ((abs_le.mp hdV_abs).2)
  have hA2_nn : 0 ≤ A₂ := div_nonneg (hres_nn x hx) hμ_pos.le
  have hF_eq : Ftilde = 3 * κ * V / (3 * μ + κ * H) := by
    dsimp [Ftilde]; rw [frictionTerm_eq_mul_div hμ_pos.ne' (by positivity)]; field_simp [hμ_pos.ne']
  have hF_lo : c_F ≤ Ftilde := by
    rw [hF_eq, hc_F_def]
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity)
      (by nlinarith only [hκ, hH_hi, hμ_half])
  have hF_hi : Ftilde ≤ C_F := by
    rw [hF_eq, hC_F_def]
    calc 3 * κ * V / (3 * μ + κ * H) ≤ 3 * κ * V / (κ * H) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by linarith only [show 0 < 3 * μ by positivity])
      _ ≤ 3 * κ * (2 * V₀) / (κ * (H₀ / 2)) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
      _ = 12 * V₀ / H₀ := by field_simp [hκ.ne', hH₀.ne']; ring
  have hrf_nn : 0 ≤ rf := by dsimp [rf]; positivity
  have hrf_hi : rf ≤ C_rf * μ := by
    dsimp [rf]; rw [hC_rf_def]
    calc 3 * μ / (3 * μ + κ * H) ≤ 3 * μ / (κ * (H₀ / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith only [hκ, hH_lo, hμ_pos])
      _ = 6 / (κ * H₀) * μ := by field_simp [hκ.ne', hH₀.ne']; ring
  have hu_gt_one : 1 < u := by
    dsimp [u]
    rw [one_lt_div (sq_pos_of_pos hV_pos)]
    linarith only [hsub_x]
  have hu_le_max : u ≤ u_max := by
    dsimp [u]; rw [hu_max_def]
    have hH_le_H0 : H ≤ H₀ := by
      have hVx_ge : V₀ ≤ V := hV_mono x hx
      nlinarith only [hHV_x, hVx_ge, hH_pos, hV₀]
    exact div_le_div₀ (mul_nonneg hg.le hH₀.le)
      (mul_le_mul_of_nonneg_left hH_le_H0 hg.le) (sq_pos_of_pos hV₀)
      (sq_le_sq.mpr (by rw [abs_of_pos hV₀, abs_of_pos hV_pos]; exact hV_mono x hx))
  have hΓ_eq_u : steadyStateDamping g (H₀ * V₀) V = V * (u - 1) := by
    rw [steadyStateDamping_def]; dsimp [u]; rw [← hHV_x]; field_simp [hV_pos.ne']
  have hu_sub_lo : δ_u ≤ u - 1 := by
    rw [hΓ_eq_u] at hΓ_lo; rw [hδ_u_def, div_le_iff₀ (by positivity)]
    nlinarith only [hΓ_lo, hV_hi, (show 0 < u - 1 by linarith only [hu_gt_one])]
  have hsub_lo : (V₀ / 2) ^ 2 * δ_u ≤ g * H - V ^ 2 := by
    have heq : g * H - V ^ 2 = V ^ 2 * (u - 1) := by dsimp [u]; field_simp [hV_pos.ne']
    rw [heq]; exact mul_le_mul (by gcongr) hu_sub_lo hδ_u_pos.le (sq_nonneg _)
  have hsub_hi : g * H - V ^ 2 ≤ g * (2 * H₀) := by nlinarith only [hH_hi, hg, sq_nonneg V]
  have hsum_eq : A₁ + A₂ = V * Ftilde / (H * (g * H - V ^ 2)) := by
    dsimp [A₁, A₂, S, Ftilde]; field_simp [hμ_pos.ne', hH_pos.ne', hsub_x.ne']; ring
  have hF_nn : 0 ≤ Ftilde := le_trans hc_F_pos.le hF_lo
  have hsum_lo : c_A ≤ A₁ + A₂ := by
    rw [hsum_eq, hc_A_def]
    exact div_le_div₀ (mul_nonneg hV_pos.le hF_nn)
      (mul_le_mul hV_lo hF_lo hc_F_pos.le (by positivity))
      (by positivity) (mul_le_mul hH_hi hsub_hi hsub_x.le (by positivity))
  have hsum_hi : A₁ + A₂ ≤ C_A := by
    rw [hsum_eq, hC_A_def]
    exact div_le_div₀ (mul_nonneg (mul_nonneg zero_le_two hV₀.le) hC_F_pos.le)
      (mul_le_mul hV_hi hF_hi hF_nn (mul_nonneg zero_le_two hV₀.le))
      (by positivity) (mul_le_mul hH_lo hsub_lo (by positivity) (by positivity))
  have hA2_hi : A₂ ≤ C_A := by linarith only [hA1_nn, hsum_hi]
  have hc_sub_le : c_sub ≤ (g * H - V ^ 2) / H := by
    rw [hc_sub_def]; exact div_le_div₀ (by positivity) hsub_lo (by positivity) hH_hi
  have hD00_eq : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 =
      -μ * (1 + μ) * (g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H) := by
    rw [hD00_same, hD00_ext, ← hHx]
  have hD01_eq : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 =
      μ * (1 + μ) * (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H -
        (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)) := by
    rw [hD01_same, hD01_ext, ← hHx]
  have hX_lo :
      min g c_sub * c_A ≤ g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left g c_sub) hA1_nn
    have h2 := mul_le_mul_of_nonneg_right (le_trans (min_le_right g c_sub) hc_sub_le) hA2_nn
    have h3 : 0 ≤ 4 * μ ^ 2 * A₁ ^ 2 / H := by positivity
    have h4 := mul_le_mul_of_nonneg_left hsum_lo (by positivity : 0 ≤ min g c_sub)
    linarith only [h1, h2, h3, h4]
  have hD00_ub : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 ≤ -c_D00 * μ := by
    have hc_nn : 0 ≤ min g c_sub * c_A := hc_D00_def ▸ hc_D00_pos.le
    rw [hD00_eq, hc_D00_def]; nlinarith only [hX_lo, hμ_pos, hc_nn]
  have hδX_nn : 0 ≤ 4 * μ ^ 2 * A₁ ^ 2 / H := by positivity
  have hδX_hi : 4 * μ ^ 2 * A₁ ^ 2 / H ≤ C_δX * μ := by
    rw [hC_δX_def]
    calc 4 * μ ^ 2 * A₁ ^ 2 / H = (4 * μ * A₁ ^ 2 / H) * μ := by ring
      _ ≤ (4 * 1 * C_Vx1 ^ 2 / (H₀ / 2)) * μ := by
          gcongr
          linarith only [hμ_half]
      _ = (4 * C_Vx1 ^ 2 / (H₀ / 2)) * μ := by ring
  have hX_hi : g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H ≤
      g * C_Vx1 + (g * (2 * H₀) / (H₀ / 2)) * C_A + C_δX := by
    have h1 : g * A₁ ≤ g * C_Vx1 := by gcongr
    have h2 := mul_le_mul (div_le_div₀ (by positivity) hsub_hi (by positivity) hH_lo)
      hA2_hi hA2_nn (by positivity)
    have h3 : 4 * μ ^ 2 * A₁ ^ 2 / H ≤ C_δX := by
      nlinarith only [hδX_hi, hμ_half, show 0 < C_δX by positivity]
    linarith only [h1, h2, h3]
  have hD00_abs_D00 : |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0| ≤ C_D00 * μ := by
    rw [abs_of_nonpos (by nlinarith only [hD00_ub, hc_D00_pos, hμ_pos]), hD00_eq]
    have hX_le_D00 :
        2 * (g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H) ≤ C_D00 := by
      rw [hC_D00_def]; linarith only [hX_hi]
    calc -(-μ * (1 + μ) * (g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H))
        = (μ * (1 + μ) / 2) *
            (2 * (g * A₁ + ((g * H - V ^ 2) / H) * A₂ + 4 * μ ^ 2 * A₁ ^ 2 / H)) := by ring
      _ ≤ (μ * 2 / 2) * C_D00 := by gcongr; linarith only [hμ_half]
      _ = C_D00 * μ := by ring
  have hD00_abs : |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0| ≤ C_D * μ := by
    have hle : C_D00 ≤ C_D := by rw [hC_D_def]; exact le_max_left _ _
    exact hD00_abs_D00.trans (mul_le_mul_of_nonneg_right hle hμ_pos.le)
  have hF_nn : 0 ≤ Ftilde := le_trans hc_F_pos.le hF_lo
  have hZ0_abs : |-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H| ≤ C_Z0 := by
    have h1 : |-((g * H - V ^ 2) / V) * A₂| ≤ (g * (2 * H₀) / (V₀ / 2)) * C_A := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hA2_nn]
      exact mul_le_mul (div_le_div₀ (by positivity) hsub_hi (by positivity) hV_lo) hA2_hi hA2_nn
        (by positivity)
    have h2 : |2 * Ftilde / H| ≤ 2 * C_F / (H₀ / 2) := by
      rw [abs_of_nonneg (by positivity)]; gcongr
    exact le_trans (abs_add_le _ _) (by rw [hC_Z0_def]; linarith only [h1, h2])
  have hδZ_nn : 0 ≤ rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V := by positivity
  have hδZ_hi : rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V ≤ C_δZ * μ := by
    rw [hC_δZ_def]
    have h1 : rf * Ftilde / H ≤ (C_rf * C_F / (H₀ / 2)) * μ := by
      calc rf * Ftilde / H ≤ (C_rf * μ) * C_F / (H₀ / 2) := by gcongr
        _ = (C_rf * C_F / (H₀ / 2)) * μ := by ring
    have h2 : 4 * μ ^ 2 * A₁ ^ 2 / V ≤ (4 * C_Vx1 ^ 2 / (V₀ / 2)) * μ := by
      calc 4 * μ ^ 2 * A₁ ^ 2 / V = (4 * μ * A₁ ^ 2 / V) * μ := by ring
        _ ≤ (4 * 1 * C_Vx1 ^ 2 / (V₀ / 2)) * μ := by gcongr; linarith only [hμ_half]
        _ = (4 * C_Vx1 ^ 2 / (V₀ / 2)) * μ := by ring
    linarith only [h1, h2]
  have hD01_abs : |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1| ≤ C_D * μ := by
    rw [hD01_eq, abs_mul, abs_mul, abs_of_pos hμ_pos, abs_of_pos (by linarith only [hμ_pos])]
    have htri := abs_sub (-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H)
      (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)
    have hδZ_le1 : rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V ≤ C_δZ := by
      nlinarith only [hδZ_hi, hμ_half, show 0 < C_δZ by positivity]
    have hle : C_D01 ≤ C_D := by rw [hC_D_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hCZ_nn : 0 ≤ C_Z0 + C_δZ := by rw [hC_Z0_def, hC_δZ_def]; positivity
    have habs_le : |-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H -
        (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)| ≤ C_Z0 + C_δZ := by
      rw [abs_of_nonneg hδZ_nn] at htri
      linarith only [htri, hZ0_abs, hδZ_le1]
    rw [hC_D01_def] at hle
    calc μ * (1 + μ) * |-((g * H - V ^ 2) / V) * A₂ + 2 * Ftilde / H -
            (rf * Ftilde / H + 4 * μ ^ 2 * A₁ ^ 2 / V)|
        ≤ (μ * 2) * (C_Z0 + C_δZ) :=
            mul_le_mul (by nlinarith only [hμ_pos, hμ_half]) habs_le (abs_nonneg _) (by positivity)
      _ = (2 * (C_Z0 + C_δZ)) * μ := by ring
      _ ≤ C_D * μ := mul_le_mul_of_nonneg_right hle hμ_pos.le
  have hY_nn : 0 ≤ 2 * (H * A₁ + Ftilde / V) := by positivity
  have hY_hi : 2 * (H * A₁ + Ftilde / V) ≤ C_Y := by rw [hC_Y_def]; gcongr
  have hdet_exact_lb : (c_lead / 2) * μ ^ 2 ≤
      (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
        (-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V)) -
      (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ^ 2 := by
    rw [hD00_eq, hD01_eq]
    exact interiorMatrixD_det_exact_lb_aux hV₀ hu_max_hi hc_poly_pos hδ_u_pos hc_A_pos
      hc_lead_pos hC_δZ_pos hC_rem_pos hc_poly_def hc_lead_def hC_rem_def hμ_pos hμ_half
      hμ_rem' hH_pos hV_pos hV_lo hsub_x rfl hu_gt_one hu_le_max hu_sub_lo hA1_nn hA2_nn
      hsum_lo hsum_eq hδX_nn hδX_hi hY_nn hY_hi hZ0_abs hδZ_nn hδZ_hi
  exact ⟨hD10_same, hD00_ub, hD00_abs_D00, hD00_abs, hD01_abs, hD11_orig, hdet_exact_lb⟩

private lemma interiorMatrixD_entry_bounds
    {L g κ H₀ V₀ C_Vx1 C_Vxx1 C_Γ_lo μ x : ℝ}
    {Q₀ u_max c_poly δ_u c_F C_F C_rf c_sub c_A C_A c_D00 c_lead C_δX C_Y C_Z0 C_δZ
      C_rem C_D00 C_D01 C_VxxL C_HxxL C_D11 C_D c_det0 c_det : ℝ}
    {Hstar Vstar : ℝ → ℝ → ℝ} {H_ext : ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hsub₀ : IsSubcritical g H₀ V₀) (hthresh : HasSteadyStateThreshold g H₀ V₀)
    (hCVx1 : 0 < C_Vx1) (hCVxx1 : 0 < C_Vxx1) (hCΓlo : 0 < C_Γ_lo)
    (hQ₀ : 0 < Q₀) (hu_max_lo : 1 ≤ u_max) (hu_max_hi : u_max < 2 + Real.sqrt 2)
    (hc_poly_pos : 0 < c_poly) (hδ_u_pos : 0 < δ_u)
    (hc_F_pos : 0 < c_F) (hC_F_pos : 0 < C_F) (hC_rf_pos : 0 < C_rf)
    (hc_sub_pos : 0 < c_sub) (hc_A_pos : 0 < c_A) (hC_A_pos : 0 < C_A)
    (hc_D00_pos : 0 < c_D00) (hc_lead_pos : 0 < c_lead)
    (hC_δX_pos : 0 < C_δX) (hC_Y_pos : 0 < C_Y) (hC_Z0_pos : 0 < C_Z0) (hC_δZ_pos : 0 < C_δZ)
    (hC_rem_pos : 0 < C_rem) (hC_D00_pos : 0 < C_D00) (hC_D01_pos : 0 < C_D01)
    (hC_VxxL_pos : 0 < C_VxxL) (hC_HxxL_pos : 0 < C_HxxL) (hC_D11_pos : 0 < C_D11)
    (hC_D_pos : 0 < C_D) (hc_det0_pos : 0 < c_det0) (hc_det_pos : 0 < c_det)
    (hQ₀_def : Q₀ = H₀ * V₀)
    (hu_max_def : u_max = g * H₀ / V₀ ^ 2)
    (hc_poly_def : c_poly = min 2 (-2 * u_max ^ 2 + 8 * u_max - 4))
    (hδ_u_def : δ_u = C_Γ_lo / (2 * V₀))
    (hc_F_def : c_F = 3 * κ * (V₀ / 2) / (3 + 2 * κ * H₀))
    (hC_F_def : C_F = 12 * V₀ / H₀)
    (hC_rf_def : C_rf = 6 / (κ * H₀))
    (hc_sub_def : c_sub = (V₀ / 2) ^ 2 * δ_u / (2 * H₀))
    (hc_A_def : c_A = (V₀ / 2) * c_F / ((2 * H₀) * (g * (2 * H₀))))
    (hC_A_def : C_A = (2 * V₀) * C_F / ((H₀ / 2) * ((V₀ / 2) ^ 2 * δ_u)))
    (hc_D00_def : c_D00 = min g c_sub * c_A)
    (hc_lead_def : c_lead = (V₀ / 2) ^ 2 * (min c_poly (δ_u ^ 2) / 2) * c_A ^ 2)
    (hC_δX_def : C_δX = 4 * C_Vx1 ^ 2 / (H₀ / 2))
    (hC_Y_def : C_Y = 2 * ((2 * H₀) * C_Vx1 + C_F / (V₀ / 2)))
    (hC_Z0_def : C_Z0 = (g * (2 * H₀) / (V₀ / 2)) * C_A + 2 * C_F / (H₀ / 2))
    (hC_δZ_def : C_δZ = C_rf * C_F / (H₀ / 2) + 4 * C_Vx1 ^ 2 / (V₀ / 2))
    (hC_rem_def : C_rem = C_δX * C_Y + (2 * C_Z0 + C_δZ) * C_δZ)
    (hC_D00_def : C_D00 = 2 * (g * C_Vx1 + (g * (2 * H₀) / (H₀ / 2)) * C_A + C_δX))
    (hC_D01_def : C_D01 = 2 * (C_Z0 + C_δZ))
    (hC_VxxL_def : C_VxxL = C_A / (4 * (V₀ / 2)) * (g * (2 * H₀)) * (4 / (C_Γ_lo * L)) + C_Vxx1)
    (hC_HxxL_def : C_HxxL = Q₀ * C_VxxL / (V₀ / 2) ^ 2 + 2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3)
    (hC_D11_def : C_D11 = 2 * C_Y + 8 * C_HxxL)
    (hC_D_def : C_D = max C_D00 (max C_D01 C_D11))
    (hc_det0_def : c_det0 = (c_F / H₀) ^ 2 * (3 / (3 + κ * H₀)))
    (hc_det_def : c_det = min (c_lead / 4) c_det0)
    (hμ_pos : 0 < μ) (hμ_half : μ ≤ 1 / 2) (hμ_κH : μ ≤ κ * H₀ / 3)
    (hμ_rem' : μ ≤ c_lead / (2 * C_rem))
    (hμ_L' : μ ≤ c_lead / (32 * C_D00 * C_HxxL + 1))
    (hSteady : IsSteadyState L g κ μ (Hstar μ) (Vstar μ))
    (hsub_all : ∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x))
    (hH0 : Hstar μ 0 = H₀) (hV0 : Vstar μ 0 = V₀) (hdV0 : deriv (Vstar μ) 0 = 0)
    (hprop : ∀ x ∈ Icc (0 : ℝ) L,
      0 ≤ deriv (Vstar μ) x ∧
      Hstar μ x * Vstar μ x = H₀ * V₀ ∧
      V₀ / 2 ≤ Vstar μ x ∧ Vstar μ x ≤ 2 * V₀ ∧
      H₀ / 2 ≤ Hstar μ x ∧ Hstar μ x ≤ 2 * H₀ ∧
      C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (Vstar μ x) ∧
      |deriv (Vstar μ) x| ≤ C_Vx1 * μ ∧
      |deriv (deriv (Vstar μ)) x -
        (steadyStateC0 g κ μ H₀ V₀ / (4 * Vstar μ x) *
          (g * Hstar μ x - Vstar μ x ^ 2) *
          Real.exp (-(1 / (4 * μ)) *
            ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))| ≤
        C_Vxx1 * μ)
    (hHV_all : ∀ x ∈ Icc (0 : ℝ) L, Hstar μ x * Vstar μ x = H₀ * V₀)
    (hres_nn : ∀ x ∈ Icc (0 : ℝ) L,
      0 ≤ Vstar μ x * frictionTerm κ μ (Hstar μ x) (Vstar μ x) /
        (Hstar μ x * (g * Hstar μ x - Vstar μ x ^ 2)) - deriv (Vstar μ) x)
    (hH_ext_cd2 : ContDiff ℝ 2 H_ext)
    (hH_ext_eq : EqOn H_ext (Hstar μ) (Icc 0 L))
    (hH_ext_pos : ∀ t : ℝ, 0 < H_ext t)
    (hdH_on : EqOn (deriv (Hstar μ)) (deriv H_ext) (Icc 0 L))
    (hH_ext_steady : IsSteadyState L g κ μ H_ext (Vstar μ))
    (hHV_ext_all : ∀ x ∈ Icc (0 : ℝ) L, H_ext x * Vstar μ x = H₀ * V₀)
    (hV_mono : ∀ x ∈ Icc (0 : ℝ) L, V₀ ≤ Vstar μ x)
    (hx : x ∈ Icc (0 : ℝ) L) :
    (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 0 =
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ∧
      (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 ≤ -c_D00 * μ ∧
      |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0| ≤ C_D * μ ∧
      |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1| ≤ C_D * μ ∧
      |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1| ≤ C_D * μ ∧
      c_det * μ ^ 3 ≤
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
          (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 -
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ^ 2 := by
  obtain ⟨hD10_same, hD00_ub, h00_le, hD00_abs, hD01_abs, hD11_orig, hdet_exact_lb⟩ :=
    interiorMatrixD_entry_00_01_and_det_lead hL hg hκ hH₀ hV₀ hsub₀ hthresh
      hCVx1 hCVxx1 hCΓlo hQ₀ hu_max_lo hu_max_hi hc_poly_pos hδ_u_pos
      hc_F_pos hC_F_pos hC_rf_pos hc_sub_pos hc_A_pos hC_A_pos hc_D00_pos hc_lead_pos
      hC_δX_pos hC_Y_pos hC_Z0_pos hC_δZ_pos hC_rem_pos hC_D00_pos hC_D01_pos
      hC_VxxL_pos hC_HxxL_pos hC_D11_pos hC_D_pos hc_det0_pos hc_det_pos
      hQ₀_def hu_max_def hc_poly_def hδ_u_def hc_F_def hC_F_def hC_rf_def hc_sub_def
      hc_A_def hC_A_def hc_D00_def hc_lead_def hC_δX_def hC_Y_def hC_Z0_def hC_δZ_def
      hC_rem_def hC_D00_def hC_D01_def hC_VxxL_def hC_HxxL_def hC_D11_def hC_D_def hc_det_def
      hμ_pos hμ_half hμ_κH hμ_rem' hSteady hsub_all hH0 hV0 hdV0 hprop hHV_all hres_nn
      hH_ext_cd2 hH_ext_eq hH_ext_pos hdH_on hH_ext_steady hHV_ext_all hV_mono hx
  have hddH_x : deriv (deriv (Hstar μ)) x = deriv (deriv H_ext) x :=
    deriv_eq_of_eqOn_Icc hL hdH_on hx
      (((contDiff_succ_iff_deriv (n := 1)).mp hSteady.1).2.2.differentiable one_ne_zero x)
      (((contDiff_succ_iff_deriv (n := 1)).mp hH_ext_cd2).2.2.differentiable one_ne_zero x)
  obtain ⟨hdV_nn, hHV_x, hV_lo, hV_hi, hH_lo, hH_hi, hΓ_lo, hdV_abs, heq8⟩ := hprop x hx
  have hH_pos : 0 < Hstar μ x := by linarith only [hH₀, hH_lo]
  have hV_pos : 0 < Vstar μ x := by linarith only [hV₀, hV_lo]
  have hsub_x : 0 < g * Hstar μ x - Vstar μ x ^ 2 := sub_pos.mpr (hsub_all x hx)
  set H := Hstar μ x
  set V := Vstar μ x
  set A₁ := deriv (Vstar μ) x / μ
  set S := V * frictionTerm κ μ H V / (H * (g * H - V ^ 2)) - deriv (Vstar μ) x
  set A₂ := S / μ
  set Ftilde := frictionTerm κ μ H V / μ
  set rf := 3 * μ / (3 * μ + κ * H)
  have hA1_nn : 0 ≤ A₁ := div_nonneg hdV_nn hμ_pos.le
  have hA1_hi : A₁ ≤ C_Vx1 := (div_le_iff₀ hμ_pos).mpr ((abs_le.mp hdV_abs).2)
  have hA2_nn : 0 ≤ A₂ := div_nonneg (hres_nn x hx) hμ_pos.le
  have hF_eq : Ftilde = 3 * κ * V / (3 * μ + κ * H) := by
    dsimp [Ftilde]; rw [frictionTerm_eq_mul_div hμ_pos.ne' (by positivity)]; field_simp [hμ_pos.ne']
  have hF_hi : Ftilde ≤ C_F := by
    rw [hF_eq, hC_F_def]
    calc 3 * κ * V / (3 * μ + κ * H)
        ≤ 3 * κ * (2 * V₀) / (κ * (H₀ / 2)) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity)
            (by nlinarith only [hκ, hH_lo, hμ_pos])
      _ = 12 * V₀ / H₀ := by field_simp [hκ.ne', hH₀.ne']; ring
  have hY_nn : 0 ≤ 2 * (H * A₁ + Ftilde / V) := by
    have hF_nn : 0 ≤ Ftilde := by rw [hF_eq]; positivity
    positivity
  have hY_hi : 2 * (H * A₁ + Ftilde / V) ≤ C_Y := by rw [hC_Y_def]; gcongr
  by_cases hdiff : DifferentiableAt ℝ (deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ))) x
  · have hddQ11 : (deriv (deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ))) x) 1 1 =
        (1 + μ) * deriv (deriv H_ext) x := by
      rw [← hddH_x]
      have hd_entry := ((matProj 1 1).hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt)
      have hU_open : IsOpen {t : ℝ | 0 < Hstar μ t} := isOpen_Ioi.preimage hSteady.1.continuous
      have hev_entry : (fun t ↦ (deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ)) t) 1 1) =ᶠ[𝓝 x]
          fun t ↦ (1 + μ) * deriv (Hstar μ) t := by
        filter_upwards [hU_open.mem_nhds hH_pos] with t ht
        have hQ_dt := differentiableAt_lyapWeightQ (g := g) (μ := μ) hSteady.1 hSteady.2.1
          (show 0 < Hstar μ t from ht).ne'
        rw [deriv_mat_apply hQ_dt 1 1]
        have hq11 : (fun s ↦ (lyapWeightQ g μ (Hstar μ) (Vstar μ) s) 1 1) =
            fun s ↦ (1 + μ) * Hstar μ s := by
          ext s; simp only [lyapWeightQ_def, lyapTildeQ2_def, Matrix.of_apply, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]; ring
        rw [hq11]
        exact ((hSteady.1.differentiable two_ne_zero t).hasDerivAt.const_mul (1 + μ)).deriv
      have hd2 : HasDerivAt (fun t ↦ (1 + μ) * deriv (Hstar μ) t)
          ((1 + μ) * deriv (deriv (Hstar μ)) x) x :=
        (((contDiff_succ_iff_deriv (n := 1)).mp hSteady.1).2.2.differentiable
          one_ne_zero x).hasDerivAt.const_mul (1 + μ)
      exact ((hd2.congr_of_eventuallyEq hev_entry).unique hd_entry).symm
    have hD11_exact : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 =
        -2 * μ * (1 + μ) * (H * A₁ + Ftilde / V) := by rw [hD11_orig, hddQ11]; ring
    have hD11_abs : |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1| ≤ C_D * μ := by
      have hnonpos : -2 * μ * (1 + μ) * (H * A₁ + Ftilde / V) ≤ 0 := by
        have hpos1 : 0 ≤ μ * (1 + μ) * (2 * (H * A₁ + Ftilde / V)) := by positivity
        linarith
      rw [hD11_exact, abs_of_nonpos hnonpos]
      have hle : C_D11 ≤ C_D := by
        rw [hC_D_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      calc -(-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V))
          = μ * (1 + μ) * (2 * (H * A₁ + Ftilde / V)) := by ring
        _ ≤ μ * 2 * C_Y := by gcongr; linarith only [hμ_half]
        _ ≤ C_D11 * μ := by rw [hC_D11_def]; nlinarith only [hμ_pos, hC_HxxL_pos]
        _ ≤ C_D * μ := by gcongr
    have hdet_lb : c_det * μ ^ 3 ≤
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
          (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 -
        (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ^ 2 := by
      rw [hD11_exact]
      have hμ2 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ_pos, hμ_half]
      have hcdet : c_det ≤ c_lead / 4 := by rw [hc_det_def]; exact min_le_left _ _
      nlinarith only [hdet_exact_lb, hμ2, hcdet, hμ_pos, hc_det_pos]
    exact ⟨hD10_same, hD00_ub, hD00_abs, hD01_abs, hD11_abs, hdet_lb⟩
  · have hddQ11_zero : (deriv (deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ))) x) 1 1 = 0 := by
      simp [deriv_zero_of_not_differentiableAt hdiff]
    have hD11_no_ddQ : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 =
        -2 * μ * (1 + μ) * (H * A₁ + Ftilde / V) -
          4 * μ * (1 + μ) * deriv (deriv H_ext) x := by rw [hD11_orig, hddQ11_zero]; ring
    have hx_end : x = 0 ∨ x = L := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · exact Or.inr rfl
        · exfalso; apply hdiff
          have hQ_eq_Ioo : EqOn (lyapWeightQ g μ (Hstar μ) (Vstar μ))
              (lyapWeightQ g μ H_ext (Vstar μ)) (Icc 0 L) := fun t ht ↦ by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [lyapWeightQ_def, lyapTildeQ1_def, lyapTildeQ2_def, hH_ext_eq ht]
          have hdQ_eq : deriv (lyapWeightQ g μ (Hstar μ) (Vstar μ)) =ᶠ[𝓝 x]
              deriv (lyapWeightQ g μ H_ext (Vstar μ)) := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hx_pos, hx_lt⟩] with t ht
            exact deriv_eq_of_eqOn_Icc hL hQ_eq_Ioo (Ioo_subset_Icc_self ht)
              (differentiableAt_lyapWeightQ hSteady.1 hSteady.2.1
                (hSteady.2.2.1 t (Ioo_subset_Icc_self ht)).1.ne')
              (differentiableAt_lyapWeightQ hH_ext_cd2 hSteady.2.1 (hH_ext_pos t).ne')
          exact (differentiableAt_deriv_lyapWeightQ_of_mem_Ioo hL hμ_pos hκ hH_ext_steady
            hH_ext_pos ⟨hx_pos, hx_lt⟩).congr_of_eventuallyEq hdQ_eq
    rcases hx_end with hx0 | hxL
    · -- `x = 0`
      have hA1_0 : A₁ = 0 := by dsimp [A₁]; rw [hx0, hdV0, zero_div]
      have hddV_0 : 4 * μ * deriv (deriv (Vstar μ)) 0 = frictionTerm κ μ H₀ V₀ / H₀ := by
        have hode := steadyState_second_deriv_V_eq hL hμ_pos hSteady hHV_all hx
          (by rw [hx0, hH0, hV0]; exact (sub_pos.mpr hsub₀).ne')
        rw [hx0, hH0, hV0, hdV0] at hode
        field_simp [hH₀.ne', hV₀.ne', (sub_pos.mpr hsub₀).ne'] at hode ⊢
        nlinarith only [hode, hV₀]
      have hddH_0 : deriv (deriv H_ext) 0 = -(H₀ / V₀) * deriv (deriv (Vstar μ)) 0 := by
        rw [← hx0, ← hddH_x, steadyState_second_deriv_H_eq hL (mul_ne_zero hH₀.ne' hV₀.ne')
          hSteady.1 hSteady.2.1 hHV_all hx (by rw [hx0, hV0]; exact hV₀.ne'), hx0, hV0, hdV0]
        field_simp [hV₀.ne']; ring
      have hddH_term0 : -4 * μ * (1 + μ) * deriv (deriv H_ext) 0 = μ * (1 + μ) * Ftilde / V₀ := by
        have : -4 * μ * (1 + μ) * deriv (deriv H_ext) 0 =
            (1 + μ) * (H₀ / V₀) * (4 * μ * deriv (deriv (Vstar μ)) 0) := by rw [hddH_0]; ring
        rw [this, hddV_0]
        have hf_rel : frictionTerm κ μ H₀ V₀ = μ * Ftilde := by
          dsimp [Ftilde, H, V]; rw [hx0, hH0, hV0, mul_div_cancel₀ _ hμ_pos.ne']
        rw [hf_rel]; field_simp [hH₀.ne', hV₀.ne']
      have hA2_0 : A₂ = V₀ * Ftilde / (H₀ * (g * H₀ - V₀ ^ 2)) := by
        have hsum_eq : A₁ + A₂ = V * Ftilde / (H * (g * H - V ^ 2)) := by
          dsimp [A₁, A₂, S, Ftilde]; field_simp [hμ_pos.ne', hH_pos.ne', hsub_x.ne']; ring
        dsimp [H, V] at hsum_eq
        rw [hx0, hH0, hV0] at hsum_eq
        linarith only [hsum_eq, hA1_0]
      have hsub0_ne : g * H₀ - V₀ ^ 2 ≠ 0 := (sub_pos.mpr hsub₀).ne'
      have hHx0 : H_ext 0 = H₀ := by rw [hH_ext_eq ⟨le_rfl, hL.le⟩, hH0]
      obtain ⟨hD00_ext0, hD01_ext0, _, _⟩ :=
        interiorMatrixD_raw_entries hL hg hκ hμ_pos hH_ext_steady hHV_ext_all hH_ext_pos
          ⟨le_rfl, hL.le⟩ (by rw [hHx0, hV0]; exact hsub0_ne)
      have hQB_on0 : EqOn
          (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
            linMatrixB g μ (Hstar μ) (Vstar μ) t)
          (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
            linMatrixB g μ H_ext (Vstar μ) t) (Icc 0 L) := fun t ht ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lyapWeightQ_def, lyapTildeQ1_def, lyapTildeQ2_def, linMatrixB_def,
            hH_ext_eq ht, hdH_on ht]
      have hdQB10 : DifferentiableAt ℝ
          (fun t ↦ lyapWeightQ g μ (Hstar μ) (Vstar μ) t *
            linMatrixB g μ (Hstar μ) (Vstar μ) t) 0 := by
        have h1 := differentiableAt_lyapWeightQ (g := g) (μ := μ) hSteady.1 hSteady.2.1
          (by rw [hH0]; exact hH₀.ne')
        have h2 := differentiableAt_linMatrixB (g := g) (μ := μ) hSteady.1 hSteady.2.1
          (by rw [hH0]; exact hH₀.ne')
        refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 0).mul
          (differentiableAt_pi.mp (differentiableAt_pi.mp h2 0) j)).add
          ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 1).mul
            (differentiableAt_pi.mp (differentiableAt_pi.mp h2 1) j))
      have hdQB20 : DifferentiableAt ℝ
          (fun t ↦ lyapWeightQ g μ H_ext (Vstar μ) t *
            linMatrixB g μ H_ext (Vstar μ) t) 0 := by
        have h1 := differentiableAt_lyapWeightQ (g := g) (μ := μ) hH_ext_cd2 hSteady.2.1
          (hH_ext_pos 0).ne'
        have h2 := differentiableAt_linMatrixB (g := g) (μ := μ) hH_ext_cd2 hSteady.2.1
          (hH_ext_pos 0).ne'
        refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 0).mul
          (differentiableAt_pi.mp (differentiableAt_pi.mp h2 0) j)).add
          ((differentiableAt_pi.mp (differentiableAt_pi.mp h1 i) 1).mul
            (differentiableAt_pi.mp (differentiableAt_pi.mp h2 1) j))
      have hdQB_0 := deriv_eq_of_eqOn_Icc hL hQB_on0 ⟨le_rfl, hL.le⟩ hdQB10 hdQB20
      have hQC_eq0 : lyapWeightQ g μ (Hstar μ) (Vstar μ) 0 *
          linMatrixC κ μ (Hstar μ) (Vstar μ) 0 =
          lyapWeightQ g μ H_ext (Vstar μ) 0 * linMatrixC κ μ H_ext (Vstar μ) 0 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [lyapWeightQ_def, lyapTildeQ1_def, lyapTildeQ2_def, linMatrixC_def,
            hH0, hHx0, hdH_on ⟨le_rfl, hL.le⟩]
      have hD00_0 : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 0 0 =
          -μ * (1 + μ) * V₀ * Ftilde / H₀ ^ 2 := by
        have hsame : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 0 0 =
            (interiorMatrixD g κ μ H_ext (Vstar μ) 0) 0 0 := by
          simp only [interiorMatrixD_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
            Fin.sum_univ_two, linMatrixA_def, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, hQC_eq0]
          congr 1
          exact congr_fun (congr_fun hdQB_0 0) 0
        rw [hsame, hD00_ext0, hHx0, hV0, hdV0]
        have hf0 : frictionTerm κ μ H₀ V₀ = μ * Ftilde := by
          dsimp [Ftilde, H, V]; rw [hx0, hH0, hV0, mul_div_cancel₀ _ hμ_pos.ne']
        rw [hf0]; field_simp [hμ_pos.ne', hH₀.ne', hV₀.ne', hsub0_ne]; ring
      have hD01_0 : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 0 1 =
          μ * (1 + μ) * (1 - rf) * Ftilde / H₀ := by
        have hsame : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 0 1 =
            (interiorMatrixD g κ μ H_ext (Vstar μ) 0) 0 1 := by
          simp only [interiorMatrixD_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
            Fin.sum_univ_two, linMatrixA_def, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, hQC_eq0,
            deriv2_lyapWeightQ_zero_one g μ (Hstar μ) (Vstar μ) 0,
            deriv2_lyapWeightQ_zero_one g μ H_ext (Vstar μ) 0]
          congr 1
          exact congr_fun (congr_fun hdQB_0 0) 1
        rw [hsame, hD01_ext0, hHx0, hV0, hdV0]
        have hf0 : frictionTerm κ μ H₀ V₀ = μ * Ftilde := by
          dsimp [Ftilde, H, V]; rw [hx0, hH0, hV0, mul_div_cancel₀ _ hμ_pos.ne']
        have hrf0 : 3 * μ / (3 * μ + κ * H₀) = rf := by dsimp [rf, H]; rw [hx0, hH0]
        rw [hf0, hrf0]; field_simp [hμ_pos.ne', hH₀.ne', hV₀.ne', hsub0_ne]; ring
      have hD11_0 : (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 1 1 =
          -μ * (1 + μ) * Ftilde / V₀ := by
        rw [← hx0, hD11_no_ddQ]
        dsimp [H, V]
        rw [hx0, hA1_0, hV0]
        have h1 :
            -2 * μ * (1 + μ) * (Hstar μ 0 * 0 + Ftilde / V₀) -
              4 * μ * (1 + μ) * deriv (deriv H_ext) 0 =
            -2 * (μ * (1 + μ) * Ftilde / V₀) + (-4 * μ * (1 + μ) * deriv (deriv H_ext) 0) := by
          ring
        rw [h1, hddH_term0]
        ring
      have hH_eq0 : H = H₀ := by dsimp [H]; rw [hx0, hH0]
      have hD11_abs0 : |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 1 1| ≤ C_D * μ := by
        have h1p' : 0 < 1 + μ := by linarith only [hμ_pos]
        have hF_nn : 0 ≤ Ftilde := by rw [hF_eq]; positivity
        have hnonpos : -μ * (1 + μ) * Ftilde / V₀ ≤ 0 := by
          have h0 : 0 ≤ μ * (1 + μ) * Ftilde / V₀ :=
            div_nonneg (mul_nonneg (mul_nonneg hμ_pos.le h1p'.le) hF_nn) hV₀.le
          have hneg : -μ * (1 + μ) * Ftilde / V₀ = -(μ * (1 + μ) * Ftilde / V₀) := by ring
          linarith only [h0, hneg]
        have hle : C_D11 ≤ C_D := by
          rw [hC_D_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        rw [hC_D11_def, hC_Y_def] at hle
        have hC_HxxL_nn : 0 ≤ C_HxxL := by rw [hC_HxxL_def, hC_VxxL_def]; positivity
        have h1 : Ftilde / V₀ ≤ C_F / (V₀ / 2) :=
          div_le_div₀ hC_F_pos.le hF_hi (by positivity) (by linarith only [hV₀])
        rw [hD11_0, abs_of_nonpos hnonpos]
        calc -(-μ * (1 + μ) * Ftilde / V₀)
            = μ * (1 + μ) * (Ftilde / V₀) := by ring
          _ ≤ μ * 2 * (C_F / (V₀ / 2)) := by gcongr; linarith only [hμ_half]
          _ ≤ C_D * μ := by
              have h2 : 0 ≤ 2 * H₀ * C_Vx1 := by positivity
              have h3 : 0 ≤ C_F / (V₀ / 2) := by positivity
              have h1' : 2 * (C_F / (V₀ / 2)) ≤ C_D := by
                linarith only [hle, hC_HxxL_nn, h2, h3]
              calc μ * 2 * (C_F / (V₀ / 2)) = (2 * (C_F / (V₀ / 2))) * μ := by ring
                _ ≤ C_D * μ := mul_le_mul_of_nonneg_right h1' hμ_pos.le
      have hdet_0 : c_det * μ ^ 3 ≤
          (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 0 0 *
            (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 1 1 -
          (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) 0) 0 1 ^ 2 := by
        rw [hD00_0, hD11_0, hD01_0]
        have hdet_alg :
            (-μ * (1 + μ) * V₀ * Ftilde / H₀ ^ 2) * (-μ * (1 + μ) * Ftilde / V₀) -
              (μ * (1 + μ) * (1 - rf) * Ftilde / H₀) ^ 2 =
            μ ^ 2 * (1 + μ) ^ 2 * (Ftilde / H₀) ^ 2 * (rf * (2 - rf)) := by
          field_simp [hH₀.ne', hV₀.ne']; ring
        rw [hdet_alg]
        have hrf_lo0 : (3 / (3 + κ * H₀)) * μ ≤ rf := by
          dsimp [rf]; rw [hH_eq0]
          calc (3 / (3 + κ * H₀)) * μ = 3 * μ / (3 + κ * H₀) := by ring
            _ ≤ 3 * μ / (3 * μ + κ * H₀) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by linarith only [hμ_half])
        have hrf_le1 : rf ≤ 1 := by
          dsimp [rf]; rw [hH_eq0, div_le_one (by positivity)]
          have h1 : 3 * μ ≤ κ * H₀ := by linarith only [hμ_κH]
          linarith only [h1, hμ_pos]
        have h2mrf : 1 ≤ 2 - rf := by linarith only [hrf_le1]
        have hF_lo : c_F ≤ Ftilde := by
          rw [hF_eq, hc_F_def]
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity)
            (by nlinarith only [hκ, hH_hi, hμ_half])
        have hF_sq : (c_F / H₀) ^ 2 ≤ (Ftilde / H₀) ^ 2 := by gcongr
        have h1p' : 1 ≤ 1 + μ := by linarith only [hμ_pos]
        have h1p : 1 ≤ (1 + μ) ^ 2 := by nlinarith only [h1p']
        have hcdet0 : c_det ≤ c_det0 := by rw [hc_det_def]; exact min_le_right _ _
        calc c_det * μ ^ 3
            ≤ c_det0 * μ ^ 3 := mul_le_mul_of_nonneg_right hcdet0 (by positivity)
          _ = μ ^ 2 * ((c_F / H₀) ^ 2 * ((3 / (3 + κ * H₀) * μ) * 1)) := by
              rw [hc_det0_def]; ring
          _ ≤ μ ^ 2 * ((Ftilde / H₀) ^ 2 * (rf * (2 - rf))) := by gcongr
          _ ≤ μ ^ 2 * (1 + μ) ^ 2 * ((Ftilde / H₀) ^ 2 * (rf * (2 - rf))) := by
              have hbase : 0 ≤ μ ^ 2 * ((Ftilde / H₀) ^ 2 * (rf * (2 - rf))) := by positivity
              nlinarith only [h1p, hbase]
          _ = μ ^ 2 * (1 + μ) ^ 2 * (Ftilde / H₀) ^ 2 * (rf * (2 - rf)) := by ring
      rw [← hx0] at hD11_abs0 hdet_0
      exact ⟨hD10_same, hD00_ub, hD00_abs, hD01_abs, hD11_abs0, hdet_0⟩
    · -- `x = L`
      have hΓ_int_lo :
          C_Γ_lo * L ≤ ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s) := by
        rw [hxL]
        have hcont :
            ContinuousOn (fun s ↦ steadyStateDamping g (H₀ * V₀) (Vstar μ s)) (Icc 0 L) := by
          have hV_ne : ∀ s ∈ Icc 0 L, Vstar μ s ≠ 0 := fun s hs ↦ by
            have := (hprop s hs).2.2.1; linarith only [hV₀, this]
          have heq_sd : (fun s ↦ steadyStateDamping g (H₀ * V₀) (Vstar μ s)) =
              fun s ↦ g * (H₀ * V₀) / Vstar μ s ^ 2 - Vstar μ s := by
            ext s; exact steadyStateDamping_def g (H₀ * V₀) (Vstar μ s)
          rw [heq_sd]
          exact (continuousOn_const.div (hSteady.2.1.continuous.continuousOn.pow 2)
            fun s hs ↦ pow_ne_zero 2 (hV_ne s hs)).sub hSteady.2.1.continuous.continuousOn
        have hconst : ∫ _s in (0 : ℝ)..L, C_Γ_lo = C_Γ_lo * L := by simp [mul_comm]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hL.le
          (continuous_const.intervalIntegrable 0 L) (hcont.intervalIntegrable_of_Icc hL.le)
          fun s hs ↦ (hprop s hs).2.2.2.2.2.2.1
      have hexp_ub :
          Real.exp (-(1 / (4 * μ)) *
            ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)) ≤
          (4 / (C_Γ_lo * L)) * μ := by
        set I := ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)
        have hI_pos : 0 < I := lt_of_lt_of_le (mul_pos hCΓlo hL) hΓ_int_lo
        have hadd : 1 + I / (4 * μ) ≤ Real.exp (I / (4 * μ)) := by
          linarith only [Real.add_one_le_exp (I / (4 * μ))]
        have hinv : Real.exp (-(1 / (4 * μ)) * I) ≤ 1 / (I / (4 * μ)) := by
          rw [show -(1 / (4 * μ)) * I = -(I / (4 * μ)) by ring, Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by linarith only [hadd])
        calc Real.exp (-(1 / (4 * μ)) * I) ≤ 1 / (I / (4 * μ)) := hinv
          _ = 4 * μ / I := by field_simp [hμ_pos.ne', hI_pos.ne']
          _ ≤ 4 * μ / (C_Γ_lo * L) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hΓ_int_lo
          _ = (4 / (C_Γ_lo * L)) * μ := by ring
      have hC0_ub : steadyStateC0 g κ μ H₀ V₀ ≤ C_A := by
        rw [steadyStateC0_def]
        have hf0_eq : (1 / μ) * (V₀ * frictionTerm κ μ H₀ V₀ / (H₀ * (g * H₀ - V₀ ^ 2))) =
            V₀ * (frictionTerm κ μ H₀ V₀ / μ) / (H₀ * (g * H₀ - V₀ ^ 2)) := by
          field_simp [hμ_pos.ne']
        rw [hf0_eq]
        have hF0_hi : frictionTerm κ μ H₀ V₀ / μ ≤ C_F := by
          rw [frictionTerm_eq_mul_div hμ_pos.ne' (by positivity)]
          have h1 : 3 * μ * κ * V₀ / (3 * μ + κ * H₀) / μ = 3 * κ * V₀ / (3 * μ + κ * H₀) := by
            field_simp [hμ_pos.ne']
          rw [h1, hC_F_def]
          calc 3 * κ * V₀ / (3 * μ + κ * H₀) ≤ 3 * κ * V₀ / (κ * H₀) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by linarith only [show 0 < 3 * μ by positivity])
            _ ≤ 12 * V₀ / H₀ := by
                rw [div_le_div_iff₀ (by positivity) hH₀]
                have hpos3 : 0 < κ * H₀ * V₀ := mul_pos (mul_pos hκ hH₀) hV₀
                linarith only [hpos3]
        rw [hC_A_def]
        have hsub0_lo : (V₀ / 2) ^ 2 * δ_u ≤ g * H₀ - V₀ ^ 2 := by
          have hΓ0 : steadyStateDamping g (H₀ * V₀) V₀ = V₀ * (u_max - 1) := by
            rw [steadyStateDamping_def, hu_max_def]; field_simp [hV₀.ne']
          have hΓ0_lo := (hprop 0 ⟨le_rfl, hL.le⟩).2.2.2.2.2.2.1
          rw [hV0, hΓ0] at hΓ0_lo
          have hu0 : δ_u ≤ u_max - 1 := by
            rw [hδ_u_def, div_le_iff₀ (by positivity)]
            nlinarith only [hΓ0_lo, hV₀, hCΓlo]
          have heq0 : g * H₀ - V₀ ^ 2 = V₀ ^ 2 * (u_max - 1) := by
            rw [hu_max_def]; field_simp [hV₀.ne']
          rw [heq0]; exact mul_le_mul (by nlinarith only [hV₀]) hu0 hδ_u_pos.le (sq_nonneg _)
        have hF0_nn : 0 ≤ frictionTerm κ μ H₀ V₀ / μ :=
          div_nonneg (frictionTerm_pos hκ hμ_pos hH₀ hV₀).le hμ_pos.le
        exact div_le_div₀ (by positivity)
          (mul_le_mul (by linarith only [hV₀]) hF0_hi hF0_nn (by positivity))
          (by positivity)
          (mul_le_mul (by linarith only [hH₀]) hsub0_lo (by positivity) (by positivity))
      have hddV_L_abs : |deriv (deriv (Vstar μ)) x| ≤ C_VxxL * μ := by
        have hC0_pos := steadyStateC0_pos hκ hμ_pos hH₀ hV₀ hsub₀
        have hlead_abs :
            |steadyStateC0 g κ μ H₀ V₀ / (4 * V) * (g * H - V ^ 2) *
              Real.exp (-(1 / (4 * μ)) *
                ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s))| ≤
            (C_A / (4 * (V₀ / 2)) * (g * (2 * H₀)) * (4 / (C_Γ_lo * L))) * μ := by
          rw [abs_of_nonneg (by positivity)]
          calc steadyStateC0 g κ μ H₀ V₀ / (4 * V) * (g * H - V ^ 2) *
                Real.exp (-(1 / (4 * μ)) *
                  ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s))
              ≤ (C_A / (4 * (V₀ / 2))) * (g * (2 * H₀)) * ((4 / (C_Γ_lo * L)) * μ) := by
                gcongr
                nlinarith only [hg, hH_hi, sq_nonneg V]
            _ = (C_A / (4 * (V₀ / 2)) * (g * (2 * H₀)) * (4 / (C_Γ_lo * L))) * μ := by ring
        have htri := abs_sub_abs_le_abs_sub (deriv (deriv (Vstar μ)) x)
          (steadyStateC0 g κ μ H₀ V₀ / (4 * V) * (g * H - V ^ 2) *
            Real.exp (-(1 / (4 * μ)) *
              ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))
        rw [hC_VxxL_def]; linarith only [htri, hlead_abs, heq8]
      have hddH_L_abs : |deriv (deriv H_ext) x| ≤ C_HxxL * μ := by
        rw [← hddH_x, steadyState_second_deriv_H_eq hL (mul_ne_zero hH₀.ne' hV₀.ne')
          hSteady.1 hSteady.2.1 hHV_all hx hV_pos.ne']
        have h1 : |-(H₀ * V₀) * deriv (deriv (Vstar μ)) x / V ^ 2| ≤
            (Q₀ * C_VxxL / (V₀ / 2) ^ 2) * μ := by
          rw [← hQ₀_def, abs_div, abs_mul, abs_neg, abs_of_pos hQ₀,
            abs_of_pos (sq_pos_of_pos hV_pos)]
          calc Q₀ * |deriv (deriv (Vstar μ)) x| / V ^ 2
              ≤ Q₀ * (C_VxxL * μ) / (V₀ / 2) ^ 2 := by gcongr
            _ = (Q₀ * C_VxxL / (V₀ / 2) ^ 2) * μ := by ring
        have h2 : |2 * (H₀ * V₀) * deriv (Vstar μ) x ^ 2 / V ^ 3| ≤
            (2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3) * μ := by
          rw [← hQ₀_def, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hQ₀, abs_of_pos (pow_pos hV_pos 3), abs_pow]
          have hsq : |deriv (Vstar μ) x| ^ 2 ≤ C_Vx1 ^ 2 * μ := by
            have h1' : |deriv (Vstar μ) x| ≤ C_Vx1 := by nlinarith only [hdV_abs, hμ_half, hCVx1]
            calc |deriv (Vstar μ) x| ^ 2 = |deriv (Vstar μ) x| * |deriv (Vstar μ) x| := sq _
              _ ≤ C_Vx1 * (C_Vx1 * μ) := mul_le_mul h1' hdV_abs (abs_nonneg _) hCVx1.le
              _ = C_Vx1 ^ 2 * μ := by ring
          calc 2 * Q₀ * |deriv (Vstar μ) x| ^ 2 / V ^ 3
              ≤ 2 * Q₀ * (C_Vx1 ^ 2 * μ) / (V₀ / 2) ^ 3 := by gcongr
            _ = (2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3) * μ := by ring
        exact le_trans (abs_add_le _ _) (by rw [hC_HxxL_def]; linarith only [h1, h2])
      have hpert11_abs : |-4 * μ * (1 + μ) * deriv (deriv H_ext) x| ≤ 8 * C_HxxL * μ ^ 2 := by
        have h1p : 0 < 1 + μ := by linarith only [hμ_pos]
        calc |-4 * μ * (1 + μ) * deriv (deriv H_ext) x|
            = 4 * μ * (1 + μ) * |deriv (deriv H_ext) x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg,
                abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hμ_pos, abs_of_pos h1p]
          _ ≤ 4 * μ * 2 * (C_HxxL * μ) := by gcongr; linarith only [hμ_half]
          _ = 8 * C_HxxL * μ ^ 2 := by ring
      have hD11_absL : |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1| ≤ C_D * μ := by
        rw [hD11_no_ddQ]
        have htri := abs_sub (-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V))
          (4 * μ * (1 + μ) * deriv (deriv H_ext) x)
        have ht1 : |-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V)| ≤ (2 * C_Y) * μ := by
          have h1p : 0 < 1 + μ := by linarith only [hμ_pos]
          have hnonpos1 : -2 * μ * (1 + μ) * (H * A₁ + Ftilde / V) ≤ 0 := by
            have := mul_nonneg (mul_nonneg hμ_pos.le h1p.le) hY_nn; linarith
          calc |-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V)|
              = μ * (1 + μ) * (2 * (H * A₁ + Ftilde / V)) := by
                rw [abs_of_nonpos hnonpos1]; ring
            _ ≤ μ * 2 * C_Y := by gcongr; linarith only [hμ_half]
            _ = (2 * C_Y) * μ := by ring
        have ht2 : |4 * μ * (1 + μ) * deriv (deriv H_ext) x| ≤ (8 * C_HxxL) * μ := by
          have h1 : |4 * μ * (1 + μ) * deriv (deriv H_ext) x| =
              |-4 * μ * (1 + μ) * deriv (deriv H_ext) x| := by
            rw [show -4 * μ * (1 + μ) * deriv (deriv H_ext) x =
              -(4 * μ * (1 + μ) * deriv (deriv H_ext) x) by ring, abs_neg]
          rw [h1]
          have hμ_sq : μ ^ 2 ≤ μ := by nlinarith only [hμ_pos, hμ_half]
          have hC_HxxL_nn : 0 ≤ C_HxxL := by rw [hC_HxxL_def, hC_VxxL_def]; positivity
          nlinarith only [hpert11_abs, hμ_sq, hC_HxxL_nn]
        have hle : C_D11 ≤ C_D := by
          rw [hC_D_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
        rw [hC_D11_def] at hle; nlinarith only [htri, ht1, ht2, hμ_pos, hle]
      have hdet_L : c_det * μ ^ 3 ≤
          (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
            (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 -
          (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ^ 2 := by
        have hsplit :
            (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
              (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1 -
            (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ^ 2 =
            ((interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
              (-2 * μ * (1 + μ) * (H * A₁ + Ftilde / V)) -
              (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1 ^ 2) +
            (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
              (-4 * μ * (1 + μ) * deriv (deriv H_ext) x) := by rw [hD11_no_ddQ]; ring
        rw [hsplit]
        have hcross_abs :
            |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0 *
              (-4 * μ * (1 + μ) * deriv (deriv H_ext) x)| ≤
            (8 * C_D00 * C_HxxL * μ) * μ ^ 2 := by
          rw [abs_mul]
          calc |(interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0| *
                |-4 * μ * (1 + μ) * deriv (deriv H_ext) x|
              ≤ (C_D00 * μ) * (8 * C_HxxL * μ ^ 2) :=
                  mul_le_mul h00_le hpert11_abs (abs_nonneg _) (mul_nonneg hC_D00_pos.le hμ_pos.le)
            _ = (8 * C_D00 * C_HxxL * μ) * μ ^ 2 := by ring
        have hcross_ge := (abs_le.mp hcross_abs).1
        have hposL : (0 : ℝ) < 32 * C_D00 * C_HxxL + 1 := by
          have h1 : 0 ≤ 32 * C_D00 * C_HxxL :=
            mul_nonneg (mul_nonneg (by norm_num) hC_D00_pos.le) hC_HxxL_pos.le
          linarith only [h1]
        have hμ_L'' : (32 * C_D00 * C_HxxL + 1) * μ ≤ c_lead := by
          rw [le_div_iff₀ hposL, mul_comm] at hμ_L'
          exact hμ_L'
        have h8 : 8 * C_D00 * C_HxxL * μ ≤ c_lead / 4 := by
          nlinarith only [hμ_L'', hμ_pos, hC_D00_pos, hC_HxxL_pos]
        have hμ2 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ_pos, hμ_half]
        have hcdet : c_det ≤ c_lead / 4 := by rw [hc_det_def]; exact min_le_left _ _
        have h8' : 8 * C_D00 * C_HxxL * μ * μ ^ 2 ≤ (c_lead / 4) * μ ^ 2 :=
          mul_le_mul_of_nonneg_right h8 (sq_nonneg μ)
        have hcd' : c_det * μ ^ 3 ≤ (c_lead / 4) * μ ^ 2 :=
          mul_le_mul hcdet hμ2 (pow_nonneg hμ_pos.le 3) (div_nonneg hc_lead_pos.le (by norm_num))
        linarith only [hdet_exact_lb, hcross_ge, h8', hcd']
      exact ⟨hD10_same, hD00_ub, hD00_abs, hD01_abs, hD11_absL, hdet_L⟩

/-- Proposition 4.2 stated for any steady-state family `(H*, V*)`
satisfying the uniform estimates of `exists_unique_steadyState`: in the subcritical regime
`V₀² < g H₀ < (2 + √2) V₀²`, there exists `μ_a > 0` such that for every `μ ∈ (0, μ_a)`,
there exists `γ > 0` making `ϕ(μ, γ) = γ Q - (Q C + (Q C)ᵀ) - Q_{xx} A + (Q B)_x` uniformly
negative definite on `[0, L]`. -/
theorem interior_matrix_negDef_of_steadyState
    {L g κ H₀ V₀ μ_star C_Vx1 C_Vxx1 C_Γ_lo : ℝ} {Hstar Vstar : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hsub₀ : IsSubcritical g H₀ V₀) (hthresh : HasSteadyStateThreshold g H₀ V₀)
    (hμ_star : 0 < μ_star) (hCVx1 : 0 < C_Vx1) (hCVxx1 : 0 < C_Vxx1) (hCΓlo : 0 < C_Γ_lo)
    (hss : ∀ μ ∈ Ioo (0 : ℝ) μ_star,
      IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
      (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
      Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) L,
        0 ≤ deriv (Vstar μ) x ∧
        Hstar μ x * Vstar μ x = H₀ * V₀ ∧
        V₀ / 2 ≤ Vstar μ x ∧ Vstar μ x ≤ 2 * V₀ ∧
        H₀ / 2 ≤ Hstar μ x ∧ Hstar μ x ≤ 2 * H₀ ∧
        C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (Vstar μ x) ∧
        |deriv (Vstar μ) x| ≤ C_Vx1 * μ ∧
        |deriv (deriv (Vstar μ)) x -
          (steadyStateC0 g κ μ H₀ V₀ / (4 * Vstar μ x) *
            (g * Hstar μ x - Vstar μ x ^ 2) *
            Real.exp (-(1 / (4 * μ)) *
              ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))| ≤
          C_Vxx1 * μ)) :
    ∃ μ_a > 0, ∀ μ ∈ Ioo (0 : ℝ) μ_a, ∃ γ > 0,
      ∀ x ∈ Icc (0 : ℝ) L, ∀ w : Fin 2 → ℝ,
        dotProduct w ((interiorMatrixPhi g κ μ γ (Hstar μ) (Vstar μ) x).mulVec w) ≤ 0 ∧
          (w ≠ 0 →
            dotProduct w ((interiorMatrixPhi g κ μ γ (Hstar μ) (Vstar μ) x).mulVec w) < 0) := by
  let Q₀ := H₀ * V₀
  have hQ₀ : 0 < Q₀ := mul_pos hH₀ hV₀
  let u_max := g * H₀ / V₀ ^ 2
  have hu_max_lo : 1 ≤ u_max := by
    dsimp [u_max]; rw [one_le_div (sq_pos_of_pos hV₀)]
    linarith only [show V₀ ^ 2 < g * H₀ from hsub₀]
  have hu_max_hi : u_max < 2 + Real.sqrt 2 := by
    dsimp [u_max]; rw [div_lt_iff₀ (sq_pos_of_pos hV₀)]; exact hthresh
  let c_poly := min 2 (-2 * u_max ^ 2 + 8 * u_max - 4)
  have hc_poly_pos : 0 < c_poly :=
    (poly_pos_on_subcritical_interval (u := u_max) hu_max_lo le_rfl hu_max_hi).1
  let δ_u := C_Γ_lo / (2 * V₀)
  have hδ_u_pos : 0 < δ_u := by positivity
  let c_F := 3 * κ * (V₀ / 2) / (3 + 2 * κ * H₀)
  let C_F := 12 * V₀ / H₀
  have hc_F_pos : 0 < c_F := by positivity
  have hC_F_pos : 0 < C_F := by positivity
  let C_rf := 6 / (κ * H₀)
  let c_sub := (V₀ / 2) ^ 2 * δ_u / (2 * H₀)
  have hc_sub_pos : 0 < c_sub := by positivity
  let c_A := (V₀ / 2) * c_F / ((2 * H₀) * (g * (2 * H₀)))
  let C_A := (2 * V₀) * C_F / ((H₀ / 2) * ((V₀ / 2) ^ 2 * δ_u))
  have hc_A_pos : 0 < c_A := by positivity
  have hC_A_pos : 0 < C_A := by positivity
  let c_D00 := min g c_sub * c_A
  have hc_D00_pos : 0 < c_D00 := mul_pos (lt_min hg hc_sub_pos) hc_A_pos
  let c_lead := (V₀ / 2) ^ 2 * (min c_poly (δ_u ^ 2) / 2) * c_A ^ 2
  have hc_lead_pos : 0 < c_lead := by positivity
  let C_δX := 4 * C_Vx1 ^ 2 / (H₀ / 2)
  let C_Y := 2 * ((2 * H₀) * C_Vx1 + C_F / (V₀ / 2))
  let C_Z0 := (g * (2 * H₀) / (V₀ / 2)) * C_A + 2 * C_F / (H₀ / 2)
  let C_δZ := C_rf * C_F / (H₀ / 2) + 4 * C_Vx1 ^ 2 / (V₀ / 2)
  let C_rem := C_δX * C_Y + (2 * C_Z0 + C_δZ) * C_δZ
  have hC_rem_pos : 0 < C_rem := by positivity
  let C_D00 := 2 * (g * C_Vx1 + (g * (2 * H₀) / (H₀ / 2)) * C_A + C_δX)
  let C_D01 := 2 * (C_Z0 + C_δZ)
  let C_VxxL := C_A / (4 * (V₀ / 2)) * (g * (2 * H₀)) * (4 / (C_Γ_lo * L)) + C_Vxx1
  let C_HxxL := Q₀ * C_VxxL / (V₀ / 2) ^ 2 + 2 * Q₀ * C_Vx1 ^ 2 / (V₀ / 2) ^ 3
  let C_D11 := 2 * C_Y + 8 * C_HxxL
  let C_D := max C_D00 (max C_D01 C_D11)
  have hC_D_pos : 0 < C_D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let c_det0 := (c_F / H₀) ^ 2 * (3 / (3 + κ * H₀))
  have hc_det0_pos : 0 < c_det0 := by positivity
  let μ_a := min μ_star (min (1 / 2) (min (κ * H₀ / 3)
    (min (g * H₀ / (16 * (C_Vx1 + 1)))
      (min (c_lead / (2 * C_rem)) (c_lead / (32 * C_D00 * C_HxxL + 1))))))
  have hμ_a_pos : 0 < μ_a := by
    dsimp [μ_a]
    refine lt_min hμ_star (lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  refine ⟨μ_a, hμ_a_pos, fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ.1
  have hμ_lt_star : μ < μ_star := lt_of_lt_of_le hμ.2 (min_le_left _ _)
  have hμ_half : μ ≤ 1 / 2 :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hμ_κH : μ ≤ κ * H₀ / 3 :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hμ_Q : μ ≤ g * H₀ / (16 * (C_Vx1 + 1)) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hμ_rem : μ ≤ c_lead / (2 * C_rem) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hμ_L : μ ≤ c_lead / (32 * C_D00 * C_HxxL + 1) :=
    le_trans hμ.2.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  obtain ⟨hSteady, hsub_all, hH0, hV0, hdV0, hprop⟩ := hss μ ⟨hμ_pos, hμ_lt_star⟩
  have hHV_all : ∀ x ∈ Icc (0 : ℝ) L, Hstar μ x * Vstar μ x = H₀ * V₀ := fun x hx ↦
    (hprop x hx).2.1
  have hres_nn := steadyState_residual_nonneg hL hg hκ hμ_pos hH₀ hV₀ hsub₀ hSteady
    hsub_all hH0 hV0 hdV0 hHV_all
  obtain ⟨H_ext, hH_ext_cd2, hH_ext_eq, hH_ext_lb⟩ :=
    extend_positive_C2 hL (by positivity : 0 < H₀ / 2) hSteady.1 (fun x hx ↦ (hprop x hx).2.2.2.2.1)
  have hH_ext_pos : ∀ t : ℝ, 0 < H_ext t := fun t ↦
    lt_of_lt_of_le (lt_min hH₀ (by positivity)) (hH_ext_lb t)
  have hdH_on : EqOn (deriv (Hstar μ)) (deriv H_ext) (Icc 0 L) := fun t ht ↦
    (deriv_eq_of_eqOn_Icc hL hH_ext_eq ht
      (hH_ext_cd2.differentiable two_ne_zero t) (hSteady.1.differentiable two_ne_zero t)).symm
  have hH_ext_steady : IsSteadyState L g κ μ H_ext (Vstar μ) := by
    obtain ⟨hH_s, hV, hpos, hcons, hmom⟩ := hSteady
    refine ⟨hH_ext_cd2, hV, fun x hx ↦ ⟨hH_ext_pos x, (hpos x hx).2⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [deriv_eq_of_eqOn_Icc hL
        (f := fun s ↦ H_ext s * Vstar μ s) (g := fun s ↦ Hstar μ s * Vstar μ s)
        (fun s hs ↦ by simp [hH_ext_eq hs]) hx
        ((hH_ext_cd2.differentiable two_ne_zero x).mul (hV.differentiable two_ne_zero x))
        ((hH_s.differentiable two_ne_zero x).mul (hV.differentiable two_ne_zero x))]
      exact hcons x hx
    · have hdV1 := ((contDiff_succ_iff_deriv (n := 1)).mp hV).2.2
      rw [hH_ext_eq hx, ← hdH_on hx, deriv_eq_of_eqOn_Icc hL
        (f := fun s ↦ H_ext s * deriv (Vstar μ) s) (g := fun s ↦ Hstar μ s * deriv (Vstar μ) s)
        (fun s hs ↦ by simp [hH_ext_eq hs]) hx
        ((hH_ext_cd2.differentiable two_ne_zero x).mul (hdV1.differentiable one_ne_zero x))
        ((hH_s.differentiable two_ne_zero x).mul (hdV1.differentiable one_ne_zero x))]
      exact hmom x hx
  have hHV_ext_all : ∀ x ∈ Icc (0 : ℝ) L, H_ext x * Vstar μ x = H₀ * V₀ := fun x hx ↦ by
    rw [hH_ext_eq hx]; exact hHV_all x hx
  have hV_mono : ∀ x ∈ Icc (0 : ℝ) L, V₀ ≤ Vstar μ x := fun x hx ↦ by
    rw [← hV0]
    exact (monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hSteady.2.1.continuous.continuousOn
      (hSteady.2.1.differentiable two_ne_zero).differentiableOn
      (fun t ht ↦ (hprop t (interior_subset ht)).1)) ⟨le_rfl, hL.le⟩ hx hx.1
  let c_det := min (c_lead / 4) c_det0
  have hc_det_pos : 0 < c_det := lt_min (by positivity) hc_det0_pos
  let c₂ := max (2 * g) (4 * H₀)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let γ := min (c_D00 * μ / (2 * c₂)) (c_det * μ ^ 3 / (4 * c₂ * C_D * μ + 1))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  refine ⟨γ, hγ_pos, fun x hx w ↦ ?_⟩
  have hQ_pos_bds := lyapWeightQ_bounds_of_deriv_nonneg hg hH₀ hμ_pos hCVx1
    (hprop x hx).2.2.2.2.1 (hprop x hx).2.2.2.2.2.1
    (hprop x hx).1 (hprop x hx).2.2.2.2.2.2.2.1
    (le_min (by linarith only [hμ_half]) hμ_Q)
  have hq00_pos : 0 < (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 0 := by
    linarith only [hg, hQ_pos_bds.1]
  have hq00_le : (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 0 ≤ c₂ :=
    le_trans hQ_pos_bds.2.1 (le_max_left _ _)
  have hq11_pos : 0 < (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 1 1 := by
    linarith only [hH₀, hQ_pos_bds.2.2.1]
  have hq11_le : (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 1 1 ≤ c₂ :=
    le_trans hQ_pos_bds.2.2.2 (le_max_right _ _)
  obtain ⟨hDsym, hD00_ub, hD00_abs, hD01_abs, hD11_abs, hDdet⟩ :=
    interiorMatrixD_entry_bounds hL hg hκ hH₀ hV₀ hsub₀ hthresh hCVx1 hCVxx1 hCΓlo
      hQ₀ hu_max_lo hu_max_hi hc_poly_pos hδ_u_pos
      hc_F_pos hC_F_pos (by positivity)
      hc_sub_pos hc_A_pos hC_A_pos
      hc_D00_pos hc_lead_pos
      (by positivity) (by positivity) (by positivity) (by positivity)
      hC_rem_pos (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity)
      hC_D_pos hc_det0_pos hc_det_pos
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hμ_pos hμ_half hμ_κH hμ_rem hμ_L hSteady hsub_all hH0 hV0 hdV0 hprop hHV_all hres_nn
      hH_ext_cd2 hH_ext_eq hH_ext_pos hdH_on hH_ext_steady hHV_ext_all hV_mono hx
  let Φ := interiorMatrixPhi g κ μ γ (Hstar μ) (Vstar μ) x
  have hΦ_eq : Φ = γ • lyapWeightQ g μ (Hstar μ) (Vstar μ) x +
      interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x :=
    interiorMatrixPhi_eq_smul_add_D g κ μ γ (Hstar μ) (Vstar μ) x
  have hΦ_sym : Φ 1 0 = Φ 0 1 := by rw [hΦ_eq]; simp [lyapWeightQ_def, hDsym]
  have hΦ00 : Φ 0 0 < 0 := by
    rw [hΦ_eq]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hγ1 : γ * c₂ ≤ c_D00 * μ / 2 := by
      have h1 : γ ≤ c_D00 * μ / (2 * c₂) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith only [h1]
    nlinarith only [hγ_pos, hq00_le, hD00_ub, hγ1, hμ_pos, hc_D00_pos]
  have hΦdet : 0 < Φ 0 0 * Φ 1 1 - Φ 0 1 ^ 2 := by
    rw [hΦ_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    set q0 := (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 0
    set q1 := (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 1 1
    set d00 := (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 0
    set d01 := (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 0 1
    set d11 := (interiorMatrixD g κ μ (Hstar μ) (Vstar μ) x) 1 1
    have hq01 : (lyapWeightQ g μ (Hstar μ) (Vstar μ) x) 0 1 = 0 := by
      simp [lyapWeightQ_def]
    rw [hq01, mul_zero, zero_add]
    have hexp : (γ * q0 + d00) * (γ * q1 + d11) - d01 ^ 2 =
        (d00 * d11 - d01 ^ 2) + γ * (q0 * d11 + q1 * d00) + γ ^ 2 * q0 * q1 := by ring
    rw [hexp]
    have hlin_abs : |q0 * d11 + q1 * d00| ≤ 2 * c₂ * C_D * μ := by
      have h1 : |q0 * d11| ≤ c₂ * (C_D * μ) := by
        rw [abs_mul, abs_of_pos hq00_pos]
        exact mul_le_mul hq00_le hD11_abs (abs_nonneg _) hc₂_pos.le
      have h2 : |q1 * d00| ≤ c₂ * (C_D * μ) := by
        rw [abs_mul, abs_of_pos hq11_pos]
        exact mul_le_mul hq11_le hD00_abs (abs_nonneg _) hc₂_pos.le
      exact le_trans (abs_add_le _ _) (by linarith only [h1, h2])
    have hγ2 : γ * (4 * c₂ * C_D * μ + 1) ≤ c_det * μ ^ 3 := by
      have h2 : γ ≤ c_det * μ ^ 3 / (4 * c₂ * C_D * μ + 1) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at h2
    have hlin_ge : -(c_det * μ ^ 3 / 2) ≤ γ * (q0 * d11 + q1 * d00) := by
      have h1 := (abs_le.mp hlin_abs).1
      nlinarith only [h1, hγ_pos, hγ2, hμ_pos, hc_det_pos, hc₂_pos, hC_D_pos]
    have hquad_pos : 0 < γ ^ 2 * q0 * q1 := by positivity
    linarith only [hDdet, hlin_ge, hquad_pos, (show 0 < c_det * μ ^ 3 by positivity)]
  exact negDef_of_topLeft_neg_det_pos hΦ_sym hΦ00 hΦdet w

/-- Proposition 4.2: in the subcritical regime `V₀² < g H₀ < (2 + √2) V₀²`,
there exists a subcritical steady-state family `(H*(μ), V*(μ))` with inlet data `(H₀, V₀)` and
`V*_x(0) = 0`, together with a viscosity threshold `μ_a > 0`, such that for every `μ ∈ (0, μ_a)`
there exists `γ > 0` making `ϕ(μ, γ)` negative definite on `[0, L]`. -/
theorem interior_matrix_negDef
    {L g κ H₀ V₀ : ℝ} (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ)
    (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub₀ : IsSubcritical g H₀ V₀)
    (hthresh : HasSteadyStateThreshold g H₀ V₀) :
    ∃ μ_a > 0, ∃ Hstar Vstar : ℝ → ℝ → ℝ,
      ∀ μ ∈ Ioo (0 : ℝ) μ_a,
        IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
        (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
        Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
        ∃ γ > 0,
          ∀ x ∈ Icc (0 : ℝ) L, ∀ w : Fin 2 → ℝ,
            dotProduct w ((interiorMatrixPhi g κ μ γ (Hstar μ) (Vstar μ) x).mulVec w) ≤ 0 ∧
              (w ≠ 0 →
                dotProduct w ((interiorMatrixPhi g κ μ γ (Hstar μ) (Vstar μ) x).mulVec w) < 0) := by
  obtain ⟨μ_star, hμ_star, Hstar, Vstar, _, _, _, _, C_Vx1, hCVx1, _, _, _, _, _, _, _, _,
    C_Vxx1, hCVxx1, C_Γ_lo, hCΓlo, _, _, hss⟩ :=
    exists_unique_steadyState hL hg hκ hH₀ hV₀ hsub₀
  obtain ⟨μ_a, hμ_a, hneg⟩ :=
    interior_matrix_negDef_of_steadyState hL hg hκ hH₀ hV₀ hsub₀ hthresh
      hμ_star hCVx1 hCVxx1 hCΓlo
      (fun μ hμ ↦ by
        obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := hss μ hμ
        refine ⟨h1, h2, h3, h4, h5, fun x hx ↦ ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, _, _, a11, _, _, _, _, a16⟩ := h7 x hx
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a11, a16⟩)
  refine ⟨min μ_a μ_star, lt_min hμ_a hμ_star, Hstar, Vstar, fun μ hμ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := hss μ ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_right _ _)⟩
  exact ⟨h1, h2, h3, h4, h5, hneg μ ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_left _ _)⟩⟩

/-! ## Equation (34): Nonpositivity of the Interior Integral Term `ℐ` -/

/-- Negative semidefiniteness of `Q(x) A = diag(0, -4 μ (1 + μ) H*(x))` for `μ ≥ 0` and
`H*(x) ≥ 0`. -/
theorem lyapWeightQ_mul_linMatrixA_nonpos {g μ : ℝ} {Hstar Vstar : ℝ → ℝ} {x : ℝ}
    (hμ : 0 ≤ μ) (hHx : 0 ≤ Hstar x) (w : Fin 2 → ℝ) :
    dotProduct w ((lyapWeightQ g μ Hstar Vstar x * linMatrixA μ).mulVec w) ≤ 0 := by
  have hquad : dotProduct w ((lyapWeightQ g μ Hstar Vstar x * linMatrixA μ).mulVec w) =
      -4 * μ * (1 + μ) * Hstar x * w 1 ^ 2 := by
    simp only [lyapWeightQ_def, lyapTildeQ2_def, linMatrixA_def, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hquad]
  have : 0 ≤ 4 * μ * (1 + μ) * Hstar x * w 1 ^ 2 := by positivity
  linarith only [this]

/-- Nonpositivity of the interior dissipation integral `ℐ` (Equation (34)) whenever
`ϕ(μ, γ)` is negative semidefinite on `[0, L]`. -/
theorem lyapIntegralTerm_nonpos_of_interiorMatrixPhi_nonpos
    {L g κ μ γ : ℝ} {Hstar Vstar : ℝ → ℝ}
    (hL : 0 < L) (hμ : 0 ≤ μ) (hH_nn : ∀ x ∈ Icc (0 : ℝ) L, 0 ≤ Hstar x)
    (hΦ : ∀ x ∈ Icc (0 : ℝ) L, ∀ w : Fin 2 → ℝ,
      dotProduct w ((interiorMatrixPhi g κ μ γ Hstar Vstar x).mulVec w) ≤ 0)
    (h v : ℝ → ℝ) :
    lyapIntegralTerm L g κ μ γ Hstar Vstar (lyapWeightQ g μ Hstar Vstar) h v ≤ 0 := by
  rw [lyapIntegralTerm_def]
  have h1 : (∫ x in (0 : ℝ)..L,
      dotProduct (WithLp.toLp 2 ![h x, v x])
        ((γ • lyapWeightQ g μ Hstar Vstar x -
            (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x +
              (lyapWeightQ g μ Hstar Vstar x * linMatrixC κ μ Hstar Vstar x)ᵀ) -
            deriv (deriv (lyapWeightQ g μ Hstar Vstar)) x * linMatrixA μ +
            deriv (fun t ↦ lyapWeightQ g μ Hstar Vstar t *
              linMatrixB g μ Hstar Vstar t) x).mulVec
          (WithLp.toLp 2 ![h x, v x]))) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact integral_nonpos_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      hΦ x (Ioc_subset_Icc_self hx) _)
  have h2 : (∫ x in (0 : ℝ)..L,
      dotProduct (WithLp.toLp 2 ![deriv h x, deriv v x])
        ((lyapWeightQ g μ Hstar Vstar x * linMatrixA μ).mulVec
          (WithLp.toLp 2 ![deriv h x, deriv v x]))) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact integral_nonpos_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      lyapWeightQ_mul_linMatrixA_nonpos hμ (hH_nn x (Ioc_subset_Icc_self hx)) _)
  linarith only [h1, h2]

/-- Nonpositivity of `ℐ` (Equation (34)) for any steady-state family satisfying
`exists_unique_steadyState` under `V₀² < g H₀ < (2 + √2) V₀²`. -/
theorem lyapIntegralTerm_nonpos_of_steadyState
    {L g κ H₀ V₀ μ_star C_Vx1 C_Vxx1 C_Γ_lo : ℝ} {Hstar Vstar : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ) (hH₀ : 0 < H₀) (hV₀ : 0 < V₀)
    (hsub₀ : IsSubcritical g H₀ V₀) (hthresh : HasSteadyStateThreshold g H₀ V₀)
    (hμ_star : 0 < μ_star) (hCVx1 : 0 < C_Vx1) (hCVxx1 : 0 < C_Vxx1) (hCΓlo : 0 < C_Γ_lo)
    (hss : ∀ μ ∈ Ioo (0 : ℝ) μ_star,
      IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
      (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
      Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) L,
        0 ≤ deriv (Vstar μ) x ∧
        Hstar μ x * Vstar μ x = H₀ * V₀ ∧
        V₀ / 2 ≤ Vstar μ x ∧ Vstar μ x ≤ 2 * V₀ ∧
        H₀ / 2 ≤ Hstar μ x ∧ Hstar μ x ≤ 2 * H₀ ∧
        C_Γ_lo ≤ steadyStateDamping g (H₀ * V₀) (Vstar μ x) ∧
        |deriv (Vstar μ) x| ≤ C_Vx1 * μ ∧
        |deriv (deriv (Vstar μ)) x -
          (steadyStateC0 g κ μ H₀ V₀ / (4 * Vstar μ x) *
            (g * Hstar μ x - Vstar μ x ^ 2) *
            Real.exp (-(1 / (4 * μ)) *
              ∫ s in (0 : ℝ)..x, steadyStateDamping g (H₀ * V₀) (Vstar μ s)))| ≤
          C_Vxx1 * μ)) :
    ∃ μ_a > 0, μ_a ≤ μ_star ∧ ∀ μ ∈ Ioo (0 : ℝ) μ_a, ∃ γ > 0,
      ∀ h v : ℝ → ℝ, ContDiff ℝ 2 h → ContDiff ℝ 2 v →
        lyapIntegralTerm L g κ μ γ (Hstar μ) (Vstar μ)
          (lyapWeightQ g μ (Hstar μ) (Vstar μ)) h v ≤ 0 := by
  obtain ⟨μ_raw, hμ_raw, hneg⟩ :=
    interior_matrix_negDef_of_steadyState hL hg hκ hH₀ hV₀ hsub₀ hthresh
      hμ_star hCVx1 hCVxx1 hCΓlo hss
  refine ⟨min μ_raw μ_star, lt_min hμ_raw hμ_star, min_le_right _ _, fun μ hμ ↦ ?_⟩
  obtain ⟨γ, hγ, hΦ⟩ := hneg μ ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_left _ _)⟩
  have hH_nn : ∀ x ∈ Icc (0 : ℝ) L, 0 ≤ Hstar μ x := fun x hx ↦ by
    have := ((hss μ ⟨hμ.1, lt_of_lt_of_le hμ.2 (min_le_right _ _)⟩).2.2.2.2.2 x hx).2.2.2.2.1
    linarith only [hH₀, this]
  exact ⟨γ, hγ, fun h v _ _ ↦
    lyapIntegralTerm_nonpos_of_interiorMatrixPhi_nonpos hL hμ.1.le hH_nn
      (fun x hx w ↦ (hΦ x hx w).1) h v⟩

/-- Nonpositivity of the interior dissipation integral `ℐ` (Equation (34)) for the subcritical
steady-state family with inlet data `(H₀, V₀)` under `V₀² < g H₀ < (2 + √2) V₀²`. -/
theorem lyapIntegralTerm_nonpos
    {L g κ H₀ V₀ : ℝ} (hL : 0 < L) (hg : 0 < g) (hκ : 0 < κ)
    (hH₀ : 0 < H₀) (hV₀ : 0 < V₀) (hsub₀ : IsSubcritical g H₀ V₀)
    (hthresh : HasSteadyStateThreshold g H₀ V₀) :
    ∃ μ_a > 0, ∃ Hstar Vstar : ℝ → ℝ → ℝ,
      ∀ μ ∈ Ioo (0 : ℝ) μ_a,
        IsSteadyState L g κ μ (Hstar μ) (Vstar μ) ∧
        (∀ x ∈ Icc (0 : ℝ) L, IsSubcritical g (Hstar μ x) (Vstar μ x)) ∧
        Hstar μ 0 = H₀ ∧ Vstar μ 0 = V₀ ∧ deriv (Vstar μ) 0 = 0 ∧
        ∃ γ > 0,
          ∀ h v : ℝ → ℝ, ContDiff ℝ 2 h → ContDiff ℝ 2 v →
            lyapIntegralTerm L g κ μ γ (Hstar μ) (Vstar μ)
              (lyapWeightQ g μ (Hstar μ) (Vstar μ)) h v ≤ 0 := by
  obtain ⟨μ_a, hμ_a, Hstar, Vstar, hmain⟩ :=
    interior_matrix_negDef hL hg hκ hH₀ hV₀ hsub₀ hthresh
  refine ⟨μ_a, hμ_a, Hstar, Vstar, fun μ hμ ↦ ?_⟩
  obtain ⟨hSt, hsub, hH0, hV0, hdV0, γ, hγ, hΦ⟩ := hmain μ hμ
  exact ⟨hSt, hsub, hH0, hV0, hdV0, γ, hγ, fun h v _ _ ↦
    lyapIntegralTerm_nonpos_of_interiorMatrixPhi_nonpos hL hμ.1.le
      (fun x hx ↦ (hSt.2.2.1 x hx).1.le) (fun x hx w ↦ (hΦ x hx w).1) h v⟩

end Papers.arxiv_2603_06411

end
