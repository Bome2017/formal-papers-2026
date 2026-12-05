module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Martina
   Conte, Tommaso Lorenzi, "Speed and stability of segregated waves in a pressure-based model of
   heterogeneous cell populations", arXiv:2609.09043 (v1), https://arxiv.org/abs/2609.09043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09043.TravellingWaveShape
public import Papers.arxiv_2609_09043.VariationalPrinciple

/-!
# Variational Speed Estimates for Two-Species Segregated Travelling Waves

This module specializes the Benguria-Depassier variational principle (`VariationalPrinciple`) to
the two-species segregated travelling wave problem with power-law pressure `P_γ` (Section 3.2),
deriving general, `γ`-logistic, and Gompertz wave-speed lower bounds as well as their sharp
incompressible limit as `γ → ∞`.

## Main declarations

* `segregated_wave_variational_bound`: general two-species variational speed bound
  (`eq: bound two species`, `main.tex:434`).
* `segregated_wave_gamma_logistic_bound`: explicit `γ`-logistic speed bound in terms of
  `Real.upperIncompleteGamma` (`eq: logistic two species`, `main.tex:446`).
* `segregated_wave_gompertz_bound`: explicit Gompertz speed bound (`eq: gompertz two species`,
  `main.tex:460-472`).
* `segregated_wave_variational_bound_incompressible_limit`: convergence of the variational lower
  bound as `γ → ∞` to `2 μ ∫_{m_v c / ν}^1 G(p) dp` (`eq: variational incompressible`,
  `main.tex:481`).

## Source correspondence

* Section 3.2 (`sec:var_princ_2species`, Eqs. `def:fdrhokappa`–`eq: variational incompressible`).

## Formalization Notes

* None in Section 3.2 (`eq: bound two species`, `eq: logistic two species`,
  `eq: gompertz two species`, and `eq: variational incompressible` are consistent).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2609_09043

/-- Two-species segregated travelling wave variational speed bound (`eq: bound two species`,
`main.tex:434`): specializing `benguria_depassier_variational_bound` via (`def:fdrhokappa`) with
`f(u) = u G(p_γ(u))`, `D(u) = μ (γ + 1) u^γ`, `ϱ = ϱ_{c_γ, γ}`, and `κ = ϱ_{c_γ, γ}^{-1}` gives
`c_γ² / 2 ≥ (μ (γ + 1) / (ϱ_{c_γ, γ}² (2 - e^{1 - 1 / ϱ_{c_γ, γ}})))`
`∫_{ϱ_{c_γ, γ}}^1 u^{γ+1} G(p_γ(u)) e^{1 - u / ϱ_{c_γ, γ}} du`. -/
theorem segregated_wave_variational_bound
    {mu gamma ϱ c : ℝ} {G : ℝ → ℝ}
    (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1)
    (hvar : (c ^ 2 / 2) *
      (expTestFn (1 / ϱ) ϱ ϱ / (1 / ϱ) ^ 2 +
        ∫ u in ϱ..1, expTestFn (1 / ϱ) ϱ u ^ 2 / expTestFnWeight (1 / ϱ) ϱ u) ≥
      ∫ u in ϱ..1, (u * G (powerLawPressure gamma u)) *
        (mu * (gamma + 1) * u ^ gamma) * expTestFn (1 / ϱ) ϱ u) :
    c ^ 2 / 2 ≥
      (mu * (gamma + 1) / (ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)))) *
        ∫ u in ϱ..1, u ^ (gamma + 1) * G (powerLawPressure gamma u) *
          Real.exp (1 - u / ϱ) := by
  have hkappa : 0 < 1 / ϱ := one_div_pos.mpr hϱ0
  obtain ⟨hφ0, _, _, hnorm⟩ := exp_test_function_norm hkappa hϱ1.le
  rw [hφ0, hnorm] at hvar
  have hexp_arg : -(1 / ϱ) * (1 - ϱ) = 1 - 1 / ϱ := by field_simp [hϱ0.ne']; ring
  have hbrack : 1 / (1 / ϱ) ^ 2 + (1 / (1 / ϱ) ^ 2) * (1 - Real.exp (-(1 / ϱ) * (1 - ϱ))) =
      ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)) := by
    rw [hexp_arg]
    field_simp [hϱ0.ne']
    ring
  have hrhs_congr :
      (∫ u in ϱ..1, (u * G (powerLawPressure gamma u)) *
        (mu * (gamma + 1) * u ^ gamma) * expTestFn (1 / ϱ) ϱ u) =
      mu * (gamma + 1) *
        ∫ u in ϱ..1, u ^ (gamma + 1) * G (powerLawPressure gamma u) * Real.exp (1 - u / ϱ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hϱ1.le] at hu
    have hupos : 0 < u := lt_of_lt_of_le hϱ0 hu.1
    simp only [expTestFn_def]
    have harg : -(1 / ϱ) * (u - ϱ) = 1 - u / ϱ := by field_simp [hϱ0.ne']; ring
    have hpow : u * u ^ gamma = u ^ (gamma + 1) := by
      calc
        u * u ^ gamma = u ^ (1 : ℝ) * u ^ gamma := by rw [Real.rpow_one]
        _ = u ^ (1 + gamma) := (Real.rpow_add hupos 1 gamma).symm
        _ = u ^ (gamma + 1) := by congr 1; ring
    rw [harg]
    calc
      u * G (powerLawPressure gamma u) * (mu * (gamma + 1) * u ^ gamma) * Real.exp (1 - u / ϱ)
          = mu * (gamma + 1) * ((u * u ^ gamma) * G (powerLawPressure gamma u) *
              Real.exp (1 - u / ϱ)) := by ring
      _ = mu * (gamma + 1) * (u ^ (gamma + 1) * G (powerLawPressure gamma u) *
            Real.exp (1 - u / ϱ)) := by rw [hpow]
  rw [hbrack, hrhs_congr] at hvar
  have hden_pos : 0 < ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)) := by
    have h1lt : 1 < 1 / ϱ := (one_lt_div hϱ0).mpr hϱ1
    have hexp_lt : Real.exp (1 - 1 / ϱ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2e : 0 < 2 - Real.exp (1 - 1 / ϱ) := by linarith
    exact mul_pos (sq_pos_of_pos hϱ0) h2e
  rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- Two-species segregated travelling wave speed bound for `γ`-logistic kinetics
`G(p_γ(u)) = 1 - u^γ` (`eq: logistic two species`, `main.tex:446`). -/
theorem segregated_wave_gamma_logistic_bound
    {mu gamma ϱ c : ℝ}
    (hmu : 0 < mu) (hgamma : 1 ≤ gamma) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1)
    (hvar : c ^ 2 / 2 ≥
      (mu * (gamma + 1) / (ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)))) *
        ∫ u in ϱ..1, u ^ (gamma + 1) * (1 - u ^ gamma) * Real.exp (1 - u / ϱ)) :
    c ^ 2 ≥
      (mu * (gamma + 1) * ϱ ^ gamma / (Real.exp (-1) - (1 / 2) * Real.exp (-1 / ϱ))) *
        ((Real.upperIncompleteGamma (gamma + 2) 1 -
            Real.upperIncompleteGamma (gamma + 2) (1 / ϱ)) -
          ϱ ^ gamma *
            (Real.upperIncompleteGamma (2 * gamma + 2) 1 -
              Real.upperIncompleteGamma (2 * gamma + 2) (1 / ϱ))) := by
  have hg2 : 0 < gamma + 2 := by linarith
  have h2g2 : 0 < 2 * gamma + 2 := by linarith
  have hkappa : 0 < 1 / ϱ := one_div_pos.mpr hϱ0
  have h1_int : IntervalIntegrable
      (fun u => u ^ (gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u)) volume ϱ 1 := by
    have hmeas : IntegrableOn
        (fun u => u ^ (gamma + 2 - 1) * Real.exp (-((1 / ϱ) * u))) (Ioi 0) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hg2 hkappa (le_refl 0)
    have heq : (fun u => u ^ (gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u)) =
        (fun u => u ^ (gamma + 2 - 1) * Real.exp (-((1 / ϱ) * u))) := by ext u; ring_nf
    rw [heq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hϱ1.le).mpr
      (hmeas.mono_set fun x hx => lt_of_le_of_lt hϱ0.le hx.1)
  have h2_int : IntervalIntegrable
      (fun u => u ^ (2 * gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u)) volume ϱ 1 := by
    have hmeas : IntegrableOn
        (fun u => u ^ (2 * gamma + 2 - 1) * Real.exp (-((1 / ϱ) * u))) (Ioi 0) :=
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos h2g2 hkappa (le_refl 0)
    have heq : (fun u => u ^ (2 * gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u)) =
        (fun u => u ^ (2 * gamma + 2 - 1) * Real.exp (-((1 / ϱ) * u))) := by ext u; ring_nf
    rw [heq]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hϱ1.le).mpr
      (hmeas.mono_set fun x hx => lt_of_le_of_lt hϱ0.le hx.1)
  have hint_eq :
      (∫ u in ϱ..1, u ^ (gamma + 1) * (1 - u ^ gamma) * Real.exp (1 - u / ϱ)) =
        Real.exp 1 *
          ((∫ u in ϱ..1, u ^ (gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u)) -
            (∫ u in ϱ..1, u ^ (2 * gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u))) := by
    rw [← intervalIntegral.integral_sub h1_int h2_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hϱ1.le] at hu
    have hupos : 0 < u := lt_of_lt_of_le hϱ0 hu.1
    have hexp : Real.exp (1 - u / ϱ) = Real.exp 1 * Real.exp (-(1 / ϱ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp1 : u ^ (gamma + 1) = u ^ (gamma + 2 - 1) := by congr 1; ring
    have hp2 : u ^ (gamma + 1) * u ^ gamma = u ^ (2 * gamma + 2 - 1) := by
      rw [← Real.rpow_add hupos]; congr 1; ring
    rw [hexp]
    calc
      u ^ (gamma + 1) * (1 - u ^ gamma) * (Real.exp 1 * Real.exp (-(1 / ϱ) * u))
          = Real.exp 1 * (u ^ (gamma + 1) * Real.exp (-(1 / ϱ) * u) -
              (u ^ (gamma + 1) * u ^ gamma) * Real.exp (-(1 / ϱ) * u)) := by ring
      _ = Real.exp 1 * (u ^ (gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u) -
            u ^ (2 * gamma + 2 - 1) * Real.exp (-(1 / ϱ) * u)) := by rw [hp2, hp1]
  rw [integral_rpow_mul_exp_neg_eq_upperIncompleteGamma hg2 hkappa hϱ0.le hϱ1.le,
    integral_rpow_mul_exp_neg_eq_upperIncompleteGamma h2g2 hkappa hϱ0.le hϱ1.le] at hint_eq
  have h1ϱ : (1 / ϱ) * ϱ = 1 := one_div_mul_cancel hϱ0.ne'
  rw [h1ϱ] at hint_eq
  have hpow_inv : ∀ s : ℝ, 1 / (1 / ϱ) ^ s = ϱ ^ s := by
    intro s
    rw [one_div, one_div, Real.inv_rpow hϱ0.le, inv_inv]
  rw [hpow_inv (gamma + 2), hpow_inv (2 * gamma + 2)] at hint_eq
  rw [hint_eq] at hvar
  have hϱ_ne : ϱ ≠ 0 := hϱ0.ne'
  have he1_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hsplit1 : ϱ ^ (gamma + 2) = ϱ ^ 2 * ϱ ^ gamma := by
    rw [Real.rpow_add hϱ0, Real.rpow_two]; ring
  have hsplit2 : ϱ ^ (2 * gamma + 2) = ϱ ^ 2 * ϱ ^ gamma * ϱ ^ gamma := by
    have hexp : 2 * gamma + 2 = 2 + gamma + gamma := by ring
    rw [hexp, Real.rpow_add hϱ0, Real.rpow_add hϱ0, Real.rpow_two]
  have hexp_rel : Real.exp (-1) - (1 / 2) * Real.exp (-1 / ϱ) =
      (1 / (2 * Real.exp 1)) * (2 - Real.exp (1 - 1 / ϱ)) := by
    rw [Real.exp_neg, show -1 / ϱ = (-1) + (1 - 1 / ϱ) by ring, Real.exp_add, Real.exp_neg]
    field_simp [he1_ne]
  have h2e : 2 - Real.exp (1 - 1 / ϱ) ≠ 0 := by
    have h1lt : 1 < 1 / ϱ := (one_lt_div hϱ0).mpr hϱ1
    have hexp_lt : Real.exp (1 - 1 / ϱ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hrel :
      2 * ((mu * (gamma + 1) / (ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)))) *
        (Real.exp 1 *
          (ϱ ^ (gamma + 2) *
              (Real.upperIncompleteGamma (gamma + 2) 1 -
                Real.upperIncompleteGamma (gamma + 2) (1 / ϱ)) -
            ϱ ^ (2 * gamma + 2) *
              (Real.upperIncompleteGamma (2 * gamma + 2) 1 -
                Real.upperIncompleteGamma (2 * gamma + 2) (1 / ϱ))))) =
      (mu * (gamma + 1) * ϱ ^ gamma / (Real.exp (-1) - (1 / 2) * Real.exp (-1 / ϱ))) *
        ((Real.upperIncompleteGamma (gamma + 2) 1 -
            Real.upperIncompleteGamma (gamma + 2) (1 / ϱ)) -
          ϱ ^ gamma *
            (Real.upperIncompleteGamma (2 * gamma + 2) 1 -
              Real.upperIncompleteGamma (2 * gamma + 2) (1 / ϱ))) := by
    rw [hsplit1, hsplit2, hexp_rel]
    field_simp [hϱ_ne, he1_ne, h2e]
  linarith

/-- Two-species segregated travelling wave speed bound for Gompertz kinetics
`G(p_γ(u)) = -γ log u` (`eq: gompertz two species`, `main.tex:460-472`):
`c_γ² ≥ (μ γ (γ + 1) / (ϱ² (e^{-1} - (1/2) e^{-1/ϱ})))`
`(d/ds)|_{s = γ + 2} [ϱ^s (Γ(s, 1/ϱ) - Γ(s, 1))]`. -/
theorem segregated_wave_gompertz_bound
    {mu gamma ϱ c : ℝ}
    (hmu : 0 < mu) (hgamma : 1 ≤ gamma) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1)
    (hvar : c ^ 2 / 2 ≥
      (mu * (gamma + 1) / (ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)))) *
        ∫ u in ϱ..1, u ^ (gamma + 1) * (-gamma * Real.log u) * Real.exp (1 - u / ϱ)) :
    c ^ 2 ≥
      (mu * gamma * (gamma + 1) / (ϱ ^ 2 * (Real.exp (-1) - (1 / 2) * Real.exp (-1 / ϱ)))) *
        deriv (fun s => ϱ ^ s *
          (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1))
          (gamma + 2) := by
  have hg2 : 0 < gamma + 2 := by linarith
  have hkappa : 0 < 1 / ϱ := one_div_pos.mpr hϱ0
  have hderiv_s := hasDerivAt_upperIncompleteGamma_diff hg2 hkappa hϱ0 hϱ1
  have hfn_eq :
      (fun s => (1 / (1 / ϱ) ^ s) *
        (Real.upperIncompleteGamma s ((1 / ϱ) * ϱ) - Real.upperIncompleteGamma s (1 / ϱ))) =
      (fun s => -(ϱ ^ s *
        (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1))) := by
    ext s
    have h1ϱ : (1 / ϱ) * ϱ = 1 := one_div_mul_cancel hϱ0.ne'
    rw [h1ϱ, one_div, one_div, Real.inv_rpow hϱ0.le, inv_inv]
    ring
  rw [hfn_eq] at hderiv_s
  have hderiv_val :
      deriv (fun s => ϱ ^ s *
        (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1))
        (gamma + 2) =
      -(∫ u in ϱ..1, u ^ (gamma + 2 - 1) * Real.log u * Real.exp (-(1 / ϱ) * u)) := by
    have hneg := hderiv_s.neg
    have hneg_eq :
        (-fun s => -(ϱ ^ s *
          (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1))) =
        (fun s => ϱ ^ s *
          (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1)) := by
      ext s; simp
    rw [hneg_eq] at hneg
    exact hneg.deriv
  have hint_eq :
      (∫ u in ϱ..1, u ^ (gamma + 1) * (-gamma * Real.log u) * Real.exp (1 - u / ϱ)) =
        gamma * Real.exp 1 *
          deriv (fun s => ϱ ^ s *
            (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1))
            (gamma + 2) := by
    rw [hderiv_val,
      show gamma * Real.exp 1 *
          -(∫ u in ϱ..1, u ^ (gamma + 2 - 1) * Real.log u * Real.exp (-(1 / ϱ) * u)) =
        (-gamma * Real.exp 1) *
          ∫ u in ϱ..1, u ^ (gamma + 2 - 1) * Real.log u * Real.exp (-(1 / ϱ) * u) by ring,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hϱ1.le] at hu
    have hexp : Real.exp (1 - u / ϱ) = Real.exp 1 * Real.exp (-(1 / ϱ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hp1 : u ^ (gamma + 1) = u ^ (gamma + 2 - 1) := by congr 1; ring
    rw [hexp, hp1]
    ring
  rw [hint_eq] at hvar
  have hϱ_ne : ϱ ≠ 0 := hϱ0.ne'
  have he1_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hexp_rel : Real.exp (-1) - (1 / 2) * Real.exp (-1 / ϱ) =
      (1 / (2 * Real.exp 1)) * (2 - Real.exp (1 - 1 / ϱ)) := by
    rw [Real.exp_neg, show -1 / ϱ = (-1) + (1 - 1 / ϱ) by ring, Real.exp_add, Real.exp_neg]
    field_simp [he1_ne]
  have h2e : 2 - Real.exp (1 - 1 / ϱ) ≠ 0 := by
    have h1lt : 1 < 1 / ϱ := (one_lt_div hϱ0).mpr hϱ1
    have hexp_lt : Real.exp (1 - 1 / ϱ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hrel :
      2 * ((mu * (gamma + 1) / (ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)))) *
        (gamma * Real.exp 1 *
          deriv (fun s => ϱ ^ s *
            (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1))
            (gamma + 2))) =
      (mu * gamma * (gamma + 1) / (ϱ ^ 2 * (Real.exp (-1) - (1 / 2) * Real.exp (-1 / ϱ)))) *
        deriv (fun s => ϱ ^ s *
          (Real.upperIncompleteGamma s (1 / ϱ) - Real.upperIncompleteGamma s 1))
          (gamma + 2) := by
    rw [hexp_rel]
    field_simp [hϱ_ne, he1_ne, h2e]
  linarith

/-- Prefactor convergence `(2 μ (γ + 1)) / (γ ϱ_γ² (2 - exp(1 - 1 / ϱ_γ))) → 2 μ` as `γ → ∞`. -/
private theorem prefactor_tendsto_two_mul (mu : ℝ) {nu mV c : ℝ}
    (hc : 0 < c) (hnu : 0 < nu) (hmV : 0 < mV) :
    Tendsto (fun γ : ℝ =>
      (2 * mu * (γ + 1)) /
        (γ * rhoInterface c γ nu mV ^ 2 * (2 - Real.exp (1 - 1 / rhoInterface c γ nu mV))))
      atTop (𝓝 (2 * mu)) := by
  have hrho_lim := tendsto_rhoInterface_atTop hc hnu hmV
  have hgam : Tendsto (fun γ : ℝ => (γ + 1) / γ) atTop (𝓝 1) := by
    have heq : (fun γ : ℝ => (γ + 1) / γ) =ᶠ[atTop] (fun γ : ℝ => 1 + 1 / γ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      field_simp [hγ.ne']
    rw [tendsto_congr' heq]
    have hlim : Tendsto (fun γ : ℝ => (1 : ℝ) + 1 / γ) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rwa [add_zero] at hlim
  have hden : Tendsto (fun γ : ℝ =>
      rhoInterface c γ nu mV ^ 2 * (2 - Real.exp (1 - (rhoInterface c γ nu mV)⁻¹)))
      atTop (𝓝 ((1 : ℝ) ^ 2 * (2 - Real.exp (1 - (1 : ℝ)⁻¹)))) := by
    refine (hrho_lim.pow 2).mul (tendsto_const_nhds.sub ?_)
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (hrho_lim.inv₀ one_ne_zero))
  norm_num at hden
  have hquot : Tendsto (fun γ : ℝ =>
      (2 * mu * ((γ + 1) / γ)) /
        (rhoInterface c γ nu mV ^ 2 * (2 - Real.exp (1 - (rhoInterface c γ nu mV)⁻¹))))
      atTop (𝓝 ((2 * mu * 1) / 1)) :=
    (tendsto_const_nhds.mul hgam).div hden one_ne_zero
  simp only [mul_one, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  rw [one_div]
  field_simp [hγ.ne']

/-- Change of variables `p = u^γ` on `[ϱ, 1]` for continuous `Gext : ℝ → ℝ`. -/
private theorem integral_rpow_subst_eq {Gext : ℝ → ℝ} (hGext : Continuous Gext)
    {γ ϱ : ℝ} (hγ1 : 1 ≤ γ) (hϱ_pos : 0 < ϱ) (hϱ_lt1 : ϱ < 1) :
    (∫ u in ϱ..1, Gext (u ^ γ) * (γ * u ^ (γ - 1))) = ∫ p in (ϱ ^ γ)..1, Gext p := by
  have hγpos : 0 < γ := by linarith
  have hI_cont : Continuous (fun y : ℝ => ∫ p in (0 : ℝ)..y, Gext p) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (intervalIntegral.integral_hasDerivAt_right
      (hGext.intervalIntegrable (0 : ℝ) y)
      (hGext.stronglyMeasurableAtFilter volume (𝓝 y))
      hGext.continuousAt).differentiableAt.continuousAt
  have hcont : ContinuousOn (fun u : ℝ => ∫ p in (0 : ℝ)..(u ^ γ), Gext p) (Icc ϱ 1) :=
    hI_cont.comp_continuousOn
      (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hγpos.le)
  have hderiv : ∀ u ∈ Ioo ϱ 1,
      HasDerivAt (fun x : ℝ => ∫ p in (0 : ℝ)..(x ^ γ), Gext p)
        (Gext (u ^ γ) * (γ * u ^ (γ - 1))) u := by
    intro u hu
    have hupos : 0 < u := lt_trans hϱ_pos hu.1
    have hF : HasDerivAt (fun y : ℝ => ∫ p in (0 : ℝ)..y, Gext p) (Gext (u ^ γ)) (u ^ γ) :=
      intervalIntegral.integral_hasDerivAt_right
        (hGext.intervalIntegrable _ _)
        (hGext.stronglyMeasurableAtFilter volume (𝓝 (u ^ γ)))
        hGext.continuousAt
    exact hF.comp u (Real.hasDerivAt_rpow_const (Or.inl hupos.ne'))
  have hint_sub : IntervalIntegrable (fun u => Gext (u ^ γ) * (γ * u ^ (γ - 1))) volume ϱ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hϱ_lt1.le]
    exact (hGext.comp_continuousOn
      (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hγpos.le)).mul
      (continuousOn_const.mul (continuous_id.continuousOn.rpow_const
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ_pos hu.1).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hϱ_lt1.le hcont hderiv hint_sub
  rw [Real.one_rpow] at hftc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hGext.intervalIntegrable (0 : ℝ) (ϱ ^ γ) (μ := volume))
    (hGext.intervalIntegrable (ϱ ^ γ) (1 : ℝ) (μ := volume))
  linarith

/-- Convergence of the scaled variational integral as `γ → ∞` (`eq: variational incompressible`). -/
private theorem integral_gamma_approx_tendsto {nu mV c : ℝ} {G : ℝ → ℝ}
    (hnu : 0 < nu) (hmV : 0 < mV) (hc : 0 < c)
    (ha_lt : mV * c / nu < 1) (hG : ContinuousOn G (Icc 0 2)) :
    Tendsto (fun γ : ℝ =>
      γ * ∫ u in (rhoInterface c γ nu mV)..1,
        u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / rhoInterface c γ nu mV))
      atTop (𝓝 (∫ p in (mV * c / nu)..1, G p)) := by
  set a := mV * c / nu
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let Gext : ℝ → ℝ := fun p => G (max 0 (min 2 p))
  have hGext_cont : Continuous Gext := by
    refine hG.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun p => ?_
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hGext_eq : ∀ p ∈ Icc (0 : ℝ) 2, Gext p = G p := by
    intro p hp; dsimp [Gext]; rw [min_eq_right hp.2, max_eq_right hp.1]
  have hrho_lim := tendsto_rhoInterface_atTop hc hnu hmV
  have hpow_lim : Tendsto (fun γ : ℝ => rhoInterface c γ nu mV ^ γ) atTop (𝓝 a) := by
    have hexp : Tendsto (fun γ : ℝ => γ / (γ + 1)) atTop (𝓝 1) := by
      have heq : (fun γ : ℝ => γ / (γ + 1)) =ᶠ[atTop] (fun γ : ℝ => 1 - 1 / (γ + 1)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
        have h1g : γ + 1 ≠ 0 := by linarith
        field_simp [h1g]; ring
      rw [tendsto_congr' heq]
      have hlim : Tendsto (fun γ : ℝ => (1 : ℝ) - 1 / (γ + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
      rwa [sub_zero] at hlim
    have h1 := ((Real.continuousAt_const_rpow ha_pos.ne').tendsto.comp hexp)
    rw [Real.rpow_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with γ _
    dsimp [Function.comp_def]
    rw [rhoInterface_def, ← Real.rpow_mul ha_pos.le]
    congr 1; ring
  have hbase_int : Tendsto (fun γ : ℝ => ∫ p in (rhoInterface c γ nu mV ^ γ)..1, Gext p)
      atTop (𝓝 (∫ p in a..1, G p)) := by
    have hI_cont : Continuous (fun y : ℝ => ∫ p in y..1, Gext p) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      exact (intervalIntegral.integral_hasDerivAt_left
        (hGext_cont.intervalIntegrable _ _)
        (hGext_cont.stronglyMeasurableAtFilter volume (𝓝 y))
        hGext_cont.continuousAt).differentiableAt.continuousAt
    have hGa : ∫ p in a..1, Gext p = ∫ p in a..1, G p := by
      refine intervalIntegral.integral_congr fun p hp => ?_
      rw [uIcc_of_le ha_lt.le] at hp
      exact hGext_eq p ⟨le_trans ha_pos.le hp.1, le_trans hp.2 (by norm_num)⟩
    rw [← hGa]
    exact hI_cont.continuousAt.tendsto.comp hpow_lim
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hG.norm
  set B := max 1 M
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Metric.tendsto_atTop] at hbase_int ⊢
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hG
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 4) (by linarith)
  obtain ⟨N₁, hN₁⟩ := hbase_int (ε / 4) (by linarith)
  have hrem : Tendsto (fun γ : ℝ =>
      (1 - rhoInterface c γ nu mV ^ 2 * Real.exp (1 - 1 / rhoInterface c γ nu mV)) * B)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun γ : ℝ =>
        rhoInterface c γ nu mV ^ 2 * Real.exp (1 - 1 / rhoInterface c γ nu mV))
        atTop (𝓝 ((1 : ℝ) ^ 2 * Real.exp (1 - 1 / 1))) :=
      (hrho_lim.pow 2).mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (tendsto_const_nhds.div hrho_lim one_ne_zero)))
    norm_num at h1
    simp only [one_div]
    have h2 : Tendsto (fun γ : ℝ =>
        ((1 : ℝ) - rhoInterface c γ nu mV ^ 2 * Real.exp (1 - (rhoInterface c γ nu mV)⁻¹)) * B)
        atTop (𝓝 (((1 : ℝ) - 1) * B)) :=
      ((tendsto_const_nhds (f := atTop) (x := (1 : ℝ))).sub h1).mul_const B
    rwa [sub_self, zero_mul] at h2
  rw [Metric.tendsto_atTop] at hrem
  obtain ⟨N₂, hN₂⟩ := hrem (ε / 4) (by linarith)
  refine ⟨max (max 1 (2 / δ)) (max N₁ N₂), fun γ hγ => ?_⟩
  have hγ1 : 1 ≤ γ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hγ)
  have hγδ : 2 / δ ≤ γ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hγ)
  have hγN₁ : N₁ ≤ γ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hγ)
  have hγN₂ : N₂ ≤ γ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hγ)
  have hγpos : 0 < γ := by linarith
  set ϱ := rhoInterface c γ nu mV
  have hϱ_pos : 0 < ϱ := by dsimp [ϱ]; rw [rhoInterface_def]; exact Real.rpow_pos_of_pos ha_pos _
  have hϱ_lt1 : ϱ < 1 := by
    dsimp [ϱ]; rw [rhoInterface_def]; exact Real.rpow_lt_one ha_pos.le ha_lt (by positivity)
  have hsub_eq := integral_rpow_subst_eq hGext_cont hγ1 hϱ_pos hϱ_lt1
  have hpow_int : (∫ u in ϱ..1, γ * u ^ (γ - 1)) = 1 - ϱ ^ γ := by
    have hcont : ContinuousOn (fun u : ℝ => u ^ γ) (Icc ϱ 1) :=
      continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hγpos.le
    have hderiv : ∀ u ∈ Ioo ϱ 1, HasDerivAt (fun x : ℝ => x ^ γ) (γ * u ^ (γ - 1)) u := by
      intro u hu
      simpa [mul_comm] using Real.hasDerivAt_rpow_const (p := γ)
        (Or.inl (lt_trans hϱ_pos hu.1).ne')
    have hint_p : IntervalIntegrable (fun u => γ * u ^ (γ - 1)) volume ϱ 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hϱ_lt1.le]
      exact continuousOn_const.mul (continuous_id.continuousOn.rpow_const
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ_pos hu.1).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hϱ_lt1.le hcont hderiv hint_p
    rwa [Real.one_rpow] at hftc
  have hi1 : IntervalIntegrable
      (fun u => γ * (u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)))
      volume ϱ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hϱ_lt1.le]
    have hG_comp : ContinuousOn (fun u => Gext (((γ + 1) / γ) * u ^ γ)) (Icc ϱ 1) :=
      hGext_cont.comp_continuousOn (continuousOn_const.mul
        (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hγpos.le))
    have hG_eq_on : EqOn (fun u => G (powerLawPressure γ u))
        (fun u => Gext (((γ + 1) / γ) * u ^ γ)) (Icc ϱ 1) := by
      intro u hu
      dsimp only
      rw [powerLawPressure_def]
      have hupos : 0 < u := lt_of_lt_of_le hϱ_pos hu.1
      have h1 : (γ + 1) / γ ≤ 2 := by rw [div_le_iff₀ hγpos]; linarith
      have h2 : u ^ γ ≤ 1 := Real.rpow_le_one hupos.le hu.2 hγpos.le
      have hpmem : ((γ + 1) / γ) * u ^ γ ∈ Icc (0 : ℝ) 2 :=
        ⟨by positivity, by simpa using mul_le_mul h1 h2 (Real.rpow_nonneg hupos.le _) (by norm_num)⟩
      exact (hGext_eq _ hpmem).symm
    exact continuousOn_const.mul (((continuous_id.continuousOn.rpow_const
      fun _ _ => Or.inr (by positivity)).mul (hG_comp.congr hG_eq_on)).mul (by fun_prop))
  have hi2 : IntervalIntegrable (fun u => Gext (u ^ γ) * (γ * u ^ (γ - 1))) volume ϱ 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hϱ_lt1.le]
    exact (hGext_cont.comp_continuousOn
      (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hγpos.le)).mul
      (continuousOn_const.mul (continuous_id.continuousOn.rpow_const
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ_pos hu.1).ne'))
  have hrem_γ := hN₂ γ hγN₂
  have h1_rem_nonneg : 0 ≤ 1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ) := by
    have h1 : ϱ ^ 2 ≤ 1 := by simpa [sq] using mul_le_mul hϱ_lt1.le hϱ_lt1.le hϱ_pos.le zero_le_one
    have h2 : Real.exp (1 - 1 / ϱ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : 1 < 1 / ϱ := (one_lt_div hϱ_pos).mpr hϱ_lt1; linarith)
    have h3 : ϱ ^ 2 * Real.exp (1 - 1 / ϱ) ≤ 1 * 1 :=
      mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg h1_rem_nonneg hB_pos.le)] at hrem_γ
  have hdiff_le :
      ‖γ * (∫ u in ϱ..1,
          u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)) -
        ∫ p in (ϱ ^ γ)..1, Gext p‖ ≤ ε / 2 := by
    rw [← intervalIntegral.integral_const_mul, ← hsub_eq, ← intervalIntegral.integral_sub hi1 hi2]
    have hbound_pt : ∀ u ∈ Icc ϱ 1,
        ‖γ * (u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)) -
          Gext (u ^ γ) * (γ * u ^ (γ - 1))‖ ≤
        ((1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ)) * B + ε / 4) * (γ * u ^ (γ - 1)) := by
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le hϱ_pos hu.1
      have hug_mem : u ^ γ ∈ Icc (0 : ℝ) 2 :=
        ⟨Real.rpow_nonneg hupos.le _,
          le_trans (Real.rpow_le_one hupos.le hu.2 hγpos.le) (by norm_num)⟩
      rw [hGext_eq (u ^ γ) hug_mem]
      have hpow_rel : u ^ (γ + 1) = u ^ 2 * u ^ (γ - 1) := by
        have hexp : γ + 1 = 2 + (γ - 1) := by ring
        rw [hexp, Real.rpow_add hupos, Real.rpow_two]
      have hfactor_pt :
          γ * (u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)) -
            G (u ^ γ) * (γ * u ^ (γ - 1)) =
          (u ^ 2 * Real.exp (1 - u / ϱ) * G (powerLawPressure γ u) - G (u ^ γ)) *
            (γ * u ^ (γ - 1)) := by
        rw [hpow_rel]; ring
      rw [hfactor_pt, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg hγpos.le (Real.rpow_nonneg hupos.le _))]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hγpos.le (Real.rpow_nonneg hupos.le _))
      have hw_lo : ϱ ^ 2 * Real.exp (1 - 1 / ϱ) ≤ u ^ 2 * Real.exp (1 - u / ϱ) := by
        have h1 : ϱ ^ 2 ≤ u ^ 2 := by simpa [sq] using mul_le_mul hu.1 hu.1 hϱ_pos.le hupos.le
        have h2 : 1 - 1 / ϱ ≤ 1 - u / ϱ := by
          have : u / ϱ ≤ 1 / ϱ := div_le_div_of_nonneg_right hu.2 hϱ_pos.le
          linarith
        exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (sq_nonneg u)
      have hw_hi : u ^ 2 * Real.exp (1 - u / ϱ) ≤ 1 := by
        have h1 : u ^ 2 ≤ 1 := by simpa [sq] using mul_le_mul hu.2 hu.2 hupos.le zero_le_one
        have h2 : Real.exp (1 - u / ϱ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have : 1 ≤ u / ϱ := (one_le_div hϱ_pos).mpr hu.1; linarith)
        have h3 : u ^ 2 * Real.exp (1 - u / ϱ) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        linarith
      have hpmem : powerLawPressure γ u ∈ Icc (0 : ℝ) 2 := by
        rw [powerLawPressure_def]
        refine ⟨by positivity, ?_⟩
        have h1 : (γ + 1) / γ ≤ 2 := by rw [div_le_iff₀ hγpos]; linarith
        have h2 : u ^ γ ≤ 1 := Real.rpow_le_one hupos.le hu.2 hγpos.le
        have h3 : ((γ + 1) / γ) * u ^ γ ≤ 2 * 1 :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hupos.le _) (by norm_num)
        linarith
      have hGp_le : |G (powerLawPressure γ u)| ≤ B :=
        le_trans (hM (mem_image_of_mem _ hpmem)) (le_max_right _ _)
      have hGdiff : |G (powerLawPressure γ u) - G (u ^ γ)| < ε / 4 := by
        refine hδ _ hpmem _ hug_mem ?_
        rw [Real.dist_eq, powerLawPressure_def]
        have h1 : ((γ + 1) / γ) * u ^ γ - u ^ γ = (1 / γ) * u ^ γ := by
          field_simp [hγpos.ne']; ring
        rw [h1, abs_of_nonneg (by positivity)]
        have hug1 : u ^ γ ≤ 1 := Real.rpow_le_one hupos.le hu.2 hγpos.le
        have h1g : 1 / γ < δ := by
          rw [div_lt_iff₀ hγpos]
          have h2 := (div_le_iff₀ hδ_pos).mp hγδ
          linarith
        have hmul1 : (1 / γ) * u ^ γ ≤ (1 / γ) * 1 :=
          mul_le_mul_of_nonneg_left hug1 (one_div_pos.mpr hγpos).le
        linarith
      have habs_w : |u ^ 2 * Real.exp (1 - u / ϱ) - 1| ≤ 1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ) := by
        rw [abs_of_nonpos (by linarith)]; linarith
      have htri :
          |u ^ 2 * Real.exp (1 - u / ϱ) * G (powerLawPressure γ u) - G (u ^ γ)| ≤
            |u ^ 2 * Real.exp (1 - u / ϱ) - 1| * |G (powerLawPressure γ u)| +
              |G (powerLawPressure γ u) - G (u ^ γ)| := by
        calc
          |u ^ 2 * Real.exp (1 - u / ϱ) * G (powerLawPressure γ u) - G (u ^ γ)|
              = |(u ^ 2 * Real.exp (1 - u / ϱ) - 1) * G (powerLawPressure γ u) +
                  (G (powerLawPressure γ u) - G (u ^ γ))| := by ring_nf
          _ ≤ |(u ^ 2 * Real.exp (1 - u / ϱ) - 1) * G (powerLawPressure γ u)| +
                |G (powerLawPressure γ u) - G (u ^ γ)| := abs_add_le _ _
          _ = |u ^ 2 * Real.exp (1 - u / ϱ) - 1| * |G (powerLawPressure γ u)| +
                |G (powerLawPressure γ u) - G (u ^ γ)| := by rw [abs_mul]
      have hprod_w : |u ^ 2 * Real.exp (1 - u / ϱ) - 1| * |G (powerLawPressure γ u)| ≤
          (1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ)) * B :=
        mul_le_mul habs_w hGp_le (abs_nonneg _) h1_rem_nonneg
      linarith
    have hint_rhs : IntervalIntegrable
        (fun u => ((1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ)) * B + ε / 4) * (γ * u ^ (γ - 1)))
        volume ϱ 1 := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      rw [uIcc_of_le hϱ_lt1.le]
      exact continuousOn_const.mul (continuous_id.continuousOn.rpow_const
        fun u (hu : u ∈ Icc ϱ 1) => Or.inl (lt_of_lt_of_le hϱ_pos hu.1).ne')
    have hmono := intervalIntegral.integral_mono_on hϱ_lt1.le (hi1.sub hi2).norm hint_rhs hbound_pt
    rw [intervalIntegral.integral_const_mul, hpow_int] at hmono
    have hfac_nonneg : 0 ≤ (1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ)) * B + ε / 4 :=
      add_nonneg (mul_nonneg h1_rem_nonneg hB_pos.le) (by linarith)
    have h1_sub_le : 1 - ϱ ^ γ ≤ 1 := by
      have : 0 ≤ ϱ ^ γ := Real.rpow_nonneg hϱ_pos.le _; linarith
    have hprod_le :
        ((1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ)) * B + ε / 4) * (1 - ϱ ^ γ) ≤ ε / 2 := by
      have h1 : ((1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ)) * B + ε / 4) * (1 - ϱ ^ γ) ≤
          ((1 - ϱ ^ 2 * Real.exp (1 - 1 / ϱ)) * B + ε / 4) * 1 :=
        mul_le_mul_of_nonneg_left h1_sub_le hfac_nonneg
      linarith
    exact (intervalIntegral.norm_integral_le_integral_norm hϱ_lt1.le).trans (hmono.trans hprod_le)
  have hbase_γ := hN₁ γ hγN₁
  rw [Real.dist_eq] at hbase_γ ⊢
  rw [Real.norm_eq_abs] at hdiff_le
  have htri_all :
      |γ * (∫ u in ϱ..1,
          u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)) -
        ∫ p in a..1, G p| ≤
      |γ * (∫ u in ϱ..1,
          u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)) -
        ∫ p in (ϱ ^ γ)..1, Gext p| +
      |(∫ p in (ϱ ^ γ)..1, Gext p) - ∫ p in a..1, G p| := by
    calc
      |γ * (∫ u in ϱ..1,
            u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)) -
          ∫ p in a..1, G p|
          = |(γ * (∫ u in ϱ..1,
              u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ)) -
            ∫ p in (ϱ ^ γ)..1, Gext p) +
            ((∫ p in (ϱ ^ γ)..1, Gext p) - ∫ p in a..1, G p)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith

/-- Incompressible limit `γ → ∞` of the two-species variational speed bound
(`eq: variational incompressible`, `main.tex:481`): for fixed `c, μ, ν, m_v > 0` with
`m_v c / ν < 1` and `G` continuous on `[0, 2]`, the variational lower bound from
`segregated_wave_variational_bound` converges to `2 μ ∫_{m_v c / ν}^1 G(p) dp`. -/
theorem segregated_wave_variational_bound_incompressible_limit
    {mu nu mV c : ℝ} {G : ℝ → ℝ}
    (hmu : 0 < mu) (hnu : 0 < nu) (hmV : 0 < mV) (hc : 0 < c)
    (ha_lt : mV * c / nu < 1) (hG : ContinuousOn G (Icc 0 2)) :
    Tendsto
      (fun γ : ℝ =>
        let ϱ := rhoInterface c γ nu mV
        (2 * mu * (γ + 1) / (ϱ ^ 2 * (2 - Real.exp (1 - 1 / ϱ)))) *
          ∫ u in ϱ..1, u ^ (γ + 1) * G (powerLawPressure γ u) * Real.exp (1 - u / ϱ))
      atTop (𝓝 (2 * mu * ∫ p in (mV * c / nu)..1, G p)) := by
  have hprod := (prefactor_tendsto_two_mul mu hc hnu hmV).mul
    (integral_gamma_approx_tendsto hnu hmV hc ha_lt hG)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  dsimp only
  field_simp [hγ.ne']

end Papers.arxiv_2609_09043
