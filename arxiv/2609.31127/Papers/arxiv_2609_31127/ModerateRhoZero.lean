module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.ModerateRhoZeroLower

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Moderate Deviations for the Hill Estimator when `ρ = 0`

Formalizes the upper-tail moderate-deviation theorem (`\label{thm:hill-rho0}`, upper tail) and the
combined two-sided moderate-deviation theorem (`\label{thm:hill-rho0}`) for the Hill estimator
under the second-order condition with $\rho = 0$ from Martijn Gösgens, Bart P. G. van Parys, and
Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index Estimation*
(`arXiv:2609.31127`), re-exporting `Papers.«arxiv-2609.31127».ModerateRhoZeroLower` (and
`ModerateRhoZeroAux`), under standard Lean axioms.

## Main declarations

* `thm_hill_rho0_upperTail`: upper-tail moderate-deviation asymptotics
  $-\log \mathbb{P}(\alpha H_{k,n} > 1 + \theta_n) \sim \frac{1}{2} k \theta_n^2$ when $\rho = 0$
  (`\label{thm:hill-rho0}`).
* `thm_hill_rho0`: combined upper- and lower-tail moderate-deviation theorem for the Hill
  estimator when $\rho = 0$ (`\label{thm:hill-rho0}`).

## Source correspondence

Corresponds to `body.tex`: L924–1164
(`\label{eq:haan-soc-rewritten}`, `\label{eq:haan-soc-rewritten-upper}`, `\label{thm:hill-rho0}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Asymptotics

namespace Papers.arxiv_2609_31127

/-! ### 1. Upper-Tail Upper Bound Helpers -/

private lemma lintegral_exp_mul_Ioi_expMeasure {a y₀ : ℝ} (ha : a < 1) (hy₀ : 0 ≤ y₀) :
    ∫⁻ y in Set.Ioi y₀, ENNReal.ofReal (Real.exp (a * y)) ∂(expMeasure 1) =
      ENNReal.ofReal ((1 - a)⁻¹ * Real.exp (-(1 - a) * y₀)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have hint : Integrable (fun y : ℝ ↦ Real.exp (a * y)) (expMeasure 1) :=
    (integrable_exp_mul_expMeasure_iff one_pos).mpr ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  have hmem := map_sub_cond_expMeasure one_pos hy₀
  have hIoi_pos : (expMeasure 1) (Set.Ioi y₀) ≠ 0 := by
    rw [measure_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr fun h ↦ (h hy₀).elim, one_mul]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcond_int : ∫ y, Real.exp (a * (y + y₀)) ∂(expMeasure 1) =
      ((expMeasure 1).real (Set.Ioi y₀))⁻¹ *
        ∫ y in Set.Ioi y₀, Real.exp (a * y) ∂(expMeasure 1) := by
    conv_lhs => rw [← hmem]
    rw [integral_map (by fun_prop : Measurable fun x : ℝ ↦ x - y₀).aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (a * (y + y₀))).aestronglyMeasurable]
    simp only [sub_add_cancel]
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul]
  have hlhs : ∫ y, Real.exp (a * (y + y₀)) ∂(expMeasure 1) =
      Real.exp (a * y₀) * (1 - a)⁻¹ := by
    have hfun : (fun y : ℝ ↦ Real.exp (a * (y + y₀))) =
        fun y ↦ Real.exp (a * y₀) * Real.exp (a * y) := by
      funext y; rw [mul_add, Real.exp_add, mul_comm]
    rw [hfun, integral_const_mul]
    have hm := mgf_id_expMeasure one_pos ha
    rw [mgf] at hm; simp only [id_eq, one_div] at hm
    rw [hm]
  have hmeas_real : (expMeasure 1).real (Set.Ioi y₀) = Real.exp (-y₀) := by
    rw [measureReal_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr fun h ↦ (h hy₀).elim, one_mul]
  rw [hlhs, hmeas_real] at hcond_int
  have hexp_ne : Real.exp (-y₀) ≠ 0 := (Real.exp_pos _).ne'
  have hsol : ∫ y in Set.Ioi y₀, Real.exp (a * y) ∂(expMeasure 1) =
      Real.exp (-y₀) * (Real.exp (a * y₀) * (1 - a)⁻¹) := by
    have h := congrArg (Real.exp (-y₀) * ·) hcond_int
    rw [← mul_assoc (Real.exp (-y₀)) (Real.exp (-y₀))⁻¹, mul_inv_cancel₀ hexp_ne, one_mul] at h
    exact h.symm
  rw [hsol, ← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring

private lemma upperTail_mgf_bound {U A₀ : ℝ → ℝ} {α κ θ s u y₀ : ℝ}
    (hα : 0 < α) (hκ0 : 0 < κ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / 20) (hs_eq : s = θ / (1 + θ))
    (hy₀_pos : 0 < y₀) (hU_pos : ∀ t > (1 : ℝ), 0 < U t)
    (hu_gt1 : 1 < Real.exp u) (hA₀_ne : A₀ (Real.exp u) ≠ 0)
    (hA₀_le : |A₀ (Real.exp u)| ≤ astar A₀ (Real.exp u))
    (hast_le : astar A₀ (Real.exp u) ≤ θ ^ (1 + κ))
    (hy_b : κ * Real.exp (κ * y₀ / 5) + y₀ ≤ θ ^ (-(κ / 2)))
    (hy_e : Real.exp (-y₀) = (2 * κ) ^ (5 / κ) * θ ^ (5 / 2 : ℝ))
    (hpot_ne : (potterSet U α (Real.exp u)).Nonempty)
    (hpot_le1 : potterRate U α (Real.exp u) ≤ 1)
    (hhaan_u : ∀ y ≥ (0 : ℝ),
      |((U (Real.exp u * Real.exp y) / U (Real.exp u) - (Real.exp y) ^ (1 / α)) /
          A₀ (Real.exp u)) - (Real.exp y) ^ (1 / α) * secondOrderKernel 0 (Real.exp y)| ≤
        κ * (Real.exp y) ^ (1 / α + 0) * max ((Real.exp y) ^ (κ / 5)) ((Real.exp y) ^ (-(κ / 5)))) :
    let Cκ : ℝ := (2 * κ) ^ (5 / κ)
    ∫⁻ y, ENNReal.ofReal (Real.exp (s * α *
      Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
        ∂(expMeasure 1) ≤
      ENNReal.ofReal ((1 + θ) * (Real.exp (α * θ ^ (2 + κ / 2)) +
        2 * (2 : ℝ) ^ α * max 1 Cκ * θ ^ (9 / 4 : ℝ))) := by
  intro Cκ
  have hCκ_pos : 0 < Cκ := Real.rpow_pos_of_pos (by positivity) _
  have h1θ_pos : 0 < 1 + θ := by linarith
  have hs_le_θ : s ≤ θ := by rw [hs_eq, div_le_iff₀ h1θ_pos]; nlinarith
  have hs_lt1 : s < 1 := by linarith
  have h2s_lt1 : 2 * s < 1 := by linarith
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (s * α *
    Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
  have hsplit : ∫⁻ y, g y ∂(expMeasure 1) =
      (∫⁻ y in Set.Iic y₀, g y ∂(expMeasure 1)) + ∫⁻ y in Set.Ioi y₀, g y ∂(expMeasure 1) := by
    rw [← lintegral_add_compl _ measurableSet_Iic, Set.compl_Iic]
  have hpart1 : ∫⁻ y in Set.Iic y₀, g y ∂(expMeasure 1) ≤
      ENNReal.ofReal ((1 + θ) * Real.exp (α * θ ^ (2 + κ / 2))) := by
    have hpt : ∀ᵐ y ∂(expMeasure 1), y ∈ Set.Iic y₀ →
        g y ≤ ENNReal.ofReal (Real.exp (α * θ ^ (2 + κ / 2))) *
          ENNReal.ofReal (Real.exp (s * y)) := by
      filter_upwards [ae_pos_expMeasure 1] with y hy0 hy_le
      have heuy1 : 1 < Real.exp (u + y) := hu_gt1.trans (Real.exp_lt_exp.mpr (by linarith))
      have hUrat_pos : 0 < U (Real.exp u * Real.exp y) / U (Real.exp u) :=
        div_pos (hU_pos _ (Real.exp_add _ _ ▸ heuy1)) (hU_pos _ hu_gt1)
      have hup := lem_haan_soc_rewritten_upper hα hA₀_ne hκ0.le hy0.le (by positivity)
        hUrat_pos hA₀_le (hhaan_u y hy0.le)
      have hterm_le : y * astar A₀ (Real.exp u) +
          κ * astar A₀ (Real.exp u) * Real.exp (κ / 5 * y) ≤ θ ^ (1 + κ / 2) := by
        have hmono1 : κ * Real.exp (κ / 5 * y) + y ≤ κ * Real.exp (κ * y₀ / 5) + y₀ := by
          have hex : Real.exp (κ / 5 * y) ≤ Real.exp (κ * y₀ / 5) :=
            Real.exp_le_exp.mpr (by nlinarith [show y ≤ y₀ from hy_le])
          nlinarith [show y ≤ y₀ from hy_le]
        have hast_nn : 0 ≤ astar A₀ (Real.exp u) := (abs_nonneg _).trans hA₀_le
        calc y * astar A₀ (Real.exp u) + κ * astar A₀ (Real.exp u) * Real.exp (κ / 5 * y)
            = (κ * Real.exp (κ / 5 * y) + y) * astar A₀ (Real.exp u) := by ring
          _ ≤ (κ * Real.exp (κ * y₀ / 5) + y₀) * θ ^ (1 + κ) :=
              mul_le_mul hmono1 hast_le hast_nn (by positivity)
          _ ≤ θ ^ (-(κ / 2)) * θ ^ (1 + κ) :=
              mul_le_mul_of_nonneg_right hy_b (Real.rpow_nonneg hθ.le _)
          _ = θ ^ (1 + κ / 2) := by rw [← Real.rpow_add hθ]; congr 1; ring
      have hαlog_le : α * Real.log (U (Real.exp (u + y)) / U (Real.exp u)) ≤
          y + α * θ ^ (1 + κ / 2) := by
        rw [Real.exp_add]; nlinarith [hup.1, hup.2]
      have htr_eq : tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u) =
          U (Real.exp (u + y)) / U (Real.exp u) := by
        rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h heuy1).elim,
          tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hu_gt1).elim]
      dsimp only [g]; rw [htr_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hsθ : s * α * θ ^ (1 + κ / 2) ≤ α * θ ^ (2 + κ / 2) := by
        have h1 : s * α * θ ^ (1 + κ / 2) ≤ θ * α * θ ^ (1 + κ / 2) := by gcongr
        have hpow : θ ^ (2 + κ / 2) = θ * θ ^ (1 + κ / 2) := by
          rw [show (2 + κ / 2 : ℝ) = 1 + (1 + κ / 2) by ring, Real.rpow_add hθ, Real.rpow_one]
        rw [hpow]; linarith
      nlinarith
    have hmgf : ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂(expMeasure 1) =
        ENNReal.ofReal (1 + θ) := by
      have hint : Integrable (fun y : ℝ ↦ Real.exp (s * y)) (expMeasure 1) :=
        (integrable_exp_mul_expMeasure_iff one_pos).mpr hs_lt1
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have hm := mgf_id_expMeasure one_pos hs_lt1
      rw [mgf] at hm; simp only [id_eq] at hm
      rw [hm]; congr 1; rw [hs_eq]; field_simp [h1θ_pos.ne']; ring
    calc ∫⁻ y in Set.Iic y₀, g y ∂(expMeasure 1)
        ≤ ∫⁻ y in Set.Iic y₀, ENNReal.ofReal (Real.exp (α * θ ^ (2 + κ / 2))) *
            ENNReal.ofReal (Real.exp (s * y)) ∂(expMeasure 1) :=
          setLIntegral_mono_ae' measurableSet_Iic hpt
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (α * θ ^ (2 + κ / 2))) *
            ENNReal.ofReal (Real.exp (s * y)) ∂(expMeasure 1) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (α * θ ^ (2 + κ / 2))) *
            ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂(expMeasure 1) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      _ = ENNReal.ofReal ((1 + θ) * Real.exp (α * θ ^ (2 + κ / 2))) := by
          rw [hmgf, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hpart2 : ∫⁻ y in Set.Ioi y₀, g y ∂(expMeasure 1) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ α * max 1 Cκ * θ ^ (9 / 4 : ℝ)) := by
    have hpt2 : ∀ᵐ y ∂(expMeasure 1), y ∈ Set.Ioi y₀ →
        g y ≤ ENNReal.ofReal ((2 : ℝ) ^ (α * s)) * ENNReal.ofReal (Real.exp (2 * s * y)) := by
      filter_upwards [ae_pos_expMeasure 1] with y hy0 _
      have heuy1 : 1 < Real.exp (u + y) := hu_gt1.trans (Real.exp_lt_exp.mpr (by linarith))
      have hpb := (potterRate_bounds hpot_ne (Real.exp_pos u) le_rfl
        (Real.exp_le_exp.mpr (by linarith : u ≤ u + y))).2
      have hrat_eq : Real.exp (u + y) / Real.exp u = Real.exp y := by
        rw [Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_pos u).ne']
      rw [hrat_eq] at hpb
      have hU_le : U (Real.exp (u + y)) / U (Real.exp u) ≤ 2 * Real.exp (2 * y / α) := by
        have h1 : 1 + potterRate U α (Real.exp u) ≤ 2 := by linarith
        have h2 : (Real.exp y) ^ ((1 + potterRate U α (Real.exp u)) / α) ≤
            (Real.exp y) ^ (2 / α) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hy0.le)
            (div_le_div_of_nonneg_right h1 hα.le)
        have h3 : (Real.exp y) ^ (2 / α) = Real.exp (2 * y / α) := by
          rw [← Real.exp_mul]; congr 1; ring
        calc U (Real.exp (u + y)) / U (Real.exp u)
            ≤ (1 + potterRate U α (Real.exp u)) *
                (Real.exp y) ^ ((1 + potterRate U α (Real.exp u)) / α) := hpb
          _ ≤ 2 * (Real.exp y) ^ (2 / α) :=
              mul_le_mul h1 h2 (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num)
          _ = 2 * Real.exp (2 * y / α) := by rw [h3]
      have htr_eq : tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u) =
          U (Real.exp (u + y)) / U (Real.exp u) := by
        rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h heuy1).elim,
          tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hu_gt1).elim]
      have hU_pos' : 0 < U (Real.exp (u + y)) / U (Real.exp u) :=
        div_pos (hU_pos _ heuy1) (hU_pos _ hu_gt1)
      have hlog_le : Real.log (U (Real.exp (u + y)) / U (Real.exp u)) ≤
          Real.log 2 + 2 * y / α := by
        have h := Real.log_le_log hU_pos' hU_le
        rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h
      dsimp only [g]
      rw [htr_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        Real.rpow_def_of_pos two_pos, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_pos hs_pos hα).le
      have hid : s * α * (Real.log 2 + 2 * y / α) = Real.log 2 * (α * s) + 2 * s * y := by
        field_simp [hα.ne']
      linarith
    calc ∫⁻ y in Set.Ioi y₀, g y ∂(expMeasure 1)
        ≤ ∫⁻ y in Set.Ioi y₀, ENNReal.ofReal ((2 : ℝ) ^ (α * s)) *
            ENNReal.ofReal (Real.exp (2 * s * y)) ∂(expMeasure 1) :=
          setLIntegral_mono_ae' measurableSet_Ioi hpt2
      _ = ENNReal.ofReal ((2 : ℝ) ^ (α * s)) *
            ∫⁻ y in Set.Ioi y₀, ENNReal.ofReal (Real.exp (2 * s * y)) ∂(expMeasure 1) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (α * s) *
            ((1 - 2 * s)⁻¹ * Real.exp (-(1 - 2 * s) * y₀))) := by
          rw [lintegral_exp_mul_Ioi_expMeasure h2s_lt1 hy₀_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ α * max 1 Cκ * θ ^ (9 / 4 : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2α : (2 : ℝ) ^ (α * s) ≤ (2 : ℝ) ^ α :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          have h1m2s : (1 - 2 * s)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) two_pos]; linarith
          have hexp_eq : Real.exp (-(1 - 2 * s) * y₀) =
              Cκ ^ (1 - 2 * s) * θ ^ ((5 / 2 : ℝ) * (1 - 2 * s)) := by
            rw [show -(1 - 2 * s) * y₀ = (-y₀) * (1 - 2 * s) by ring,
              Real.exp_mul, hy_e, Real.mul_rpow hCκ_pos.le (Real.rpow_nonneg hθ.le _),
              ← Real.rpow_mul hθ.le]
          have hCκ_le : Cκ ^ (1 - 2 * s) ≤ max 1 Cκ := by
            rcases le_total Cκ 1 with hle1 | hge1
            · exact (Real.rpow_le_one hCκ_pos.le hle1 (by linarith)).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : 1 - 2 * s ≤ 1)).trans
                (by rw [Real.rpow_one]; exact le_max_right _ _)
          have hθ_le : θ ^ ((5 / 2 : ℝ) * (1 - 2 * s)) ≤ θ ^ (9 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hθ hθ1 (by linarith)
          rw [hexp_eq]
          calc (2 : ℝ) ^ (α * s) * ((1 - 2 * s)⁻¹ * (Cκ ^ (1 - 2 * s) *
                θ ^ ((5 / 2 : ℝ) * (1 - 2 * s))))
              ≤ (2 : ℝ) ^ α * (2 * (max 1 Cκ * θ ^ (9 / 4 : ℝ))) := by gcongr
            _ = 2 * (2 : ℝ) ^ α * max 1 Cκ * θ ^ (9 / 4 : ℝ) := by ring
  rw [hsplit]
  refine (add_le_add hpart1 hpart2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm2_nn : 0 ≤ 2 * (2 : ℝ) ^ α * max 1 Cκ * θ ^ (9 / 4 : ℝ) := by positivity
  nlinarith

private lemma upperTail_upper_bound {U A : ℝ → ℝ} {α κ : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) (hk : IsIntermediateSeq k)
    (hκ0 : 0 < κ)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    Filter.limsup (fun n : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x}) /
      ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal))) atTop ≤ -1 := by
  obtain ⟨hα, _, hU_pos, hU_mono, _, hA_zero, _⟩ := satisfiesSecondOrderCond_def U α A 0 ▸ hsoc
  obtain ⟨A₀, hA₀_meas, hA₀_eq, hA₀_srv, hA₀_zero, _, hA₀_rv, h_haan⟩ :=
    exists_secondOrderAux_haan hsoc
  obtain ⟨t₀, _, hbound⟩ := h_haan κ hκ0 (κ / 5) (by positivity)
  obtain ⟨T_nz, hT_nz⟩ := eventually_atTop.mp hA₀_srv.eventually_ne_zero
  obtain ⟨T_le, hT_le⟩ := eventually_atTop.mp (abs_le_astar_eventually hA₀_zero)
  obtain ⟨T_ant, hT_ant⟩ := astar_antitone_eventually hA₀_zero
  have hpot := potterSet_nonempty_and_tendsto_potterRate hα hU_mono (isRegularlyVarying_of_soc hsoc)
  obtain ⟨T_pot, hT_pot⟩ := eventually_atTop.mp
    (hpot.1.and (hpot.2.eventually (Iio_mem_nhds one_pos)))
  let T₀ : ℝ := max (max (max t₀ T_nz) T_pot) (max (max T_le T_ant) 2)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le two_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _))
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * (θ n) ^ 2 / 2
  have hlam : Tendsto lam atTop atTop := hθ_sqrt.atTop_div_const two_pos
  let e : ℕ → ℝ := fun n ↦ max (Real.log T₀) (Real.log ((n : ℝ) / (k n : ℝ)) - κ)
  let G : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {δ | e n ≤ renyiOrderDec n δ (k n)}
  let Aset : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {δ | 1 + θ n < α * renyiHillStat (tailRestrict U) n (k n) δ}
  have hA_meas : ∀ n, MeasurableSet (Aset n) := fun n ↦
    measurableSet_lt measurable_const (measurable_const.mul
      (measurable_renyiHillStat (measurable_tailRestrict hU_mono) n (k n)))
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hGc := liminf_renyiOrderDec_lt_gt_one (T₀ := T₀) hk hκ0 hθ_zero hθ_sqrt
  have hG_one := (tendsto_measure_one_of_compl_ld
    (P := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1)
    (G := G) (fun n ↦ measurableSet_le measurable_const (measurable_renyiOrderDec n (k n)))
    hlam hGc).1
  have hast_o := astar_comp_div_rpow_tendsto_zero hk hκ0 (Real.exp_pos (-κ))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ0)) hA₀_meas hA₀_eq hA₀_rv hA₀_zero hA_zero
    hθ_pos hθ_A
  obtain ⟨hy_top, hy_exp, hy_bound⟩ := rho0Cutoff_props hκ0 hθ_pos hθ_zero
  let Cκ : ℝ := (2 * κ) ^ (5 / κ)
  let K : ℝ := 2 * (2 : ℝ) ^ α * max 1 Cκ
  have h_pow_κ : Tendsto (fun n ↦ (θ n) ^ (κ / 2)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (κ / 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (half_pos hκ0).le)
    simpa [Real.zero_rpow (half_pos hκ0).ne', Function.comp_def] using hc.tendsto.comp hθ_zero
  have h_pow_q : Tendsto (fun n ↦ (θ n) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (1 / 4 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), Function.comp_def] using
      hc.tendsto.comp hθ_zero
  have h_err_lim : Tendsto (fun n ↦
      ((Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1) + K * (θ n) ^ (9 / 4 : ℝ)) / (θ n) ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1) / (θ n) ^ 2)
        atTop (𝓝 0) := by
      have hexp_small : Tendsto (fun n ↦ α * (θ n) ^ (2 + κ / 2)) atTop (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℝ ↦ z ^ (2 + κ / 2)) 0 :=
          continuousAt_id.rpow_const (Or.inr (by linarith))
        simpa [Real.zero_rpow (by linarith : (2 + κ / 2 : ℝ) ≠ 0), Function.comp_def] using
          (hc.tendsto.comp hθ_zero).const_mul α
      refine squeeze_zero' ?_ ?_ (by simpa using h_pow_κ.const_mul (2 * α))
      · filter_upwards [hθ_pos] with n hθn
        exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (sq_nonneg _)
      · filter_upwards [hθ_pos, hexp_small.eventually (Iio_mem_nhds one_pos)] with n hθn hsm
        have hle : Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1 ≤ 2 * (α * (θ n) ^ (2 + κ / 2)) := by
          have hsub := Real.exp_bound' (by positivity : 0 ≤ α * (θ n) ^ (2 + κ / 2))
            hsm.le (n := 1) (by norm_num)
          simp at hsub; linarith
        calc (Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1) / (θ n) ^ 2
            ≤ (2 * (α * (θ n) ^ (2 + κ / 2))) / (θ n) ^ 2 :=
              div_le_div_of_nonneg_right hle (sq_nonneg _)
          _ = 2 * α * (θ n) ^ (κ / 2) := by
              rw [Real.rpow_add hθn, Real.rpow_two]; field_simp [hθn.ne']
    have h2 : Tendsto (fun n ↦ (K * (θ n) ^ (9 / 4 : ℝ)) / (θ n) ^ 2) atTop (𝓝 0) := by
      refine (by simpa using h_pow_q.const_mul K :
          Tendsto (fun n ↦ K * (θ n) ^ (1 / 4 : ℝ)) atTop (𝓝 0)).congr' ?_
      filter_upwards [hθ_pos] with n hθn
      rw [show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, Real.rpow_add hθn, Real.rpow_two]
      field_simp [hθn.ne']
    simpa [add_div] using h1.add h2
  have h_rf_ratio : Tendsto (fun n ↦ rateFun (-θ n) / ((θ n) ^ 2 / 2)) atTop (𝓝 1) :=
    tendsto_rateFun_neg_div_sq.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_zero
        (hθ_pos.mono fun _ h ↦ Set.mem_compl_singleton_iff.mpr h.ne'))
  have h_inv_kθ : Tendsto (fun n ↦ θ n / ((k n : ℝ) * (θ n) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero' (by filter_upwards [hk.eventually_le 1, hθ_pos] with n _ hθn; positivity)
      (by filter_upwards [hk.eventually_le 1, hθ_pos, hθ_zero.eventually (Iio_mem_nhds one_pos)]
            with n _ hθn h1
          exact div_le_div_of_nonneg_right h1.le (by positivity))
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hθ_sqrt)
  have h_log_ratio : Tendsto (fun n ↦
      (((k n : ℝ) - 1) * (-rateFun (-θ n) +
        ((Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1) + K * (θ n) ^ (9 / 4 : ℝ))) - θ n) / lam n)
      atTop (𝓝 (-1)) := by
    have hk_ratio : Tendsto (fun n ↦ ((k n : ℝ) - 1) / (k n : ℝ)) atTop (𝓝 1) := by
      have hkR : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1
      have h1 : Tendsto (fun n ↦ 1 - (k n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hkR)
      rw [sub_zero] at h1
      refine h1.congr' ((hk.eventually_le 1).mono fun n hk1 ↦ ?_)
      have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]
    have hcomb : Tendsto (fun n ↦
        (((k n : ℝ) - 1) / (k n : ℝ)) *
          (-(rateFun (-θ n) / ((θ n) ^ 2 / 2)) +
            2 * (((Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1) +
              K * (θ n) ^ (9 / 4 : ℝ)) / (θ n) ^ 2)) -
          2 * (θ n / ((k n : ℝ) * (θ n) ^ 2))) atTop (𝓝 (-1)) := by
      simpa using (hk_ratio.mul (h_rf_ratio.neg.add (h_err_lim.const_mul 2))).sub
        (h_inv_kθ.const_mul 2)
    refine hcomb.congr' ?_
    filter_upwards [hk.eventually_le 1, hθ_pos] with n hk1 hθn
    have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [lam]; field_simp [hk0, hθn.ne']
  have hcond_le : Filter.limsup (fun n ↦
      ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n)) /
        ((lam n : ℝ) : EReal)) atTop ≤ -1 := by
    rw [Filter.limsup_le_iff]; intro b hb
    cases b with
    | bot => exact absurd hb (by simp)
    | top =>
      filter_upwards [hlam.eventually_gt_atTop 0] with n hpos
      have hlog : ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n)) ≤
          0 := by simpa using ENNReal.log_monotone (prob_le_one (s := Aset n))
      exact (ereal_div_coe_le_coe' hpos hlog).trans_lt (EReal.coe_lt_top _)
    | coe x =>
      have hx : -1 < x := EReal.coe_lt_coe_iff.mp hb
      filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos,
        hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)),
        hast_o.eventually (Iio_mem_nhds one_pos),
        hy_top.eventually (eventually_gt_atTop 0), hy_exp, hy_bound,
        hG_one.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)),
        (hk.tendsto_div_atTop.const_mul_atTop (Real.exp_pos (-κ))).eventually
          (eventually_ge_atTop T₀),
        h_log_ratio.eventually (Iio_mem_nhds hx)] with
        n hk2 hkn hθn hθ_sm hast_lt hy_pos hy_e hy_b hGn_pos hnk_T₀ hratio_lt
      have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
      have hlam_pos : 0 < lam n := by dsimp only [lam]; positivity
      have h1θ_pos : 0 < 1 + θ n := by linarith
      let s : ℝ := θ n / (1 + θ n)
      have hs_pos : 0 < s := div_pos hθn h1θ_pos
      have hs_le : s ≤ 1 / 20 := by
        dsimp only [s]; rw [div_le_iff₀ h1θ_pos]; linarith
      let Hval : ℝ := (1 + θ n) * (Real.exp (α * (θ n) ^ (2 + κ / 2)) + K * (θ n) ^ (9 / 4 : ℝ))
      have hHval_pos : 0 < Hval := by
        have : 0 < Cκ := Real.rpow_pos_of_pos (by positivity) _
        have : 0 < K := by dsimp only [K]; positivity
        dsimp only [Hval]; positivity
      have hH_unif : ∀ u ≥ e n,
          ∫⁻ y, ENNReal.ofReal (Real.exp (s * α *
            Real.log (tailRestrict U (Real.exp (u + y)) / tailRestrict U (Real.exp u))))
              ∂(expMeasure 1) ≤ ENNReal.ofReal Hval := fun u hu ↦ by
        have hu_T₀ : T₀ ≤ Real.exp u :=
          (Real.log_le_iff_le_exp hT₀_pos).mp ((le_max_left _ _).trans hu)
        have hu_nk : Real.exp (-κ) * ((n : ℝ) / (k n : ℝ)) ≤ Real.exp u := by
          have h1 : Real.log ((n : ℝ) / (k n : ℝ)) - κ ≤ u := (le_max_right _ _).trans hu
          have h2 : Real.exp (-κ + Real.log ((n : ℝ) / (k n : ℝ))) ≤ Real.exp u :=
            Real.exp_le_exp.mpr (by linarith)
          rwa [Real.exp_add, Real.exp_log (div_pos (Nat.cast_pos.mpr (by omega)) hk_pos)] at h2
        have hpot_u := hT_pot (Real.exp u)
          (((le_max_right _ _).trans (le_max_left _ _)).trans hu_T₀)
        exact upperTail_mgf_bound hα hκ0 hθn (hθ_sm.le.trans (by norm_num)) hs_pos hs_le rfl
          hy_pos hU_pos (hT₀_gt1.trans_le hu_T₀)
          (hT_nz _ (((le_max_right _ _).trans ((le_max_left _ _).trans
            (le_max_left _ _))).trans hu_T₀))
          (hT_le _ (((le_max_left _ _).trans ((le_max_left _ _).trans
            (le_max_right _ _))).trans hu_T₀))
          ((hT_ant _ (((le_max_right _ _).trans ((le_max_left _ _).trans
            (le_max_right _ _))).trans hnk_T₀) _ hu_nk).trans
            (((div_lt_one (Real.rpow_pos_of_pos hθn (1 + κ))).mp hast_lt).le))
          hy_b hy_e hpot_u.1 hpot_u.2.le
          (fun y hy0 ↦ hbound (Real.exp u)
            (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hu_T₀)
            (Real.exp y) (Real.exp_pos y)
            ((((le_max_left _ _).trans ((le_max_left _ _).trans
              (le_max_left _ _))).trans hu_T₀).trans
              (le_mul_of_one_le_right (Real.exp_pos u).le (Real.one_le_exp hy0))))
      have hch := cond_hill_chernoff_le hU_pos hU_mono hk2 hkn.le (ENNReal.ofReal Hval)
        (hA_meas n) (ne_of_gt hGn_pos) (c := s) (thresh := s * (k n : ℝ) * (1 + θ n))
        (fun δ _ _ hδA ↦ by
          change 1 + θ n < α * renyiHillStat (tailRestrict U) n (k n) δ at hδA
          have hsk : 0 < s * (k n : ℝ) := mul_pos hs_pos hk_pos
          nlinarith [hδA, hsk])
        hH_unif
      rw [← ENNReal.ofReal_pow hHval_pos.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hch
      have hlog_ch : ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n)) ≤
          ((-(s * (k n : ℝ) * (1 + θ n)) + ((k n - 1 : ℕ) : ℝ) * Real.log Hval : ℝ) : EReal) := by
        calc ENNReal.log (cond (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n) (Aset n))
            ≤ ENNReal.log (ENNReal.ofReal (Real.exp (-(s * (k n : ℝ) * (1 + θ n))) *
                Hval ^ (k n - 1))) := ENNReal.log_monotone hch
          _ = ((Real.log (Real.exp (-(s * (k n : ℝ) * (1 + θ n))) * Hval ^ (k n - 1)) : ℝ) :
                EReal) :=
              ENNReal.log_ofReal_of_pos (mul_pos (Real.exp_pos _) (pow_pos hHval_pos _))
          _ = ((-(s * (k n : ℝ) * (1 + θ n)) + ((k n - 1 : ℕ) : ℝ) * Real.log Hval : ℝ) :
                EReal) := by
              rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hHval_pos _).ne',
                Real.log_exp, Real.log_pow]
      have hlog_Hval : Real.log Hval ≤
          Real.log (1 + θ n) +
            ((Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1) + K * (θ n) ^ (9 / 4 : ℝ)) := by
        have hCκ_pos : 0 < Cκ := Real.rpow_pos_of_pos (by positivity) _
        have hK_pos : 0 < K := by dsimp only [K]; positivity
        have hfac_pos : 0 < Real.exp (α * (θ n) ^ (2 + κ / 2)) + K * (θ n) ^ (9 / 4 : ℝ) := by
          positivity
        dsimp only [Hval]
        rw [Real.log_mul h1θ_pos.ne' hfac_pos.ne']
        linarith [Real.log_le_sub_one_of_pos hfac_pos]
      have hks : s * (k n : ℝ) * (1 + θ n) = (k n : ℝ) * θ n := by
        dsimp only [s]; field_simp [h1θ_pos.ne']
      have hkm1_eq : ((k n - 1 : ℕ) : ℝ) = (k n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
      have hnum_le : -(s * (k n : ℝ) * (1 + θ n)) + ((k n - 1 : ℕ) : ℝ) * Real.log Hval ≤
          ((k n : ℝ) - 1) * (-rateFun (-θ n) +
            ((Real.exp (α * (θ n) ^ (2 + κ / 2)) - 1) + K * (θ n) ^ (9 / 4 : ℝ))) - θ n := by
        rw [hks, hkm1_eq, rateFun_def, show 1 - -θ n = 1 + θ n by ring]
        have hkm1_nn : 0 ≤ (k n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ k n := by exact_mod_cast hk2
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hlog_Hval hkm1_nn]
      exact (ereal_div_coe_le_coe' hlam_pos
        (hlog_ch.trans (EReal.coe_le_coe_iff.mpr hnum_le))).trans_lt
        (EReal.coe_lt_coe_iff.mpr hratio_lt)
  have hrenyi := limsup_log_div_le_neg_one_of_cond
    (P := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1)
    (G := G) (A := Aset)
    (fun n ↦ measurableSet_le measurable_const (measurable_renyiOrderDec n (k n)))
    hlam hGc hcond_le
  refine (Filter.limsup_congr ?_).trans_le hrenyi
  filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
  have hS_eq : {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x} =
      {x : Fin n → ℝ | hillStatFin (k n) x ∈ Set.Ioi ((1 + θ n) / α)} := by
    ext x; simp [div_lt_iff₀' hα]
  have hA_eq : Aset n =
      {δ : Fin n → ℝ | renyiHillStat (tailRestrict U) n (k n) δ ∈ Set.Ioi ((1 + θ n) / α)} := by
    ext δ; simp [Aset, div_lt_iff₀' hα]
  rw [hS_eq, prob_rvLaw_hillStatFin_eq_renyi hU_mono hk1 hkn.le measurableSet_Ioi, ← hA_eq]

/-! ### 2. Upper-Tail Lower Bound Helpers (Truncated Exponential Mean & Chebyshev) -/

private lemma integral_trunc_expMeasure {a : ℝ} (ha : 0 ≤ a) :
    ∫ y : ℝ, (if y ≤ a then y else 0) ∂(expMeasure 1) = 1 - (1 + a) * Real.exp (-a) := by
  rw [integral_expMeasure_eq_integral_Ioi one_pos]
  have h_ae : (fun y : ℝ ↦ (1 * Real.exp (-(1 * y))) • (if y ≤ a then y else 0)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      (Set.Ioc 0 a).indicator (fun y : ℝ ↦ y * Real.exp (-y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy0
    simp only [one_mul, smul_eq_mul, Set.indicator]
    by_cases hya : y ≤ a
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hya).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hy0, hya⟩).elim, mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hya h).elim, mul_zero,
        ite_eq_right_iff.mpr fun h ↦ (hya h.2).elim]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
    measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le ha]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun x : ℝ ↦ -(1 + x) * Real.exp (-x)) (y * Real.exp (-y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(1 + x)) (-1) y :=
      ((hasDerivAt_id y).const_add 1).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    convert h1.mul h2 using 1; ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ y * Real.exp (-y)) volume 0 a :=
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp; ring

private lemma truncated_diff_chebyshev_tendsto_zero {k : ℕ → ℕ} {θ y₀ β : ℕ → ℝ} {η : ℝ}
    (hk : IsIntermediateSeq k) (hη : 0 < η) (hθ_pos : ∀ᶠ n in atTop, 0 < θ n)
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hy₀_pos : ∀ᶠ n in atTop, 0 < y₀ n)
    (hβ_pos : ∀ᶠ n in atTop, 0 < β n) (hβ_le : ∀ᶠ n in atTop, β n ≤ 3) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | ((k n - 1 : ℕ) : ℝ) * (η * θ n) ≤
          |(∑ i : Fin (k n - 1),
              if β n * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)) ≤ y₀ n
              then β n * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)) else 0) -
            ((k n - 1 : ℕ) : ℝ) * (β n - (β n + y₀ n) * Real.exp (-y₀ n / β n))|})
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hkm1_sq : Tendsto (fun n : ℕ ↦ ((k n - 1 : ℕ) : ℝ) * (η * θ n) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (η ^ 2 / 2) * ((k n : ℝ) * (θ n) ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hθ_sqrt
    refine Filter.tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hk.eventually_le 2] with n hk2
    have hhalf : (k n : ℝ) / 2 ≤ ((k n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k n), Nat.cast_one]
      have : (2 : ℝ) ≤ k n := by exact_mod_cast hk2
      linarith
    have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ (η * θ n) ^ 2)
    linarith [show (k n : ℝ) / 2 * (η * θ n) ^ 2 = (η ^ 2 / 2) * ((k n : ℝ) * (θ n) ^ 2) by ring]
  have hzero : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (18 * (((k n - 1 : ℕ) : ℝ) * (η * θ n) ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, mul_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_inv_atTop_zero.comp hkm1_sq).const_mul 18)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos, hy₀_pos, hβ_pos, hβ_le] with
    n hk2 hkn hθn hy₀n hβn hβ3
  let m : ℕ := k n - 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let f : ℝ → ℝ := fun y ↦ if β n * y ≤ y₀ n then β n * y else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
      (measurable_const.mul measurable_id) measurable_const
  have hf_eq : ∀ y : ℝ, f y = β n * (if y ≤ y₀ n / β n then y else 0) := fun y ↦ by
    dsimp only [f]
    by_cases h : y ≤ y₀ n / β n
    · have h1 : β n * y ≤ y₀ n := by rwa [le_div_iff₀' hβn] at h
      simp [h, h1]
    · have h1 : ¬ β n * y ≤ y₀ n := by rwa [le_div_iff₀' hβn] at h
      simp [h, h1]
  have hf_mean : ∫ y, f y ∂(expMeasure 1) = β n - (β n + y₀ n) * Real.exp (-y₀ n / β n) := by
    simp_rw [hf_eq]
    rw [integral_const_mul, integral_trunc_expMeasure (div_pos hy₀n hβn).le]
    rw [show -(y₀ n / β n) = -y₀ n / β n by ring]
    field_simp [hβn.ne']
  have hf_memLp : MemLp f 2 (expMeasure 1) := by
    refine (memLp_id_expMeasure one_pos).const_mul (β n) |>.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_pos_expMeasure 1] with y hy0
    dsimp only [f]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_pos (mul_pos hβn hy0)]; exact le_rfl
    · rw [norm_zero]; exact mul_nonneg hβn.le hy0.le
  have hf_var : Var[f; expMeasure 1] ≤ 2 * (β n) ^ 2 := by
    rw [variance_eq_integral hf_meas.aemeasurable]
    have hint1 : Integrable (fun y ↦ (f y) ^ 2) (expMeasure 1) := hf_memLp.integrable_sq
    have hint2 : Integrable (fun y ↦ (β n * y) ^ 2) (expMeasure 1) := by
      have heq : (fun y : ℝ ↦ (β n * y) ^ 2) = fun y ↦ (β n) ^ 2 * y ^ 2 := funext fun y ↦ by ring
      rw [heq]; exact (integrable_pow_expMeasure one_pos 2).const_mul _
    have hvar_le : ∫ y, (f y - ∫ z, f z ∂(expMeasure 1)) ^ 2 ∂(expMeasure 1) ≤
        ∫ y, (f y) ^ 2 ∂(expMeasure 1) := by
      have hid := variance_eq_sub hf_memLp
      rw [variance_eq_integral hf_meas.aemeasurable] at hid
      simp only [Pi.pow_apply] at hid
      linarith [sq_nonneg (∫ z, f z ∂(expMeasure 1))]
    have hsq_le : ∫ y, (f y) ^ 2 ∂(expMeasure 1) ≤ ∫ y, (β n * y) ^ 2 ∂(expMeasure 1) := by
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards with y; dsimp only [f]; split_ifs
      · exact le_rfl
      · simp [sq_nonneg]
    have h2 : ∫ y, (β n * y) ^ 2 ∂(expMeasure 1) = 2 * (β n) ^ 2 := by
      have heq : (fun y : ℝ ↦ (β n * y) ^ 2) = fun y ↦ (β n) ^ 2 * y ^ 2 := funext fun y ↦ by ring
      rw [heq, integral_const_mul, integral_sq_expMeasure one_pos]; ring
    linarith
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ expMeasure 1
  let Wpi : (Fin m → ℝ) → ℝ := fun z ↦ ∑ i : Fin m, f (z i)
  have hWpi_meas : Measurable Wpi :=
    Finset.measurable_sum _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
  have hWpi_memLp : MemLp Wpi 2 μm :=
    memLp_finsetSum Finset.univ fun i _ ↦
      hf_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) i)
  have hWpi_mean : ∫ z, Wpi z ∂μm = (m : ℝ) * (β n - (β n + y₀ n) * Real.exp (-y₀ n / β n)) := by
    dsimp only [Wpi]
    rw [integral_finsetSum Finset.univ (f := fun (i : Fin m) (z : Fin m → ℝ) ↦ f (z i)) fun i _ ↦
      (hf_memLp.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) i)).integrable one_le_two]
    have hterm : ∀ i : Fin m, ∫ z, f (z i) ∂μm = ∫ y, f y ∂(expMeasure 1) := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) i).map_eq
      exact (integral_map (measurable_pi_apply i).aemeasurable
        hf_meas.aestronglyMeasurable).symm.trans (by rw [hmp])
    dsimp only [μm] at hterm ⊢
    simp [hterm, hf_mean]; ring
  have hWpi_var : Var[Wpi; μm] ≤ (m : ℝ) * (2 * (β n) ^ 2) := by
    have hpi := variance_sum_pi (μ := fun _ : Fin m ↦ expMeasure 1) (X := fun _ ↦ f)
      (fun _ ↦ hf_memLp)
    have hW_eq : (∑ i : Fin m, fun ω : Fin m → ℝ ↦ f (ω i)) = Wpi := by ext z; simp [Wpi]
    rw [hW_eq] at hpi; rw [hpi]
    calc ∑ _i : Fin m, Var[f; expMeasure 1]
        ≤ ∑ _i : Fin m, (2 * (β n) ^ 2) := Finset.sum_le_sum fun _ _ ↦ hf_var
      _ = (m : ℝ) * (2 * (β n) ^ 2) := by simp
  let Y : (Fin n → ℝ) → (Fin m → ℝ) := fun δ i ↦
    renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun i ↦
    (measurable_renyiOrderDec n (i.1 + 1)).sub (measurable_renyiOrderDec n (k n))
  have hdec_meas : Measurable fun z : Fin m → ℝ ↦ fun i : Fin m ↦ decOrderStatFin z (i.1 + 1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin m (i.1 + 1)
  let T : Set ℝ := {x : ℝ | (m : ℝ) * (η * θ n) ≤
    |x - (m : ℝ) * (β n - (β n + y₀ n) * Real.exp (-y₀ n / β n))|}
  have hT_meas : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hlaw_eq : (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | Wpi (Y δ) ∈ T} =
      μm {z | Wpi z ∈ T} := by
    have hlaw := (hasLaw_renyiDiff_sub_orderStats n (k n) (by omega) hkn.le).map_eq
    have h1 : (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | Wpi (Y δ) ∈ T} =
        ((Measure.pi fun _ : Fin n ↦ expMeasure 1).map Y) (Wpi ⁻¹' T) := by
      rw [Measure.map_apply hY_meas (hWpi_meas hT_meas)]; rfl
    rw [h1, hlaw, Measure.map_apply hdec_meas (hWpi_meas hT_meas)]
    congr 1; ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Wpi]
    rw [sum_comp_decOrderStatFin_eq_sum z f]
  change (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | Wpi (Y δ) ∈ T} ≤ _
  rw [hlaw_eq]
  have hcheb := meas_ge_le_variance_div_sq hWpi_memLp (mul_pos hm_pos (mul_pos hη hθn))
  rw [hWpi_mean] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc Var[Wpi; μm] / ((m : ℝ) * (η * θ n)) ^ 2
      ≤ ((m : ℝ) * (2 * (β n) ^ 2)) / ((m : ℝ) * (η * θ n)) ^ 2 :=
        div_le_div_of_nonneg_right hWpi_var (sq_nonneg _)
    _ ≤ ((m : ℝ) * 18) / ((m : ℝ) * (η * θ n)) ^ 2 := by
        gcongr; nlinarith
    _ = 18 * ((m : ℝ) * (η * θ n) ^ 2)⁻¹ := by
        field_simp [hm_pos.ne', hη.ne', hθn.ne']

private lemma upperTail_tilted_pointwise {U A₀ : ℝ → ℝ} {α κ θ ε y₀ : ℝ} {n k : ℕ}
    {δ : Fin n → ℝ} (hα : 0 < α) (hκ0 : 0 < κ) (hε0 : 0 < ε) (hθ : 0 < θ)
    (hθ_sm : θ ^ (κ / 2) < ε / (8 * (2 * α + 1)))
    (hy_err : (1 + (1 + ε) * θ + y₀) * Real.exp (-y₀ / (1 + (1 + ε) * θ)) < (ε / 4) * θ)
    (hk_inv : (1 + (1 + ε) * θ) / (k : ℝ) < (ε / 4) * θ)
    (hθ1κ_le : θ ^ (1 + κ / 2) ≤ 1 / 2)
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hU_pos : ∀ t > (1 : ℝ), 0 < U t) (hU_mono : MonotoneOn U (Set.Ioi 1))
    (hδ_pos : ∀ j : Fin n, 0 < δ j)
    (hEk_gt1 : 1 < Real.exp (renyiOrderDec n δ k))
    (hA₀_ne : A₀ (Real.exp (renyiOrderDec n δ k)) ≠ 0)
    (hA₀_le : |A₀ (Real.exp (renyiOrderDec n δ k))| ≤ θ ^ (1 + κ))
    (hy_b : κ * Real.exp (κ * y₀ / 5) + y₀ ≤ θ ^ (-(κ / 2)))
    (hhaan_u : ∀ y ≥ (0 : ℝ),
      |((U (Real.exp (renyiOrderDec n δ k) * Real.exp y) /
          U (Real.exp (renyiOrderDec n δ k)) - (Real.exp y) ^ (1 / α)) /
          A₀ (Real.exp (renyiOrderDec n δ k))) -
        (Real.exp y) ^ (1 / α) * secondOrderKernel 0 (Real.exp y)| ≤
        κ * (Real.exp y) ^ (1 / α + 0) * max ((Real.exp y) ^ (κ / 5)) ((Real.exp y) ^ (-(κ / 5))))
    (hW_gt : ((k - 1 : ℕ) : ℝ) *
        ((1 + (1 + ε) * θ) - (1 + (1 + ε) * θ + y₀) * Real.exp (-y₀ / (1 + (1 + ε) * θ)) -
          (ε / 4) * θ) <
      ∑ i : Fin (k - 1),
        if (1 + (1 + ε) * θ) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) ≤ y₀
        then (1 + (1 + ε) * θ) * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) else 0) :
    1 + θ < α * renyiHillStat (tailRestrict U) n k (scalePrefix n k (1 + 1 * (1 + ε) * θ) δ) := by
  let β : ℝ := 1 + (1 + ε) * θ
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hm_eq : 1 + 1 * (1 + ε) * θ = β := by dsimp only [β]; ring
  rw [hm_eq]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hδ'_pos : ∀ j : Fin n, 0 < scalePrefix n k β δ j := fun j ↦ by
    rw [scalePrefix_def]; split_ifs; exacts [mul_pos hβ_pos (hδ_pos j), hδ_pos j]
  let W : ℝ := ∑ i : Fin (k - 1),
    if β * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) ≤ y₀
    then β * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) else 0
  have hsum_ge : W - ((k - 1 : ℕ) : ℝ) * (2 * α * θ ^ (1 + κ / 2)) ≤
      (k : ℝ) * (α * renyiHillStat (tailRestrict U) n k (scalePrefix n k β δ)) := by
    rw [show (k : ℝ) * (α * renyiHillStat (tailRestrict U) n k (scalePrefix n k β δ)) =
        α * ((k : ℝ) * renyiHillStat (tailRestrict U) n k (scalePrefix n k β δ)) by ring,
      renyiHillStat_eq_sum_diff hU_pos hk2 hkn hδ'_pos, Finset.mul_sum]
    have hterm_ge : ∀ i : Fin (k - 1),
        (if β * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) ≤ y₀
          then β * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) else 0) -
          2 * α * θ ^ (1 + κ / 2) ≤
        α * Real.log (tailRestrict U (Real.exp (renyiOrderDec n (scalePrefix n k β δ) k +
            (renyiOrderDec n (scalePrefix n k β δ) (i.1 + 1) -
              renyiOrderDec n (scalePrefix n k β δ) k))) /
          tailRestrict U (Real.exp (renyiOrderDec n (scalePrefix n k β δ) k))) := by
      intro i
      rw [renyiOrderDec_sub_scalePrefix (by omega) β δ, renyiOrderDec_scalePrefix_eq (by omega) β δ]
      set y : ℝ := β * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k)
      have hy_nn : 0 ≤ y := mul_nonneg hβ_pos.le
        (sub_nonneg.mpr (renyiOrderDec_antitone (fun j ↦ (hδ_pos j).le) (by omega)))
      have hEuy_gt1 : 1 < Real.exp (renyiOrderDec n δ k + y) :=
        hEk_gt1.trans_le (Real.exp_le_exp.mpr (by linarith))
      rw [tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hEuy_gt1).elim,
        tailRestrict_def, ite_eq_left_iff.mpr fun h ↦ (h hEk_gt1).elim]
      by_cases hyle : y ≤ y₀
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hyle).elim, Real.exp_add]
        have hterm_le : (κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp (renyiOrderDec n δ k))| ≤
            θ ^ (1 + κ / 2) := by
          have hmono1 : κ * Real.exp (κ / 5 * y) + y ≤ κ * Real.exp (κ * y₀ / 5) + y₀ := by
            have hex : Real.exp (κ / 5 * y) ≤ Real.exp (κ * y₀ / 5) :=
              Real.exp_le_exp.mpr (by nlinarith)
            nlinarith
          have hy₀_nn : 0 ≤ y₀ := hy_nn.trans hyle
          calc (κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp (renyiOrderDec n δ k))|
              ≤ (κ * Real.exp (κ * y₀ / 5) + y₀) * θ ^ (1 + κ) :=
                mul_le_mul hmono1 hA₀_le (abs_nonneg _) (by positivity)
            _ ≤ θ ^ (-(κ / 2)) * θ ^ (1 + κ) :=
                mul_le_mul_of_nonneg_right hy_b (Real.rpow_nonneg hθ.le _)
            _ = θ ^ (1 + κ / 2) := by rw [← Real.rpow_add hθ]; congr 1; ring
        have hlt1 : (κ * Real.exp (κ / 5 * y) + y) * |A₀ (Real.exp (renyiOrderDec n δ k))| < 1 :=
          hterm_le.trans_lt (hθ1κ_le.trans_lt (by norm_num))
        have hlow := lem_haan_soc_rewritten_lower hα hA₀_ne hy_nn (by positivity)
          (hhaan_u y hy_nn) hlt1
        have hlog_ge : -2 * θ ^ (1 + κ / 2) ≤
            Real.log (1 - (κ * Real.exp (κ / 5 * y) + y) *
              |A₀ (Real.exp (renyiOrderDec n δ k))|) :=
          (by linarith : -2 * θ ^ (1 + κ / 2) ≤
            -2 * ((κ * Real.exp (κ / 5 * y) + y) *
              |A₀ (Real.exp (renyiOrderDec n δ k))|)).trans
            (log_one_sub_ge_neg_two_mul (by positivity) (hterm_le.trans hθ1κ_le))
        nlinarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hyle h).elim]
        have hrat1 : 1 ≤ U (Real.exp (renyiOrderDec n δ k + y)) /
            U (Real.exp (renyiOrderDec n δ k)) :=
          (one_le_div (hU_pos _ hEk_gt1)).mpr
            (hU_mono hEk_gt1 hEuy_gt1 (Real.exp_le_exp.mpr (by linarith)))
        have hlog_nn : 0 ≤ α * Real.log (U (Real.exp (renyiOrderDec n δ k + y)) /
            U (Real.exp (renyiOrderDec n δ k))) := mul_nonneg hα.le (Real.log_nonneg hrat1)
        linarith [show 0 ≤ 2 * α * θ ^ (1 + κ / 2) by positivity]
    calc W - ((k - 1 : ℕ) : ℝ) * (2 * α * θ ^ (1 + κ / 2))
        = ∑ i : Fin (k - 1),
            ((if β * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) ≤ y₀
              then β * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) else 0) -
              2 * α * θ ^ (1 + κ / 2)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ i : Fin (k - 1), α * Real.log _ := Finset.sum_le_sum fun i _ ↦ hterm_ge i
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have h2α_lt : 2 * α * θ ^ (1 + κ / 2) < (ε / 4) * θ := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (2 * α + 1))).mp hθ_sm
    rw [Real.rpow_add hθ, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hθ (κ / 2)]
  have hdiv : (W - ((k - 1 : ℕ) : ℝ) * (2 * α * θ ^ (1 + κ / 2))) / (k : ℝ) ≤
      α * renyiHillStat (tailRestrict U) n k (scalePrefix n k β δ) :=
    (div_le_iff₀ hk_pos).mpr (by linarith [hsum_ge])
  have hmain : 1 + θ < (W - ((k - 1 : ℕ) : ℝ) * (2 * α * θ ^ (1 + κ / 2))) / (k : ℝ) := by
    rw [lt_div_iff₀ hk_pos]
    have hW_gt' : ((k - 1 : ℕ) : ℝ) * (β - (ε / 2) * θ) < W := by
      have h1 : β - (ε / 2) * θ <
          β - (β + y₀) * Real.exp (-y₀ / β) - (ε / 4) * θ := by linarith
      exact (mul_lt_mul_of_pos_left h1 (Nat.cast_pos.mpr (by omega))).trans hW_gt
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have h1 : ((k - 1 : ℕ) : ℝ) * (2 * α * θ ^ (1 + κ / 2)) ≤ (k : ℝ) * ((ε / 4) * θ) :=
      mul_le_mul hkm1_le h2α_lt.le (by positivity) hk_pos.le
    have hk_sub : β < (k : ℝ) * ((ε / 4) * θ) := by
      have := (div_lt_iff₀ hk_pos).mp hk_inv; linarith
    rw [hkm1_eq] at hW_gt'
    dsimp only [β] at hW_gt' hk_sub ⊢
    nlinarith
  exact hmain.trans_le hdiv

private lemma upperTail_lower_bound {U A : ℝ → ℝ} {α κ : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) (hk : IsIntermediateSeq k)
    (hκ0 : 0 < κ)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    (-1 : EReal) ≤ Filter.liminf (fun n : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x}) /
      ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal))) atTop := by
  obtain ⟨hα, _, hU_pos, hU_mono, _, hA_zero, _⟩ := satisfiesSecondOrderCond_def U α A 0 ▸ hsoc
  obtain ⟨A₀, hA₀_meas, hA₀_eq, hA₀_srv, hA₀_zero, _, hA₀_rv, h_haan⟩ :=
    exists_secondOrderAux_haan hsoc
  obtain ⟨t₀, _, hbound⟩ := h_haan κ hκ0 (κ / 5) (by positivity)
  obtain ⟨T_nz, hT_nz⟩ := eventually_atTop.mp hA₀_srv.eventually_ne_zero
  obtain ⟨T_le, hT_le⟩ := eventually_atTop.mp (abs_le_astar_eventually hA₀_zero)
  obtain ⟨T_ant, hT_ant⟩ := astar_antitone_eventually hA₀_zero
  let T₀ : ℝ := max (max t₀ T_nz) (max (max T_le T_ant) 2)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le two_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _))
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let lam : ℕ → ℝ := fun n ↦ (k n : ℝ) * (θ n) ^ 2 / 2
  have hlam : Tendsto lam atTop atTop := hθ_sqrt.atTop_div_const two_pos
  let e : ℕ → ℝ := fun n ↦ max (Real.log T₀) (Real.log ((n : ℝ) / (k n : ℝ)) - κ)
  let G : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦ {δ | e n ≤ renyiOrderDec n δ (k n)}
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦
    measurableSet_le measurable_const (measurable_renyiOrderDec n (k n))
  have hG_compl : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n)ᶜ) atTop (𝓝 0) :=
    tendsto_prob_compl_zero_of_one hG_meas
      (tendsto_measure_one_of_compl_ld (P := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1)
        hG_meas hlam (liminf_renyiOrderDec_lt_gt_one (T₀ := T₀) hk hκ0 hθ_zero hθ_sqrt)).1
  have hast_o := astar_comp_div_rpow_tendsto_zero hk hκ0 (Real.exp_pos (-κ))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hκ0))
    hA₀_meas hA₀_eq hA₀_rv hA₀_zero hA_zero hθ_pos hθ_A
  obtain ⟨hy_top, hy_exp, hy_bound⟩ := rho0Cutoff_props hκ0 hθ_pos hθ_zero
  let y₀ := rho0Cutoff κ θ
  let Cκ : ℝ := (2 * κ) ^ (5 / κ)
  have hCκ_pos : 0 < Cκ := Real.rpow_pos_of_pos (by positivity) _
  let Aset : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {δ | 1 + θ n < α * renyiHillStat (tailRestrict U) n (k n) δ}
  have hA_meas : ∀ n, MeasurableSet (Aset n) := fun n ↦
    measurableSet_lt measurable_const (measurable_const.mul
      (measurable_renyiHillStat (measurable_tailRestrict hU_mono) n (k n)))
  have h_pow_κ : Tendsto (fun n ↦ (θ n) ^ (κ / 2)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (κ / 2)) 0 :=
      continuousAt_id.rpow_const (Or.inr (half_pos hκ0).le)
    simpa [Real.zero_rpow (half_pos hκ0).ne', Function.comp_def] using hc.tendsto.comp hθ_zero
  have h_pow_q : Tendsto (fun n ↦ (θ n) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ (1 / 4 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), Function.comp_def] using
      hc.tendsto.comp hθ_zero
  have hkθ_top : Tendsto (fun n : ℕ ↦ (k n : ℝ) * θ n) atTop atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ hθ_sqrt
    filter_upwards [hk.eventually_le 1, hθ_pos,
      hθ_zero.eventually (Iio_mem_nhds one_pos)] with n _ hθn h1
    exact mul_le_mul_of_nonneg_left (by nlinarith : (θ n) ^ 2 ≤ θ n) (Nat.cast_nonneg _)
  have hrenyi : (-1 : EReal) ≤ Filter.liminf (fun n : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin n ↦ expMeasure 1) (Aset n)) /
        ((lam n : ℝ) : EReal)) atTop := by
    refine liminf_log_div_ge_neg_one_of_tilting (Or.inl rfl) hk hθ_pos hθ_zero hθ_sqrt hA_meas ?_
    intro ε ⟨hε0, hε1⟩
    let β : ℕ → ℝ := fun n ↦ 1 + (1 + ε) * θ n
    have hβ_pos : ∀ᶠ n in atTop, 0 < β n := hθ_pos.mono fun n hθn ↦ by dsimp only [β]; positivity
    have hβ_le : ∀ᶠ n in atTop, β n ≤ 3 :=
      (hθ_zero.eventually (Iio_mem_nhds one_pos)).mono fun n h1 ↦ by dsimp only [β]; nlinarith
    let B : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
      {δ | ((k n - 1 : ℕ) : ℝ) * ((ε / 4) * θ n) ≤
        |(∑ i : Fin (k n - 1),
            if β n * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)) ≤ y₀ n
            then β n * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)) else 0) -
          ((k n - 1 : ℕ) : ℝ) * (β n - (β n + y₀ n) * Real.exp (-y₀ n / β n))|}
    have hB_zero : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1) (B n))
        atTop (𝓝 0) :=
      truncated_diff_chebyshev_tendsto_zero hk (by positivity) hθ_pos hθ_sqrt
        (hy_top.eventually (eventually_gt_atTop 0)) hβ_pos hβ_le
    have hsum_zero : Tendsto (fun n : ℕ ↦
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n)ᶜ +
          (Measure.pi fun _ : Fin n ↦ expMeasure 1) (B n)) atTop (𝓝 0) := by
      simpa using hG_compl.add hB_zero
    have hy_lin_exp : ∀ᶠ n in atTop, 3 + y₀ n ≤ Real.exp (y₀ n / 4) := by
      have h1 : Tendsto (fun y : ℝ ↦ (3 + y) / Real.exp (y / 4)) atTop (𝓝 0) := by
        have h_id : Tendsto (fun x : ℝ ↦ x / Real.exp x) atTop (𝓝 0) := by
          simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun x ↦ by
            rw [pow_one, Real.exp_neg, div_eq_mul_inv]
        have h_c : Tendsto (fun x : ℝ ↦ 3 / Real.exp x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
        have h_comb : Tendsto (fun x : ℝ ↦ (3 + 4 * x) / Real.exp x) atTop (𝓝 0) := by
          simpa [add_div, mul_div_assoc] using h_c.add (h_id.const_mul 4)
        refine (h_comb.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).congr
          fun y ↦ by simp only [Function.comp_apply, id_eq]; ring_nf
      filter_upwards [(h1.comp hy_top).eventually (Iio_mem_nhds one_pos)] with n hn
      dsimp only [Function.comp_apply] at hn
      exact ((div_lt_one (Real.exp_pos _)).mp hn).le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hk.eventually_le 2, hk.eventually_lt, hθ_pos,
      hθ_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
      h_pow_κ.eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < min (1 / 2) (ε / (8 * (2 * α + 1))))),
      h_pow_q.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * (Real.sqrt Cκ + 1)))),
      hkθ_top.eventually (eventually_gt_atTop (12 / ε)),
      hast_o.eventually (Iio_mem_nhds one_pos),
      hy_top.eventually (eventually_gt_atTop 0), hy_exp, hy_bound, hy_lin_exp,
      (hk.tendsto_div_atTop.const_mul_atTop (Real.exp_pos (-κ))).eventually
        (eventually_ge_atTop T₀)] with
      n hk2 hkn hθn hθ_sm hθκ_sm hθq_sm hkθ_gt hast_lt hy_pos hy_e hy_b hylin hnk_T₀
    let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    have hβ_le43 : β n ≤ 4 / 3 := by dsimp only [β]; nlinarith
    have hβ_pos_n : 0 < β n := by dsimp only [β]; positivity
    have hθ1κ_le : (θ n) ^ (1 + κ / 2) ≤ 1 / 2 := by
      calc (θ n) ^ (1 + κ / 2) = θ n * (θ n) ^ (κ / 2) := by rw [Real.rpow_add hθn, Real.rpow_one]
        _ ≤ (1 / 6) * (1 / 2) := mul_le_mul hθ_sm.le (hθκ_sm.trans_le (min_le_left _ _)).le
            (Real.rpow_nonneg hθn.le _) (by norm_num)
        _ ≤ 1 / 2 := by norm_num
    have hy_err : (β n + y₀ n) * Real.exp (-y₀ n / β n) < (ε / 4) * θ n := by
      have hdiv34 : 3 / 4 ≤ (β n)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hβ_pos_n]; linarith
      have hexp_le : Real.exp (-y₀ n / β n) ≤ Real.exp (-((3 / 4 : ℝ) * y₀ n)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_eq_mul_inv, neg_mul]; nlinarith
      have hprod_le : (β n + y₀ n) * Real.exp (-y₀ n / β n) ≤ Real.exp (-y₀ n / 2) := by
        calc (β n + y₀ n) * Real.exp (-y₀ n / β n)
            ≤ Real.exp (y₀ n / 4) * Real.exp (-((3 / 4 : ℝ) * y₀ n)) :=
              mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (-y₀ n / 2) := by rw [← Real.exp_add]; congr 1; ring
      have hhalf_eq : Real.exp (-y₀ n / 2) = Real.sqrt Cκ * (θ n) ^ (1 / 4 : ℝ) * θ n := by
        rw [show -y₀ n / 2 = (-y₀ n) * (1 / 2 : ℝ) by ring, Real.exp_mul, hy_e,
          Real.mul_rpow hCκ_pos.le (Real.rpow_nonneg hθn.le _), ← Real.rpow_mul hθn.le,
          ← Real.sqrt_eq_rpow, show (5 / 2 : ℝ) * (1 / 2) = 1 / 4 + 1 by norm_num,
          Real.rpow_add hθn, Real.rpow_one]
        ring
      have hq := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Real.sqrt Cκ + 1))).mp hθq_sm
      have hlt : Real.sqrt Cκ * (θ n) ^ (1 / 4 : ℝ) < ε / 4 := by
        nlinarith [Real.rpow_pos_of_pos hθn (1 / 4 : ℝ)]
      calc (β n + y₀ n) * Real.exp (-y₀ n / β n)
          ≤ Real.exp (-y₀ n / 2) := hprod_le
        _ = Real.sqrt Cκ * (θ n) ^ (1 / 4 : ℝ) * θ n := hhalf_eq
        _ < (ε / 4) * θ n := mul_lt_mul_of_pos_right hlt hθn
    have hk_inv : β n / (k n : ℝ) < (ε / 4) * θ n := by
      rw [div_lt_iff₀ hk_pos]
      have h1 := (div_lt_iff₀ hε0).mp hkθ_gt
      nlinarith
    have hsub : (scalePrefix n (k n) (1 + 1 * (1 + ε) * θ n) ⁻¹' Aset n)ᶜ ⊆
        {δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} ∪ (G n)ᶜ ∪ B n := by
      intro δ hδ
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_ofPred_eq] at hnot
      rcases hnot with ⟨⟨hδ_pos, hδG⟩, hδB⟩
      have hu_T₀ : T₀ ≤ Real.exp (renyiOrderDec n δ (k n)) :=
        (Real.log_le_iff_le_exp hT₀_pos).mp ((le_max_left _ _).trans hδG)
      have hu_nk : Real.exp (-κ) * ((n : ℝ) / (k n : ℝ)) ≤ Real.exp (renyiOrderDec n δ (k n)) := by
        have h1 : Real.log ((n : ℝ) / (k n : ℝ)) - κ ≤ renyiOrderDec n δ (k n) :=
          (le_max_right _ _).trans hδG
        have h2 : Real.exp (-κ + Real.log ((n : ℝ) / (k n : ℝ))) ≤
            Real.exp (renyiOrderDec n δ (k n)) := Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_add, Real.exp_log (div_pos (Nat.cast_pos.mpr (by omega)) hk_pos)] at h2
      have hA₀_le_rpow : |A₀ (Real.exp (renyiOrderDec n δ (k n)))| ≤ (θ n) ^ (1 + κ) :=
        ((hT_le _ (((le_max_left _ _).trans ((le_max_left _ _).trans
          (le_max_right _ _))).trans hu_T₀)).trans
          (hT_ant _ (((le_max_right _ _).trans ((le_max_left _ _).trans
            (le_max_right _ _))).trans hnk_T₀) _ hu_nk)).trans
          (((div_lt_one (Real.rpow_pos_of_pos hθn (1 + κ))).mp hast_lt).le)
      have hW_gt : ((k n - 1 : ℕ) : ℝ) *
          (β n - (β n + y₀ n) * Real.exp (-y₀ n / β n) - (ε / 4) * θ n) <
        ∑ i : Fin (k n - 1),
          if β n * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)) ≤ y₀ n
          then β n * (renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (k n)) else 0 := by
        simp only [B, Set.mem_ofPred_eq, not_le] at hδB
        have h1 := abs_lt.mp hδB
        linarith [h1.1]
      exact hδ (upperTail_tilted_pointwise hα hκ0 hε0 hθn
        (hθκ_sm.trans_le (min_le_right _ _)) hy_err hk_inv hθ1κ_le hk2 hkn.le hU_pos hU_mono
        hδ_pos (hT₀_gt1.trans_le hu_T₀)
        (hT_nz _ (((le_max_right _ _).trans (le_max_left _ _)).trans hu_T₀))
        hA₀_le_rpow hy_b
        (fun y hy0 ↦ hbound (Real.exp (renyiOrderDec n δ (k n)))
          (((le_max_left _ _).trans (le_max_left _ _)).trans hu_T₀) (Real.exp y) (Real.exp_pos y)
          ((((le_max_left _ _).trans (le_max_left _ _)).trans hu_T₀).trans
            (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hy0))))
        hW_gt)
    have hnull : μE {δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} = 0 :=
      ae_iff.mp (ae_pos_pi_expMeasure_rho0 n)
    calc μE (scalePrefix n (k n) (1 + 1 * (1 + ε) * θ n) ⁻¹' Aset n)ᶜ
        ≤ μE ({δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} ∪ (G n)ᶜ ∪ B n) := measure_mono hsub
      _ ≤ μE {δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} + μE (G n)ᶜ + μE (B n) := by
          calc _ ≤ μE ({δ : Fin n → ℝ | ¬ ∀ j : Fin n, 0 < δ j} ∪ (G n)ᶜ) + μE (B n) :=
                measure_union_le _ _
            _ ≤ _ := add_le_add_left (measure_union_le _ _) _
      _ = μE (G n)ᶜ + μE (B n) := by rw [hnull, zero_add]
  refine hrenyi.trans_eq (Filter.liminf_congr ?_)
  filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
  have hS_eq : {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x} =
      {x : Fin n → ℝ | hillStatFin (k n) x ∈ Set.Ioi ((1 + θ n) / α)} := by
    ext x; simp [div_lt_iff₀' hα]
  have hA_eq : Aset n =
      {δ : Fin n → ℝ | renyiHillStat (tailRestrict U) n (k n) δ ∈ Set.Ioi ((1 + θ n) / α)} := by
    ext δ; simp [Aset, div_lt_iff₀' hα]
  rw [hS_eq, prob_rvLaw_hillStatFin_eq_renyi hU_mono hk1 hkn.le measurableSet_Ioi, ← hA_eq]

/-! ### 3. Main Upper-Tail and Combined Theorems (`thm:hill-rho0`) -/

/-- Upper-tail moderate deviations for the Hill estimator under the second-order condition with
$\rho = 0$ (`\label{thm:hill-rho0}`). -/
theorem thm_hill_rho0_upperTail {U A : ℝ → ℝ} {α κ : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) (hk : IsIntermediateSeq k)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x})) /
        ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
      atTop (𝓝 (1 : EReal)) :=
  let _ := hκ1
  tendsto_neg_log_div_of_bounds (hθ_sqrt.atTop_div_const two_pos)
    (upperTail_upper_bound hsoc hk hκ0 hθ_pos hθ_zero hθ_sqrt hθ_A)
    (upperTail_lower_bound hsoc hk hκ0 hθ_pos hθ_zero hθ_sqrt hθ_A)

/-- Combined two-sided moderate deviations for the Hill estimator under the second-order condition
with $\rho = 0$ (`\label{thm:hill-rho0}`). -/
theorem thm_hill_rho0 {U A : ℝ → ℝ} {α κ : ℝ} {k : ℕ → ℕ} {θ : ℕ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A 0) (hk : IsIntermediateSeq k)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hθ_pos : ∀ᶠ n in atTop, 0 < θ n) (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_sqrt : Tendsto (fun n ↦ (k n : ℝ) * (θ n) ^ 2) atTop atTop)
    (hθ_A : Tendsto
      (fun n : ℕ ↦ (sSup ((fun t' ↦ |A t'|) '' Set.Ici ((n : ℝ) / (k n : ℝ)))) ^ ((1 + κ)⁻¹) /
        θ n)
      atTop (𝓝 0)) :
    Tendsto
        (fun n : ℕ ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
            {x : Fin n → ℝ | 1 + θ n < α * hillStatFin (k n) x})) /
          ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
        atTop (𝓝 (1 : EReal)) ∧
      Tendsto
        (fun n : ℕ ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
            {x : Fin n → ℝ | α * hillStatFin (k n) x < 1 - θ n})) /
          ((((k n : ℝ) * (θ n) ^ 2 / 2 : ℝ) : EReal)))
        atTop (𝓝 (1 : EReal)) :=
  ⟨thm_hill_rho0_upperTail hsoc hk hκ0 hκ1 hθ_pos hθ_zero hθ_sqrt hθ_A,
   thm_hill_rho0_lowerTail hsoc hk hκ0 hκ1 hθ_pos hθ_zero hθ_sqrt hθ_A⟩

end Papers.arxiv_2609_31127
