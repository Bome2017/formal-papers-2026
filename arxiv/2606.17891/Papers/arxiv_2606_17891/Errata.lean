module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2606_17891.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2606_17891.MixingDiffusive
import Papers.arxiv_2606_17891.MixingSharp
import Papers.arxiv_2606_17891.SharpFrontsInner

/-!
# Errata Disproofs for *A nonlinear theory for chemotactic fronts of mixed populations*

This module proves explicit, `sorry`-free mathematical counterexamples showing why the literal
typographical slips in `apssamp.tex` (`arXiv:2606.17891v2`)
conflict with the derived model equations and cannot hold:

1. `erratum_regimeC_exp_factor_disproof`, `erratum_regimeC_exp_factor_scale_disproof`: Regime C
   factor `2` (`apssamp.tex:190` vs `:754`).
2. `erratum_mixingC_large_kappa_dRho_disproof`,
   `erratum_mixingC_large_kappa_dRho_regimeC_disproof`: `D_ρ` vs `D_η` in Sublimit C
   (`apssamp.tex:854` vs `:852`, Table S2 at `:504-506`).
3. `erratum_sublimitB_sigma_sq_disproof`: `σ²` limit `1 / 12` vs `1 / (2 √3)`
   (`apssamp.tex:828`).
4. `erratum_compositeConsumer_s48_{arg,ode,sublimitD}_disproof`: `z < 0` composite consumer
   argument in `(S48)` missing `√` on `1 + χ_ρ` (`apssamp.tex:718` vs `(S40)` at `:646`,
   `(S41)`/`(S43)` at `:650-672`, and `:780`).
5. `erratum_mixingC_s60_{peak_integral,peak_bernoulli,integral_const,bernoulli_const}_disproof`:
   Sublimit C tail integral `I_+` display `(S60)` (`apssamp.tex:848` vs `:755, 852`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_17891

/-! ### 1. Regime C exponential decay factor (`apssamp.tex:190` vs `apssamp.tex:754`) -/

/-- The missing factor `2` in `e⁻¹ exp(-z² / (D_ρ χ_ρ))` (`apssamp.tex:190`) violates Regime C
inner-scale asymptotic equivalence with the derived profile `exp(-z² / (2 D_ρ χ_ρ) - 1)`
(`apssamp.tex:754`). -/
theorem erratum_regimeC_exp_factor_disproof :
    ¬ ∀ (dRho chiRho : ℕ → ℝ) (Z : ℝ),
      (∀ n, 0 < dRho n) → (∀ n, 0 < chiRho n) →
      Tendsto chiRho atTop (𝓝 0) →
      Tendsto (fun n ↦ dRho n / chiRho n) atTop (𝓝 0) →
      0 < Z →
      let z := fun n ↦ Real.sqrt (dRho n * chiRho n) * Z
      (fun n ↦ Real.exp (-1) * Real.exp (-(z n) ^ 2 / (dRho n * chiRho n))) ~[atTop]
        (fun n ↦ Real.exp (-(z n) ^ 2 / (2 * dRho n * chiRho n) - 1)) := by
  intro hAll
  let chiRho : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  let dRho : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℝ) ^ 2)
  have hchi : ∀ n, 0 < chiRho n := fun n ↦ by dsimp [chiRho]; positivity
  have hd : ∀ n, 0 < dRho n := fun n ↦ by dsimp [dRho]; positivity
  have hlim_chi : Tendsto chiRho atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_ratio : Tendsto (fun n ↦ dRho n / chiRho n) atTop (𝓝 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [dRho, chiRho]
    field_simp [hn]
  have hEquiv := hAll dRho chiRho 1 hd hchi hlim_chi hlim_ratio one_pos
  dsimp only at hEquiv
  have hL : (fun n ↦ Real.exp (-1) *
      Real.exp (-(Real.sqrt (dRho n * chiRho n) * 1) ^ 2 / (dRho n * chiRho n))) =
      fun _ ↦ Real.exp (-2) := by
    ext n
    have hprod : 0 < dRho n * chiRho n := mul_pos (hd n) (hchi n)
    rw [mul_one, Real.sq_sqrt hprod.le, neg_div, div_self hprod.ne', ← Real.exp_add]
    norm_num
  have hR : (fun n ↦ Real.exp
      (-(Real.sqrt (dRho n * chiRho n) * 1) ^ 2 / (2 * dRho n * chiRho n) - 1)) =
      fun _ ↦ Real.exp (-3 / 2) := by
    ext n
    have hprod : 0 < dRho n * chiRho n := mul_pos (hd n) (hchi n)
    rw [mul_one, Real.sq_sqrt hprod.le]
    congr 1
    field_simp [(hd n).ne', (hchi n).ne']
    ring
  rw [hL, hR] at hEquiv
  have hEq : Real.exp (-2) = Real.exp (-3 / 2) :=
    tendsto_nhds_unique tendsto_const_nhds hEquiv.tendsto_const
  have hArg := Real.exp_injective hEq
  norm_num at hArg

/-- The missing factor `2` in `e⁻¹ exp(-z² / (D_ρ χ_ρ))` (`apssamp.tex:190`) disagrees with
the derived Regime C profile `exp(-z² / (2 D_ρ χ_ρ) - 1)` (`apssamp.tex:754`) on every
small-scale neighbourhood `0 < D_ρ < δ χ_ρ`, `0 < χ_ρ < δ`. -/
theorem erratum_regimeC_exp_factor_scale_disproof :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ dRho chiRho z : ℝ,
      0 < dRho → dRho < delta * chiRho → chiRho < delta → 0 < z →
      Real.exp (-1) * Real.exp (-z ^ 2 / (dRho * chiRho)) =
        Real.exp (-z ^ 2 / (2 * dRho * chiRho) - 1) := by
  rintro ⟨delta, hdelta, hAll⟩
  let chiRho : ℝ := delta / 2
  let dRho : ℝ := delta * chiRho / 2
  have hchi_pos : 0 < chiRho := half_pos hdelta
  have hd_pos : 0 < dRho := by dsimp [dRho]; positivity
  have hd_lt : dRho < delta * chiRho := by
    dsimp [dRho]; linarith [mul_pos hdelta hchi_pos]
  have hEq := hAll dRho chiRho 1 hd_pos hd_lt (half_lt_self hdelta) one_pos
  rw [← Real.exp_add] at hEq
  have hArg := Real.exp_injective hEq
  have hprod : dRho * chiRho ≠ 0 := (mul_pos hd_pos hchi_pos).ne'
  field_simp [hprod] at hArg
  linarith

/-! ### 2. Sublimit C large-`κ` asymptotic (`apssamp.tex:854` vs `apssamp.tex:852`) -/

private lemma tendsto_log_colocBernoulliC_scaled {chiRho dRho dEta : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) :
    Tendsto (fun kappa : ℝ ↦ Real.log (colocBernoulliC chiRho dEta kappa) /
        ((chiRho / dRho) * kappa * Real.log kappa))
      atTop (𝓝 (-(dRho / dEta))) := by
  have hlim := (tendsto_log_colocBernoulliC_atTop_kappa hchi hdEta).const_mul (dRho / dEta)
  rw [mul_neg_one] at hlim
  refine hlim.congr fun kappa ↦ ?_
  by_cases hkl : kappa * Real.log kappa = 0
  · have h1 : (chiRho / dEta) * kappa * Real.log kappa = 0 := by rw [mul_assoc, hkl, mul_zero]
    have h2 : (chiRho / dRho) * kappa * Real.log kappa = 0 := by rw [mul_assoc, hkl, mul_zero]
    simp [h1, h2]
  · rw [mul_assoc (chiRho / dEta), mul_assoc (chiRho / dRho)]
    field_simp [hchi.ne', hdRho.ne', hdEta.ne', hkl]

/-- The printed large-`κ` Sublimit C asymptotic `- (χ_ρ / D_ρ) κ log κ` (`apssamp.tex:854`)
disagrees with `colocBernoulliC` (`apssamp.tex:852`) on every small-scale neighbourhood
`0 < D_ρ < δ χ_ρ`, `0 < χ_ρ < δ`, `0 < D_ρ < δ D_η`. -/
theorem erratum_mixingC_large_kappa_dRho_disproof :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ (chiRho dRho dEta : ℝ),
      0 < dRho → dRho < delta * chiRho → chiRho < delta → 0 < dEta → dRho < delta * dEta →
      Tendsto (fun kappa : ℝ ↦ Real.log (colocBernoulliC chiRho dEta kappa) /
        ((chiRho / dRho) * kappa * Real.log kappa)) atTop (𝓝 (-1)) := by
  rintro ⟨delta, hdelta, hAll⟩
  let chiRho : ℝ := delta / 2
  let dEta : ℝ := 1
  let dRho : ℝ := min (min (delta * chiRho) (delta * dEta)) dEta / 2
  have hchi_pos : 0 < chiRho := half_pos hdelta
  have hdEta_pos : 0 < dEta := one_pos
  have hd_pos : 0 < dRho := by
    dsimp [dRho]
    exact half_pos (lt_min (lt_min (mul_pos hdelta hchi_pos) (mul_pos hdelta hdEta_pos)) hdEta_pos)
  have hd_chi : dRho < delta * chiRho := by
    dsimp [dRho]
    have hle : min (min (delta * chiRho) (delta * dEta)) dEta ≤ delta * chiRho :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith [mul_pos hdelta hchi_pos]
  have hd_eta : dRho < delta * dEta := by
    dsimp [dRho]
    have hle : min (min (delta * chiRho) (delta * dEta)) dEta ≤ delta * dEta :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith [mul_pos hdelta hdEta_pos]
  have hd_lt_eta : dRho < dEta := by
    dsimp [dRho]
    have hle : min (min (delta * chiRho) (delta * dEta)) dEta ≤ dEta := min_le_right _ _
    linarith
  have hWrong := hAll chiRho dRho dEta hd_pos hd_chi (half_lt_self hdelta) hdEta_pos hd_eta
  have hExact := tendsto_log_colocBernoulliC_scaled hchi_pos hd_pos hdEta_pos
  have hEq : -(dRho / dEta) = -1 := tendsto_nhds_unique hExact hWrong
  have hDiv : dRho / dEta = 1 := by linarith
  exact hd_lt_eta.ne ((div_eq_one_iff_eq hdEta_pos.ne').1 hDiv)

/-- The printed large-`κ` Sublimit C asymptotic `- (χ_ρ / D_ρ) κ log κ` (`apssamp.tex:854`)
fails directly at Table S2's Regime C parameters `χ_ρ = 1 / 1000`, `D_ρ = 1 / 10000`,
`D_η = 1 / 10` (`apssamp.tex:504-506`). -/
theorem erratum_mixingC_large_kappa_dRho_regimeC_disproof :
    ¬ ∀ (chiRho dRho dEta : ℝ),
      0 < dRho → dRho < chiRho → chiRho < 1 → 0 < dEta →
      Tendsto (fun kappa : ℝ ↦ Real.log (colocBernoulliC chiRho dEta kappa) /
        ((chiRho / dRho) * kappa * Real.log kappa)) atTop (𝓝 (-1)) := by
  intro hAll
  have hWrong := hAll (1 / 1000) (1 / 10000) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hExact := tendsto_log_colocBernoulliC_scaled
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num : (0 : ℝ) < 1 / 10000)
    (by norm_num : (0 : ℝ) < 1 / 10)
  have hEq : -((1 / 10000 : ℝ) / (1 / 10)) = -1 := tendsto_nhds_unique hExact hWrong
  norm_num at hEq

/-! ### 3. Sublimit B large-`ν` variance limit (`apssamp.tex:828`) -/

/-- The printed Sublimit B large-`ν` limit `σ² → 1 / (2 √3)` (`apssamp.tex:828`) conflates
the standard deviation `σ_max = 1 / (2 √3)` with the variance limit `1 / 12`. -/
theorem erratum_sublimitB_sigma_sq_disproof :
    ¬ ∀ kappa : ℝ, 1 < kappa →
      Tendsto (fun nu : ℝ ↦ colocVarB nu kappa) atTop (𝓝 (1 / (2 * Real.sqrt 3))) := by
  intro hAll
  have hsq : (1 / 12 : ℝ) = 1 / (2 * Real.sqrt 3) :=
    tendsto_nhds_unique (tendsto_colocVarB_atTop_nu 2) (hAll 2 (by norm_num))
  have hpow : (1 / 144 : ℝ) = 1 / (4 * Real.sqrt 3 ^ 2) := by
    convert congr_arg (fun x : ℝ ↦ x ^ 2) hsq using 1 <;> ring
  rw [Real.sq_sqrt (by norm_num)] at hpow; norm_num at hpow

/-! ### 4. Composite `z < 0` consumer argument (`apssamp.tex:718` vs `:646, 650-672, 780`) -/

/-- For `z < 0`, the printed composite inner argument `z(1 + χ_ρ) / (ε √χ_ρ)` in `(S48)`
(`apssamp.tex:718`) omits the square root on `1 + χ_ρ` required by the inner scaling `(S40)`
(`apssamp.tex:646`, `z / innerWidthScale χ_ρ (ε²)`), failing on every `0 < ε < δ`. -/
theorem erratum_compositeConsumer_s48_arg_disproof :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ (eps chiRho z : ℝ),
      0 < eps → eps < delta → 0 < chiRho → z < 0 →
      z * (1 + chiRho) / (eps * Real.sqrt chiRho) = z / innerWidthScale chiRho (eps ^ 2) := by
  rintro ⟨delta, hdelta, hAll⟩
  let eps : ℝ := min (delta / 2) (1 / 10)
  have heps : 0 < eps := lt_min (half_pos hdelta) (by norm_num)
  have heps_lt : eps < delta := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hdelta)
  have hEq := hAll eps 3 (-1) heps heps_lt (by norm_num) (by norm_num)
  have hScale : innerWidthScale 3 (eps ^ 2) = eps * (Real.sqrt 3 / 2) := by
    rw [innerWidthScale_sq_eq heps.le, Real.sqrt_div (by norm_num),
      show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hScale] at hEq
  have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp [heps.ne', hsq] at hEq
  linarith

/-- Using the literal `z < 0` composite argument from `(S48)` (`apssamp.tex:718`) fails the
inner boundary-layer ODE `(S41)`/`(S43)` (`apssamp.tex:650-672`, rescaled by `(S40)` at `:646`)
on `matchedInnerProfile` for every `0 < ε < δ`. -/
theorem erratum_compositeConsumer_s48_ode_disproof :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ (ρ₀ Y₀ : ℝ → ℝ) (eps chiRho z : ℝ),
      Differentiable ℝ ρ₀ → (∀ u, ρ₀ u ∈ Ioo 0 1) → InnerLeadingODE ρ₀ Y₀ →
      0 < eps → eps < delta → 0 < chiRho → z < 0 →
      let ρS48 := fun t ↦ ρ₀ (t * (1 + chiRho) / (eps * Real.sqrt chiRho))
      innerWidthScale chiRho (eps ^ 2) * deriv ρS48 z =
        -Y₀ (z * (1 + chiRho) / (eps * Real.sqrt chiRho)) * ρS48 z := by
  rintro ⟨delta, hdelta, hAll⟩
  let eps : ℝ := min (delta / 2) (1 / 10)
  have heps : 0 < eps := lt_min (half_pos hdelta) (by norm_num)
  have heps_lt : eps < delta := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hdelta)
  let u0 : ℝ := -1 * (1 + 3) / (eps * Real.sqrt 3)
  have hEq := hAll matchedInnerProfile (fun u ↦ innerPhaseY (matchedInnerProfile u))
    eps 3 (-1) matchedInnerProfile_differentiable matchedInnerProfile_mem
    matchedInnerProfile_innerLeadingODE heps heps_lt (by norm_num) (by norm_num)
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hScale : innerWidthScale 3 (eps ^ 2) = eps * (Real.sqrt 3 / 2) := by
    rw [innerWidthScale_sq_eq heps.le, Real.sqrt_div (by norm_num),
      show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDeriv : HasDerivAt (fun t ↦ matchedInnerProfile (t * (1 + 3) / (eps * Real.sqrt 3)))
      (deriv matchedInnerProfile u0 * ((1 + 3) / (eps * Real.sqrt 3))) (-1) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t * (1 + 3) / (eps * Real.sqrt 3))
        ((1 + 3) / (eps * Real.sqrt 3)) (-1) := by
      simpa using ((hasDerivAt_id (-1 : ℝ)).mul_const (1 + 3 : ℝ)).div_const (eps * Real.sqrt 3)
    exact (matchedInnerProfile_differentiable u0).hasDerivAt.comp (-1) hlin
  have hODE := ((innerLeadingODE_iff matchedInnerProfile
    (fun u ↦ innerPhaseY (matchedInnerProfile u))).1
    matchedInnerProfile_innerLeadingODE u0).1
  dsimp only at hEq
  rw [hScale, hDeriv.deriv] at hEq
  change (eps * (Real.sqrt 3 / 2)) *
      (deriv matchedInnerProfile u0 * ((1 + 3) / (eps * Real.sqrt 3))) =
    -innerPhaseY (matchedInnerProfile u0) * matchedInnerProfile u0 at hEq
  have hMul : eps * (Real.sqrt 3 / 2) * ((1 + 3) / (eps * Real.sqrt 3)) = 2 := by
    field_simp [heps.ne', hsq.ne']; ring
  rw [mul_left_comm (eps * (Real.sqrt 3 / 2)), hMul, mul_comm (deriv _ _), hODE] at hEq
  have hZero : innerPhaseY (matchedInnerProfile u0) * matchedInnerProfile u0 = 0 := by linarith
  have hY_pos : 0 < innerPhaseY (matchedInnerProfile u0) :=
    innerPhaseY_pos (matchedInnerProfile_mem u0)
  have hρ_pos : 0 < matchedInnerProfile u0 := (matchedInnerProfile_mem u0).1
  exact (mul_pos hY_pos hρ_pos).ne' hZero

/-- Using the literal `z < 0` composite argument from `(S48)` (`apssamp.tex:718`) fails to
converge to the Sublimit D profile `ρ₀ (z / ε)` (`apssamp.tex:780`) as `χ_ρ → ∞` for every
`0 < ε < δ`. -/
theorem erratum_compositeConsumer_s48_sublimitD_disproof :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ (ρ₀ : ℝ → ℝ) (eps z : ℝ),
      Differentiable ℝ ρ₀ → (∀ u, ρ₀ u ∈ Ioo 0 1) → InnerScalarODE ρ₀ →
      Tendsto ρ₀ atBot (𝓝 1) → 0 < eps → eps < delta → z < 0 →
      Tendsto (fun chiRho ↦ ρ₀ (z * (1 + chiRho) / (eps * Real.sqrt chiRho)))
        atTop (𝓝 (ρ₀ (z / eps))) := by
  rintro ⟨delta, hdelta, hAll⟩
  let eps : ℝ := min (delta / 2) (1 / 10)
  have heps : 0 < eps := lt_min (half_pos hdelta) (by norm_num)
  have heps_lt : eps < delta := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hdelta)
  have heps_le : eps ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hWrong := hAll matchedInnerProfile eps (-1) matchedInnerProfile_differentiable
    matchedInnerProfile_mem matchedInnerProfile_innerScalarODE matchedInnerProfile_tendsto_atBot
    heps heps_lt (by norm_num)
  have hArgBot : Tendsto (fun chiRho : ℝ ↦ -1 * (1 + chiRho) / (eps * Real.sqrt chiRho))
      atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atBot_iff.2
      (Real.tendsto_sqrt_atTop.comp tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    have hdiv_le : -1 * (1 + c) / (eps * Real.sqrt c) ≤ -Real.sqrt c := by
      rw [div_le_iff₀ (mul_pos heps hsq)]
      have hsq_sq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
      have hmul : eps * (Real.sqrt c * Real.sqrt c) ≤ c := by
        rw [hsq_sq]
        exact mul_le_of_le_one_left hc.le heps_le
      linarith
    simpa only [Function.comp_def, id_eq] using hdiv_le
  have hOne : (1 : ℝ) = matchedInnerProfile (-1 / eps) :=
    tendsto_nhds_unique (matchedInnerProfile_tendsto_atBot.comp hArgBot) hWrong
  exact (matchedInnerProfile_mem (-1 / eps)).2.ne hOne.symm

/-! ### 5. Sublimit C tail integral `I_+` display (`(S60)`, `apssamp.tex:848` vs `:755, 852`) -/

private lemma erratum_s60_gaussian_bound (chiRho dEta kappa zEta : ℝ)
    (hchi : 0 < chiRho) (hdEta : 0 < dEta) (hkappa : 0 < kappa) :
    (∫ z in Ioi (0 : ℝ),
      Real.exp (-(kappa * (z - zEta) ^ 2 / (2 * chiRho * dEta)) +
        kappa * zEta ^ 2 / (2 * chiRho * dEta))) ≤
      Real.exp (kappa * zEta ^ 2 / (2 * chiRho * dEta)) *
        Real.sqrt (Real.pi * (2 * chiRho * dEta / kappa)) := by
  let b : ℝ := kappa / (2 * chiRho * dEta)
  let c : ℝ := Real.exp (kappa * zEta ^ 2 / (2 * chiRho * dEta))
  have hb : 0 < b := div_pos hkappa (by positivity)
  have hint_g : Integrable (fun z : ℝ ↦ Real.exp (-b * (z - zEta) ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right zEta
  have hrewrite :
      (fun z : ℝ ↦ Real.exp (-(kappa * (z - zEta) ^ 2 / (2 * chiRho * dEta)) +
          kappa * zEta ^ 2 / (2 * chiRho * dEta))) =
        fun z : ℝ ↦ c * Real.exp (-b * (z - zEta) ^ 2) := by
    ext z; dsimp only [b, c]
    rw [Real.exp_add, mul_comm (Real.exp _)]; congr 2; ring
  rw [hrewrite, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hmono : (∫ z in Ioi (0 : ℝ), Real.exp (-b * (z - zEta) ^ 2)) ≤
      ∫ z : ℝ, Real.exp (-b * (z - zEta) ^ 2) :=
    setIntegral_le_integral hint_g (Eventually.of_forall fun z ↦ (Real.exp_pos _).le)
  have hshift : (∫ z : ℝ, Real.exp (-b * (z - zEta) ^ 2)) = ∫ z : ℝ, Real.exp (-b * z ^ 2) :=
    integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-b * z ^ 2)) zEta
  rw [hshift, integral_gaussian b] at hmono
  simpa [b, div_div_eq_mul_div, mul_div_assoc] using hmono

private lemma erratum_s60_tailMassAheadC_diag {c : ℝ} (hc : 0 < c) :
    tailMassAheadC c c 2 = 5 * c := by
  rw [tailMassAheadC_eq hc hc 2]
  have hgam3 : Real.upperIncompleteGamma 3 1 = 5 * Real.exp (-1) := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num,
      Real.upperIncompleteGamma_add_one (by norm_num) zero_le_one,
      Real.upperIncompleteGamma_two_one, Real.one_rpow]
    ring
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  rw [div_self hc.ne', Real.rpow_one, mul_div_assoc,
    div_self (Real.rpow_pos_of_pos hc 2).ne', mul_one,
    show (2 : ℝ) * c / c + 1 = 3 by field_simp [hc.ne']; norm_num, hgam3]
  calc c * Real.exp 1 * (5 * Real.exp (-1)) = 5 * c * (Real.exp 1 * Real.exp (-1)) := by ring
    _ = 5 * c := by rw [hexp1, mul_one]

private lemma erratum_s60_peak_lt_tailMassAheadC {c : ℝ} (hc : 0 < c) :
    (∫ z in Ioi (0 : ℝ),
      Real.exp (-(2 * (z - c) ^ 2 / (2 * c * c)) + 2 * c ^ 2 / (2 * c * c))) <
      tailMassAheadC c c 2 := by
  have hb := erratum_s60_gaussian_bound c c 2 c hc hc (by norm_num)
  have hsqrt : Real.sqrt (Real.pi * (2 * c * c / 2)) < 9 / 5 * c := by
    rw [show Real.pi * (2 * c * c / 2) = Real.pi * c ^ 2 by ring,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hc.le]
    exact mul_lt_mul_of_pos_right
      (Real.sqrt_lt' (by norm_num) |>.2 (lt_trans Real.pi_lt_d4 (by norm_num))) hc
  have hexp1 : Real.exp (2 * c ^ 2 / (2 * c * c)) < 11 / 4 := by
    rw [show 2 * c ^ 2 / (2 * c * c) = 1 by field_simp [hc.ne']]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hprod : Real.exp (2 * c ^ 2 / (2 * c * c)) *
      Real.sqrt (Real.pi * (2 * c * c / 2)) < 5 * c := by
    have hp := mul_lt_mul' hexp1.le hsqrt (Real.sqrt_nonneg _) (by norm_num)
    linarith
  rw [erratum_s60_tailMassAheadC_diag hc]
  exact lt_of_le_of_lt hb hprod

private lemma erratum_s60_const_gap (zEta : ℝ) :
    let dEta := max (zEta ^ 2 + 1) 100
    (∫ z in Ioi (0 : ℝ),
      Real.exp (-(2 * (z - zEta) ^ 2 / (2 * 1 * dEta)) + 2 * zEta ^ 2 / (2 * 1 * dEta))) <
      tailMassAheadC 1 dEta 2 ∧
      (1 + (∫ z in Ioi (0 : ℝ),
        Real.exp (-(2 * (z - zEta) ^ 2 / (2 * 1 * dEta)) +
          2 * zEta ^ 2 / (2 * 1 * dEta))) / tailMassBehind dEta 2)⁻¹ ≠
        colocBernoulliC 1 dEta 2 := by
  intro dEta
  have hd : 100 ≤ dEta := le_max_right _ _
  have hd_pos : 0 < dEta := by linarith
  have hz_le : zEta ^ 2 + 1 ≤ dEta := le_max_left _ _
  have hb := erratum_s60_gaussian_bound 1 dEta 2 zEta one_pos hd_pos (by norm_num)
  have hexp : Real.exp (2 * zEta ^ 2 / (2 * 1 * dEta)) < 3 := by
    have harg : 2 * zEta ^ 2 / (2 * 1 * dEta) ≤ 1 := by
      rw [show 2 * zEta ^ 2 / (2 * 1 * dEta) = zEta ^ 2 / dEta by ring]
      exact (div_le_one hd_pos).2 (by linarith)
    exact lt_of_le_of_lt (Real.exp_le_exp.2 harg) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hsqrt : Real.sqrt (Real.pi * (2 * 1 * dEta / 2)) < 2 * Real.sqrt dEta := by
    rw [show Real.pi * (2 * 1 * dEta / 2) = Real.pi * dEta by ring,
      Real.sqrt_mul Real.pi_pos.le]
    exact mul_lt_mul_of_pos_right (Real.sqrt_lt' (by norm_num) |>.2
      (lt_trans Real.pi_lt_d4 (by norm_num))) (Real.sqrt_pos.2 hd_pos)
  have hupper : Real.exp (2 * zEta ^ 2 / (2 * 1 * dEta)) *
      Real.sqrt (Real.pi * (2 * 1 * dEta / 2)) < dEta := by
    have h6 : Real.exp (2 * zEta ^ 2 / (2 * 1 * dEta)) *
        Real.sqrt (Real.pi * (2 * 1 * dEta / 2)) < 6 * Real.sqrt dEta := by
      have hp := mul_lt_mul' hexp.le hsqrt (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hsq10 : 10 ≤ Real.sqrt dEta := (Real.le_sqrt_of_sq_le (by linarith : (10 : ℝ) ^ 2 ≤ dEta))
    have h6d : 6 * Real.sqrt dEta < dEta := by nlinarith [Real.sq_sqrt hd_pos.le]
    linarith
  have htail_ge : dEta ≤ tailMassAheadC 1 dEta 2 := by
    rw [tailMassAheadC_apply]
    have hbase : ∫ z in Ioi (0 : ℝ), z ^ ((1 : ℝ) - 1) * Real.exp (-(1 / dEta * z)) = dEta := by
      rw [Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one (one_div_pos.2 hd_pos),
        Real.Gamma_one, mul_one, one_div, Real.rpow_neg_one, inv_inv]
    calc dEta = ∫ z in Ioi (0 : ℝ), z ^ ((1 : ℝ) - 1) * Real.exp (-(1 / dEta * z)) := hbase.symm
      _ ≤ ∫ z in Ioi (0 : ℝ), Real.exp (-z / dEta) * (1 + z / 1) ^ (1 * 2 / dEta) := by
        refine setIntegral_mono_on
          (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos zero_lt_one (one_div_pos.2 hd_pos)
            le_rfl)
          (integrableOn_tailMassAheadC one_pos hd_pos 2) measurableSet_Ioi fun z hz ↦ ?_
        have hz0 : 0 < z := mem_Ioi.1 hz
        have hrpow : 1 ≤ (1 + z / 1) ^ (1 * 2 / dEta) :=
          Real.one_le_rpow (by linarith) (by positivity)
        have hexpeq : z ^ ((1 : ℝ) - 1) * Real.exp (-(1 / dEta * z)) = Real.exp (-z / dEta) := by
          simp; ring
        rw [hexpeq]
        exact le_mul_of_one_le_right (Real.exp_pos _).le hrpow
  have hlt : (∫ z in Ioi (0 : ℝ),
      Real.exp (-(2 * (z - zEta) ^ 2 / (2 * 1 * dEta)) + 2 * zEta ^ 2 / (2 * 1 * dEta))) <
      tailMassAheadC 1 dEta 2 := lt_of_le_of_lt hb (lt_of_lt_of_le hupper htail_ge)
  refine ⟨hlt, ?_⟩
  rw [← colocBernoulliC_eq_mass_ratio one_pos hd_pos (by norm_num : (1 : ℝ) < 2)]
  have hbeh : 0 < tailMassBehind dEta 2 := tailMassBehind_pos hd_pos (by norm_num)
  have hint_pos : 0 < 1 + (∫ z in Ioi (0 : ℝ),
      Real.exp (-(2 * (z - zEta) ^ 2 / (2 * 1 * dEta)) +
        2 * zEta ^ 2 / (2 * 1 * dEta))) / tailMassBehind dEta 2 := by
    have hnn : 0 ≤ ∫ z in Ioi (0 : ℝ),
        Real.exp (-(2 * (z - zEta) ^ 2 / (2 * 1 * dEta)) + 2 * zEta ^ 2 / (2 * 1 * dEta)) :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
    have hdiv : 0 ≤ (∫ z in Ioi (0 : ℝ),
        Real.exp (-(2 * (z - zEta) ^ 2 / (2 * 1 * dEta)) +
          2 * zEta ^ 2 / (2 * 1 * dEta))) / tailMassBehind dEta 2 := div_nonneg hnn hbeh.le
    linarith
  have hlt_inv : (1 + tailMassAheadC 1 dEta 2 / tailMassBehind dEta 2)⁻¹ <
      (1 + (∫ z in Ioi (0 : ℝ),
        Real.exp (-(2 * (z - zEta) ^ 2 / (2 * 1 * dEta)) +
          2 * zEta ^ 2 / (2 * 1 * dEta))) / tailMassBehind dEta 2)⁻¹ :=
    (inv_lt_inv₀ (by linarith [div_pos (lt_of_lt_of_le hd_pos htail_ge) hbeh]) hint_pos).2
      (by linarith [div_lt_div_of_pos_right hlt hbeh])
  exact hlt_inv.ne'

/-- At the Sublimit C sensor peak `z_η = (κ - 1) χ_ρ`, the quadratic Gaussian integral `I_+` in
`(S60)` (`apssamp.tex:848`) disagrees with `tailMassAheadC` (`apssamp.tex:755`) on every
small-scale neighbourhood `0 < χ_ρ < δ`, `0 < D_η < δ`. -/
theorem erratum_mixingC_s60_peak_integral_disproof :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ (chiRho dEta kappa : ℝ),
      0 < chiRho → chiRho < delta → 0 < dEta → dEta < delta → 1 < kappa →
      let zEta := (kappa - 1) * chiRho
      (∫ z in Ioi (0 : ℝ),
        Real.exp (-(kappa * (z - zEta) ^ 2 / (2 * chiRho * dEta)) +
          kappa * zEta ^ 2 / (2 * chiRho * dEta))) =
        tailMassAheadC chiRho dEta kappa := by
  rintro ⟨delta, hdelta, hAll⟩
  let c : ℝ := min delta 1 / 10
  have hc : 0 < c := div_pos (lt_min hdelta zero_lt_one) (by norm_num)
  have hc_lt : c < delta := by
    have hle : min delta 1 ≤ delta := min_le_left _ _
    dsimp [c]; linarith
  have hEq := hAll c c 2 hc hc_lt hc hc_lt (by norm_num)
  dsimp only at hEq
  rw [show (2 - 1 : ℝ) * c = c by ring] at hEq
  exact (erratum_s60_peak_lt_tailMassAheadC hc).ne hEq

/-- At the Sublimit C sensor peak `z_η = (κ - 1) χ_ρ`, plugging the `I_+` display `(S60)`
(`apssamp.tex:848`) into `(1 + I_+/I_-)⁻¹` fails to yield `colocBernoulliC` (`apssamp.tex:852`)
on every small-scale neighbourhood `0 < χ_ρ < δ`, `0 < D_η < δ`. -/
theorem erratum_mixingC_s60_peak_bernoulli_disproof :
    ¬ ∃ delta : ℝ, 0 < delta ∧ ∀ (chiRho dEta kappa : ℝ),
      0 < chiRho → chiRho < delta → 0 < dEta → dEta < delta → 1 < kappa →
      let zEta := (kappa - 1) * chiRho
      (1 + (∫ z in Ioi (0 : ℝ),
        Real.exp (-(kappa * (z - zEta) ^ 2 / (2 * chiRho * dEta)) +
          kappa * zEta ^ 2 / (2 * chiRho * dEta))) / tailMassBehind dEta kappa)⁻¹ =
        colocBernoulliC chiRho dEta kappa := by
  rintro ⟨delta, hdelta, hAll⟩
  let c : ℝ := min delta 1 / 10
  have hc : 0 < c := div_pos (lt_min hdelta zero_lt_one) (by norm_num)
  have hc_lt : c < delta := by
    have hle : min delta 1 ≤ delta := min_le_left _ _
    dsimp [c]; linarith
  have hEq := hAll c c 2 hc hc_lt hc hc_lt (by norm_num)
  dsimp only at hEq
  rw [show (2 - 1 : ℝ) * c = c by ring,
    ← colocBernoulliC_eq_mass_ratio hc hc (by norm_num : (1 : ℝ) < 2)] at hEq
  have hbeh : 0 < tailMassBehind c 2 := tailMassBehind_pos hc (by norm_num)
  have hlt := erratum_s60_peak_lt_tailMassAheadC hc
  have hinv := congrArg Inv.inv hEq
  simp only [inv_inv] at hinv
  have hdiv_lt : (∫ z in Ioi (0 : ℝ),
      Real.exp (-(2 * (z - c) ^ 2 / (2 * c * c)) + 2 * c ^ 2 / (2 * c * c))) /
      tailMassBehind c 2 < tailMassAheadC c c 2 / tailMassBehind c 2 :=
    div_lt_div_of_pos_right hlt hbeh
  linarith

/-- No fixed constant `z_η : ℝ` makes the `I_+` display `(S60)` (`apssamp.tex:848`) equal
`tailMassAheadC` (`apssamp.tex:755`) across all `0 < χ_ρ`, `0 < D_η`, `1 < κ`. -/
theorem erratum_mixingC_s60_integral_const_disproof :
    ¬ ∃ zEta : ℝ, ∀ (chiRho dEta kappa : ℝ), 0 < chiRho → 0 < dEta → 1 < kappa →
      (∫ z in Ioi (0 : ℝ),
        Real.exp (-(kappa * (z - zEta) ^ 2 / (2 * chiRho * dEta)) +
          kappa * zEta ^ 2 / (2 * chiRho * dEta))) =
        tailMassAheadC chiRho dEta kappa := by
  rintro ⟨zEta, hAll⟩
  have hd_pos : 0 < max (zEta ^ 2 + 1) 100 := by positivity
  exact (erratum_s60_const_gap zEta).1.ne (hAll 1 _ 2 one_pos hd_pos (by norm_num))

/-- No fixed constant `z_η : ℝ` makes the `I_+` display `(S60)` (`apssamp.tex:848`) yield
`colocBernoulliC` (`apssamp.tex:852`) in `(1 + I_+ / I_-)⁻¹` across all
`0 < χ_ρ`, `0 < D_η`, `1 < κ`. -/
theorem erratum_mixingC_s60_bernoulli_const_disproof :
    ¬ ∃ zEta : ℝ, ∀ (chiRho dEta kappa : ℝ), 0 < chiRho → 0 < dEta → 1 < kappa →
      (1 + (∫ z in Ioi (0 : ℝ),
        Real.exp (-(kappa * (z - zEta) ^ 2 / (2 * chiRho * dEta)) +
          kappa * zEta ^ 2 / (2 * chiRho * dEta))) / tailMassBehind dEta kappa)⁻¹ =
        colocBernoulliC chiRho dEta kappa := by
  rintro ⟨zEta, hAll⟩
  have hd_pos : 0 < max (zEta ^ 2 + 1) 100 := by positivity
  exact (erratum_s60_const_gap zEta).2 (hAll 1 _ 2 one_pos hd_pos (by norm_num))

end Papers.arxiv_2606_17891
