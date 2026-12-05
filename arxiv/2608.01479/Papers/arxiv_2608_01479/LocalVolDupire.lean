module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import PaperLib.Probability.StochasticOrder.ConvexOrder.Dupire
public import TauCeti.Probability.Finance.BlackScholes.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul

import TauCeti.Probability.Finance.BlackScholes.Greeks
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean-Reverting Dupire Formula, Characteristic Transport, and Implied-Volatility Repairs

Formalizes the mean-reverting Dupire local-volatility PDE, Fokker–Planck derivation,
characteristic strike transport, Drimus–Farkas interpolation repairs, Black implied-volatility
mean-reverting Dupire formula, and compiling counterexamples to printed formulas for
`arXiv:2608.01479v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.meanRevDupireLocalVolSq`,
  `Papers.arxiv_2608_01479.SatisfiesMeanRevDupirePDE`,
  `Papers.arxiv_2608_01479.meanRevDupire_of_density_fokkerPlanck`,
  `Papers.arxiv_2608_01479.exists_meanRevDupire_witness`
* `Papers.arxiv_2608_01479.characteristicStrike`,
  `Papers.arxiv_2608_01479.characteristic_transport_hasDerivAt`,
  `Papers.arxiv_2608_01479.drimusFarkas_transport_integral_eq`,
  `Papers.arxiv_2608_01479.drimusFarkas_rightEndpoint_residual`,
  `Papers.arxiv_2608_01479.drimusFarkasEq_repaired_at_left`,
  `Papers.arxiv_2608_01479.drimusFarkasLinearSystem_repaired_iff`,
  `Papers.arxiv_2608_01479.drimusFarkasLinearSystem_residual_of_transport`,
  `Papers.arxiv_2608_01479.drimusFarkasNuCurve`
* `Papers.arxiv_2608_01479.blackForwardCallPrice`,
  `Papers.arxiv_2608_01479.blackImpliedVol_meanRevDupire_repaired`
* `Papers.arxiv_2608_01479.erratum_drimusFarkas_L857_KTilde`,
  `Papers.arxiv_2608_01479.erratum_drimusFarkas_L870_matrix`,
  `Papers.arxiv_2608_01479.erratum_app_lv_vol_L845_vega`,
  `Papers.arxiv_2608_01479.erratum_app_lv_vol_L846_prefactor`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  Section 3 (`eq:Dupire-VIX`, lines 648–655) and Appendix A.2 (`eq:app_lv`, `eq:app_lv-vol`,
  `eq:diff_prices`, `eq:linearsystem`, lines 827–885).

## Formalization Notes

* `eq:app_lv-vol` (`L845`–`L846`), `eq:diff_prices` (`L857`), `eq:linearsystem` (`L870`):
  disproved by `erratum_app_lv_vol_L845_vega`, `erratum_app_lv_vol_L846_prefactor`,
  `erratum_drimusFarkas_L857_KTilde`, and `erratum_drimusFarkas_L870_matrix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set
open TauCeti TauCeti.BlackScholes
open scoped Topology Matrix

namespace Papers.arxiv_2608_01479

/-! ### 1. Mean-Reverting Dupire PDE and Fokker–Planck Derivation -/

section MeanRevDupire

/-- Mean-reverting Dupire squared local volatility (`eq:Dupire-VIX` / `eq:app_lv`). -/
def meanRevDupireLocalVolSq (k r : ℝ) (θ : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (T K : ℝ) : ℝ :=
  (k * (θ T - K) * deriv (C T) K + (r + k) * C T K + deriv (fun s ↦ C s K) T) /
    ((1 / 2 : ℝ) * K ^ 2 * deriv (deriv (C T)) K)

/-- Function-level unfolding of `meanRevDupireLocalVolSq`. -/
lemma meanRevDupireLocalVolSq_def (k r : ℝ) (θ : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (T : ℝ) :
    meanRevDupireLocalVolSq k r θ C T = fun K ↦ (k * (θ T - K) * deriv (C T) K +
      (r + k) * C T K + deriv (fun s ↦ C s K) T) /
      ((1 / 2 : ℝ) * K ^ 2 * deriv (deriv (C T)) K) := by rfl

/-- Pointwise evaluation formula for `meanRevDupireLocalVolSq`. -/
@[simp, grind =] lemma meanRevDupireLocalVolSq_apply (k r : ℝ) (θ : ℝ → ℝ) (C : ℝ → ℝ → ℝ)
    (T K : ℝ) : meanRevDupireLocalVolSq k r θ C T K = (k * (θ T - K) * deriv (C T) K +
      (r + k) * C T K + deriv (fun s ↦ C s K) T) /
      ((1 / 2 : ℝ) * K ^ 2 * deriv (deriv (C T)) K) := by rfl

/-- Regularity-guarded mean-reverting Dupire forward PDE on `D : Set (ℝ × ℝ)`. -/
def SatisfiesMeanRevDupirePDE (k r : ℝ) (θ : ℝ → ℝ) (σSq C : ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1) ∧
    (∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u) ∧
    (∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2) ∧
    ∀ p ∈ D, deriv (fun s ↦ C s p.2) p.1 + k * (θ p.1 - p.2) * deriv (C p.1) p.2 +
      (r + k) * C p.1 p.2 = (1 / 2 : ℝ) * σSq p.1 p.2 * p.2 ^ 2 * deriv (deriv (C p.1)) p.2

/-- Function-level unfolding of `SatisfiesMeanRevDupirePDE`. -/
lemma satisfiesMeanRevDupirePDE_def (k r : ℝ) (θ : ℝ → ℝ) (σSq C : ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    SatisfiesMeanRevDupirePDE k r θ σSq C D =
      ((∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1) ∧
        (∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u) ∧
        (∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2) ∧ ∀ p ∈ D,
          deriv (fun s ↦ C s p.2) p.1 + k * (θ p.1 - p.2) * deriv (C p.1) p.2 + (r + k) *
          C p.1 p.2 = (1 / 2 : ℝ) * σSq p.1 p.2 * p.2 ^ 2 * deriv (deriv (C p.1)) p.2) := by rfl

/-- Characterization of `SatisfiesMeanRevDupirePDE`. -/
@[simp, grind =] lemma satisfiesMeanRevDupirePDE_iff {k r : ℝ} {θ : ℝ → ℝ} {σSq C : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} : SatisfiesMeanRevDupirePDE k r θ σSq C D ↔
      (∀ p ∈ D, DifferentiableAt ℝ (fun s ↦ C s p.2) p.1) ∧
        (∀ p ∈ D, ∀ᶠ u in 𝓝 p.2, DifferentiableAt ℝ (C p.1) u) ∧
        (∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2) ∧ ∀ p ∈ D,
          deriv (fun s ↦ C s p.2) p.1 + k * (θ p.1 - p.2) * deriv (C p.1) p.2 + (r + k) *
          C p.1 p.2 = (1 / 2 : ℝ) * σSq p.1 p.2 * p.2 ^ 2 * deriv (deriv (C p.1)) p.2 := Iff.rfl

/-- Uniqueness of `meanRevDupireLocalVolSq` under `SatisfiesMeanRevDupirePDE`. -/
theorem eq_meanRevDupireLocalVolSq_of_satisfiesMeanRevDupirePDE {k r : ℝ} {θ : ℝ → ℝ}
    {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} (hPDE : SatisfiesMeanRevDupirePDE k r θ σSq C D)
    {T K : ℝ} (hp : (T, K) ∈ D) (hK : K ≠ 0) (hcurv : deriv (deriv (C T)) K ≠ 0) :
    σSq T K = meanRevDupireLocalVolSq k r θ C T K := by
  have h1 := hPDE.2.2.2 (T, K) hp; dsimp only at h1
  rw [meanRevDupireLocalVolSq_apply,
    eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hK)) hcurv)]; linarith

private lemma callPayoff_mul_eq_indicator_Ioi (K : ℝ) (g : ℝ → ℝ) :
    (fun x ↦ callPayoff K x * g x) = (Ioi K).indicator (fun x ↦ (x - K) * g x) := by
  ext x; by_cases hx : K < x
  · rw [indicator_of_mem hx, callPayoff_of_ge hx.le]
  · rw [indicator_of_notMem hx, callPayoff_of_le (not_lt.mp hx), zero_mul]

/-- Derivation of the mean-reverting Dupire PDE and local volatility formula (`eq:Dupire-VIX` /
`eq:app_lv`) from discounted Lebesgue-density call prices and the Fokker–Planck PDE. -/
theorem meanRevDupire_of_density_fokkerPlanck {k r : ℝ} {θ : ℝ → ℝ} {σLV p pt : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)}
    (h_int : ∀ q ∈ D, ∀ᶠ s in 𝓝 q.1, Integrable (p s) ∧ Integrable (fun x ↦ x * p s x))
    (h_cont : ∀ q ∈ D, ContinuousAt (p q.1) q.2)
    (h_dom : ∀ q ∈ D, ∃ U ∈ 𝓝 q.1, ∃ bound : ℝ → ℝ, Integrable bound ∧ Integrable
      (fun x ↦ x * bound x) ∧ AEStronglyMeasurable (pt q.1) volume ∧ ∀ᵐ x, ∀ u ∈ U,
      HasDerivAt (fun s ↦ p s x) (pt u x) u ∧ |pt u x| ≤ bound x)
    (h_drift_diff : ∀ q ∈ D, ∀ x ∈ Ici q.2,
      DifferentiableAt ℝ (fun y ↦ k * (θ q.1 - y) * p q.1 y) x)
    (h_diff_diff : ∀ q ∈ D, ∀ x ∈ Ici q.2, DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) *
      σLV q.1 y ^ 2 * y ^ 2 * p q.1 y) x ∧ DifferentiableAt ℝ (deriv fun y ↦ (1 / 2 : ℝ) *
      σLV q.1 y ^ 2 * y ^ 2 * p q.1 y) x)
    (h_drift_int : ∀ q ∈ D, IntegrableOn (fun x ↦ (x - q.2) *
      deriv (fun y ↦ k * (θ q.1 - y) * p q.1 y) x) (Ioi q.2))
    (h_diff_int : ∀ q ∈ D, IntegrableOn (fun x ↦ (x - q.2) *
      deriv (deriv fun y ↦ (1 / 2 : ℝ) * σLV q.1 y ^ 2 * y ^ 2 * p q.1 y) x) (Ioi q.2))
    (h_tend_drift : ∀ q ∈ D, Tendsto (fun x ↦ (x - q.2) * (k * (θ q.1 - x) * p q.1 x))
      atTop (𝓝 0))
    (h_tend_diff : ∀ q ∈ D, Tendsto (fun x ↦ (x - q.2) * deriv (fun y ↦ (1 / 2 : ℝ) *
      σLV q.1 y ^ 2 * y ^ 2 * p q.1 y) x - (1 / 2 : ℝ) * σLV q.1 x ^ 2 * x ^ 2 * p q.1 x)
      atTop (𝓝 0))
    (h_fp : ∀ q ∈ D, ∀ x ∈ Ioi q.2, pt q.1 x = -deriv (fun y ↦ k * (θ q.1 - y) * p q.1 y) x +
      deriv (deriv fun y ↦ (1 / 2 : ℝ) * σLV q.1 y ^ 2 * y ^ 2 * p q.1 y) x) :
    let C : ℝ → ℝ → ℝ := fun s K ↦ Real.exp (-r * s) * densityCallPrice (p s) K
    SatisfiesMeanRevDupirePDE k r θ (fun s x ↦ σLV s x ^ 2) C D ∧ ∀ T K, (T, K) ∈ D →
      K ≠ 0 → p T K ≠ 0 → meanRevDupireLocalVolSq k r θ C T K = σLV T K ^ 2 := by
  intro C
  have h_d1 : ∀ q ∈ D, ∀ u : ℝ,
      HasDerivAt (C q.1) (Real.exp (-r * q.1) * deriv (densityCallPrice (p q.1)) u) u := by
    intro q hq u; have hqi := (h_int q hq).self_of_nhds
    have hd := hasDerivAt_densityCallPrice hqi.1 hqi.2 u
    rw [← hd.deriv] at hd; exact hd.const_mul _
  have h_d2 : ∀ q ∈ D, HasDerivAt (deriv (C q.1)) (Real.exp (-r * q.1) * p q.1 q.2) q.2 := by
    intro q hq; have hqi := (h_int q hq).self_of_nhds
    rw [show deriv (C q.1) = fun u ↦ Real.exp (-r * q.1) * deriv (densityCallPrice (p q.1)) u
      from funext fun u ↦ (h_d1 q hq u).deriv]
    exact (hasDerivAt_deriv_densityCallPrice hqi.1 hqi.2 (h_cont q hq)).const_mul _
  have h_dt : ∀ q ∈ D, HasDerivAt (fun s ↦ C s q.2) (-r * Real.exp (-r * q.1) *
      densityCallPrice (p q.1) q.2 + Real.exp (-r * q.1) * (-k * (θ q.1 - q.2) *
      deriv (densityCallPrice (p q.1)) q.2 - k * densityCallPrice (p q.1) q.2 +
      (1 / 2 : ℝ) * σLV q.1 q.2 ^ 2 * q.2 ^ 2 * p q.1 q.2)) q.1 := by
    intro q hq; have hqi := (h_int q hq).self_of_nhds
    obtain ⟨U, hU, bound, hb, hxb, hpt_m, h_bd⟩ := h_dom q hq
    have hFm : ∀ᶠ s in 𝓝 q.1, AEStronglyMeasurable (fun x ↦ callPayoff q.2 x * p s x) volume :=
      (h_int q hq).mono fun s hs ↦ (lipschitzWith_one_callPayoff_right
        q.2).continuous.aestronglyMeasurable.mul hs.1.aestronglyMeasurable
    have hFi := integrable_callPayoff_mul hqi.1 hqi.2 q.2
    have hdom : Integrable (fun x ↦ (|x| + |q.2|) * bound x) := (hxb.norm.add
      (hb.norm.const_mul |q.2|)).mono' (((continuous_abs.add
      continuous_const).aestronglyMeasurable).mul hb.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg q.2)), add_mul])
    have hle : ∀ᵐ x, ∀ u ∈ U, ‖callPayoff q.2 x * pt u x‖ ≤ (|x| + |q.2|) * bound x :=
      h_bd.mono fun x hx u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (callPayoff_nonneg q.2 x), callPayoff_apply]
        exact mul_le_mul (max_le ((le_abs_self _).trans (abs_sub _ _)) (add_nonneg (abs_nonneg x)
          (abs_nonneg q.2))) (hx u hu).2 (abs_nonneg _) (add_nonneg (abs_nonneg x) (abs_nonneg q.2))
    obtain ⟨_, hd_call⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hFm hFi
      ((lipschitzWith_one_callPayoff_right q.2).continuous.aestronglyMeasurable.mul hpt_m) hle
      hdom (h_bd.mono fun x hx u hu ↦ (hx u hu).1.const_mul (callPayoff q.2 x))
    let J : ℝ → ℝ := fun x ↦ k * (θ q.1 - x) * p q.1 x
    let B : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * σLV q.1 x ^ 2 * x ^ 2 * p q.1 x
    have hJi : Integrable J := by
      rw [show J = fun x ↦ k * θ q.1 * p q.1 x - k * (x * p q.1 x) by ext x; simp [J]; ring]
      exact (hqi.1.const_mul _).sub (hqi.2.const_mul _)
    have h_drift_ibp : ∫ x in Ioi q.2, -((x - q.2) * deriv J x) = ∫ x in Ioi q.2, J x := by
      let f₁ : ℝ → ℝ := fun x ↦ -(x - q.2) * J x
      have hf₁ : ∀ x ∈ Ici q.2, HasDerivAt f₁ (-((x - q.2) * deriv J x) - J x) x := fun x hx ↦
        ((((hasDerivAt_id' x).sub_const q.2).neg).mul (h_drift_diff q hq x hx).hasDerivAt
          ).congr_deriv (by dsimp only [J]; simp only [Pi.neg_apply]; ring)
      have h_nint : IntegrableOn (fun x ↦ -((x - q.2) * deriv J x)) (Ioi q.2) :=
        (h_drift_int q hq).neg.congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
      have h_ibp := integral_Ioi_of_hasDerivAt_of_tendsto' hf₁ (h_nint.sub hJi.integrableOn)
        (by have h0 := (h_tend_drift q hq).neg; rw [neg_zero] at h0
            exact h0.congr fun x ↦ by dsimp only [f₁]; ring)
      rw [show f₁ q.2 = 0 by simp [f₁], sub_zero, integral_sub h_nint hJi.integrableOn] at h_ibp
      linarith
    have h_drift_eval : ∫ x in Ioi q.2, J x = -k * (θ q.1 - q.2) *
        deriv (densityCallPrice (p q.1)) q.2 - k * densityCallPrice (p q.1) q.2 := by
      have hxI : IntegrableOn (fun x ↦ k * ((x - q.2) * p q.1 x)) (Ioi q.2) :=
        (hFi.const_mul k).integrableOn.congr_fun (fun x hx ↦ by
          dsimp only; rw [callPayoff_of_ge (le_of_lt hx)]) measurableSet_Ioi
      have hcI : ∫ x in Ioi q.2, (x - q.2) * p q.1 x = densityCallPrice (p q.1) q.2 := by
        rw [densityCallPrice_apply, callPayoff_mul_eq_indicator_Ioi,
          MeasureTheory.integral_indicator measurableSet_Ioi]
      rw [show J = fun x ↦ k * (θ q.1 - q.2) * p q.1 x - k * ((x - q.2) * p q.1 x) by
        ext x; simp only [J]; ring, integral_sub (hqi.1.const_mul _).integrableOn hxI,
        integral_const_mul, integral_const_mul, hcI, deriv_densityCallPrice_eq hqi.1 hqi.2 q.2]
      ring
    have h_diff_ibp : ∫ x in Ioi q.2, (x - q.2) * deriv (deriv B) x = B q.2 := by
      let f₂ : ℝ → ℝ := fun x ↦ (x - q.2) * deriv B x - B x
      simpa [f₂, B] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun x hx ↦
        ((((hasDerivAt_id' x).sub_const q.2).mul (h_diff_diff q hq x hx).2.hasDerivAt).sub
          (h_diff_diff q hq x hx).1.hasDerivAt).congr_deriv (by ring))
        (h_diff_int q hq) (h_tend_diff q hq)
    have h_pt_eq : ∫ x, callPayoff q.2 x * pt q.1 x = -k * (θ q.1 - q.2) *
        deriv (densityCallPrice (p q.1)) q.2 - k * densityCallPrice (p q.1) q.2 +
        (1 / 2 : ℝ) * σLV q.1 q.2 ^ 2 * q.2 ^ 2 * p q.1 q.2 := by
      have h_drift_neg_int :
          IntegrableOn (fun x ↦ -((x - q.2) * deriv J x)) (Ioi q.2) := (h_drift_int q hq).neg
      rw [callPayoff_mul_eq_indicator_Ioi, MeasureTheory.integral_indicator measurableSet_Ioi,
        show (∫ x in Ioi q.2, (x - q.2) * pt q.1 x) =
            ∫ x in Ioi q.2, (-((x - q.2) * deriv J x) + (x - q.2) * deriv (deriv B) x) from
          setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
            rw [h_fp q hq x hx]; simp only [J, B]; ring,
        integral_add h_drift_neg_int (h_diff_int q hq), h_drift_ibp, h_drift_eval, h_diff_ibp]
    rw [h_pt_eq] at hd_call
    have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * q.1)) q.1 := by
      simpa [mul_comm] using ((hasDerivAt_id' q.1).const_mul (-r)).exp
    refine ((hexp.mul hd_call).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [C, densityCallPrice_apply, Pi.mul_apply])).congr_deriv ?_
    rw [densityCallPrice_apply]
  have hPDE : SatisfiesMeanRevDupirePDE k r θ (fun s x ↦ σLV s x ^ 2) C D :=
    ⟨fun q hq ↦ (h_dt q hq).differentiableAt, fun q hq ↦ Eventually.of_forall fun u ↦
      (h_d1 q hq u).differentiableAt, fun q hq ↦ (h_d2 q hq).differentiableAt, fun q hq ↦ by
      rw [(h_dt q hq).deriv, (h_d1 q hq q.2).deriv, (h_d2 q hq).deriv]; simp only [C]; ring⟩
  exact ⟨hPDE, fun T K hTK hK hpTK ↦ (eq_meanRevDupireLocalVolSq_of_satisfiesMeanRevDupirePDE hPDE
    hTK hK (by rw [(h_d2 (T, K) hTK).deriv]; exact mul_ne_zero (Real.exp_ne_zero _) hpTK)).symm⟩

private lemma gaussian01_pow_int_tendsto (i : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ i * gaussianPDFReal 0 1 x) ∧
      Tendsto (fun x : ℝ ↦ x ^ i * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have hintp : IntegrableOn (fun x : ℝ ↦ x ^ i * gaussianPDFReal 0 1 x) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) i] : (-1 : ℝ) < (i : ℝ))).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹) (fun x _ ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.rpow_natCast]; ring_nf)
      measurableSet_Ioi
  have hintn : IntegrableOn (fun x : ℝ ↦ x ^ i * gaussianPDFReal 0 1 x) (Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
    exact IntegrableOn.congr_fun (hintp.const_mul ((-1 : ℝ) ^ i)) (fun x _ ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_zero_neg, neg_eq_neg_one_mul, mul_pow]; ring)
      measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union]
    exact ⟨hintn, (integrableOn_Ici_iff_integrableOn_Ioi).mpr hintp⟩
  · have ht := ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1 / 2) one_half_pos
      (i : ℝ)).const_mul (Real.sqrt (2 * Real.pi))⁻¹).comp atTop_le_cocompact
    rw [mul_zero] at ht; refine tendsto_zero_iff_norm_tendsto_zero.mpr (ht.congr fun y ↦ ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul, abs_pow,
      TauCeti.Probability.gaussianPDFReal_zero_one, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)))]
    rw [← Real.rpow_natCast |y| i, show -(y ^ 2 / 2) = -(1 / 2) * y ^ 2 by ring]; ring

private lemma gaussian_shift_int_tendsto (m : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * gaussianPDFReal m 1 x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * gaussianPDFReal m 1 x) atTop (𝓝 0) := by
  have hs : ∀ s : Finset ℕ, Integrable (fun y : ℝ ↦ ∑ i ∈ s, ((n.choose i : ℝ) * m ^ (n - i)) *
      (y ^ i * gaussianPDFReal 0 1 y)) ∧ Tendsto (fun y : ℝ ↦ ∑ i ∈ s,
      ((n.choose i : ℝ) * m ^ (n - i)) * (y ^ i * gaussianPDFReal 0 1 y)) atTop (𝓝 0) := by
    classical intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; have ha0 := gaussian01_pow_int_tendsto a
      exact ⟨(ha0.1.const_mul _).add ih.1,
        by simpa only [mul_zero, add_zero] using (ha0.2.const_mul _).add ih.2⟩
  have hg : ∀ y : ℝ, (y + m) ^ n * gaussianPDFReal m 1 (y + m) = ∑ i ∈ Finset.range (n + 1),
      ((n.choose i : ℝ) * m ^ (n - i)) * (y ^ i * gaussianPDFReal 0 1 y) := fun y ↦ by
    rw [show gaussianPDFReal m 1 (y + m) = gaussianPDFReal 0 1 y by
      simp only [gaussianPDFReal, sub_zero, add_sub_cancel_right], add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨?_, (((hs (Finset.range (n + 1))).2.congr fun y ↦ (hg y).symm).comp
    (tendsto_atTop_add_const_right atTop (-m) tendsto_id)).congr fun x ↦ by simp⟩
  rw [← (measurePreserving_add_right (volume : Measure ℝ) m).integrable_comp_emb
    (Homeomorph.addRight m).measurableEmbedding]
  exact (hs _).1.congr (ae_of_all _ fun y ↦ (hg y).symm)

/-- Concrete positive smooth witness on `Set.univ ×ˢ Ioi 0` for
`meanRevDupire_of_density_fokkerPlanck` (`k = r = 1`, `θ ≡ 20`, `p(s, x) = φ_{20, 1}(x)`). -/
theorem exists_meanRevDupire_witness :
    ∃ (k r T K : ℝ) (θ : ℝ → ℝ) (σLV p : ℝ → ℝ → ℝ),
      0 < k ∧ 0 < r ∧ 0 < T ∧ 0 < K ∧ 0 < θ T ∧ σLV T K ≠ 0 ∧ p T K ≠ 0 ∧
      let C : ℝ → ℝ → ℝ := fun s K' ↦ Real.exp (-r * s) * densityCallPrice (p s) K'
      SatisfiesMeanRevDupirePDE k r θ (fun s x ↦ σLV s x ^ 2) C (Set.univ ×ˢ Ioi 0) ∧
        meanRevDupireLocalVolSq k r θ C T K = σLV T K ^ 2 := by
  let θ : ℝ → ℝ := fun _ ↦ 20; let σLV : ℝ → ℝ → ℝ := fun _ x ↦ Real.sqrt 2 / x
  let p : ℝ → ℝ → ℝ := fun _ x ↦ gaussianPDFReal 20 1 x; have hp := gaussian_shift_int_tendsto 20
  have hp_d : ∀ x : ℝ, HasDerivAt (gaussianPDFReal 20 1) ((20 - x) * gaussianPDFReal 20 1 x) x :=
    fun x ↦ by simpa [NNReal.coe_one, div_one, neg_sub] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 20 1 x
  have hJ_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 * (20 - y) * gaussianPDFReal 20 1 y)
      ((-1 + (20 - x) ^ 2) * gaussianPDFReal 20 1 x) x := fun x ↦
    ((((hasDerivAt_id' x).const_sub 20).const_mul 1).mul (hp_d x)).congr_deriv (by ring)
  have hB_eq : Set.EqOn (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt 2 / y) ^ 2 * y ^ 2 *
      gaussianPDFReal 20 1 y) (gaussianPDFReal 20 1) (Ioi 0) := fun y hy ↦ by
    dsimp only; rw [div_pow, Real.sq_sqrt zero_le_two]; field_simp [ne_of_gt hy]
  have hB_d : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt 2 / y) ^ 2 *
      y ^ 2 * gaussianPDFReal 20 1 y) ((20 - x) * gaussianPDFReal 20 1 x) x := fun x hx ↦
    (hp_d x).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) fun _ hy ↦ hB_eq hy)
  have hB_d2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (deriv fun y : ℝ ↦ (1 / 2 : ℝ) *
      (Real.sqrt 2 / y) ^ 2 * y ^ 2 * gaussianPDFReal 20 1 y)
      ((-1 + (20 - x) ^ 2) * gaussianPDFReal 20 1 x) x := fun x hx ↦
    (hJ_d x).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ by
      rw [(hB_d y hy).deriv]; ring)
  have h_poly : ∀ c : ℝ, Integrable (fun x : ℝ ↦
      (x ^ 3 - (40 + c) * x ^ 2 + (399 + 40 * c) * x - 399 * c) * gaussianPDFReal 20 1 x) :=
    fun c ↦ ((((hp 3).1.sub ((hp 2).1.const_mul (40 + c))).add ((hp 1).1.const_mul
      (399 + 40 * c))).sub ((hp 0).1.const_mul (399 * c))).congr (ae_of_all _ fun x ↦ by
      simp only [Pi.sub_apply, Pi.add_apply]; ring)
  have h_main := meanRevDupire_of_density_fokkerPlanck (k := 1) (r := 1) (θ := θ) (σLV := σLV)
    (p := p) (pt := fun _ _ ↦ 0) (D := Set.univ ×ˢ Ioi 0)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ ⟨by simpa using (hp 0).1, by simpa using (hp 1).1⟩)
    (fun _ _ ↦
      (TauCeti.Probability.contDiff_gaussianPDFReal (n := 0) 20 1).continuous.continuousAt)
    (fun _ _ ↦ ⟨univ, univ_mem, fun _ ↦ 0, integrable_zero _ _ _,
      (integrable_zero ℝ ℝ volume).congr (ae_of_all _ fun _ ↦ by simp),
      aestronglyMeasurable_const, ae_of_all _ fun _ _ _ ↦ ⟨hasDerivAt_const _ _, by simp⟩⟩)
    (fun _ _ x _ ↦ (hJ_d x).differentiableAt) (fun _ hq x hx ↦ ⟨(hB_d x
      (hq.2.trans_le hx)).differentiableAt, (hB_d2 x (hq.2.trans_le hx)).differentiableAt⟩)
    (fun q _ ↦ (h_poly q.2).integrableOn.congr_fun
      (fun x _ ↦ by dsimp only; rw [(hJ_d x).deriv]; ring) measurableSet_Ioi)
    (fun q hq ↦ (h_poly q.2).integrableOn.congr_fun
      (fun x hx ↦ by dsimp only; rw [(hB_d2 x (hq.2.trans hx)).deriv]; ring) measurableSet_Ioi)
    (fun q _ ↦ by simpa using (((hp 2).2.neg.add ((hp 1).2.const_mul (20 + q.2))).sub
      ((hp 0).2.const_mul (20 * q.2))).congr fun x ↦ by ring)
    (fun q _ ↦ by
      have ht : Tendsto (fun x ↦ -(x ^ 2 * gaussianPDFReal 20 1 x) + (20 + q.2) *
          (x * gaussianPDFReal 20 1 x) - (20 * q.2 + 1) * (x ^ 0 * gaussianPDFReal 20 1 x))
          atTop (𝓝 0) := by
        simpa using ((hp 2).2.neg.add ((hp 1).2.const_mul (20 + q.2))).sub
          ((hp 0).2.const_mul (20 * q.2 + 1))
      refine ht.congr' ?_; filter_upwards [Ioi_mem_atTop 0] with x hx
      have hBx := hB_eq hx; simp only [σLV, p] at *; rw [(hB_d x hx).deriv, hBx]; ring)
    (fun _ hq x hx ↦ by
      dsimp only [θ, σLV, p]; rw [(hJ_d x).deriv, (hB_d2 x (hq.2.trans hx)).deriv]; ring)
  exact ⟨1, 1, 1, 25, θ, σLV, p, one_pos, one_pos, one_pos, by norm_num, by norm_num,
    div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' (by norm_num),
    (gaussianPDFReal_pos 20 1 25 one_ne_zero).ne', h_main.1, h_main.2 1 25
    ⟨mem_univ _, by norm_num⟩ (by norm_num) (gaussianPDFReal_pos 20 1 25 one_ne_zero).ne'⟩

end MeanRevDupire

/-! ### 2. Characteristic Transport and Drimus–Farkas Interpolation Repairs -/

section CharacteristicAndDrimusFarkas

/-- Characteristic strike trajectory `K(s) = θ_i + (K - θ_i) e^{k (T - s)}`. -/
def characteristicStrike (θi k T s K : ℝ) : ℝ := θi + (K - θi) * Real.exp (k * (T - s))

/-- Function-level unfolding of `characteristicStrike`. -/
lemma characteristicStrike_def (θi k T s : ℝ) : characteristicStrike θi k T s =
    fun K ↦ θi + (K - θi) * Real.exp (k * (T - s)) := by rfl

/-- Pointwise evaluation formula for `characteristicStrike`. -/
@[simp, grind =] lemma characteristicStrike_apply (θi k T s K : ℝ) :
    characteristicStrike θi k T s K = θi + (K - θi) * Real.exp (k * (T - s)) := by rfl

/-- Terminal identity `characteristicStrike θi k T T K = K`. -/
lemma characteristicStrike_self (θi k T K : ℝ) : characteristicStrike θi k T T K = K := by
  simp [characteristicStrike_apply]

/-- Derivative of `s ↦ characteristicStrike θi k T s K` equals `k * (θi - K(s))`. -/
lemma hasDerivAt_characteristicStrike (θi k T s K : ℝ) : HasDerivAt
    (fun u ↦ characteristicStrike θi k T u K) (k * (θi - characteristicStrike θi k T s K)) s := by
  have hexp : HasDerivAt (fun u ↦ Real.exp (k * (T - u))) (-k * Real.exp (k * (T - s))) s := by
    simpa [mul_comm] using (((hasDerivAt_id' s).const_sub T).const_mul k).exp
  exact ((hexp.const_mul (K - θi)).const_add θi).congr_deriv
    (by simp only [characteristicStrike_apply]; ring)

/-- Characteristic transport along `s ↦ characteristicStrike θi k T s K` (`eq:diff_prices`). -/
theorem characteristic_transport_hasDerivAt {k r θi T s K : ℝ} {θ : ℝ → ℝ}
    {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} (hPDE : SatisfiesMeanRevDupirePDE k r θ σSq C D)
    (hp : (s, characteristicStrike θi k T s K) ∈ D) (hθ : θ s = θi)
    (hC_diff : DifferentiableAt ℝ (Function.uncurry C) (s, characteristicStrike θi k T s K)) :
    HasDerivAt (fun u ↦ Real.exp ((r + k) * u) * C u (characteristicStrike θi k T u K))
      (Real.exp ((r + k) * s) * ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
        characteristicStrike θi k T s K ^ 2 *
        deriv (deriv (C s)) (characteristicStrike θi k T s K))) s := by
  let K₀ := characteristicStrike θi k T s K; let L := fderiv ℝ (Function.uncurry C) (s, K₀)
  have hf := hC_diff.hasFDerivAt
  have h_time : HasDerivAt (fun u ↦ C u K₀) (L (1, 0)) s := (hf.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s K₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  have h_strike : HasDerivAt (C s) (L (0, 1)) K₀ := (hf.comp_hasDerivAt K₀
    ((hasDerivAt_const K₀ s).prodMk (hasDerivAt_id' K₀))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  have h_comp : HasDerivAt (fun u ↦ C u (characteristicStrike θi k T u K))
      (deriv (fun u ↦ C u K₀) s + k * (θi - K₀) * deriv (C s) K₀) s := by
    have hγ := (hf.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk
      (hasDerivAt_characteristicStrike θi k T s K))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rwa [show ((1, k * (θi - K₀)) : ℝ × ℝ) = (1, 0) + (k * (θi - K₀)) • ((0, 1) : ℝ × ℝ) by
      ext <;> simp, L.map_add, L.map_smul, smul_eq_mul, ← h_time.deriv, ← h_strike.deriv] at hγ
  have h_pde := hPDE.2.2.2 (s, K₀) hp; dsimp only at h_pde; rw [hθ] at h_pde
  have hexp : HasDerivAt (fun u ↦ Real.exp ((r + k) * u))
      ((r + k) * Real.exp ((r + k) * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (r + k)).exp
  refine (hexp.mul h_comp).congr_deriv ?_
  change (r + k) * Real.exp ((r + k) * s) * C s K₀ + Real.exp ((r + k) * s) *
    (deriv (fun u ↦ C u K₀) s + k * (θi - K₀) * deriv (C s) K₀) = _
  linear_combination Real.exp ((r + k) * s) * h_pde

/-- Repaired Drimus–Farkas interpolation strike `θ_i + (K - θ_i) exp (k (T - T_{i-1}))`. -/
def drimusFarkasKTildeRepaired (θi k T TiPrev K : ℝ) : ℝ := characteristicStrike θi k T TiPrev K

/-- Function-level unfolding of `drimusFarkasKTildeRepaired`. -/
lemma drimusFarkasKTildeRepaired_def (θi k T TiPrev : ℝ) : drimusFarkasKTildeRepaired θi k T
    TiPrev = fun K ↦ θi + (K - θi) * Real.exp (k * (T - TiPrev)) := by rfl

/-- Pointwise evaluation formula for `drimusFarkasKTildeRepaired`. -/
@[simp, grind =] lemma drimusFarkasKTildeRepaired_apply (θi k T TiPrev K : ℝ) :
    drimusFarkasKTildeRepaired θi k T TiPrev K =
      θi + (K - θi) * Real.exp (k * (T - TiPrev)) := by rfl

/-- Printed Drimus–Farkas strike `θ_i + (K - θ_i) exp (k (T - T_i))` in L857. -/
def drimusFarkasKTildePrinted (θi k T Ti K : ℝ) : ℝ := θi + (K - θi) * Real.exp (k * (T - Ti))

/-- Function-level unfolding of `drimusFarkasKTildePrinted`. -/
lemma drimusFarkasKTildePrinted_def (θi k T Ti : ℝ) : drimusFarkasKTildePrinted θi k T Ti =
    fun K ↦ θi + (K - θi) * Real.exp (k * (T - Ti)) := by rfl

/-- Pointwise evaluation formula for `drimusFarkasKTildePrinted`. -/
@[simp, grind =] lemma drimusFarkasKTildePrinted_apply (θi k T Ti K : ℝ) :
    drimusFarkasKTildePrinted θi k T Ti K = θi + (K - θi) * Real.exp (k * (T - Ti)) := by rfl

/-- At `T = T_{i-1}`, `drimusFarkasKTildeRepaired` reduces to `K`. -/
lemma drimusFarkasKTildeRepaired_self (θi k TiPrev K : ℝ) :
    drimusFarkasKTildeRepaired θi k TiPrev TiPrev K = K := characteristicStrike_self θi k TiPrev K

/-- **Exact continuous characteristic-transport integral representation (`eq:diff_prices`,
L852–857)**: for any `T ≥ T_{i-1}` with constant `\theta = \theta_i` on `[T_{i-1}, T]`,
integrating `characteristic_transport_hasDerivAt` over `[T_{i-1}, T]` relates `C(T, K)` and
`C(T_{i-1}, \tilde{K}_{i-1})` cleanly on the entire interval. -/
theorem drimusFarkas_transport_integral_eq {θi k r TiPrev T K : ℝ} {θ : ℝ → ℝ}
    {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} (hPDE : SatisfiesMeanRevDupirePDE k r θ σSq C D)
    (hT : TiPrev ≤ T) (hp : ∀ s ∈ Icc TiPrev T, (s, characteristicStrike θi k T s K) ∈ D)
    (hθ : ∀ s ∈ Icc TiPrev T, θ s = θi)
    (hC_diff : ∀ s ∈ Icc TiPrev T,
      DifferentiableAt ℝ (Function.uncurry C) (s, characteristicStrike θi k T s K))
    (hint : IntervalIntegrable (fun s ↦ Real.exp ((r + k) * s) *
      ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
        characteristicStrike θi k T s K ^ 2 *
        deriv (deriv (C s)) (characteristicStrike θi k T s K))) volume TiPrev T) :
    C T K - Real.exp (-(r + k) * (T - TiPrev)) *
        C TiPrev (drimusFarkasKTildeRepaired θi k T TiPrev K) =
      Real.exp (-(r + k) * T) * ∫ s in TiPrev..T, Real.exp ((r + k) * s) *
        ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
          characteristicStrike θi k T s K ^ 2 *
          deriv (deriv (C s)) (characteristicStrike θi k T s K)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ characteristic_transport_hasDerivAt hPDE (hp s (uIcc_of_le hT ▸ hs))
      (hθ s (uIcc_of_le hT ▸ hs)) (hC_diff s (uIcc_of_le hT ▸ hs))) hint
  rw [characteristicStrike_self] at hftc
  calc C T K - Real.exp (-(r + k) * (T - TiPrev)) *
          C TiPrev (drimusFarkasKTildeRepaired θi k T TiPrev K)
      = Real.exp (-(r + k) * T) * (Real.exp ((r + k) * T) * C T K -
          Real.exp ((r + k) * TiPrev) *
            C TiPrev (characteristicStrike θi k T TiPrev K)) := by
        rw [drimusFarkasKTildeRepaired, mul_sub (Real.exp (-(r + k) * T)),
          ← mul_assoc (Real.exp (-(r + k) * T)), ← mul_assoc (Real.exp (-(r + k) * T)),
          ← Real.exp_add, ← Real.exp_add, show -(r + k) * T + (r + k) * T = 0 by ring,
          Real.exp_zero, one_mul,
          show -(r + k) * T + (r + k) * TiPrev = -(r + k) * (T - TiPrev) by ring]
    _ = Real.exp (-(r + k) * T) * ∫ s in TiPrev..T, Real.exp ((r + k) * s) *
          ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
            characteristicStrike θi k T s K ^ 2 *
            deriv (deriv (C s)) (characteristicStrike θi k T s K)) := by
        rw [← hftc]

/-- **Drimus–Farkas right-endpoint quadrature residual** on `[T_{i-1}, T]` (`eq:diff_prices`,
L855): the discrepancy of the backward-Euler right-endpoint approximation equals the integral of the
characteristic diffusion integrand deviation over `[T_{i-1}, T]`, bounded by
`(T - T_{i-1}) e^{-(r+k)T} \delta` when the integrand oscillates by at most `\delta`. -/
theorem drimusFarkas_rightEndpoint_residual {θi k r TiPrev Ti T K ν δ : ℝ} {θ : ℝ → ℝ}
    {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} (hPDE : SatisfiesMeanRevDupirePDE k r θ σSq C D)
    (hT : TiPrev ≤ T) (hp : ∀ s ∈ Icc TiPrev T, (s, characteristicStrike θi k T s K) ∈ D)
    (hθ : ∀ s ∈ Icc TiPrev T, θ s = θi)
    (hC_diff : ∀ s ∈ Icc TiPrev T,
      DifferentiableAt ℝ (Function.uncurry C) (s, characteristicStrike θi k T s K))
    (hint : IntervalIntegrable (fun s ↦ Real.exp ((r + k) * s) *
      ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
        characteristicStrike θi k T s K ^ 2 *
        deriv (deriv (C s)) (characteristicStrike θi k T s K))) volume TiPrev T)
    (hosc : ∀ s ∈ Ioc TiPrev T,
      |Real.exp ((r + k) * s) * ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
          characteristicStrike θi k T s K ^ 2 *
          deriv (deriv (C s)) (characteristicStrike θi k T s K)) -
        Real.exp ((r + k) * T) * ((1 / 2 : ℝ) * drimusFarkasKTildeRepaired θi k T TiPrev K ^ 2 *
          ν ^ 2 * Real.exp (-2 * k * (T - Ti)) * deriv (deriv (C T)) K)| ≤ δ) :
    let Ktilde := drimusFarkasKTildeRepaired θi k T TiPrev K
    let rhsConst := Real.exp ((r + k) * T) *
      ((1 / 2 : ℝ) * Ktilde ^ 2 * ν ^ 2 * Real.exp (-2 * k * (T - Ti)) * deriv (deriv (C T)) K)
    (C T K - ((T - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 *
        Real.exp (-2 * k * (T - Ti)) * deriv (deriv (C T)) K) -
      Real.exp (-(r + k) * (T - TiPrev)) * C TiPrev Ktilde =
      Real.exp (-(r + k) * T) * ∫ s in TiPrev..T, (Real.exp ((r + k) * s) *
        ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
          characteristicStrike θi k T s K ^ 2 *
          deriv (deriv (C s)) (characteristicStrike θi k T s K)) - rhsConst) ∧
    |(C T K - ((T - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 *
        Real.exp (-2 * k * (T - Ti)) * deriv (deriv (C T)) K) -
      Real.exp (-(r + k) * (T - TiPrev)) * C TiPrev Ktilde| ≤
      (T - TiPrev) * Real.exp (-(r + k) * T) * δ := by
  intro Ktilde rhsConst
  have htr := drimusFarkas_transport_integral_eq hPDE hT hp hθ hC_diff hint
  have hconst : Real.exp (-(r + k) * T) * ∫ _s in TiPrev..T, rhsConst =
      ((T - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 *
        Real.exp (-2 * k * (T - Ti)) * deriv (deriv (C T)) K := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    calc Real.exp (-(r + k) * T) * ((T - TiPrev) * rhsConst)
        = (Real.exp (-(r + k) * T) * Real.exp ((r + k) * T)) *
            (((T - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 * Real.exp (-2 * k * (T - Ti)) *
              deriv (deriv (C T)) K) := by dsimp [rhsConst]; ring
      _ = ((T - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 *
            Real.exp (-2 * k * (T - Ti)) * deriv (deriv (C T)) K := by
          rw [← Real.exp_add, show -(r + k) * T + (r + k) * T = 0 by ring, Real.exp_zero, one_mul]
  have heq : (C T K - ((T - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 *
        Real.exp (-2 * k * (T - Ti)) * deriv (deriv (C T)) K) -
      Real.exp (-(r + k) * (T - TiPrev)) * C TiPrev Ktilde =
      Real.exp (-(r + k) * T) * ∫ s in TiPrev..T, (Real.exp ((r + k) * s) *
        ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k T s K) *
          characteristicStrike θi k T s K ^ 2 *
          deriv (deriv (C s)) (characteristicStrike θi k T s K)) - rhsConst) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      mul_sub (Real.exp (-(r + k) * T)), hconst, ← htr]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := TiPrev) (b := T)
    (C := δ) fun s hs ↦ by
      rw [uIoc_of_le hT] at hs; exact (Real.norm_eq_abs _).trans_le (hosc s hs)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT)] at hnorm
  calc Real.exp (-(r + k) * T) * |∫ s in TiPrev..T, _|
      ≤ Real.exp (-(r + k) * T) * (δ * (T - TiPrev)) :=
        mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = (T - TiPrev) * Real.exp (-(r + k) * T) * δ := by ring

/-- With `drimusFarkasKTildeRepaired`, `eq:diff_prices` holds identically at `T = T_{i-1}`. -/
theorem drimusFarkasEq_repaired_at_left (θi k r TiPrev Ti K ν : ℝ) (C : ℝ → ℝ → ℝ) :
    let Ktilde := drimusFarkasKTildeRepaired θi k TiPrev TiPrev K
    C TiPrev K - ((TiPrev - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 *
        Real.exp (-2 * k * (TiPrev - Ti)) * deriv (deriv (C TiPrev)) K =
      Real.exp (-(r + k) * (TiPrev - TiPrev)) * C TiPrev Ktilde := by simp

/-- Counterexample for printed `eq:diff_prices` (L857) at `T = T_{i-1} = 0 < T_i = 1`. -/
theorem erratum_drimusFarkas_L857_KTilde :
    let C : ℝ → ℝ → ℝ := fun _ K' ↦ Real.exp (-K'); let k : ℝ := 1; let r : ℝ := 0
    let θi : ℝ := 20; let K : ℝ := 25; let TiPrev : ℝ := 0; let Ti : ℝ := 1; let ν : ℝ := 0.2
    let Ktilde := drimusFarkasKTildePrinted θi k TiPrev Ti K
    C TiPrev K - ((TiPrev - TiPrev) * Ktilde ^ 2 / 2) * ν ^ 2 *
        Real.exp (-2 * k * (TiPrev - Ti)) * deriv (deriv (C TiPrev)) K ≠
      Real.exp (-(r + k) * (TiPrev - TiPrev)) * C TiPrev Ktilde := by
  intro C k r θi K TiPrev Ti ν Ktilde
  have hKt : Ktilde < K := by
    simp only [Ktilde, drimusFarkasKTildePrinted_apply, k, θi, K, TiPrev, Ti]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (1 : ℝ) * (0 - 1) < 0)]
  simpa [C, TiPrev] using ne_of_lt (Real.exp_lt_exp.mpr (neg_lt_neg hKt))

/-- Repaired Drimus–Farkas linear system matrix `e^{(r+k) τ} (I - Λ D₂)` (`eq:linearsystem`). -/
def drimusFarkasMatrixRepaired {L : ℕ} (r k τ : ℝ) (Ktilde ν : Fin L → ℝ)
    (D₂ : Matrix (Fin L) (Fin L) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Real.exp ((r + k) * τ) • (1 - Matrix.diagonal (fun l ↦ (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂)

/-- Function-level unfolding of `drimusFarkasMatrixRepaired`. -/
lemma drimusFarkasMatrixRepaired_def {L : ℕ} (r k τ : ℝ) (Ktilde ν : Fin L → ℝ) :
    drimusFarkasMatrixRepaired r k τ Ktilde ν = fun D₂ ↦ Real.exp ((r + k) * τ) •
      (1 - Matrix.diagonal (fun l ↦ (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂) := by rfl

/-- Pointwise evaluation formula for `drimusFarkasMatrixRepaired`. -/
@[simp, grind =] lemma drimusFarkasMatrixRepaired_apply {L : ℕ} (r k τ : ℝ) (Ktilde ν : Fin L → ℝ)
    (D₂ : Matrix (Fin L) (Fin L) ℝ) : drimusFarkasMatrixRepaired r k τ Ktilde ν D₂ =
      Real.exp ((r + k) * τ) •
        (1 - Matrix.diagonal (fun l ↦ (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂) := by rfl

/-- Printed Drimus–Farkas matrix `e^{-(r+k) τ} diag(1 - (τ/2) Ktilde_l^2 ν_l^2) D₂` (L870). -/
def drimusFarkasMatrixPrinted {L : ℕ} (r k τ : ℝ) (Ktilde ν : Fin L → ℝ)
    (D₂ : Matrix (Fin L) (Fin L) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Real.exp (-(r + k) * τ) • (Matrix.diagonal (fun l ↦ 1 - (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂)

/-- Function-level unfolding of `drimusFarkasMatrixPrinted`. -/
lemma drimusFarkasMatrixPrinted_def {L : ℕ} (r k τ : ℝ) (Ktilde ν : Fin L → ℝ) :
    drimusFarkasMatrixPrinted r k τ Ktilde ν = fun D₂ ↦ Real.exp (-(r + k) * τ) •
      (Matrix.diagonal (fun l ↦ 1 - (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂) := by rfl

/-- Pointwise evaluation formula for `drimusFarkasMatrixPrinted`. -/
@[simp, grind =] lemma drimusFarkasMatrixPrinted_apply {L : ℕ} (r k τ : ℝ) (Ktilde ν : Fin L → ℝ)
    (D₂ : Matrix (Fin L) (Fin L) ℝ) : drimusFarkasMatrixPrinted r k τ Ktilde ν D₂ =
      Real.exp (-(r + k) * τ) •
        (Matrix.diagonal (fun l ↦ 1 - (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂) := by rfl

/-- Equivalence `(I - Λ D₂) *ᵥ c = e^{-(r+k) τ} • ctilde ↔ A_rep *ᵥ c = ctilde`. -/
theorem drimusFarkasLinearSystem_repaired_iff {L : ℕ} (r k τ : ℝ)
    (Ktilde ν c ctilde : Fin L → ℝ) (D₂ : Matrix (Fin L) (Fin L) ℝ) :
    (1 - Matrix.diagonal (fun l ↦ (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂) *ᵥ c =
      Real.exp (-(r + k) * τ) • ctilde ↔
      drimusFarkasMatrixRepaired r k τ Ktilde ν D₂ *ᵥ c = ctilde := by
  rw [show drimusFarkasMatrixRepaired r k τ Ktilde ν D₂ *ᵥ c = Real.exp ((r + k) * τ) •
    ((1 - Matrix.diagonal (fun l ↦ (τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * D₂) *ᵥ c)
    by simp [drimusFarkasMatrixRepaired_apply, Matrix.smul_mulVec]]; constructor
  · intro h; rw [h, smul_smul, ← Real.exp_add, show (r + k) * τ + -(r + k) * τ = 0 by ring,
      Real.exp_zero, one_smul]
  · intro h; have h2 := congrArg (Real.exp (-(r + k) * τ) • ·) h
    rwa [smul_smul, ← Real.exp_add, show -(r + k) * τ + (r + k) * τ = 0 by ring, Real.exp_zero,
      one_smul] at h2

/-- **Continuous-to-discrete Drimus–Farkas linear system bound (`eq:linearsystem`, L861–878)**:
evaluating `drimusFarkas_rightEndpoint_residual` at `T = T_i` (`\tau = T_i - T_{i-1}`) along a
strike grid `K_0, \dots, K_{L-1}` controls the discrete residual
`A_{\mathrm{rep}} c_{T_i} - \tilde{c}_{T_{i-1}}` explicitly by the characteristic quadrature
error `\delta` and second-derivative finite-difference error `\varepsilon_D`, recovering
`A_{\mathrm{rep}} c_{T_i} = \tilde{c}_{T_{i-1}}` via `drimusFarkasLinearSystem_repaired_iff` when
`\delta = 0` and `\varepsilon_D = 0`. -/
theorem drimusFarkasLinearSystem_residual_of_transport {L : ℕ} {θi k r TiPrev Ti δ εD : ℝ}
    {θ : ℝ → ℝ} {σSq C : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hPDE : SatisfiesMeanRevDupirePDE k r θ σSq C D) (hT : TiPrev ≤ Ti) (K ν : Fin L → ℝ)
    (D₂ : Matrix (Fin L) (Fin L) ℝ)
    (hp : ∀ l : Fin L, ∀ s ∈ Icc TiPrev Ti, (s, characteristicStrike θi k Ti s (K l)) ∈ D)
    (hθ : ∀ s ∈ Icc TiPrev Ti, θ s = θi)
    (hC_diff : ∀ l : Fin L, ∀ s ∈ Icc TiPrev Ti,
      DifferentiableAt ℝ (Function.uncurry C) (s, characteristicStrike θi k Ti s (K l)))
    (hint : ∀ l : Fin L, IntervalIntegrable (fun s ↦ Real.exp ((r + k) * s) *
      ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k Ti s (K l)) *
        characteristicStrike θi k Ti s (K l) ^ 2 *
        deriv (deriv (C s)) (characteristicStrike θi k Ti s (K l)))) volume TiPrev Ti)
    (hosc : ∀ l : Fin L, ∀ s ∈ Ioc TiPrev Ti,
      |Real.exp ((r + k) * s) * ((1 / 2 : ℝ) * σSq s (characteristicStrike θi k Ti s (K l)) *
          characteristicStrike θi k Ti s (K l) ^ 2 *
          deriv (deriv (C s)) (characteristicStrike θi k Ti s (K l))) -
        Real.exp ((r + k) * Ti) * ((1 / 2 : ℝ) *
          drimusFarkasKTildeRepaired θi k Ti TiPrev (K l) ^ 2 * ν l ^ 2 *
          deriv (deriv (C Ti)) (K l))| ≤ δ)
    (hD₂ : ∀ l : Fin L,
      |deriv (deriv (C Ti)) (K l) - (D₂ *ᵥ (fun j ↦ C Ti (K j))) l| ≤ εD) :
    let τ := Ti - TiPrev
    let Ktilde : Fin L → ℝ := fun l ↦ drimusFarkasKTildeRepaired θi k Ti TiPrev (K l)
    let c : Fin L → ℝ := fun l ↦ C Ti (K l)
    let ctilde : Fin L → ℝ := fun l ↦ C TiPrev (Ktilde l)
    (∀ l : Fin L, |(drimusFarkasMatrixRepaired r k τ Ktilde ν D₂ *ᵥ c - ctilde) l| ≤
      Real.exp ((r + k) * τ) *
        (τ * Real.exp (-(r + k) * Ti) * δ + (τ / 2) * Ktilde l ^ 2 * ν l ^ 2 * εD)) ∧
    ((δ = 0 → εD = 0 → drimusFarkasMatrixRepaired r k τ Ktilde ν D₂ *ᵥ c = ctilde)) := by
  intro τ Ktilde c ctilde
  let ΛD₂ : Matrix (Fin L) (Fin L) ℝ :=
    Matrix.diagonal (fun j ↦ (τ / 2) * Ktilde j ^ 2 * ν j ^ 2) * D₂
  have hres : ∀ l : Fin L,
      |((1 - ΛD₂) *ᵥ c) l - (Real.exp (-(r + k) * τ) • ctilde) l| ≤
      τ * Real.exp (-(r + k) * Ti) * δ + (τ / 2) * Ktilde l ^ 2 * ν l ^ 2 * εD := fun l ↦ by
    have hquad := (drimusFarkas_rightEndpoint_residual (Ti := Ti) (T := Ti) hPDE hT (hp l) hθ
      (hC_diff l) (hint l) (fun s hs ↦ by
        simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using hosc l s hs)).2
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hquad
    have hrow : ((1 - ΛD₂) *ᵥ c) l - (Real.exp (-(r + k) * τ) • ctilde) l =
        ((C Ti (K l) - ((Ti - TiPrev) * Ktilde l ^ 2 / 2) * ν l ^ 2 *
          deriv (deriv (C Ti)) (K l)) - Real.exp (-(r + k) * (Ti - TiPrev)) * C TiPrev
            (Ktilde l)) +
        ((τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * (deriv (deriv (C Ti)) (K l) - (D₂ *ᵥ c) l) := by
      simp only [ΛD₂, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, c, ctilde, τ]
      ring
    have hwt : 0 ≤ (τ / 2) * Ktilde l ^ 2 * ν l ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hT) (by norm_num)) (sq_nonneg _))
        (sq_nonneg _)
    have hfd : |((τ / 2) * Ktilde l ^ 2 * ν l ^ 2) * (deriv (deriv (C Ti)) (K l) - (D₂ *ᵥ c) l)| ≤
        (τ / 2) * Ktilde l ^ 2 * ν l ^ 2 * εD := by
      rw [abs_mul, abs_of_nonneg hwt]
      exact mul_le_mul_of_nonneg_left (hD₂ l) hwt
    rw [hrow]
    exact (abs_add_le _ _).trans (add_le_add hquad hfd)
  refine ⟨fun l ↦ ?_, fun hδ0 hε0 ↦ ?_⟩
  · have hmul : (drimusFarkasMatrixRepaired r k τ Ktilde ν D₂ *ᵥ c - ctilde) l =
        Real.exp ((r + k) * τ) *
          (((1 - ΛD₂) *ᵥ c) l - (Real.exp (-(r + k) * τ) • ctilde) l) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, drimusFarkasMatrixRepaired_apply,
        Matrix.smul_mulVec, ΛD₂]
      rw [mul_sub (Real.exp ((r + k) * τ)), ← mul_assoc (Real.exp ((r + k) * τ)), ← Real.exp_add,
        show (r + k) * τ + -(r + k) * τ = 0 by ring, Real.exp_zero, one_mul]
    rw [hmul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hres l) (Real.exp_pos _).le
  · refine (drimusFarkasLinearSystem_repaired_iff r k τ Ktilde ν c ctilde D₂).mp ?_
    ext l
    have h0 := hres l
    rw [hδ0, hε0] at h0
    simp only [mul_zero, add_zero] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Counterexample for printed `eq:linearsystem` (L870–876) on a `3 × 3` matrix at
`ν = r = k = 0`. -/
theorem erratum_drimusFarkas_L870_matrix :
    let D₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -2 | 1, 2 => 1 | 2, 1 => 1 | 2, 2 => -2
      | _, _ => 0
    let c : Fin 3 → ℝ := fun _ ↦ 1; let Ktilde : Fin 3 → ℝ := fun i ↦ 19 + (i : ℝ)
    let ν : Fin 3 → ℝ := 0
    drimusFarkasMatrixRepaired 0 0 1 Ktilde ν D₂ *ᵥ c = c ∧
      drimusFarkasMatrixPrinted 0 0 1 Ktilde ν D₂ *ᵥ c ≠ c := by
  intro D₂ c Ktilde ν; refine ⟨?_, ?_⟩
  · simp [drimusFarkasMatrixRepaired_apply, ν, Matrix.diagonal_zero, Matrix.one_mulVec]
  · intro heq; have h0 := congrFun heq 0
    simp only [drimusFarkasMatrixPrinted_apply, ν, Pi.zero_apply, sq, mul_zero, sub_zero,
      zero_add, mul_one, Matrix.diagonal_one, Matrix.one_mul, neg_zero, Real.exp_zero,
      one_smul] at h0
    have hcalc : (D₂ *ᵥ c) 0 = -1 := by
      simp [D₂, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    have hc0 : c 0 = 1 := rfl; linarith

/-- Piecewise-constant strike interpolation function
`\nu_i(K) := \sum_{l = 0}^{L - 2} \nu_{i, l} \mathbf{1}_{K \in [K_l, K_{l+1})}` recovered from
the grid solution vector `\vec{\nu}_i` (`main_after_refactor.tex`, line 882). -/
def drimusFarkasNuCurve {L : ℕ} (K : Fin (L + 1) → ℝ) (ν : Fin L → ℝ) (x : ℝ) : ℝ :=
  ∑ l : Fin L, (Ico (K l.castSucc) (K l.succ)).indicator (fun _ ↦ ν l) x

/-- Function-level unfolding of `drimusFarkasNuCurve`. -/
lemma drimusFarkasNuCurve_def {L : ℕ} (K : Fin (L + 1) → ℝ) (ν : Fin L → ℝ) :
    drimusFarkasNuCurve K ν =
      fun x ↦ ∑ l : Fin L, (Ico (K l.castSucc) (K l.succ)).indicator (fun _ ↦ ν l) x := by rfl

/-- Pointwise evaluation of `drimusFarkasNuCurve`. -/
@[simp, grind =] lemma drimusFarkasNuCurve_apply {L : ℕ} (K : Fin (L + 1) → ℝ) (ν : Fin L → ℝ)
    (x : ℝ) : drimusFarkasNuCurve K ν x =
      ∑ l : Fin L, (Ico (K l.castSucc) (K l.succ)).indicator (fun _ ↦ ν l) x := by rfl

/-- On a strictly increasing strike grid `K_0 < \dots < K_L`, `drimusFarkasNuCurve K ν` equals
`ν l` on `[K l, K (l + 1))`. -/
lemma drimusFarkasNuCurve_of_mem_Ico {L : ℕ} {K : Fin (L + 1) → ℝ} (hK : StrictMono K)
    (ν : Fin L → ℝ) {l : Fin L} {x : ℝ} (hx : x ∈ Ico (K l.castSucc) (K l.succ)) :
    drimusFarkasNuCurve K ν x = ν l := by
  rw [drimusFarkasNuCurve_apply, Finset.sum_eq_single l _ (fun h ↦ absurd (Finset.mem_univ l) h)]
  · simp [hx]
  · intro j _ hj; simp [show x ∉ Ico (K j.castSucc) (K j.succ) from fun hm ↦ by
      rcases lt_or_gt_of_ne hj with h | h <;>
        linarith [hx.1, hx.2, hm.1, hm.2, hK.monotone (Fin.succ_le_castSucc_iff.mpr h)]]

end CharacteristicAndDrimusFarkas

/-! ### 3. Black Implied-Volatility Mean-Reverting Dupire Repair and Errata -/

section BlackImpliedVolDupire

/-- Discounted Black forward call price with forward `F T` and vol `σ(T, log(K/x₀))`. -/
def blackForwardCallPrice (r : ℝ) (F : ℝ → ℝ) (σ : ℝ → ℝ → ℝ) (x₀ T K : ℝ) : ℝ :=
  Real.exp (-r * T) * callPrice (F T) 0 (σ T (Real.log (K / x₀))) K T

/-- Function-level unfolding of `blackForwardCallPrice`. -/
lemma blackForwardCallPrice_def (r : ℝ) (F : ℝ → ℝ) (σ : ℝ → ℝ → ℝ) (x₀ T : ℝ) :
    blackForwardCallPrice r F σ x₀ T =
      fun K ↦ Real.exp (-r * T) * callPrice (F T) 0 (σ T (Real.log (K / x₀))) K T := by rfl

/-- Pointwise evaluation formula for `blackForwardCallPrice`. -/
@[simp, grind =] lemma blackForwardCallPrice_apply (r : ℝ) (F : ℝ → ℝ) (σ : ℝ → ℝ → ℝ)
    (x₀ T K : ℝ) : blackForwardCallPrice r F σ x₀ T K =
      Real.exp (-r * T) * callPrice (F T) 0 (σ T (Real.log (K / x₀))) K T := by rfl

private lemma hasDerivAt_log_div_const {x₀ K : ℝ} (hx₀ : x₀ ≠ 0) (hK : K ≠ 0) :
    HasDerivAt (fun u ↦ Real.log (u / x₀)) K⁻¹ K := by
  refine ((Real.hasDerivAt_log (div_ne_zero hK hx₀)).comp K
    ((hasDerivAt_id' K).div_const x₀)).congr_deriv ?_; field_simp [hK, hx₀]

private lemma hasDerivAt_const_div_log {FT K : ℝ} (hFT : FT ≠ 0) (hK : K ≠ 0) :
    HasDerivAt (fun u ↦ Real.log (FT / u)) (-K⁻¹) K := by
  refine (((Real.hasDerivAt_log (div_ne_zero hFT hK)).comp K (((hasDerivAt_id' K).inv hK).const_mul
    FT)).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp [div_eq_mul_inv])).congr_deriv ?_
  field_simp [hFT, hK]

private lemma hasDerivAt_dPlus_dMinus_strike {T K FT σx : ℝ} {vfn : ℝ → ℝ}
    (hFT : 0 < FT) (hK : 0 < K) (hT : 0 < T) (hv : vfn K ≠ 0)
    (hv_deriv : HasDerivAt vfn (σx * K⁻¹) K) :
    let d₁ := dPlus FT 0 (vfn K) K T; let d₂ := dMinus FT 0 (vfn K) K T
    HasDerivAt (fun u ↦ dPlus FT 0 (vfn u) u T) (-(1 / Real.sqrt T + d₂ * σx) / (K * vfn K)) K ∧
    HasDerivAt (fun u ↦ dMinus FT 0 (vfn u) u T)
      (-(1 / Real.sqrt T + d₁ * σx) / (K * vfn K)) K := by
  intro d₁ d₂; have hsT := (Real.sqrt_pos.mpr hT).ne'
  have hden := hv_deriv.mul_const (Real.sqrt T)
  have hd₁ : HasDerivAt (fun u ↦ dPlus FT 0 (vfn u) u T) _ K :=
    ((((hasDerivAt_const_div_log hFT.ne' hK.ne').add ((((hv_deriv.pow 2).div_const 2).const_add 0
      ).mul_const T)).div hden (mul_ne_zero hv hsT)).congr_of_eventuallyEq (Eventually.of_forall
      fun u ↦ by simp only [dPlus_def, Pi.add_apply, Pi.div_apply, Pi.pow_apply]))
  have hlog_eq : Real.log (FT / K) = d₂ * (vfn K * Real.sqrt T) + vfn K ^ 2 / 2 * T := by
    have hd₂m : d₂ * (vfn K * Real.sqrt T) = Real.log (FT / K) - vfn K ^ 2 / 2 * T := by
      simp only [d₂, dMinus_eq, zero_sub]; rw [div_mul_cancel₀ _ (mul_ne_zero hv hsT)]; ring
    linarith
  have hd₁' : HasDerivAt (fun u ↦ dPlus FT 0 (vfn u) u T)
      (-(1 / Real.sqrt T + d₂ * σx) / (K * vfn K)) K := by
    refine hd₁.congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [hlog_eq, show (vfn K * Real.sqrt T) ^ 2 = vfn K ^ 2 * T by
      rw [mul_pow, Real.sq_sqrt hT.le]]
    field_simp [hv, hsT, hK.ne']; rw [Real.sq_sqrt hT.le]; ring
  refine ⟨hd₁', ((hd₁'.sub hden).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    simp only [dMinus_def, Pi.sub_apply])).congr_deriv ?_⟩
  rw [show d₁ = d₂ + vfn K * Real.sqrt T by simp only [d₁, d₂, dMinus_def]; ring]
  field_simp [hv, hsT, hK.ne']; ring

/-- Maturity derivative of `blackForwardCallPrice`. -/
theorem hasDerivAt_blackForwardCallPrice_time {r x₀ T K F' σt : ℝ} {F : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} (hFT : 0 < F T) (hK : 0 < K) (hT : 0 < T)
    (hv : σ T (Real.log (K / x₀)) ≠ 0) (hF : HasDerivAt F F' T)
    (hσ : HasDerivAt (fun t ↦ σ t (Real.log (K / x₀))) σt T) :
    let v := σ T (Real.log (K / x₀)); let d₁ := dPlus (F T) 0 v K T
    HasDerivAt (fun t ↦ blackForwardCallPrice r F σ x₀ t K)
      (Real.exp (-r * T) * (-r * callPrice (F T) 0 v K T + F' * cdf (gaussianReal 0 1) d₁ +
        F T * gaussianPDFReal 0 1 d₁ * (v / (2 * Real.sqrt T) + Real.sqrt T * σt))) T := by
  intro v d₁; let x := Real.log (K / x₀); have hsT := (Real.sqrt_pos.mpr hT).ne'
  have hsqrt := hσ.mul (Real.hasDerivAt_sqrt hT.ne')
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, HasDerivAt (fun t ↦ dPlus (F t) 0 (σ t x) K t) D₁ T :=
    ⟨_, ((((Real.hasDerivAt_log (div_ne_zero hFT.ne' hK.ne')).comp T (hF.div_const K)).add
      ((((hσ.pow 2).div_const 2).const_add 0).mul (hasDerivAt_id' T))).div hsqrt
      (mul_ne_zero hv hsT)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp only [x,
        dPlus_def, Pi.add_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply])⟩
  have hD₂ : HasDerivAt (fun t ↦ dMinus (F t) 0 (σ t x) K t)
      (D₁ - (σt * Real.sqrt T + v * (1 / (2 * Real.sqrt T)))) T := (hD₁.sub hsqrt
    ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [dMinus_def, Pi.sub_apply, Pi.mul_apply, x])
  have hcBS : HasDerivAt (fun t ↦ callPrice (F t) 0 (σ t x) K t) (F' * cdf (gaussianReal 0 1) d₁ +
      F T * gaussianPDFReal 0 1 d₁ * (v / (2 * Real.sqrt T) + Real.sqrt T * σt)) T := by
    refine (((hF.mul ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp T
      hD₁)).sub (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp T hD₂
      ).const_mul K)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp only
        [callPrice_def, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, neg_zero, zero_mul,
          Real.exp_zero, mul_one])).congr_deriv ?_
    have hdens := mul_gaussianPDFReal_dPlus (r := 0) hFT hK hv hT
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, Function.comp_apply] at hdens ⊢
    change F' * cdf (gaussianReal 0 1) d₁ + F T * (gaussianPDFReal 0 1 d₁ * D₁) - K *
      (gaussianPDFReal 0 1 (dMinus (F T) 0 v K T) *
        (D₁ - (σt * Real.sqrt T + v * (1 / (2 * Real.sqrt T))))) = _
    rw [← mul_assoc K, ← hdens]; field_simp [hsT]; ring
  have hexp : HasDerivAt (fun t ↦ Real.exp (-r * t)) (-r * Real.exp (-r * T)) T := by
    simpa [mul_comm] using ((hasDerivAt_id' T).const_mul (-r)).exp
  exact (hexp.mul hcBS).congr_deriv (by ring)

/-- First strike derivative of `blackForwardCallPrice`. -/
theorem hasDerivAt_blackForwardCallPrice_strike {r x₀ T K σx : ℝ} {F : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} (hx₀ : 0 < x₀) (hFT : 0 < F T) (hK : 0 < K) (hT : 0 < T)
    (hv : σ T (Real.log (K / x₀)) ≠ 0) (hσ : HasDerivAt (σ T) σx (Real.log (K / x₀))) :
    let v := σ T (Real.log (K / x₀))
    let d₁ := dPlus (F T) 0 v K T; let d₂ := dMinus (F T) 0 v K T
    HasDerivAt (blackForwardCallPrice r F σ x₀ T) (Real.exp (-r * T) * (-cdf (gaussianReal 0 1)
      d₂ + F T * gaussianPDFReal 0 1 d₁ * (Real.sqrt T / K) * σx)) K := by
  intro v d₁ d₂
  obtain ⟨hd₁, hd₂⟩ := hasDerivAt_dPlus_dMinus_strike hFT hK hT hv
    (by simpa [Function.comp_def] using hσ.comp K (hasDerivAt_log_div_const hx₀.ne' hK.ne'))
  have hcBS : HasDerivAt (fun u ↦ callPrice (F T) 0 (σ T (Real.log (u / x₀))) u T)
      (-cdf (gaussianReal 0 1) d₂ + F T * gaussianPDFReal 0 1 d₁ * (Real.sqrt T / K) * σx) K := by
    refine (((((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp K hd₁
      ).const_mul (F T)).sub ((hasDerivAt_id' K).mul
        ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp K hd₂))
      ).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp only [callPrice_def,
        Pi.sub_apply, Pi.mul_apply, Function.comp_apply, neg_zero, zero_mul, Real.exp_zero,
        mul_one])).congr_deriv ?_
    have hdens := mul_gaussianPDFReal_dPlus (r := 0) hFT hK hv hT
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, Function.comp_apply, one_mul, d₁, d₂,
      v] at hdens ⊢
    rw [← mul_assoc K, ← hdens, dMinus_def]; field_simp [hK.ne', hv, (Real.sqrt_pos.mpr hT).ne']
    ring
  exact hcBS.const_mul (Real.exp (-r * T))

/-- Second strike derivative of `blackForwardCallPrice`. -/
theorem hasDerivAt_deriv_blackForwardCallPrice_strike {r x₀ T K σxx : ℝ} {F : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {σx : ℝ → ℝ} (hx₀ : 0 < x₀) (hFT : 0 < F T) (hK : 0 < K) (hT : 0 < T)
    (hv : σ T (Real.log (K / x₀)) ≠ 0)
    (hσ_nhds : ∀ᶠ y in 𝓝 (Real.log (K / x₀)), HasDerivAt (σ T) (σx y) y)
    (hσx : HasDerivAt σx σxx (Real.log (K / x₀))) :
    let v := σ T (Real.log (K / x₀)); let d₁ := dPlus (F T) 0 v K T
    let d₂ := dMinus (F T) 0 v K T; let x := Real.log (K / x₀)
    HasDerivAt (deriv (blackForwardCallPrice r F σ x₀ T))
      (Real.exp (-r * T) * (F T * gaussianPDFReal 0 1 d₁ / K ^ 2) *
        (1 / (v * Real.sqrt T) + (2 * d₁ / v - Real.sqrt T) * σx x +
          Real.sqrt T * d₁ * d₂ / v * σx x ^ 2 + Real.sqrt T * σxx)) K := by
  intro v d₁ d₂ x; have hlog := hasDerivAt_log_div_const hx₀.ne' hK.ne'
  have hσK : HasDerivAt (fun u ↦ σ T (Real.log (u / x₀))) (σx x * K⁻¹) K := by
    simpa [Function.comp_def] using hσ_nhds.self_of_nhds.comp K hlog
  have hev_deriv : deriv (blackForwardCallPrice r F σ x₀ T) =ᶠ[𝓝 K] fun u ↦ Real.exp (-r * T) *
      (-cdf (gaussianReal 0 1) (dMinus (F T) 0 (σ T (Real.log (u / x₀))) u T) + F T *
        gaussianPDFReal 0 1 (dPlus (F T) 0 (σ T (Real.log (u / x₀))) u T) *
        (Real.sqrt T / u) * σx (Real.log (u / x₀))) := by
    filter_upwards [Ioi_mem_nhds hK, hσK.continuousAt.eventually_ne hv,
      hlog.continuousAt.eventually hσ_nhds] with u hu hvu hσu
    exact (hasDerivAt_blackForwardCallPrice_strike hx₀ hFT hu hT hvu hσu).deriv
  obtain ⟨hd₁, hd₂⟩ := hasDerivAt_dPlus_dMinus_strike hFT hK hT hv hσK
  have hn₁ : HasDerivAt (fun u ↦ gaussianPDFReal 0 1 (dPlus (F T) 0 (σ T (Real.log (u / x₀))) u T))
      ((-d₁ * gaussianPDFReal 0 1 d₁) * (-(1 / Real.sqrt T + d₂ * σx x) / (K * v))) K := by
    have hpdf := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 d₁
    simp only [sub_zero, NNReal.coe_one, div_one] at hpdf
    simpa [Function.comp_def] using hpdf.comp K hd₁
  have hσx_u : HasDerivAt (fun u ↦ Real.sqrt T / u * σx (Real.log (u / x₀)))
      ((-Real.sqrt T / K ^ 2) * σx x + (Real.sqrt T / K) * (σxx * K⁻¹)) K := by
    refine ((((hasDerivAt_id' K).inv hK.ne').const_mul (Real.sqrt T)).mul (by
      simpa [Function.comp_def] using hσx.comp K hlog)).congr_deriv ?_
    dsimp only [x]; simp only [Pi.inv_apply, div_eq_mul_inv]; ring
  refine ((((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp K hd₂).neg.add
    ((hn₁.const_mul (F T)).mul hσx_u)).const_mul (Real.exp (-r * T)) |>.congr_of_eventuallyEq
      (hev_deriv.mono fun u hu ↦ by rw [hu]; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
        Function.comp_apply, div_eq_mul_inv]; ring)).congr_deriv ?_
  have hdens := mul_gaussianPDFReal_dPlus (r := 0) hFT hK hv hT
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hdens; dsimp only [d₁, d₂, v, x] at *
  rw [show gaussianPDFReal 0 1 (dMinus (F T) 0 (σ T (Real.log (K / x₀))) K T) = F T *
    gaussianPDFReal 0 1 (dPlus (F T) 0 (σ T (Real.log (K / x₀))) K T) / K by
    rw [hdens]; field_simp [hK.ne']]
  field_simp [hK.ne', hv, (Real.sqrt_pos.mpr hT).ne']; ring

/-- Repaired Black implied-volatility Dupire formula (`eq:app_lv-vol`, L834–849). -/
theorem blackImpliedVol_meanRevDupire_repaired {k r x₀ T K σt σxx : ℝ} {θ F : ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {σx : ℝ → ℝ} (hx₀ : 0 < x₀) (hFT : 0 < F T) (hK : 0 < K) (hT : 0 < T)
    (hv : σ T (Real.log (K / x₀)) ≠ 0) (hF : HasDerivAt F (k * (θ T - F T)) T)
    (hσ_t : HasDerivAt (fun t ↦ σ t (Real.log (K / x₀))) σt T)
    (hσ_nhds : ∀ᶠ y in 𝓝 (Real.log (K / x₀)), HasDerivAt (σ T) (σx y) y)
    (hσx : HasDerivAt σx σxx (Real.log (K / x₀))) :
    let C := blackForwardCallPrice r F σ x₀; let x := Real.log (K / x₀); let v := σ T x
    let d₁ := dPlus (F T) 0 v K T; let d₂ := dMinus (F T) 0 v K T
    let n₁ := gaussianPDFReal 0 1 d₁
    let N₁ := k * θ T * (cdf (gaussianReal 0 1) d₁ - cdf (gaussianReal 0 1) d₂)
    let N₂_rep := F T * n₁ *
      (v / (2 * Real.sqrt T) + Real.sqrt T * σt + k * (θ T - K) * Real.sqrt T / K * σx x)
    let D_pref := (F T / 2) * n₁
    let D₁_rep := 1 / (v * Real.sqrt T) + (2 * d₁ / v - Real.sqrt T) * σx x
    let D₂ := Real.sqrt T * d₁ * d₂ / v * σx x ^ 2; let D₃ := Real.sqrt T * σxx
    meanRevDupireLocalVolSq k r θ C T K = (N₁ + N₂_rep) / (D_pref * (D₁_rep + D₂ + D₃)) := by
  intro C x v d₁ d₂ n₁ N₁ N₂_rep D_pref D₁_rep D₂ D₃
  have hnum : k * (θ T - K) * deriv (C T) K + (r + k) * C T K + deriv (fun s ↦ C s K) T =
      Real.exp (-r * T) * (N₁ + N₂_rep) := by
    rw [(hasDerivAt_blackForwardCallPrice_time (r := r) hFT hK hT hv hF hσ_t).deriv,
      (hasDerivAt_blackForwardCallPrice_strike (r := r) hx₀ hFT hK hT hv
        hσ_nhds.self_of_nhds).deriv]
    simp only [C, blackForwardCallPrice_apply, callPrice_def, neg_zero, zero_mul, Real.exp_zero,
      mul_one, N₁, N₂_rep, n₁, d₁, d₂, v, x]; ring
  have hden : (1 / 2 : ℝ) * K ^ 2 * deriv (deriv (C T)) K =
      Real.exp (-r * T) * (D_pref * (D₁_rep + D₂ + D₃)) := by
    rw [(hasDerivAt_deriv_blackForwardCallPrice_strike (r := r) hx₀ hFT hK hT hv
      hσ_nhds hσx).deriv]
    dsimp only [D_pref, D₁_rep, D₂, D₃, n₁, d₁, d₂, v, x]; field_simp [hK.ne']
  rw [meanRevDupireLocalVolSq_apply, hnum, hden, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

private lemma erratum_black_eval {c : ℝ} (hc : 0 < c) :
    dPlus 20 0 0.2 20 1 = 0.1 ∧ dMinus 20 0 0.2 20 1 = -0.1 ∧
      (1 / 10 : ℝ) < gaussianPDFReal 0 1 (0.1 : ℝ) ∧
      0 < c * (cdf (gaussianReal 0 1) (0.1 : ℝ) - cdf (gaussianReal 0 1) (-0.1 : ℝ)) := by
  refine ⟨by simp [dPlus_def]; norm_num, by simp [dMinus_def, dPlus_def]; norm_num, ?_, mul_pos hc
    (sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)))⟩
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpi : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hinv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]; exact hpi
  nlinarith [Real.add_one_le_exp (-((0.1 : ℝ) ^ 2 / 2))]

/-- Counterexample for `eq:app_lv-vol` (L845): misplaced vega drift term in `D₁` on linear
implied volatility `σ(T, x) = 0.2 + 0.1 * x`. -/
theorem erratum_app_lv_vol_L845_vega :
    let k : ℝ := 1; let r : ℝ := 0; let x₀ : ℝ := 20; let T : ℝ := 1; let K : ℝ := 20
    let θ : ℝ → ℝ := fun _ ↦ 25; let F : ℝ → ℝ := fun t ↦ 25 - 5 * Real.exp (-(t - 1))
    let σ : ℝ → ℝ → ℝ := fun _ x ↦ 0.2 + 0.1 * x; let C := blackForwardCallPrice r F σ x₀
    let x := Real.log (K / x₀); let v := σ T x; let d₁ := dPlus (F T) 0 v K T
    let d₂ := dMinus (F T) 0 v K T; let n₁ := gaussianPDFReal 0 1 d₁
    let N₁ := k * θ T * (cdf (gaussianReal 0 1) d₁ - cdf (gaussianReal 0 1) d₂)
    let N₂_printed := F T * n₁ * (v / (2 * Real.sqrt T) + Real.sqrt T * 0)
    let D₁_printed := (F T / 2) * n₁ * (1 / (v * Real.sqrt T) +
      (2 * d₁ / v - Real.sqrt T) * 0.1 + k * (θ T - K) * Real.sqrt T / K * 0.1)
    let D₂ := Real.sqrt T * d₁ * d₂ / v * (0.1 : ℝ) ^ 2; let D₃ := Real.sqrt T * 0
    meanRevDupireLocalVolSq k r θ C T K ≠ (N₁ + N₂_printed) / (D₁_printed + D₂ + D₃) := by
  intro k r x₀ T K θ F σ C x v d₁ d₂ n₁ N₁ N₂_printed D₁_printed D₂ D₃
  have hrep := blackImpliedVol_meanRevDupire_repaired (k := k) (r := r) (x₀ := x₀) (T := T)
    (K := K) (σt := 0) (σxx := 0) (θ := θ) (F := F) (σ := σ) (σx := fun _ ↦ 0.1) (by norm_num)
    (by simp [F, T]; norm_num) (by norm_num) (by norm_num) (by simp [K, x₀, σ]; norm_num)
    ((((hasDerivAt_id' T).sub_const 1).neg.exp.const_mul 5).const_sub 25 |>.congr_deriv
      (by simp [F, k, θ, T])) (hasDerivAt_const T _) (Eventually.of_forall fun y ↦
      (((hasDerivAt_id' y).const_mul (0.1 : ℝ)).const_add 0.2).congr_deriv (by ring))
    (hasDerivAt_const _ _)
  have hFT : F T = 20 := by simp [F, T]; norm_num
  have hv : v = 0.2 := by simp [v, σ, x, K, x₀]
  obtain ⟨hd1', hd2', hn1_gt, hN1_pos⟩ := erratum_black_eval (c := 25) (by norm_num)
  have hd1 : d₁ = 0.1 := by simpa [d₁, hFT, K, hv, T] using hd1'
  have hd2 : d₂ = -0.1 := by simpa [d₂, hFT, K, hv, T] using hd2'
  have hn1 : (1 / 10 : ℝ) < n₁ := by simpa [n₁, hd1] using hn1_gt
  have hN1 : 0 < N₁ := by simpa [N₁, k, θ, T, hd1, hd2] using hN1_pos
  have hN2p : N₂_printed = 2 * n₁ := by simp [N₂_printed, hFT, hv, T]; ring
  have hN2r : F T * n₁ * (v / (2 * Real.sqrt T) + Real.sqrt T * 0 +
      k * (θ T - K) * Real.sqrt T / K * 0.1) = 2.5 * n₁ := by simp [hFT, hv, k, θ, T, K]; ring
  have hDr : (F T / 2) * n₁ * (1 / (v * Real.sqrt T) + (2 * d₁ / v - Real.sqrt T) * 0.1 +
      Real.sqrt T * d₁ * d₂ / v * (0.1 : ℝ) ^ 2 + Real.sqrt T * 0) = 9999 / 200 * n₁ := by
    simp [hFT, hv, hd1, hd2, T]; ring
  have hDp : D₁_printed + D₂ + D₃ = (50.25 : ℝ) * n₁ - 1 / 2000 := by
    simp [D₁_printed, D₂, D₃, hFT, hv, hd1, hd2, k, θ, T, K]; ring
  rw [hrep]; dsimp only [N₁, n₁, d₁, d₂, v, x] at *
  exact ne_of_gt ((div_lt_div_of_pos_left (by rw [hN2p]; linarith) (by rw [hDr]; linarith)
    (by rw [hDr, hDp]; linarith)).trans (div_lt_div_of_pos_right (by rw [hN2p, hN2r]; linarith)
    (by rw [hDr]; linarith)))

/-- Counterexample for `eq:app_lv-vol` (L846): omitted prefactor `(F(T)/2) n(d₁)` on `D₃` on
smooth quadratic implied volatility `σ(T, x) = 0.2 + 0.1 * x^2` at `x = 0`. -/
theorem erratum_app_lv_vol_L846_prefactor :
    let k : ℝ := 1; let r : ℝ := 0; let x₀ : ℝ := 20; let T : ℝ := 1; let K : ℝ := 20
    let θ : ℝ → ℝ := fun _ ↦ 20; let F : ℝ → ℝ := fun _ ↦ 20
    let σ : ℝ → ℝ → ℝ := fun _ x ↦ 0.2 + 0.1 * x ^ 2; let C := blackForwardCallPrice r F σ x₀
    let x := Real.log (K / x₀); let v := σ T x; let d₁ := dPlus (F T) 0 v K T
    let d₂ := dMinus (F T) 0 v K T; let n₁ := gaussianPDFReal 0 1 d₁
    let N₁ := k * θ T * (cdf (gaussianReal 0 1) d₁ - cdf (gaussianReal 0 1) d₂)
    let N₂_printed := F T * n₁ * (v / (2 * Real.sqrt T) + Real.sqrt T * 0)
    let D₁_printed := (F T / 2) * n₁ * (1 / (v * Real.sqrt T) +
      (2 * d₁ / v - Real.sqrt T) * 0 + k * (θ T - K) * Real.sqrt T / K * 0)
    let D₂ := Real.sqrt T * d₁ * d₂ / v * (0 : ℝ) ^ 2; let D₃ := Real.sqrt T * (0.2 : ℝ)
    meanRevDupireLocalVolSq k r θ C T K ≠ (N₁ + N₂_printed) / (D₁_printed + D₂ + D₃) := by
  intro k r x₀ T K θ F σ C x v d₁ d₂ n₁ N₁ N₂_printed D₁_printed D₂ D₃
  have hrep := blackImpliedVol_meanRevDupire_repaired (k := k) (r := r) (x₀ := x₀) (T := T)
    (K := K) (σt := 0) (σxx := 0.2) (θ := θ) (F := F) (σ := σ) (σx := fun y ↦ 0.2 * y)
    (by norm_num) (by simp [F]) (by norm_num) (by norm_num) (by simp [K, x₀, σ]; norm_num)
    (by simpa [F, k, θ] using hasDerivAt_const T (20 : ℝ)) (hasDerivAt_const T _)
    (Eventually.of_forall fun y ↦
      (((hasDerivAt_pow 2 y).const_mul (0.1 : ℝ)).const_add 0.2).congr_deriv (by ring))
    (by simpa using (hasDerivAt_id' x).const_mul (0.2 : ℝ))
  have hx0 : x = 0 := by simp [x, K, x₀]
  have hv : v = 0.2 := by simp [v, σ, hx0]
  obtain ⟨hd1', hd2', hn1_gt, hN1_pos⟩ := erratum_black_eval (c := 20) (by norm_num)
  have hd1 : d₁ = 0.1 := by simpa [d₁, F, K, hv, T] using hd1'
  have hd2 : d₂ = -0.1 := by simpa [d₂, F, K, hv, T] using hd2'
  have hn1 : (1 / 10 : ℝ) < n₁ := by simpa [n₁, hd1] using hn1_gt
  have hN1 : 0 < N₁ := by simpa [N₁, k, θ, T, hd1, hd2] using hN1_pos
  have hnum_eq : N₁ + F T * n₁ * (v / (2 * Real.sqrt T) + Real.sqrt T * 0 +
      k * (θ T - K) * Real.sqrt T / K * (0.2 * x)) = N₁ + N₂_printed := by
    rw [hx0]; simp [N₂_printed]
  have hN2p : N₂_printed = 2 * n₁ := by simp [N₂_printed, F, hv, T]; ring
  have hDp : D₁_printed + D₂ + D₃ = 50 * n₁ + 0.2 := by simp [D₁_printed, D₂, D₃, F, hv, T]; ring
  have hDr : (F T / 2) * n₁ * (1 / (v * Real.sqrt T) + (2 * d₁ / v - Real.sqrt T) * (0.2 * x) +
      Real.sqrt T * d₁ * d₂ / v * (0.2 * x) ^ 2 + Real.sqrt T * 0.2) = 52 * n₁ := by
    simp [F, hx0, hv, T]; ring
  rw [hrep]; dsimp only [N₁, n₁, d₁, d₂, v, x] at *; rw [hnum_eq]
  exact ne_of_lt (div_lt_div_of_pos_left (by rw [hN2p]; linarith) (by rw [hDp]; linarith)
    (by rw [hDp, hDr]; linarith))

end BlackImpliedVolDupire

end Papers.arxiv_2608_01479

end
