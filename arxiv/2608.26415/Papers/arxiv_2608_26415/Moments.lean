module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.AxialProfiles

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bifurcation Functions, Weighted Spherical Moments, and Appendices A–B

Bifurcation and consistency functions for full-support and strictly cap-supported axial
equilibria, half-angle Beta/Gamma integral evaluations, weighted spherical moments `A(ρ)`, `B(ρ)`,
`C(ρ)`, singular-weight integrability, and the moment recurrence systems of Appendices A and B on
the round unit sphere `S^d ⊆ ℝ^(d + 1)`, formalized in Lean under standard Lean axioms.

## Main declarations

* **Bifurcation and consistency functions**: `fullSupportDenom`, `fullSupportNumer`,
  `fullSupportCMNorm`, `bifurcationH`, `kappa2`, `fullSupport_consistency_iff`, `capDenom`,
  `capNumer`, `capCMNorm`, `bifurcationF`, `bifurcationG`, `bifurcationG_eq_one_add`,
  `strictSupport_consistency_iff`, `integral_Ioo_sin_half_rpow_mul_cos_half_rpow`,
  `fullSupportCMNorm_neg_one`, `capCMNorm_pi`.
* **Weighted moments and singular-weight integrability**: `invPowWeight`, `momentA`, `momentB`,
  `momentC`, `firstMoment_invPowWeight_zonal`, `generalCenterOfMass_invPowWeight_zonal`,
  `setIntegral_tsupport_ortho_sq_zonal`, `integrable_invPowWeight_fullSupportProfile`,
  `integrable_invPowWeight_strictSupportProfile`.
* **Moment recurrence systems (Appendices A and B)**: `lemma_ABC_fullSupport_system`,
  `lemma_ABC_fullSupport_momentA`, `fullSupport_denom_factor_pos`,
  `fullSupportCMNorm_denom_factor_pos`, `lemma_ABC_strictSupport`,
  `strictSupport_denom_factor_pos`, `capCMNorm_denom_factor_pos`.

## Source correspondence

* `main.tex`, Sections 2.2, 3, 5, 6 and Appendices A–C:
  `\label{eqn:skappa-eta}`–`\label{eqn:HF-rel}`,
  Remark 5.1, `\label{eqn:cs-A}`.

## Formalization Notes

None — note that strict inequality `η < -1` is required in `\label{eqn:A-fs-calc2}` where
`η^2 - 1` appears in the denominator, whereas the linear system `\label{ABC-system-fs}` holds for
all `η ≤ -1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Bifurcation Functions, Consistency Systems, and Half-Angle Beta/Gamma Identities -/

/-- Full-support denominator `∫_0^π (cos θ - η)^(1 / (m - 1)) sin^(d - 1) θ dθ`. -/
def fullSupportDenom (d : ℕ) (m η : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)

/-- Definitional unfolding of `fullSupportDenom`. -/
theorem fullSupportDenom_def (d : ℕ) (m η : ℝ) : fullSupportDenom d m η =
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) := (rfl)

/-- Full-support numerator `∫_0^π (cos θ - η)^(1 / (m - 1)) sin^(d - 1) θ cos θ dθ`. -/
def fullSupportNumer (d : ℕ) (m η : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ

/-- Definitional unfolding of `fullSupportNumer`. -/
theorem fullSupportNumer_def (d : ℕ) (m η : ℝ) : fullSupportNumer d m η =
    ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := (rfl)

/-- Centre-of-mass norm function `s(η)` for full-support axial equilibria. -/
def fullSupportCMNorm (d : ℕ) (m η : ℝ) : ℝ := fullSupportNumer d m η / fullSupportDenom d m η

/-- Definitional unfolding of `fullSupportCMNorm`. -/
theorem fullSupportCMNorm_def (d : ℕ) (m η : ℝ) :
    fullSupportCMNorm d m η = fullSupportNumer d m η / fullSupportDenom d m η := (rfl)

/-- Full-support bifurcation function `H(η)`. -/
def bifurcationH (d : ℕ) (m η : ℝ) : ℝ :=
  ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) * fullSupportNumer d m η *
    fullSupportDenom d m η ^ (m - 2)

/-- Definitional unfolding of `bifurcationH`. -/
theorem bifurcationH_def (d : ℕ) (m η : ℝ) : bifurcationH d m η =
    ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) * fullSupportNumer d m η *
      fullSupportDenom d m η ^ (m - 2) := (rfl)

/-- Second critical interaction strength `κ₂ = H(-1)⁻¹`. -/
def kappa2 (d : ℕ) (m : ℝ) : ℝ := (bifurcationH d m (-1))⁻¹

/-- Definitional unfolding of `kappa2`. -/
theorem kappa2_def (d : ℕ) (m : ℝ) : kappa2 d m = (bifurcationH d m (-1))⁻¹ := (rfl)

/-- Cap-support denominator `∫_0^φ (cos θ - cos φ)^(1 / (m - 1)) sin^(d - 1) θ dθ`. -/
def capDenom (d : ℕ) (m φ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)

/-- Definitional unfolding of `capDenom`. -/
theorem capDenom_def (d : ℕ) (m φ : ℝ) : capDenom d m φ =
    ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) := (rfl)

/-- Cap-support numerator `∫_0^φ (cos θ - cos φ)^(1 / (m - 1)) sin^(d - 1) θ cos θ dθ`. -/
def capNumer (d : ℕ) (m φ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ

/-- Definitional unfolding of `capNumer`. -/
theorem capNumer_def (d : ℕ) (m φ : ℝ) : capNumer d m φ =
    ∫ θ in (0 : ℝ)..φ,
      (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := (rfl)

/-- Centre-of-mass norm function `s(φ)` for strictly cap-supported axial equilibria. -/
def capCMNorm (d : ℕ) (m φ : ℝ) : ℝ := capNumer d m φ / capDenom d m φ

/-- Definitional unfolding of `capCMNorm`. -/
theorem capCMNorm_def (d : ℕ) (m φ : ℝ) :
    capCMNorm d m φ = capNumer d m φ / capDenom d m φ := (rfl)

/-- Strict-support bifurcation function `F(φ)`. -/
def bifurcationF (d : ℕ) (m φ : ℝ) : ℝ :=
  ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) * capNumer d m φ * capDenom d m φ ^ (m - 2)

/-- Definitional unfolding of `bifurcationF`. -/
theorem bifurcationF_def (d : ℕ) (m φ : ℝ) : bifurcationF d m φ =
    ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) * capNumer d m φ *
      capDenom d m φ ^ (m - 2) := (rfl)

/-- Auxiliary derivative-sign function `G(φ)` governing critical points of `bifurcationF`. -/
def bifurcationG (d : ℕ) (m φ : ℝ) : ℝ :=
  Real.sin φ ^ 2 + (Real.cos φ + (m - 2) * capCMNorm d m φ) *
    (capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ)

/-- Definitional unfolding of `bifurcationG`. -/
theorem bifurcationG_def (d : ℕ) (m φ : ℝ) : bifurcationG d m φ =
    Real.sin φ ^ 2 + (Real.cos φ + (m - 2) * capCMNorm d m φ) *
      (capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ) := (rfl)

/-- Expanded polynomial form of `bifurcationG` in powers of `capCMNorm d m φ`. -/
theorem bifurcationG_eq_one_add (d : ℕ) (m φ : ℝ) : bifurcationG d m φ =
    1 + (m - 1) * ((d : ℝ) + 1) * Real.cos φ * capCMNorm d m φ +
      (m - 2) * (1 + (d : ℝ) * (m - 1)) * capCMNorm d m φ ^ 2 := by
  rw [bifurcationG_def]; linear_combination Real.sin_sq_add_cos_sq φ

/-- At `φ = 0`, `bifurcationF d m 0` vanishes. -/
@[simp, grind =]
theorem bifurcationF_zero (d : ℕ) (m : ℝ) : bifurcationF d m 0 = 0 := by
  simp [bifurcationF_def, capNumer_def]

/-- At `φ = π`, `bifurcationF d m π` agrees with `bifurcationH d m (-1)`. -/
theorem bifurcationF_pi_eq_bifurcationH_neg_one (d : ℕ) (m : ℝ) :
    bifurcationF d m Real.pi = bifurcationH d m (-1) := by
  simp [bifurcationF_def, bifurcationH_def, capNumer_def, capDenom_def, fullSupportNumer_def,
    fullSupportDenom_def]

/-- At `φ = π`, `capCMNorm d m π` agrees with `fullSupportCMNorm d m (-1)`. -/
theorem capCMNorm_pi_eq_fullSupportCMNorm_neg_one (d : ℕ) (m : ℝ) :
    capCMNorm d m Real.pi = fullSupportCMNorm d m (-1) := by
  simp [capCMNorm_def, fullSupportCMNorm_def, capNumer_def, capDenom_def, fullSupportNumer_def,
    fullSupportDenom_def]

/-- Reciprocal identity `(bifurcationF d m π)⁻¹ = kappa2 d m`. -/
theorem inv_bifurcationF_pi_eq_kappa2 (d : ℕ) (m : ℝ) :
    (bifurcationF d m Real.pi)⁻¹ = kappa2 d m := by
  rw [bifurcationF_pi_eq_bifurcationH_neg_one, kappa2_def]

private theorem intervalIntegral_pos_of_pos_on_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hpos : ∀ θ ∈ Ioo a b, 0 < f θ) :
    0 < ∫ θ in a..b, f θ := by
  have hnn : ∀ θ ∈ Ioc a b, 0 ≤ f θ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have : (𝓝[Ioo a θ] θ).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ right_mem_Icc.mpr hab.le)
      exact ge_of_tendsto ((hfc θ (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hpos y hy).le)
    · exact (hpos θ ⟨hθ.1, hlt⟩).le
  exact intervalIntegral.integral_pos hab hfc hnn
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos _ ⟨by linarith, by linarith⟩⟩

private theorem cap_weighted_integral_pos (d : ℕ) {m b c : ℝ} (hm : 1 < m)
    (hb : b ∈ Ioc 0 Real.pi) (hc : c ≤ Real.cos b) {w : ℝ → ℝ} (hwc : Continuous w)
    (hw : ∀ θ ∈ Ioo 0 b, 0 < w θ) :
    0 < ∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * w θ := by
  have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
  refine intervalIntegral_pos_of_pos_on_Ioo hb.1
    ((((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hm1).mul
      (Real.continuous_sin.pow _)).mul hwc).continuousOn fun θ hθ ↦ ?_
  have hcos : Real.cos b < Real.cos θ :=
    Real.strictAntiOn_cos ⟨hθ.1.le, (hθ.2.trans_le hb.2).le⟩ ⟨hb.1.le, hb.2⟩ hθ.2
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (pow_pos (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans_le hb.2⟩) _)) (hw θ hθ)

private theorem cos_weighted_refl_pos (d : ℕ) {m a c : ℝ} (hm : 1 < m)
    (ha : a ∈ Ico 0 (Real.pi / 2)) (hc : c ≤ -Real.cos a) :
    0 < ∫ θ in a..(Real.pi - a),
      (Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := by
  have hm1 : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  let g : ℝ → ℝ := fun θ ↦ (Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ
  let g' : ℝ → ℝ :=
    fun θ ↦ -((-Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ)
  have hg : Continuous g :=
    (((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hm1.le).mul
      (Real.continuous_sin.pow _)).mul Real.continuous_cos
  have hg' : Continuous g' :=
    ((((Real.continuous_cos.neg.sub continuous_const).rpow_const fun _ ↦ Or.inr hm1.le).mul
      (Real.continuous_sin.pow _)).mul Real.continuous_cos).neg
  change 0 < ∫ θ in a..(Real.pi - a), g θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hrefl : ∫ θ in (Real.pi / 2)..(Real.pi - a), g θ = ∫ θ in a..(Real.pi / 2), g' θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left g Real.pi (a := a) (b := Real.pi / 2)
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [g, g', Real.cos_pi_sub, Real.sin_pi_sub]; ring
  rw [hrefl, ← intervalIntegral.integral_add (hg.intervalIntegrable _ _)
    (hg'.intervalIntegrable _ _)]
  refine intervalIntegral_pos_of_pos_on_Ioo ha.2 (hg.add hg').continuousOn fun θ hθ ↦ ?_
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, hθ.1, Real.pi_pos], hθ.2⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [ha.1, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hcos_lt_a : Real.cos θ < Real.cos a :=
    Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩
      ⟨by linarith [ha.1, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
  have hrpow : (-Real.cos θ - c) ^ (1 / (m - 1)) < (Real.cos θ - c) ^ (1 / (m - 1)) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hm1
  change 0 < g θ + g' θ; dsimp only [g, g']
  rw [show (Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ +
      -((-Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) =
    ((Real.cos θ - c) ^ (1 / (m - 1)) - (-Real.cos θ - c) ^ (1 / (m - 1))) *
      Real.sin θ ^ (d - 1) * Real.cos θ by ring]
  exact mul_pos (mul_pos (sub_pos.mpr hrpow) (pow_pos hsin_pos _)) hcos_pos

private theorem denom_sub_numer_pos (d : ℕ) {m b c : ℝ} (hm : 1 < m) (hb : b ∈ Ioc 0 Real.pi)
    (hc : c ≤ Real.cos b) :
    (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) <
      ∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) := by
  rw [← sub_pos]
  have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
  let f₁ : ℝ → ℝ := fun θ ↦ (Real.cos θ - c) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hc1 : Continuous f₁ :=
    ((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hm1).mul
      (Real.continuous_sin.pow _)
  have hc2 : Continuous (fun θ ↦ f₁ θ * Real.cos θ) := hc1.mul Real.continuous_cos
  change 0 < (∫ θ in (0 : ℝ)..b, f₁ θ) - ∫ θ in (0 : ℝ)..b, f₁ θ * Real.cos θ
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    show (fun θ ↦ f₁ θ - f₁ θ * Real.cos θ) = fun θ ↦ f₁ θ * (1 - Real.cos θ) by ext; ring]
  refine cap_weighted_integral_pos d hm hb hc (continuous_const.sub Real.continuous_cos)
    fun θ hθ ↦ sub_pos.mpr ?_
  exact Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hθ.1.le, hθ.2.le.trans hb.2⟩ hθ.1

/-- Strict positivity of `fullSupportDenom d m η` for `1 < m` and `η ≤ -1`. -/
theorem fullSupportDenom_pos (d : ℕ) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < fullSupportDenom d m η := by
  simpa [fullSupportDenom_def] using cap_weighted_integral_pos d hm ⟨Real.pi_pos, le_rfl⟩
    (by rwa [Real.cos_pi]) continuous_const fun _ _ ↦ one_pos

/-- Strict positivity of `fullSupportNumer d m η` for `1 < m` and `η ≤ -1`. -/
theorem fullSupportNumer_pos (d : ℕ) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < fullSupportNumer d m η := by
  simpa [fullSupportNumer_def] using
    cos_weighted_refl_pos d hm ⟨le_rfl, by positivity⟩ (by simpa using hη)

/-- Strict positivity of `fullSupportCMNorm d m η` for `1 < m` and `η ≤ -1`. -/
theorem fullSupportCMNorm_pos (d : ℕ) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < fullSupportCMNorm d m η :=
  div_pos (fullSupportNumer_pos d hm hη) (fullSupportDenom_pos d hm hη)

/-- Upper bound `fullSupportCMNorm d m η < 1` for `1 < m` and `η ≤ -1`. -/
theorem fullSupportCMNorm_lt_one (d : ℕ) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    fullSupportCMNorm d m η < 1 :=
  (div_lt_one (fullSupportDenom_pos d hm hη)).mpr
    (denom_sub_numer_pos d hm ⟨Real.pi_pos, le_rfl⟩ (by rwa [Real.cos_pi]))

/-- Strict positivity of `bifurcationH d m η` for `1 ≤ d`, `1 < m`, and `η ≤ -1`. -/
theorem bifurcationH_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    0 < bifurcationH d m η := by
  rw [bifurcationH_def]
  exact mul_pos (mul_pos (mul_pos (div_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos (Metric.unitSphereArea_pos hd) _)) (fullSupportNumer_pos d hm hη))
    (Real.rpow_pos_of_pos (fullSupportDenom_pos d hm hη) _)

/-- Strict positivity of `kappa2 d m` for `1 ≤ d` and `1 < m`. -/
theorem kappa2_pos {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) : 0 < kappa2 d m :=
  inv_pos.mpr (bifurcationH_pos hd hm le_rfl)

/-- Strict positivity of `capDenom d m φ` for `1 < m` and `φ ∈ (0, π)`. -/
theorem capDenom_pos (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < capDenom d m φ := by
  simpa [capDenom_def] using cap_weighted_integral_pos d hm ⟨hφ.1, hφ.2.le⟩ le_rfl
    continuous_const fun _ _ ↦ one_pos

/-- Strict positivity of `capNumer d m φ` for `1 < m` and `φ ∈ (0, π)`. -/
theorem capNumer_pos (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < capNumer d m φ := by
  rw [capNumer_def]
  rcases le_or_gt φ (Real.pi / 2) with hle | hgt
  · exact cap_weighted_integral_pos d hm ⟨hφ.1, hφ.2.le⟩ le_rfl Real.continuous_cos fun θ hθ ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_le hle⟩
  · have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
    have hg : Continuous (fun θ ↦
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) :=
      (((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hm1).mul
        (Real.continuous_sin.pow _)).mul Real.continuous_cos
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi - φ)
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hcos_neg : Real.cos φ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hφ.2, Real.pi_pos])
    have hpos1 : 0 < ∫ θ in (0 : ℝ)..(Real.pi - φ),
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ :=
      cap_weighted_integral_pos d hm ⟨sub_pos.mpr hφ.2, by linarith [hφ.1]⟩
        (by rw [Real.cos_pi_sub]; linarith) Real.continuous_cos fun θ hθ ↦
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hgt]⟩
    have hpos2 : 0 < ∫ θ in (Real.pi - φ)..φ,
        (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := by
      simpa only [sub_sub_cancel] using cos_weighted_refl_pos d (a := Real.pi - φ)
        (c := Real.cos φ) hm ⟨by linarith [hφ.2], by linarith [hgt]⟩
        (by rw [Real.cos_pi_sub, neg_neg])
    exact add_pos hpos1 hpos2

/-- Strict positivity of `capCMNorm d m φ` for `1 < m` and `φ ∈ (0, π)`. -/
theorem capCMNorm_pos (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < capCMNorm d m φ := div_pos (capNumer_pos d hm hφ) (capDenom_pos d hm hφ)

/-- Strict lower bound `cos φ < capCMNorm d m φ` for `1 < m` and `φ ∈ (0, π)`. -/
theorem cos_lt_capCMNorm (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    Real.cos φ < capCMNorm d m φ := by
  rw [capCMNorm_def, lt_div_iff₀ (capDenom_pos d hm hφ), ← sub_pos, capNumer_def, capDenom_def]
  have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
  let f₁ : ℝ → ℝ := fun θ ↦ (Real.cos θ - Real.cos φ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hc1 : Continuous f₁ :=
    ((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hm1).mul
      (Real.continuous_sin.pow _)
  have hc2 : Continuous (fun θ ↦ f₁ θ * Real.cos θ) := hc1.mul Real.continuous_cos
  have hc3 : Continuous (fun θ ↦ Real.cos φ * f₁ θ) := continuous_const.mul hc1
  change 0 < (∫ θ in (0 : ℝ)..φ, f₁ θ * Real.cos θ) - Real.cos φ * ∫ θ in (0 : ℝ)..φ, f₁ θ
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
    show (fun θ ↦ f₁ θ * Real.cos θ - Real.cos φ * f₁ θ) =
      fun θ ↦ f₁ θ * (Real.cos θ - Real.cos φ) by ext; ring]
  exact cap_weighted_integral_pos d hm ⟨hφ.1, hφ.2.le⟩ le_rfl
    (Real.continuous_cos.sub continuous_const) fun θ hθ ↦ sub_pos.mpr
      (Real.strictAntiOn_cos ⟨hθ.1.le, (hθ.2.trans hφ.2).le⟩ ⟨hφ.1.le, hφ.2.le⟩ hθ.2)

/-- Strict upper bound `capCMNorm d m φ < 1` for `1 < m` and `φ ∈ (0, π)`. -/
theorem capCMNorm_lt_one (d : ℕ) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    capCMNorm d m φ < 1 :=
  (div_lt_one (capDenom_pos d hm hφ)).mpr (denom_sub_numer_pos d hm ⟨hφ.1, hφ.2.le⟩ le_rfl)

/-- Strict positivity of `bifurcationF d m φ` for `1 ≤ d`, `1 < m`, and `φ ∈ (0, π)`. -/
theorem bifurcationF_pos {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m) (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < bifurcationF d m φ := by
  rw [bifurcationF_def]
  exact mul_pos (mul_pos (mul_pos (div_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos (Metric.unitSphereArea_pos hd) _)) (capNumer_pos d hm hφ))
    (Real.rpow_pos_of_pos (capDenom_pos d hm hφ) _)

private theorem consistency_algebra_iff {A D N m κ s : ℝ} (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s)
    (hA : 0 < A) (hD : 0 < D) :
    (A * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * D = 1 ∧
        A * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * N = s) ↔
      s = N / D ∧ κ⁻¹ = ((m - 1) / m) * A ^ (m - 1) * N * D ^ (m - 2) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hc_pos : 0 < (m - 1) * κ * s / m := div_pos (mul_pos (mul_pos hm1 hκ) hs) hm0
  have hAD : 0 < A * D := mul_pos hA hD
  have hA1 : 0 < A ^ (m - 1) := Real.rpow_pos_of_pos hA _
  have hD1 : 0 < D ^ (m - 1) := Real.rpow_pos_of_pos hD _
  have hD_pow : D ^ (m - 2) = D⁻¹ * D ^ (m - 1) := by
    rw [show m - 2 = -1 + (m - 1) by ring, Real.rpow_add hD, Real.rpow_neg_one]
  have h1_iff : A * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * D = 1 ↔
      (m - 1) * κ * s / m = (A * D) ^ (-(m - 1)) := by
    refine ⟨fun h1 ↦ ?_, fun hc ↦ ?_⟩
    · have hr : ((m - 1) * κ * s / m) ^ (1 / (m - 1)) = (A * D)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by linarith)
      calc (m - 1) * κ * s / m = (((m - 1) * κ * s / m) ^ (1 / (m - 1))) ^ (m - 1) := by
            rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hm1.ne', Real.rpow_one]
        _ = (A * D) ^ (-(m - 1)) := by rw [hr, Real.inv_rpow hAD.le, Real.rpow_neg hAD.le]
    · rw [hc, ← Real.rpow_mul hAD.le, show -(m - 1) * (1 / (m - 1)) = -1 by field_simp [hm1.ne'],
        Real.rpow_neg_one]
      field_simp [hA.ne', hD.ne']
  constructor
  · rintro ⟨h1, hs_eq⟩
    have hratio : A * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) = 1 / D :=
      eq_one_div_of_mul_eq_one_left (by linarith)
    have hs_val : s = N / D := by rw [← hs_eq, hratio]; ring
    have hc := h1_iff.mp h1
    rw [hs_val, Real.mul_rpow hA.le hD.le, Real.rpow_neg hA.le, Real.rpow_neg hD.le] at hc
    exact ⟨hs_val, by
      rw [hD_pow]; field_simp [hm0.ne', hm1.ne', hκ.ne', hD.ne', hA1.ne', hD1.ne'] at hc ⊢
      linarith⟩
  · rintro ⟨hs_val, hκ_inv⟩
    have h1 : A * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * D = 1 := by
      rw [h1_iff, hs_val, Real.mul_rpow hA.le hD.le, Real.rpow_neg hA.le, Real.rpow_neg hD.le]
      rw [hD_pow] at hκ_inv
      field_simp [hm0.ne', hm1.ne', hκ.ne', hD.ne', hA1.ne', hD1.ne'] at hκ_inv ⊢; linarith
    have hratio : A * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) = 1 / D :=
      eq_one_div_of_mul_eq_one_left (by linarith)
    exact ⟨h1, by rw [hratio, hs_val]; ring⟩

/-- Equivalence between the full-support axial consistency integral system and the scalar
equations `s = fullSupportCMNorm d m η` and `κ⁻¹ = bifurcationH d m η`. -/
theorem fullSupport_consistency_iff {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η ≤ -1) :
    (Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
          fullSupportDenom d m η = 1 ∧
        Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
          fullSupportNumer d m η = s) ↔
      s = fullSupportCMNorm d m η ∧ κ⁻¹ = bifurcationH d m η :=
  consistency_algebra_iff hm hκ hs (Metric.unitSphereArea_pos hd) (fullSupportDenom_pos d hm hη)

/-- When `κ⁻¹ = bifurcationH d m η`, `fullSupportProfile` with `s = fullSupportCMNorm d m η` is a
canonical equilibrium. -/
theorem isCanonicalEquilibrium_fullSupport_of_bifurcationH {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hη : η ≤ -1) (x₀ : UnitSphere d) (hH : κ⁻¹ = bifurcationH d m η) :
    IsCanonicalEquilibrium d m κ (fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀)
      (-κ * fullSupportCMNorm d m η * η) := by
  have hs := fullSupportCMNorm_pos d hm hη
  obtain ⟨h1, hs_eq⟩ := (fullSupport_consistency_iff hd hm hκ hs hη).mpr ⟨rfl, hH⟩
  exact isCanonicalEquilibrium_fullSupportProfile hd hm hκ hs hη x₀ h1 hs_eq

/-- Centre of mass of `fullSupportProfile` along the `bifurcationH` branch. -/
theorem centerOfMass_fullSupport_of_bifurcationH {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hη : η ≤ -1) (x₀ : UnitSphere d) (hH : κ⁻¹ = bifurcationH d m η) :
    centerOfMass d (fullSupportProfile d m κ (fullSupportCMNorm d m η) η x₀) =
      fullSupportCMNorm d m η • (x₀ : AmbientSpace d) := by
  have hs := fullSupportCMNorm_pos d hm hη
  obtain ⟨_, hs_eq⟩ := (fullSupport_consistency_iff hd hm hκ hs hη).mpr ⟨rfl, hH⟩
  exact centerOfMass_fullSupportProfile hd hm hκ.le hs.le hη x₀ hs_eq

/-- Equivalence between the strict-support axial consistency integral system and the scalar
equations `s = capCMNorm d m φ` and `κ⁻¹ = bifurcationF d m φ`. -/
theorem strictSupport_consistency_iff {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) :
    (Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1 ∧
        Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) ↔
      s = capCMNorm d m φ ∧ κ⁻¹ = bifurcationF d m φ :=
  consistency_algebra_iff hm hκ hs (Metric.unitSphereArea_pos hd) (capDenom_pos d hm hφ)

/-- When `κ⁻¹ = bifurcationF d m φ`, `strictSupportProfile` with `s = capCMNorm d m φ` is a
canonical equilibrium. -/
theorem isCanonicalEquilibrium_strictSupport_of_bifurcationF {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (hF : κ⁻¹ = bifurcationF d m φ) :
    IsCanonicalEquilibrium d m κ (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀)
      (-κ * capCMNorm d m φ * Real.cos φ) := by
  have hs := capCMNorm_pos d hm hφ
  obtain ⟨h1, hs_eq⟩ := (strictSupport_consistency_iff hd hm hκ hs hφ).mpr ⟨rfl, hF⟩
  exact isCanonicalEquilibrium_strictSupportProfile hd hm hκ hs ⟨hφ.1.le, hφ.2.le⟩ x₀ h1 hs_eq

/-- Centre of mass of `strictSupportProfile` along the `bifurcationF` branch. -/
theorem centerOfMass_strictSupport_of_bifurcationF {d : ℕ} (hd : 1 ≤ d) {m κ φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d) (hF : κ⁻¹ = bifurcationF d m φ) :
    centerOfMass d (strictSupportProfile d m κ (capCMNorm d m φ) φ x₀) =
      capCMNorm d m φ • (x₀ : AmbientSpace d) := by
  have hs := capCMNorm_pos d hm hφ
  obtain ⟨_, hs_eq⟩ := (strictSupport_consistency_iff hd hm hκ hs hφ).mpr ⟨rfl, hF⟩
  exact centerOfMass_strictSupportProfile hd hm hκ.le hs.le ⟨hφ.1.le, hφ.2.le⟩ x₀ hs_eq

private theorem hasDerivAt_sin_half_sq (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ 2) (Real.sin (θ / 2) * Real.cos (θ / 2)) θ := by
  refine ((((hasDerivAt_id θ).div_const 2).sin).fun_pow 2).congr_deriv ?_
  simp only [id_eq]; push_cast; ring

private theorem sin_half_sq_image_Ioo :
    (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) '' Ioo 0 Real.pi = Ioo 0 1 := by
  ext z; constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hs : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
    have hlt : Real.sin (θ / 2) < 1 := Real.sin_pi_div_two ▸ Real.strictMonoOn_sin
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by linarith [hθ.2] : θ / 2 < Real.pi / 2)
    exact ⟨sq_pos_of_pos hs, by nlinarith⟩
  · intro hz
    have hsq_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
    have hsq_lt : Real.sqrt z < 1 := (Real.sqrt_lt_sqrt hz.1.le hz.2).trans_eq Real.sqrt_one
    refine ⟨2 * Real.arcsin (Real.sqrt z), ⟨by linarith [Real.arcsin_pos.mpr hsq_pos],
      by linarith [Real.arcsin_lt_pi_div_two.mpr hsq_lt]⟩, ?_⟩
    dsimp only; rw [mul_div_cancel_left₀ _ two_ne_zero,
      Real.sin_arcsin (by linarith) hsq_lt.le, Real.sq_sqrt hz.1.le]

private theorem sin_half_sq_injOn_Ioo :
    InjOn (fun θ : ℝ ↦ Real.sin (θ / 2) ^ 2) (Ioo 0 Real.pi) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
  have hs1 : 0 < Real.sin (θ₁ / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ₁.1], by linarith [hθ₁.2, Real.pi_pos]⟩
  have hs2 : 0 < Real.sin (θ₂ / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ₂.1], by linarith [hθ₂.2, Real.pi_pos]⟩
  linarith [Real.strictMonoOn_sin.injOn ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2]⟩
    ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2]⟩ ((sq_eq_sq₀ hs1.le hs2.le).mp heq)]

private theorem sin_half_jacobian_eq {a b θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    |Real.sin (θ / 2) * Real.cos (θ / 2)| •
        ((Real.sin (θ / 2) ^ 2) ^ ((a + 1) / 2 - 1) *
          (1 - Real.sin (θ / 2) ^ 2) ^ ((b + 1) / 2 - 1)) =
      Real.sin (θ / 2) ^ a * Real.cos (θ / 2) ^ b := by
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have h1_sub : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
    linear_combination -(Real.sin_sq_add_cos_sq (θ / 2))
  rw [smul_eq_mul, abs_of_pos (mul_pos hs hc), h1_sub, ← Real.rpow_natCast (Real.sin (θ / 2)) 2,
    ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hs.le, ← Real.rpow_mul hc.le]
  calc (Real.sin (θ / 2) * Real.cos (θ / 2)) *
        (Real.sin (θ / 2) ^ ((2 : ℕ) * ((a + 1) / 2 - 1)) *
          Real.cos (θ / 2) ^ ((2 : ℕ) * ((b + 1) / 2 - 1)))
      = (Real.sin (θ / 2) ^ ((2 : ℕ) * ((a + 1) / 2 - 1)) * Real.sin (θ / 2)) *
          (Real.cos (θ / 2) ^ ((2 : ℕ) * ((b + 1) / 2 - 1)) * Real.cos (θ / 2)) := by ring
    _ = Real.sin (θ / 2) ^ a * Real.cos (θ / 2) ^ b := by
        rw [← Real.rpow_add_one hs.ne', ← Real.rpow_add_one hc.ne', Nat.cast_ofNat]
        congr 2 <;> ring

private theorem integrableOn_sin_half_rpow_mul_cos_half_rpow {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) : IntegrableOn (fun θ : ℝ ↦ Real.sin (θ / 2) ^ a * Real.cos (θ / 2) ^ b)
      (Ioo 0 Real.pi) volume := by
  have hbeta : IntegrableOn
      (fun z : ℝ ↦ z ^ ((a + 1) / 2 - 1) * (1 - z) ^ ((b + 1) / 2 - 1)) (Ioo 0 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
  rw [← sin_half_sq_image_Ioo,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (hasDerivAt_sin_half_sq θ).hasDerivWithinAt) sin_half_sq_injOn_Ioo] at hbeta
  exact hbeta.congr_fun (fun _ hθ ↦ sin_half_jacobian_eq hθ) measurableSet_Ioo

/-- Half-angle Beta/Gamma integral identity on `(0, π)` for `a > -1` and `b > -1`. -/
theorem integral_Ioo_sin_half_rpow_mul_cos_half_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ θ in Ioo 0 Real.pi, Real.sin (θ / 2) ^ a * Real.cos (θ / 2) ^ b =
      (Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2)) / Real.Gamma ((a + b + 2) / 2) := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := (a + 1) / 2) (b := (b + 1) / 2)
    (by linarith) (by linarith)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← sin_half_sq_image_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (hasDerivAt_sin_half_sq θ).hasDerivWithinAt) sin_half_sq_injOn_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun _ hθ ↦ sin_half_jacobian_eq hθ)] at hbeta
  rw [hbeta, ProbabilityTheory.beta, show (a + 1) / 2 + (b + 1) / 2 = (a + b + 2) / 2 by ring]

private theorem one_add_cos_rpow_mul_sin_pow_eq {d : ℕ} (hd : 1 ≤ d) (q : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) :
    (1 + Real.cos θ) ^ q * Real.sin θ ^ (d - 1) =
      (2 : ℝ) ^ (q + (d : ℝ) - 1) *
        (Real.sin (θ / 2) ^ ((d : ℝ) - 1) * Real.cos (θ / 2) ^ (2 * q + (d : ℝ) - 1)) := by
  have h1c : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  rw [h1c, hs2, Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast (Real.cos (θ / 2)) 2,
    ← Real.rpow_mul hc.le, mul_pow, mul_pow, ← Real.rpow_natCast (2 : ℝ) (d - 1),
    ← Real.rpow_natCast (Real.sin (θ / 2)) (d - 1),
    ← Real.rpow_natCast (Real.cos (θ / 2)) (d - 1), hd_sub, Nat.cast_ofNat]
  calc ((2 : ℝ) ^ q * Real.cos (θ / 2) ^ (2 * q)) *
        ((2 : ℝ) ^ ((d : ℝ) - 1) * Real.sin (θ / 2) ^ ((d : ℝ) - 1) *
          Real.cos (θ / 2) ^ ((d : ℝ) - 1))
      = ((2 : ℝ) ^ q * (2 : ℝ) ^ ((d : ℝ) - 1)) *
          (Real.sin (θ / 2) ^ ((d : ℝ) - 1) *
            (Real.cos (θ / 2) ^ (2 * q) * Real.cos (θ / 2) ^ ((d : ℝ) - 1))) := by ring
    _ = (2 : ℝ) ^ (q + (d : ℝ) - 1) *
          (Real.sin (θ / 2) ^ ((d : ℝ) - 1) * Real.cos (θ / 2) ^ (2 * q + (d : ℝ) - 1)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add hc,
          show q + ((d : ℝ) - 1) = q + (d : ℝ) - 1 by ring,
          show 2 * q + ((d : ℝ) - 1) = 2 * q + (d : ℝ) - 1 by ring]

/-- Explicit critical value `fullSupportCMNorm d m (-1) = 1 / (1 + d (m - 1))` for `1 ≤ d` and
`1 < m`. -/
theorem fullSupportCMNorm_neg_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    fullSupportCMNorm d m (-1) = 1 / (1 + (d : ℝ) * (m - 1)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos := fullSupportDenom_pos d hm le_rfl
  let p : ℝ := 1 / (m - 1)
  have hp_pos : 0 < p := one_div_pos.mpr hm1
  let f₁ : ℝ → ℝ := fun θ ↦ (Real.cos θ - (-1)) ^ p * Real.sin θ ^ (d - 1)
  have hc1 : Continuous f₁ :=
    ((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le).mul
      (Real.continuous_sin.pow _)
  have hc2 : Continuous (fun θ ↦ f₁ θ * Real.cos θ) := hc1.mul Real.continuous_cos
  have hadd : fullSupportNumer d m (-1) + fullSupportDenom d m (-1) =
      ∫ θ in Ioo 0 Real.pi, (1 + Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1) := by
    rw [fullSupportNumer_def, fullSupportDenom_def]
    change (∫ θ in (0 : ℝ)..Real.pi, f₁ θ * Real.cos θ) + (∫ θ in (0 : ℝ)..Real.pi, f₁ θ) = _
    rw [← intervalIntegral.integral_add (hc2.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have h1c : 0 < 1 + Real.cos θ := by
      have h := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
      rw [Real.cos_pi] at h; linarith
    dsimp only [f₁]
    rw [sub_neg_eq_add, add_comm (Real.cos θ) 1, Real.rpow_add_one h1c.ne']; ring
  have hhalf_eval (q : ℝ) (hq : 0 < q) :
      ∫ θ in Ioo 0 Real.pi, (1 + Real.cos θ) ^ q * Real.sin θ ^ (d - 1) =
        (2 : ℝ) ^ (q + (d : ℝ) - 1) *
          ProbabilityTheory.beta ((d : ℝ) / 2) (q + (d : ℝ) / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
        (fun _ hθ ↦ one_add_cos_rpow_mul_sin_pow_eq hd q hθ), integral_const_mul,
      integral_Ioo_sin_half_rpow_mul_cos_half_rpow (by linarith) (by linarith),
      ProbabilityTheory.beta, show ((d : ℝ) - 1 + 1) / 2 = (d : ℝ) / 2 by ring,
      show (2 * q + (d : ℝ) - 1 + 1) / 2 = q + (d : ℝ) / 2 by ring,
      show ((d : ℝ) - 1 + (2 * q + (d : ℝ) - 1) + 2) / 2 =
        (d : ℝ) / 2 + (q + (d : ℝ) / 2) by ring]
  have hden_eq : fullSupportDenom d m (-1) =
      (2 : ℝ) ^ (p + (d : ℝ) - 1) * ProbabilityTheory.beta ((d : ℝ) / 2) (p + (d : ℝ) / 2) := by
    rw [fullSupportDenom_def, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, ← hhalf_eval p hp_pos]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
      rw [sub_neg_eq_add, add_comm (Real.cos θ) 1]
  have hsum_eq := hadd.trans (hhalf_eval (p + 1) (by linarith))
  have hbeta_step : ProbabilityTheory.beta ((d : ℝ) / 2) (p + 1 + (d : ℝ) / 2) =
      ((p + (d : ℝ) / 2) / (p + (d : ℝ))) *
        ProbabilityTheory.beta ((d : ℝ) / 2) (p + (d : ℝ) / 2) := by
    rw [ProbabilityTheory.beta_comm, show p + 1 + (d : ℝ) / 2 = (p + (d : ℝ) / 2) + 1 by ring,
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity),
      ProbabilityTheory.beta_comm, show p + (d : ℝ) / 2 + (d : ℝ) / 2 = p + (d : ℝ) by ring]
  have hpow2 : (2 : ℝ) ^ (p + 1 + (d : ℝ) - 1) = 2 * (2 : ℝ) ^ (p + (d : ℝ) - 1) := by
    rw [show p + 1 + (d : ℝ) - 1 = 1 + (p + (d : ℝ) - 1) by ring, Real.rpow_add two_pos,
      Real.rpow_one]
  rw [hpow2, hbeta_step, show 2 * (2 : ℝ) ^ (p + (d : ℝ) - 1) *
        ((p + (d : ℝ) / 2) / (p + (d : ℝ)) *
          ProbabilityTheory.beta ((d : ℝ) / 2) (p + (d : ℝ) / 2)) =
      (2 * ((p + (d : ℝ) / 2) / (p + (d : ℝ)))) * ((2 : ℝ) ^ (p + (d : ℝ) - 1) *
        ProbabilityTheory.beta ((d : ℝ) / 2) (p + (d : ℝ) / 2)) by ring, ← hden_eq] at hsum_eq
  have hratio : fullSupportCMNorm d m (-1) + 1 = 2 * ((p + (d : ℝ) / 2) / (p + (d : ℝ))) := by
    rw [fullSupportCMNorm_def, div_add_one hden_pos.ne', hsum_eq,
      mul_div_cancel_right₀ _ hden_pos.ne']
  have hp_def : p = 1 / (m - 1) := rfl
  have hpd_pos : 0 < p + (d : ℝ) := by positivity
  have h1dm_pos : 0 < 1 + (d : ℝ) * (m - 1) := by positivity
  rw [show fullSupportCMNorm d m (-1) = 2 * ((p + (d : ℝ) / 2) / (p + (d : ℝ))) - 1 by linarith,
    hp_def]
  field_simp [hm1.ne', hpd_pos.ne', h1dm_pos.ne']; ring

/-- Explicit endpoint value `capCMNorm d m π = 1 / (1 + d (m - 1))` for `1 ≤ d` and `1 < m`. -/
theorem capCMNorm_pi {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    capCMNorm d m Real.pi = 1 / (1 + (d : ℝ) * (m - 1)) := by
  rw [capCMNorm_pi_eq_fullSupportCMNorm_neg_one, fullSupportCMNorm_neg_one hd hm]

/-! ### 2. Weighted Spherical Moments and Singular-Weight Integrability -/

/-- Support-restricted singular weight `1_{tsupport ρ}(x) ρ(x)^(2 - m)` on `UnitSphere d`. -/
def invPowWeight (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) : UnitSphere d → ℝ :=
  (tsupport ρ).indicator fun x ↦ ρ x ^ (2 - m)

/-- Definitional unfolding of `invPowWeight`. -/
theorem invPowWeight_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    invPowWeight d m ρ = (tsupport ρ).indicator fun x ↦ ρ x ^ (2 - m) := (rfl)

/-- Zeroth weighted moment `A(ρ) = ∫_{tsupport ρ} ρ(x)^(2 - m) dS(x)`. -/
def momentA (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) : ℝ :=
  ∫ x in tsupport ρ, ρ x ^ (2 - m) ∂sphereMeasure d

/-- Definitional unfolding of `momentA`. -/
theorem momentA_def (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    momentA d m ρ = ∫ x in tsupport ρ, ρ x ^ (2 - m) ∂sphereMeasure d := (rfl)

/-- First axial weighted moment `B(ρ) = ∫_{tsupport ρ} ρ(x)^(2 - m) ⟪x₀, x⟫ dS(x)`. -/
def momentB (d : ℕ) (m : ℝ) (x₀ : UnitSphere d) (ρ : UnitSphere d → ℝ) : ℝ :=
  ∫ x in tsupport ρ, ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫
    ∂sphereMeasure d

/-- Definitional unfolding of `momentB`. -/
theorem momentB_def (d : ℕ) (m : ℝ) (x₀ : UnitSphere d) (ρ : UnitSphere d → ℝ) :
    momentB d m x₀ ρ = ∫ x in tsupport ρ,
      ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d := (rfl)

/-- Second axial weighted moment `C(ρ) = ∫_{tsupport ρ} ρ(x)^(2 - m) ⟪x₀, x⟫^2 dS(x)`. -/
def momentC (d : ℕ) (m : ℝ) (x₀ : UnitSphere d) (ρ : UnitSphere d → ℝ) : ℝ :=
  ∫ x in tsupport ρ, ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2
    ∂sphereMeasure d

/-- Definitional unfolding of `momentC`. -/
theorem momentC_def (d : ℕ) (m : ℝ) (x₀ : UnitSphere d) (ρ : UnitSphere d → ℝ) :
    momentC d m x₀ ρ = ∫ x in tsupport ρ,
      ρ x ^ (2 - m) * ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d := (rfl)

/-- The sphere integral of `invPowWeight d m ρ` equals `momentA d m ρ`. -/
theorem integral_invPowWeight_eq_momentA (d : ℕ) (m : ℝ) (ρ : UnitSphere d → ℝ) :
    ∫ x, invPowWeight d m ρ x ∂sphereMeasure d = momentA d m ρ := by
  rw [invPowWeight_def, integral_indicator (isClosed_tsupport ρ).measurableSet, momentA_def]

private theorem invPowWeight_comp_sphereEquiv_of_eq {d : ℕ} (m : ℝ) {ρ : UnitSphere d → ℝ}
    (R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d) (hR : ∀ x, ρ (R.sphereEquiv 1 x) = ρ x)
    (x : UnitSphere d) : invPowWeight d m ρ (R.sphereEquiv 1 x) = invPowWeight d m ρ x := by
  have hfun : (⇑(R.sphereEquiv 1) : UnitSphere d → UnitSphere d) = ⇑(R.sphereHomeomorph 1) := by
    ext y; simp
  have hsupp : (R.sphereHomeomorph 1) ⁻¹' Function.support ρ = Function.support ρ := by
    ext y; rw [mem_preimage, ← hfun, Function.mem_support, hR y, Function.mem_support]
  have htsupp : R.sphereEquiv 1 x ∈ tsupport ρ ↔ x ∈ tsupport ρ := by
    change x ∈ (R.sphereEquiv 1) ⁻¹' closure (Function.support ρ) ↔
      x ∈ closure (Function.support ρ)
    rw [hfun, (R.sphereHomeomorph 1).preimage_closure, hsupp]
  rw [invPowWeight_def]
  by_cases hx : x ∈ tsupport ρ
  · rw [indicator_of_mem (htsupp.mpr hx), indicator_of_mem hx, hR x]
  · rw [indicator_of_notMem (mt htsupp.mp hx), indicator_of_notMem hx]

private theorem exists_linearIsometryEquiv_fix_pole {d : ℕ} (x₀ x y : UnitSphere d)
    (hxy : ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ =
      ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫) :
    ∃ R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d,
      R (x₀ : AmbientSpace d) = (x₀ : AmbientSpace d) ∧
        R (x : AmbientSpace d) = (y : AmbientSpace d) := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨LinearIsometryEquiv.refl ℝ (AmbientSpace d), rfl, rfl⟩
  · let w : AmbientSpace d := (x : AmbientSpace d) - (y : AmbientSpace d)
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hc ↦ hne (Subtype.ext hc))
    let u : UnitSphere d := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hnw.le,
        inv_mul_cancel₀ hnw.ne']⟩
    have hu_orth : ⟪(u : AmbientSpace d), (x₀ : AmbientSpace d)⟫ = 0 := by
      change ⟪‖w‖⁻¹ • w, (x₀ : AmbientSpace d)⟫ = 0
      rw [real_inner_smul_left, inner_sub_left,
        real_inner_comm (x₀ : AmbientSpace d) (x : AmbientSpace d),
        real_inner_comm (x₀ : AmbientSpace d) (y : AmbientSpace d), hxy, sub_self, mul_zero]
    refine ⟨reflectOrthogonal u, reflectOrthogonal_apply_of_ortho u hu_orth, ?_⟩
    rw [reflectOrthogonal_apply]
    have hwx : 2 * ⟪w, (x : AmbientSpace d)⟫ = ‖w‖ ^ 2 := by
      rw [inner_sub_left, inner_self_unitSphere,
        real_inner_comm (x : AmbientSpace d) (y : AmbientSpace d)]
      dsimp only [w]; rw [norm_sub_sq_unitSphere x y]; ring
    have hsmul :
        (2 * ⟪(u : AmbientSpace d), (x : AmbientSpace d)⟫) • (u : AmbientSpace d) = w := by
      change (2 * ⟪‖w‖⁻¹ • w, (x : AmbientSpace d)⟫) • (‖w‖⁻¹ • w) = w
      rw [real_inner_smul_left, smul_smul,
        show 2 * (‖w‖⁻¹ * ⟪w, (x : AmbientSpace d)⟫) * ‖w‖⁻¹ =
          (2 * ⟪w, (x : AmbientSpace d)⟫) / ‖w‖ ^ 2 by ring,
        hwx, div_self (pow_ne_zero 2 hnw.ne'), one_smul]
    rw [hsmul, sub_sub_cancel]

private theorem invPowWeight_zonal_eq {d : ℕ} (m : ℝ) (x₀ : UnitSphere d) {ρ : UnitSphere d → ℝ}
    {g : ℝ → ℝ} (hρ : ∀ x : UnitSphere d, ρ x = g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) :
    ∃ h : ℝ → ℝ, ∀ x : UnitSphere d,
      invPowWeight d m ρ x = h ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
  classical
  refine ⟨fun z ↦ if hz : ∃ y : UnitSphere d, ⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫ = z
      then invPowWeight d m ρ hz.choose else 0, fun x ↦ ?_⟩
  dsimp only; split_ifs with hz
  · obtain ⟨R, hRx₀, hRxy⟩ :=
      exists_linearIsometryEquiv_fix_pole x₀ x hz.choose hz.choose_spec.symm
    have hRρ : ∀ z : UnitSphere d, ρ (R.sphereEquiv 1 z) = ρ z := fun z ↦ by
      rw [hρ, hρ, LinearIsometryEquiv.coe_sphereEquiv_apply]
      conv_lhs => rw [← hRx₀]
      rw [R.inner_map_map]
    have hRx_eq : R.sphereEquiv 1 x = hz.choose := Subtype.ext (by simpa using hRxy)
    rw [← hRx_eq, invPowWeight_comp_sphereEquiv_of_eq m R hRρ]
  · exact (hz ⟨x, rfl⟩).elim

/-- Axial first moment of `invPowWeight d m ρ` when `ρ` is zonal around `x₀` and `invPowWeight` is
integrable. -/
theorem firstMoment_invPowWeight_zonal {d : ℕ} (m : ℝ) (x₀ : UnitSphere d) {ρ : UnitSphere d → ℝ}
    {g : ℝ → ℝ} (hρ : ∀ x : UnitSphere d, ρ x = g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
    (hint : Integrable (invPowWeight d m ρ) (sphereMeasure d)) :
    firstMoment d (invPowWeight d m ρ) = momentB d m x₀ ρ • (x₀ : AmbientSpace d) := by
  obtain ⟨h, hh⟩ := invPowWeight_zonal_eq m x₀ hρ
  have hfun : invPowWeight d m ρ =
      fun x : UnitSphere d ↦ h ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := funext hh
  rw [hfun, firstMoment_zonal x₀ (hfun ▸ hint)]; congr 1; simp_rw [← hh]
  rw [invPowWeight_def, momentB_def, ← integral_indicator (isClosed_tsupport ρ).measurableSet]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ tsupport ρ <;> simp [hx])

/-- Normalized centre of mass of `invPowWeight d m ρ` when `ρ` is zonal around `x₀` and
`invPowWeight` is integrable. -/
theorem generalCenterOfMass_invPowWeight_zonal {d : ℕ} (m : ℝ) (x₀ : UnitSphere d)
    {ρ : UnitSphere d → ℝ} {g : ℝ → ℝ}
    (hρ : ∀ x : UnitSphere d, ρ x = g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
    (hint : Integrable (invPowWeight d m ρ) (sphereMeasure d)) :
    generalCenterOfMass d (invPowWeight d m ρ) =
      (momentB d m x₀ ρ / momentA d m ρ) • (x₀ : AmbientSpace d) := by
  rw [generalCenterOfMass_def, integral_invPowWeight_eq_momentA,
    firstMoment_invPowWeight_zonal m x₀ hρ hint, smul_smul, inv_mul_eq_div]

/-- Spherical Parseval identity for orthogonal second moments of `ρ^(2 - m)` when `ρ` is zonal
around `x₀` (`d ≥ 1`) and `⟪x₀, x₁⟫ = 0`. -/
theorem setIntegral_tsupport_ortho_sq_zonal {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (x₀ x₁ : UnitSphere d)
    {ρ : UnitSphere d → ℝ} {g : ℝ → ℝ}
    (hρ : ∀ x : UnitSphere d, ρ x = g ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫)
    (hint : Integrable (invPowWeight d m ρ) (sphereMeasure d))
    (horth : ⟪(x₀ : AmbientSpace d), (x₁ : AmbientSpace d)⟫ = 0) :
    ∫ x in tsupport ρ, ρ x ^ (2 - m) * ⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2
        ∂sphereMeasure d = (momentA d m ρ - momentC d m x₀ ρ) / (d : ℝ) := by
  have hcard : Module.finrank ℝ (AmbientSpace d) = Fintype.card (Fin (d + 1)) := by
    rw [finrank_ambientSpace, Fintype.card_fin]
  have hon : Orthonormal ℝ
      (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ (x₀ : AmbientSpace d)) :=
    ⟨fun _ ↦ norm_coe_unitSphere x₀, fun i j hij ↦ False.elim (hij (Subtype.ext
      (by simp [mem_singleton_iff.mp i.2, mem_singleton_iff.mp j.2])))⟩
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hon
  have hb0' : b 0 = (x₀ : AmbientSpace d) := hb0 0 (mem_singleton 0)
  have hint_sq (u : AmbientSpace d) :
      Integrable (fun x : UnitSphere d ↦ invPowWeight d m ρ x * ⟪u, (x : AmbientSpace d)⟫ ^ 2)
        (sphereMeasure d) := by
    refine (hint.norm.const_mul (‖u‖ ^ 2)).mono' (hint.aestronglyMeasurable.mul
      ((continuous_const.inner continuous_subtype_val).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hcs : |⟪u, (x : AmbientSpace d)⟫| ≤ ‖u‖ :=
      (abs_real_inner_le_norm u (x : AmbientSpace d)).trans_eq
        (by rw [norm_coe_unitSphere, mul_one])
    have hsq : ⟪u, (x : AmbientSpace d)⟫ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪u, (x : AmbientSpace d)⟫, hcs]
    change ‖invPowWeight d m ρ x * ⟪u, (x : AmbientSpace d)⟫ ^ 2‖ ≤
      ‖u‖ ^ 2 * ‖invPowWeight d m ρ x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs (invPowWeight d m ρ x), abs_mul,
      abs_of_nonneg (sq_nonneg ⟪u, (x : AmbientSpace d)⟫), mul_comm]
    exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  have hrewrite (u : AmbientSpace d) :
      ∫ x in tsupport ρ, ρ x ^ (2 - m) * ⟪u, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
        ∫ x, invPowWeight d m ρ x * ⟪u, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d := by
    rw [invPowWeight_def, ← integral_indicator (isClosed_tsupport ρ).measurableSet]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ tsupport ρ <;> simp [hx])
  have hbi_eq (i : Fin (d + 1)) (hi : i ≠ 0) :
      ∫ x, invPowWeight d m ρ x * ⟪b i, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
        ∫ x, invPowWeight d m ρ x * ⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2
          ∂sphereMeasure d := by
    let u_i : UnitSphere d := ⟨b i, by rw [mem_sphere_zero_iff_norm, b.norm_eq_one i]⟩
    have hu_orth : ⟪(x₀ : AmbientSpace d), (u_i : AmbientSpace d)⟫ = 0 := by
      change ⟪(x₀ : AmbientSpace d), b i⟫ = 0; rw [← hb0']; exact b.orthonormal.2 hi.symm
    obtain ⟨R, hRx₀, hRx₁⟩ :=
      exists_linearIsometryEquiv_fix_pole x₀ x₁ u_i (horth.trans hu_orth.symm)
    have hRρ : ∀ y, ρ (R.sphereEquiv 1 y) = ρ y := fun y ↦ by
      rw [hρ, hρ, LinearIsometryEquiv.coe_sphereEquiv_apply]
      conv_lhs => rw [← hRx₀]
      rw [R.inner_map_map]
    rw [← (measurePreserving_sphereEquiv R).integral_comp (measurableEmbedding_sphereEquiv R)
      (fun y : UnitSphere d ↦ invPowWeight d m ρ y * ⟪b i, (y : AmbientSpace d)⟫ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change invPowWeight d m ρ (R.sphereEquiv 1 x) *
        ⟪(u_i : AmbientSpace d), (R.sphereEquiv 1 x : AmbientSpace d)⟫ ^ 2 = _
    rw [invPowWeight_comp_sphereEquiv_of_eq m R hRρ, LinearIsometryEquiv.coe_sphereEquiv_apply,
      ← hRx₁, R.inner_map_map]
  have hsum : ∑ i : Fin (d + 1),
        ∫ x, invPowWeight d m ρ x * ⟪b i, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
      momentA d m ρ := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_sq (b i), ← integral_invPowWeight_eq_momentA]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← Finset.mul_sum]
    have hparseval : ∑ i : Fin (d + 1), ⟪b i, (x : AmbientSpace d)⟫ ^ 2 = 1 := by
      simpa [real_inner_comm, norm_coe_unitSphere] using b.sum_sq_inner_right (x : AmbientSpace d)
    rw [hparseval, mul_one]
  rw [Fin.sum_univ_succ, hb0'] at hsum
  have hsucc : ∀ i : Fin d,
      ∫ x, invPowWeight d m ρ x * ⟪b i.succ, (x : AmbientSpace d)⟫ ^ 2 ∂sphereMeasure d =
        ∫ x, invPowWeight d m ρ x * ⟪(x₁ : AmbientSpace d), (x : AmbientSpace d)⟫ ^ 2
          ∂sphereMeasure d := fun i ↦ hbi_eq i.succ (Fin.succ_ne_zero i)
  simp_rw [hsucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [← hrewrite (x₀ : AmbientSpace d), ← momentC_def, ← hrewrite (x₁ : AmbientSpace d)] at hsum
  exact eq_div_of_mul_eq (Nat.cast_pos.mpr (by omega)).ne' (by linarith)

private theorem momentA_pos_of_gt_inner {d : ℕ} {m : ℝ} {ρ : UnitSphere d → ℝ}
    (x₀ : UnitSphere d) {c : ℝ} (hc : c < 1) (hnn : ∀ x, 0 ≤ ρ x)
    (hint : Integrable (invPowWeight d m ρ) (sphereMeasure d))
    (hpos : ∀ x : UnitSphere d, c < ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ →
      invPowWeight d m ρ x ≠ 0) : 0 < momentA d m ρ := by
  rw [← integral_invPowWeight_eq_momentA, integral_pos_iff_support_of_nonneg]
  · let U : Set (UnitSphere d) := {x | c < ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫}
    have hU : IsOpen U :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    exact (hU.measure_pos (sphereMeasure d) ⟨x₀, by simpa [U] using hc⟩).trans_le
      (measure_mono fun x hx ↦ hpos x hx)
  · exact fun x ↦ indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (hnn y) _) x
  · exact hint

/-- Integrability of the singular colatitude kernel
`(cos θ - η)^((2 - m) / (m - 1)) sin^(d - 1) θ` on `(0, π)` for `2 ≤ d`, `1 < m`, `η ≤ -1`. -/
theorem integrableOn_fullSupport_invPow_kernel {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η ≤ -1) :
    IntegrableOn (fun θ : ℝ ↦ (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1))
      (Ioo 0 Real.pi) volume := by
  rcases lt_or_eq_of_le hη with hlt | rfl
  · refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
    refine (ContinuousOn.rpow_const
      (Real.continuous_cos.continuousOn.sub continuousOn_const) fun θ _ ↦ Or.inl ?_).mul
      (Real.continuous_sin.pow _).continuousOn
    exact (by linarith [Real.neg_one_le_cos θ] : Real.cos θ - η ≠ 0)
  · let q : ℝ := (2 - m) / (m - 1)
    have hd_ge : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    have h2q : -1 < 2 * q + (d : ℝ) - 1 := by
      have hq_eq : 2 * q = 2 / (m - 1) - 2 := by
        have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
        dsimp only [q]; field_simp [hm1]; ring
      linarith [div_pos two_pos (sub_pos.mpr hm)]
    have hhalf : IntegrableOn
        (fun θ : ℝ ↦ (2 : ℝ) ^ (q + (d : ℝ) - 1) *
          (Real.sin (θ / 2) ^ ((d : ℝ) - 1) * Real.cos (θ / 2) ^ (2 * q + (d : ℝ) - 1)))
        (Ioo 0 Real.pi) volume :=
      (integrableOn_sin_half_rpow_mul_cos_half_rpow (by linarith) h2q).const_mul _
    refine hhalf.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
    dsimp only; rw [sub_neg_eq_add, add_comm (Real.cos θ) 1,
      ← one_add_cos_rpow_mul_sin_pow_eq (by omega) q hθ]

private theorem invPowWeight_fullSupportProfile_eq {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) (x₀ x : UnitSphere d) :
    invPowWeight d m (fullSupportProfile d m κ s η x₀) x =
      ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η) ^ ((2 - m) / (m - 1)) := by
  have hfac : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ.le) hs.le) (by linarith)
  have hz : 0 ≤ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η := by
    linarith [(inner_unitSphere_mem_Icc x₀ x).1]
  rw [invPowWeight_def, tsupport_fullSupportProfile hd hm hκ hs hη x₀, indicator_univ,
    fullSupportProfile_eq_inner, ← Real.rpow_mul (mul_nonneg hfac hz),
    show 1 / (m - 1) * (2 - m) = (2 - m) / (m - 1) by ring, Real.mul_rpow hfac hz]

private theorem setIntegral_fullSupportProfile_invPow_mul {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d) {P : ℝ → ℝ}
    (hP : Measurable P) :
    ∫ x in tsupport (fullSupportProfile d m κ s η x₀),
        fullSupportProfile d m κ s η x₀ x ^ (2 - m) *
          P ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * P (Real.cos θ) := by
  have hmeas : Measurable (fun z : ℝ ↦
      ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) * (z - η) ^ ((2 - m) / (m - 1)) * P z) :=
    (measurable_const.mul ((measurable_id.sub measurable_const).pow_const _)).mul hP
  rw [tsupport_fullSupportProfile hd hm hκ hs hη x₀, Measure.restrict_univ]
  have heq : (fun x : UnitSphere d ↦ fullSupportProfile d m κ s η x₀ x ^ (2 - m) *
        P ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫) =
      fun x : UnitSphere d ↦ ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - η) ^ ((2 - m) / (m - 1)) *
        P ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ := by
    ext x
    have h := invPowWeight_fullSupportProfile_eq hd hm hκ hs hη x₀ x
    rw [invPowWeight_def, tsupport_fullSupportProfile hd hm hκ hs hη x₀, indicator_univ] at h
    rw [h]
  rw [heq, integral_sphereMeasure_zonal hd x₀ hmeas.aestronglyMeasurable,
    mul_assoc (Metric.unitSphereArea d)]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Integrability of `invPowWeight` for `fullSupportProfile` when `2 ≤ d`, `1 < m`, `0 < κ`,
`0 < s`, and `η ≤ -1`. -/
theorem integrable_invPowWeight_fullSupportProfile {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d) :
    Integrable (invPowWeight d m (fullSupportProfile d m κ s η x₀)) (sphereMeasure d) := by
  have hd1 : 1 ≤ d := by omega
  have hmeas : Measurable (fun z : ℝ ↦
      ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) * (z - η) ^ ((2 - m) / (m - 1))) :=
    measurable_const.mul ((measurable_id.sub measurable_const).pow_const _)
  rw [funext (invPowWeight_fullSupportProfile_eq hd1 hm hκ hs hη x₀),
    integrable_sphereMeasure_zonal_iff hd1 x₀ hmeas.aestronglyMeasurable, IntegrableOn]
  simpa only [mul_assoc] using (integrableOn_fullSupport_invPow_kernel hd hm hη).const_mul
    (((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)))

/-- Colatitude integral formula for `momentA` of `fullSupportProfile`. -/
theorem momentA_fullSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d) :
    momentA d m (fullSupportProfile d m κ s η x₀) =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) := by
  simpa [momentA_def] using
    setIntegral_fullSupportProfile_invPow_mul hd hm hκ hs hη x₀ (P := fun _ ↦ 1) measurable_const

/-- Colatitude integral formula for `momentB` of `fullSupportProfile`. -/
theorem momentB_fullSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d) :
    momentB d m x₀ (fullSupportProfile d m κ s η x₀) =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ := by
  simpa [momentB_def] using
    setIntegral_fullSupportProfile_invPow_mul hd hm hκ hs hη x₀ (P := id) measurable_id

/-- Colatitude integral formula for `momentC` of `fullSupportProfile`. -/
theorem momentC_fullSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d) :
    momentC d m x₀ (fullSupportProfile d m κ s η x₀) =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 := by
  simpa [momentC_def] using setIntegral_fullSupportProfile_invPow_mul hd hm hκ hs hη x₀
    (P := fun z ↦ z ^ 2) (measurable_id.pow_const 2)

/-- Strict positivity of `momentA` for `fullSupportProfile` when `2 ≤ d`. -/
theorem momentA_fullSupportProfile_pos {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d) :
    0 < momentA d m (fullSupportProfile d m κ s η x₀) :=
  momentA_pos_of_gt_inner x₀ zero_lt_one (fullSupportProfile_nonneg hm hκ.le hs.le hη x₀)
    (integrable_invPowWeight_fullSupportProfile hd hm hκ hs hη x₀) fun x hx ↦ by
      rw [invPowWeight_fullSupportProfile_eq (by omega) hm hκ hs hη x₀]
      have hfac : 0 < (m - 1) * κ * s / m :=
        div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
      exact (mul_pos (Real.rpow_pos_of_pos hfac _) (Real.rpow_pos_of_pos (by linarith) _)).ne'

/-- Integrability of the singular cap kernel
`(cos θ - cos φ)^((2 - m) / (m - 1)) sin^(d - 1) θ` on `(0, φ)` for `1 < m` and `φ ∈ (0, π)`. -/
theorem integrableOn_strictSupport_invPow_kernel (d : ℕ) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    IntegrableOn
      (fun θ : ℝ ↦ (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1))
      (Ioo 0 φ) volume := by
  let q : ℝ := (2 - m) / (m - 1)
  have hq_gt : -1 < q := by
    have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
    have hq_eq : q = 1 / (m - 1) - 1 := by dsimp only [q]; field_simp [hm1]; ring
    linarith [one_div_pos.mpr (sub_pos.mpr hm)]
  rcases le_or_gt 0 q with hq_nn | hq_neg
  · refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
    exact (((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hq_nn).mul
      (Real.continuous_sin.pow _)).continuousOn
  · let m₀ : ℝ := min (Real.sin (φ / 2)) (Real.sin φ)
    have hm₀_pos : 0 < m₀ := lt_min
      (Real.sin_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩)
      (Real.sin_pos_of_mem_Ioo hφ)
    let c : ℝ := 2 * m₀ * (1 / Real.pi)
    have hc_pos : 0 < c := by positivity
    have hrpow_int : IntervalIntegrable (fun θ : ℝ ↦ (φ - θ) ^ q) volume 0 φ := by
      have h :=
        (intervalIntegral.intervalIntegrable_rpow' hq_gt (a := 0) (b := φ)).comp_sub_left φ
      simpa only [sub_self, sub_zero] using h.symm
    have hdom : IntegrableOn (fun θ : ℝ ↦ c ^ q * (φ - θ) ^ q) (Ioo 0 φ) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.1.le).mp hrpow_int).const_mul (c ^ q)
    refine hdom.mono' (((Real.continuous_cos.sub continuous_const).measurable.pow_const q).mul
      (Real.continuous_sin.pow _).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hsin_sum : m₀ ≤ Real.sin ((φ + θ) / 2) := by
      rcases le_or_gt ((φ + θ) / 2) (Real.pi / 2) with hle | hgt
      · exact (min_le_left _ _).trans (Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hθ.1, hle]⟩
          ⟨by linarith [hφ.1, hθ.1, Real.pi_pos], hle⟩ (by linarith [hθ.1]))
      · have hsub := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hφ.2, Real.pi_pos], by linarith [hθ.2, hgt]⟩
          ⟨by linarith [hθ.2, hφ.2, Real.pi_pos], by linarith [hgt]⟩
          (show Real.pi - φ ≤ Real.pi - (φ + θ) / 2 by linarith [hθ.2])
        rw [Real.sin_pi_sub, Real.sin_pi_sub] at hsub
        exact (min_le_right _ _).trans hsub
    have hsin_diff : (1 / Real.pi) * (φ - θ) ≤ Real.sin ((φ - θ) / 2) := by
      linarith [Real.mul_le_sin (x := (φ - θ) / 2) (by linarith [hθ.2])
          (by linarith [hθ.1, hφ.2]),
        show 2 / Real.pi * ((φ - θ) / 2) = (1 / Real.pi) * (φ - θ) by ring]
    have hcos_ge : c * (φ - θ) ≤ Real.cos θ - Real.cos φ := by
      rw [Real.cos_sub_cos, show (θ + φ) / 2 = (φ + θ) / 2 by ring,
        show (θ - φ) / 2 = -((φ - θ) / 2) by ring, Real.sin_neg]
      have h1 := mul_le_mul hsin_sum hsin_diff
        (mul_nonneg (by positivity) (sub_nonneg.mpr hθ.2.le)) (hm₀_pos.le.trans hsin_sum)
      dsimp only [c]; linarith
    have hcφ_pos : 0 < c * (φ - θ) := mul_pos hc_pos (sub_pos.mpr hθ.2)
    have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans hφ.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hcφ_pos.le.trans hcos_ge) _)
      (pow_nonneg hsin_θ.le _))]
    calc (Real.cos θ - Real.cos φ) ^ q * Real.sin θ ^ (d - 1)
        ≤ (Real.cos θ - Real.cos φ) ^ q * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hsin_θ.le (Real.sin_le_one θ))
            (Real.rpow_nonneg (hcφ_pos.le.trans hcos_ge) _)
      _ ≤ (c * (φ - θ)) ^ q := by
          rw [mul_one]; exact Real.rpow_le_rpow_of_nonpos hcφ_pos hcos_ge hq_neg.le
      _ = c ^ q * (φ - θ) ^ q := Real.mul_rpow hc_pos.le (sub_pos.mpr hθ.2).le

private theorem invPowWeight_strictSupportProfile_eq {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioc 0 Real.pi) (x₀ x : UnitSphere d) :
    invPowWeight d m (strictSupportProfile d m κ s φ x₀) x =
      (closedCap x₀ φ).indicator (fun y ↦
        ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
          (⟪(x₀ : AmbientSpace d), (y : AmbientSpace d)⟫ - Real.cos φ) ^
            ((2 - m) / (m - 1))) x := by
  have hfac : 0 ≤ (m - 1) * κ * s / m :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ.le) hs.le) (by linarith)
  rw [invPowWeight_def, tsupport_strictSupportProfile hd hm hκ hs hφ x₀]
  by_cases hx : x ∈ closedCap x₀ φ
  · have hle : colatitude x₀ x ≤ φ := hx
    rw [indicator_of_mem hx, indicator_of_mem hx, strictSupportProfile_def,
      ite_eq_left_iff.mpr fun h ↦ (h hle).elim, cos_colatitude]
    have hz : 0 ≤ ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - Real.cos φ :=
      sub_nonneg.mpr ((mem_closedCap_iff_cos_le ⟨hφ.1.le, hφ.2⟩).mp hx)
    rw [← Real.rpow_mul (mul_nonneg hfac hz),
      show 1 / (m - 1) * (2 - m) = (2 - m) / (m - 1) by ring, Real.mul_rpow hfac hz]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

private theorem setIntegral_strictSupportProfile_invPow_mul {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioc 0 Real.pi) (x₀ : UnitSphere d)
    {P : ℝ → ℝ} (hP : Measurable P) :
    ∫ x in tsupport (strictSupportProfile d m κ s φ x₀),
        strictSupportProfile d m κ s φ x₀ x ^ (2 - m) *
          P ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..φ,
          (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) *
            P (Real.cos θ) := by
  have hmeas : Measurable (fun z : ℝ ↦ ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
      (z - Real.cos φ) ^ ((2 - m) / (m - 1)) * P z) :=
    (measurable_const.mul ((measurable_id.sub measurable_const).pow_const _)).mul hP
  rw [tsupport_strictSupportProfile hd hm hκ hs hφ x₀]
  have hcongr : ∫ x in closedCap x₀ φ,
        strictSupportProfile d m κ s φ x₀ x ^ (2 - m) *
          P ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d =
      ∫ x in closedCap x₀ φ, ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        (⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ - Real.cos φ) ^ ((2 - m) / (m - 1)) *
        P ⟪(x₀ : AmbientSpace d), (x : AmbientSpace d)⟫ ∂sphereMeasure d := by
    refine setIntegral_congr_fun (measurableSet_closedCap x₀ φ) fun x hx ↦ ?_
    have h := invPowWeight_strictSupportProfile_eq hd hm hκ hs hφ x₀ x
    rw [invPowWeight_def, tsupport_strictSupportProfile hd hm hκ hs hφ x₀,
      indicator_of_mem hx, indicator_of_mem hx] at h
    change strictSupportProfile d m κ s φ x₀ x ^ (2 - m) * _ = _; rw [h]
  rw [hcongr, setIntegral_closedCap_zonal hd x₀ ⟨hφ.1.le, hφ.2⟩ hmeas.aestronglyMeasurable,
    mul_assoc (Metric.unitSphereArea d)]
  congr 1; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Integrability of `invPowWeight` for `strictSupportProfile` when `1 ≤ d`, `1 < m`, `0 < κ`,
`0 < s`, and `φ ∈ (0, π)`. -/
theorem integrable_invPowWeight_strictSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ}
    (hm : 1 < m) (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d) :
    Integrable (invPowWeight d m (strictSupportProfile d m κ s φ x₀)) (sphereMeasure d) := by
  have hmeas : Measurable (fun z : ℝ ↦ ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
      (z - Real.cos φ) ^ ((2 - m) / (m - 1))) :=
    measurable_const.mul ((measurable_id.sub measurable_const).pow_const _)
  rw [funext (invPowWeight_strictSupportProfile_eq hd hm hκ hs ⟨hφ.1, hφ.2.le⟩ x₀),
    integrable_indicator_iff (measurableSet_closedCap x₀ φ),
    integrableOn_closedCap_zonal_iff hd x₀ ⟨hφ.1.le, hφ.2.le⟩ hmeas.aestronglyMeasurable,
    IntegrableOn]
  simpa only [mul_assoc] using (integrableOn_strictSupport_invPow_kernel d hm hφ).const_mul
    (((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)))

/-- Cap-restricted colatitude integral formula for `momentA` of `strictSupportProfile`. -/
theorem momentA_strictSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioc 0 Real.pi) (x₀ : UnitSphere d) :
    momentA d m (strictSupportProfile d m κ s φ x₀) =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..φ,
          (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) := by
  simpa [momentA_def] using setIntegral_strictSupportProfile_invPow_mul hd hm hκ hs hφ x₀
    (P := fun _ ↦ 1) measurable_const

/-- Cap-restricted colatitude integral formula for `momentB` of `strictSupportProfile`. -/
theorem momentB_strictSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioc 0 Real.pi) (x₀ : UnitSphere d) :
    momentB d m x₀ (strictSupportProfile d m κ s φ x₀) =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..φ,
          (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) *
            Real.cos θ := by
  simpa [momentB_def] using
    setIntegral_strictSupportProfile_invPow_mul hd hm hκ hs hφ x₀ (P := id) measurable_id

/-- Cap-restricted colatitude integral formula for `momentC` of `strictSupportProfile`. -/
theorem momentC_strictSupportProfile {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioc 0 Real.pi) (x₀ : UnitSphere d) :
    momentC d m x₀ (strictSupportProfile d m κ s φ x₀) =
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) *
        ∫ θ in (0 : ℝ)..φ,
          (Real.cos θ - Real.cos φ) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) *
            Real.cos θ ^ 2 := by
  simpa [momentC_def] using setIntegral_strictSupportProfile_invPow_mul hd hm hκ hs hφ x₀
    (P := fun z ↦ z ^ 2) (measurable_id.pow_const 2)

/-- Strict positivity of `momentA` for `strictSupportProfile` when `φ ∈ (0, π)`. -/
theorem momentA_strictSupportProfile_pos {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d) :
    0 < momentA d m (strictSupportProfile d m κ s φ x₀) :=
  momentA_pos_of_gt_inner x₀
    (Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1)
    (strictSupportProfile_nonneg hm hκ.le hs.le ⟨hφ.1.le, hφ.2.le⟩ x₀)
    (integrable_invPowWeight_strictSupportProfile hd hm hκ hs hφ x₀) fun x hx ↦ by
      have hcap : x ∈ closedCap x₀ φ := (mem_closedCap_iff_cos_le ⟨hφ.1.le, hφ.2.le⟩).mpr hx.le
      have hfac : 0 < (m - 1) * κ * s / m :=
        div_pos (mul_pos (mul_pos (by linarith) hκ) hs) (by linarith)
      rw [invPowWeight_strictSupportProfile_eq hd hm hκ hs ⟨hφ.1, hφ.2.le⟩ x₀,
        indicator_of_mem hcap]
      exact (mul_pos (Real.rpow_pos_of_pos hfac _) (Real.rpow_pos_of_pos (sub_pos.mpr hx) _)).ne'

/-! ### 3. Moment Recurrence Systems of Appendices A and B -/

private theorem abc_colatitude_system {d : ℕ} (hd : 1 ≤ d) {m b c : ℝ} (hm : 1 < m)
    (hb : b ∈ Ioc 0 Real.pi) (hc : c ≤ Real.cos b) (hb_end : b = Real.pi ∨ c = Real.cos b)
    (hInt : IntegrableOn
      (fun θ : ℝ ↦ (Real.cos θ - c) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1))
      (Ioo 0 b) volume) :
    let p := 1 / (m - 1)
    let q := (2 - m) / (m - 1)
    (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ) =
        (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1)) +
          c * (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1)) ∧
      (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) =
        (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) +
          c * (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ) ∧
      (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1)) -
          (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) =
        (m - 1) * (d : ℝ) *
          ∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ := by
  intro p q
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hp_pos : 0 < p := one_div_pos.mpr hm1
  have hqm1 : p - 1 = q := by dsimp only [p, q]; field_simp [hm1.ne']; ring
  have hqp : q + 1 = p := by linarith
  have hcos_pos : ∀ θ ∈ Ioo 0 b, 0 < Real.cos θ - c := fun θ hθ ↦ by
    linarith [Real.strictAntiOn_cos ⟨hθ.1.le, (hθ.2.trans_le hb.2).le⟩ ⟨hb.1.le, hb.2⟩ hθ.2]
  have hint_w : ∀ {w : ℝ → ℝ}, Measurable w → (∀ θ, |w θ| ≤ 1) →
      IntervalIntegrable (fun θ ↦ (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * w θ)
        volume 0 b := fun hwm hwb ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1.le]
    refine (hInt.norm).mono' (hInt.aestronglyMeasurable.mul hwm.aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ ?_)
    change ‖(Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * _‖ ≤
      ‖(Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hwb θ)
  have hintA : IntervalIntegrable (fun θ ↦ (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1))
      volume 0 b := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1.le).mpr hInt
  have hintB : IntervalIntegrable
      (fun θ ↦ (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ) volume 0 b :=
    hint_w Real.continuous_cos.measurable Real.abs_cos_le_one
  have hintC : IntervalIntegrable
      (fun θ ↦ (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) volume 0 b :=
    hint_w (Real.continuous_cos.pow 2).measurable fun θ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.abs_cos_le_one θ, abs_le.mp (Real.abs_cos_le_one θ)]
  have hcJ0 : Continuous (fun θ ↦ (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1)) :=
    ((Real.continuous_cos.sub continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le).mul
      (Real.continuous_sin.pow _)
  have hcJ1 : Continuous (fun θ ↦ (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) :=
    hcJ0.mul Real.continuous_cos
  have hshift (w : ℝ → ℝ) (hw_cont : Continuous (fun θ ↦ (Real.cos θ - c) ^ p *
        Real.sin θ ^ (d - 1) * w θ))
      (hw_int : IntervalIntegrable
        (fun θ ↦ (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * w θ) volume 0 b) :
      (∫ θ in (0 : ℝ)..b,
          (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * (w θ * Real.cos θ)) =
        (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * w θ) +
          c * ∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * w θ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hw_cont.intervalIntegrable _ _) (hw_int.const_mul c),
      intervalIntegral.integral_of_le hb.1.le, intervalIntegral.integral_of_le hb.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hr : (Real.cos θ - c) ^ p = (Real.cos θ - c) ^ q * (Real.cos θ - c) := by
      rw [← hqp, Real.rpow_add_one (hcos_pos θ hθ).ne']
    change _ = _ + _; rw [hr]; ring
  have hB_eq : (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ) =
      (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1)) +
        c * ∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) := by
    simpa only [one_mul, mul_one] using
      (hshift (fun _ ↦ 1) (by simpa only [mul_one] using hcJ0)
        (by simpa only [mul_one] using hintA))
  have hC_eq : (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) =
      (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) +
        c * ∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ := by
    simpa only [sq, mul_assoc] using (hshift Real.cos hcJ1 hintB)
  refine ⟨hB_eq, hC_eq, ?_⟩
  let F : ℝ → ℝ := fun θ ↦ -(m - 1) * (Real.cos θ - c) ^ p * Real.sin θ ^ d
  let f₁ : ℝ → ℝ := fun θ ↦ (Real.cos θ - c) ^ q * Real.sin θ ^ (d + 1)
  let f₂ : ℝ → ℝ :=
    fun θ ↦ (m - 1) * (d : ℝ) * ((Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ)
  have hf₁_eq : ∀ θ, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) -
      (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 = f₁ θ := fun θ ↦ by
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq θ)
    dsimp only [f₁]
    rw [show (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) -
        (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 =
      (Real.cos θ - c) ^ q * (Real.sin θ ^ (d - 1) * (1 - Real.cos θ ^ 2)) by ring,
      h1, ← pow_add, show d - 1 + 2 = d + 1 by omega]
  have hf₁_int : IntervalIntegrable f₁ volume 0 b := (funext hf₁_eq) ▸ hintA.sub hintC
  have hf₂_int : IntervalIntegrable f₂ volume 0 b := (hcJ1.const_mul _).intervalIntegrable 0 b
  have hF_cont : ContinuousOn F (Icc 0 b) :=
    (((continuous_const.mul ((Real.continuous_cos.sub continuous_const).rpow_const
      fun _ ↦ Or.inr hp_pos.le)).mul (Real.continuous_sin.pow d))).continuousOn
  have hdF : ∀ θ ∈ Ioo 0 b, HasDerivAt F (f₁ θ - f₂ θ) θ := fun θ hθ ↦ by
    have hd_l : HasDerivAt (fun t ↦ -(m - 1) * (Real.cos t - c) ^ p)
        (-(m - 1) * (-Real.sin θ * p * (Real.cos θ - c) ^ (p - 1))) θ :=
      (((Real.hasDerivAt_cos θ).sub_const c).rpow_const (Or.inl (hcos_pos θ hθ).ne')).const_mul
        (-(m - 1))
    refine (hd_l.mul ((Real.hasDerivAt_sin θ).fun_pow d)).congr_deriv ?_
    have hmp : (m - 1) * p = 1 := mul_one_div_cancel hm1.ne'
    have hsin_pow : Real.sin θ * Real.sin θ ^ d = Real.sin θ ^ (d + 1) := (pow_succ' _ d).symm
    dsimp only [f₁, f₂]; rw [hqm1]
    calc -(m - 1) * (-Real.sin θ * p * (Real.cos θ - c) ^ q) * Real.sin θ ^ d +
          -(m - 1) * (Real.cos θ - c) ^ p * ((d : ℝ) * Real.sin θ ^ (d - 1) * Real.cos θ)
        = ((m - 1) * p) * (Real.cos θ - c) ^ q * (Real.sin θ * Real.sin θ ^ d) -
            (m - 1) * (d : ℝ) *
              ((Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) := by ring
      _ = (Real.cos θ - c) ^ q * Real.sin θ ^ (d + 1) -
            (m - 1) * (d : ℝ) *
              ((Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) := by
          rw [hmp, one_mul, hsin_pow]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hF_cont hdF
    (hf₁_int.sub hf₂_int)
  have hF0 : F 0 = 0 := by simp [F, zero_pow (by omega : d ≠ 0)]
  have hFb : F b = 0 := by
    rcases hb_end with rfl | rfl
    · simp [F, zero_pow (by omega : d ≠ 0)]
    · simp [F, Real.zero_rpow hp_pos.ne']
  rw [hFb, hF0, sub_self, intervalIntegral.integral_sub hf₁_int hf₂_int] at hftc
  change (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1)) -
      (∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ q * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) =
    (m - 1) * (d : ℝ) *
      ∫ θ in (0 : ℝ)..b, (Real.cos θ - c) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ
  rw [← intervalIntegral.integral_sub hintA hintC, funext hf₁_eq, sub_eq_zero.mp hftc,
    ← intervalIntegral.integral_const_mul]

private theorem abc_scaled_system {d : ℕ} {m κ s c IA IB IC J0 J1 : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * J0 = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * J1 = s)
    (hrec : IB = J0 + c * IA ∧ IC = J1 + c * IB ∧ IA - IC = (m - 1) * (d : ℝ) * J1) :
    let w := Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1))
    w * IB = m / ((m - 1) * κ * s) + c * (w * IA) ∧
      w * IC = m / ((m - 1) * κ) + c * (w * IB) ∧ w * IA - w * IC = (d : ℝ) * m / κ := by
  intro w
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hγ : 0 < (m - 1) * κ * s / m := div_pos (mul_pos (mul_pos hm1 hκ) hs) (by linarith)
  have hw_eq : w = ((m - 1) * κ * s / m)⁻¹ *
      (Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1))) := by
    dsimp only [w]
    rw [show (2 - m) / (m - 1) = -1 + 1 / (m - 1) by field_simp [hm1.ne']; ring,
      Real.rpow_add hγ, Real.rpow_neg_one]; ring
  have hγ_inv : ((m - 1) * κ * s / m)⁻¹ = m / ((m - 1) * κ * s) := inv_div _ _
  rcases hrec with ⟨hB, hC, hAC⟩
  refine ⟨?_, ?_, ?_⟩
  · calc w * IB = w * J0 + c * (w * IA) := by rw [hB]; ring
      _ = ((m - 1) * κ * s / m)⁻¹ *
            (Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * J0) +
          c * (w * IA) := by nth_rw 1 [hw_eq]; ring
      _ = m / ((m - 1) * κ * s) + c * (w * IA) := by rw [h1, mul_one, hγ_inv]
  · calc w * IC = w * J1 + c * (w * IB) := by rw [hC]; ring
      _ = ((m - 1) * κ * s / m)⁻¹ *
            (Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * J1) +
          c * (w * IB) := by nth_rw 1 [hw_eq]; ring
      _ = m / ((m - 1) * κ) + c * (w * IB) := by
          rw [hs_eq, hγ_inv]; field_simp [hm1.ne', hκ.ne', hs.ne']
  · calc w * IA - w * IC = (m - 1) * (d : ℝ) * (((m - 1) * κ * s / m)⁻¹ *
          (Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * J1)) := by
          rw [← mul_sub, hAC, hw_eq]; ring
      _ = (d : ℝ) * m / κ := by rw [hs_eq, hγ_inv]; field_simp [hm1.ne', hκ.ne', hs.ne']

/-- Linear recurrence system relating `momentA`, `momentB`, and `momentC` of a
`fullSupportProfile` satisfying the full-support axial consistency equations. -/
theorem lemma_ABC_fullSupport_system {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η ≤ -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    let ρ := fullSupportProfile d m κ s η x₀
    momentB d m x₀ ρ = m / ((m - 1) * κ * s) + η * momentA d m ρ ∧
      momentC d m x₀ ρ = m / ((m - 1) * κ) + η * momentB d m x₀ ρ ∧
      momentA d m ρ - momentC d m x₀ ρ = (d : ℝ) * m / κ := by
  have hd1 : 1 ≤ d := by omega
  dsimp only; rw [momentA_fullSupportProfile hd1 hm hκ hs hη x₀,
    momentB_fullSupportProfile hd1 hm hκ hs hη x₀, momentC_fullSupportProfile hd1 hm hκ hs hη x₀]
  exact abc_scaled_system hm hκ hs h1 hs_eq
    (abc_colatitude_system hd1 hm ⟨Real.pi_pos, le_rfl⟩ (by rwa [Real.cos_pi]) (Or.inl rfl)
      (integrableOn_fullSupport_invPow_kernel hd hm hη))

/-- Closed-form expression for `momentA` of `fullSupportProfile` when `η < -1`. -/
theorem lemma_ABC_fullSupport_momentA {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η < -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) :
    momentA d m (fullSupportProfile d m κ s η x₀) =
      (1 / (η ^ 2 - 1)) * (m / κ) * (-1 / (m - 1) - η / ((m - 1) * s) - (d : ℝ)) := by
  obtain ⟨hB, hC, hAC⟩ := lemma_ABC_fullSupport_system hd hm hκ hs hη.le x₀ h1 hs_eq
  have hm1 : (m - 1) ≠ 0 := (sub_pos.mpr hm).ne'
  have hη2 : 0 < η ^ 2 - 1 := by nlinarith
  have hlin : (η ^ 2 - 1) * momentA d m (fullSupportProfile d m κ s η x₀) =
      (m / κ) * (-1 / (m - 1) - η / ((m - 1) * s) - (d : ℝ)) := by
    have hsub : momentA d m (fullSupportProfile d m κ s η x₀) -
        (m / ((m - 1) * κ) + η * (m / ((m - 1) * κ * s) +
          η * momentA d m (fullSupportProfile d m κ s η x₀))) = (d : ℝ) * m / κ := by
      rw [← hB, ← hC, hAC]
    field_simp [hm1, hκ.ne', hs.ne'] at hsub ⊢; linarith
  calc momentA d m (fullSupportProfile d m κ s η x₀)
      = ((η ^ 2 - 1) * momentA d m (fullSupportProfile d m κ s η x₀)) / (η ^ 2 - 1) :=
        (mul_div_cancel_left₀ _ hη2.ne').symm
    _ = (1 / (η ^ 2 - 1)) * (m / κ) * (-1 / (m - 1) - η / ((m - 1) * s) - (d : ℝ)) := by
        rw [hlin]; ring

/-- Positivity of `-s - η - s d (m - 1)` for a consistent full-support profile with `η < -1`. -/
theorem fullSupport_denom_factor_pos {d : ℕ} (hd : 2 ≤ d) {m κ s η : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hη : η < -1) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportDenom d m η = 1)
    (hs_eq : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) *
      fullSupportNumer d m η = s) : 0 < -s - η - s * (d : ℝ) * (m - 1) := by
  have hA_pos := momentA_fullSupportProfile_pos hd hm hκ hs hη.le x₀
  rw [lemma_ABC_fullSupport_momentA hd hm hκ hs hη x₀ h1 hs_eq] at hA_pos
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hη2 : 0 < η ^ 2 - 1 := by nlinarith
  have hfac_pos : 0 < (1 / (η ^ 2 - 1)) * (m / κ) := by positivity
  have hmul := mul_pos (mul_pos hm1 hs) (pos_of_mul_pos_right hA_pos hfac_pos.le)
  have heq : (m - 1) * s * (-1 / (m - 1) - η / ((m - 1) * s) - (d : ℝ)) =
      -s - η - s * (d : ℝ) * (m - 1) := by field_simp [hm1.ne', hs.ne']
  rwa [heq] at hmul

/-- Positivity of `-fullSupportCMNorm d m η - η - fullSupportCMNorm d m η * d * (m - 1)` for
`2 ≤ d`, `1 < m`, and `η < -1`. -/
theorem fullSupportCMNorm_denom_factor_pos {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η < -1) :
    0 < -fullSupportCMNorm d m η - η - fullSupportCMNorm d m η * (d : ℝ) * (m - 1) := by
  have hd1 : 1 ≤ d := by omega
  let x₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  let κ : ℝ := (bifurcationH d m η)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (bifurcationH_pos hd1 hm hη.le)
  have hs : 0 < fullSupportCMNorm d m η := fullSupportCMNorm_pos d hm hη.le
  obtain ⟨h1, hs_eq⟩ :=
    (fullSupport_consistency_iff hd1 hm hκ hs hη.le).mpr ⟨rfl, inv_inv (bifurcationH d m η)⟩
  exact fullSupport_denom_factor_pos hd hm hκ hs hη x₀ h1 hs_eq

/-- Linear recurrence system and closed-form `momentA` formula for `strictSupportProfile`
satisfying the strict-support axial consistency equations. -/
theorem lemma_ABC_strictSupport {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m) (hκ : 0 < κ)
    (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    let ρ := strictSupportProfile d m κ s φ x₀
    momentB d m x₀ ρ = m / ((m - 1) * κ * s) + Real.cos φ * momentA d m ρ ∧
      momentC d m x₀ ρ = m / ((m - 1) * κ) + Real.cos φ * momentB d m x₀ ρ ∧
      momentA d m ρ - momentC d m x₀ ρ = (d : ℝ) * m / κ ∧
      momentA d m ρ =
        (m / (κ * Real.sin φ ^ 2)) * (1 / (m - 1) + Real.cos φ / ((m - 1) * s) + (d : ℝ)) := by
  have hφ_Ioc : φ ∈ Ioc 0 Real.pi := ⟨hφ.1, hφ.2.le⟩
  have hsys := abc_scaled_system hm hκ hs h1 hs_eq
    (abc_colatitude_system hd hm hφ_Ioc le_rfl (Or.inr rfl)
      (integrableOn_strictSupport_invPow_kernel d hm hφ))
  dsimp only at hsys ⊢
  rw [← momentA_strictSupportProfile hd hm hκ hs hφ_Ioc x₀,
    ← momentB_strictSupportProfile hd hm hκ hs hφ_Ioc x₀,
    ← momentC_strictSupportProfile hd hm hκ hs hφ_Ioc x₀] at hsys
  rcases hsys with ⟨hB, hC, hAC⟩
  refine ⟨hB, hC, hAC, ?_⟩
  have hm1 : (m - 1) ≠ 0 := (sub_pos.mpr hm).ne'
  have hsin_pos : 0 < Real.sin φ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hφ)
  have h1_cos : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by
    linear_combination -(Real.sin_sq_add_cos_sq φ)
  have hlin : Real.sin φ ^ 2 * momentA d m (strictSupportProfile d m κ s φ x₀) =
      (m / κ) * (1 / (m - 1) + Real.cos φ / ((m - 1) * s) + (d : ℝ)) := by
    have hsub : momentA d m (strictSupportProfile d m κ s φ x₀) -
        (m / ((m - 1) * κ) + Real.cos φ * (m / ((m - 1) * κ * s) +
          Real.cos φ * momentA d m (strictSupportProfile d m κ s φ x₀))) = (d : ℝ) * m / κ := by
      rw [← hB, ← hC, hAC]
    rw [← h1_cos]; field_simp [hm1, hκ.ne', hs.ne'] at hsub ⊢; linarith
  calc momentA d m (strictSupportProfile d m κ s φ x₀)
      = (Real.sin φ ^ 2 * momentA d m (strictSupportProfile d m κ s φ x₀)) / Real.sin φ ^ 2 :=
        (mul_div_cancel_left₀ _ hsin_pos.ne').symm
    _ = (m / (κ * Real.sin φ ^ 2)) * (1 / (m - 1) + Real.cos φ / ((m - 1) * s) + (d : ℝ)) := by
        rw [hlin]; ring

/-- Positivity of `s + cos φ + d (m - 1) s` for a consistent strict-support profile. -/
theorem strictSupport_denom_factor_pos {d : ℕ} (hd : 1 ≤ d) {m κ s φ : ℝ} (hm : 1 < m)
    (hκ : 0 < κ) (hs : 0 < s) (hφ : φ ∈ Ioo 0 Real.pi) (x₀ : UnitSphere d)
    (h1 : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capDenom d m φ = 1)
    (hs_eq :
      Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) * capNumer d m φ = s) :
    0 < s + Real.cos φ + (d : ℝ) * (m - 1) * s := by
  have hA_pos := momentA_strictSupportProfile_pos hd hm hκ hs hφ x₀
  rw [(lemma_ABC_strictSupport hd hm hκ hs hφ x₀ h1 hs_eq).2.2.2] at hA_pos
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hsin_pos : 0 < Real.sin φ ^ 2 := sq_pos_of_pos (Real.sin_pos_of_mem_Ioo hφ)
  have hfac_pos : 0 < m / (κ * Real.sin φ ^ 2) := by positivity
  have hmul := mul_pos (mul_pos hm1 hs) (pos_of_mul_pos_right hA_pos hfac_pos.le)
  have heq : (m - 1) * s * (1 / (m - 1) + Real.cos φ / ((m - 1) * s) + (d : ℝ)) =
      s + Real.cos φ + (d : ℝ) * (m - 1) * s := by field_simp [hm1.ne', hs.ne']
  rwa [heq] at hmul

/-- Positivity of `capCMNorm d m φ + cos φ + d (m - 1) * capCMNorm d m φ` for `φ ∈ (0, π)`. -/
theorem capCMNorm_denom_factor_pos {d : ℕ} (hd : 1 ≤ d) {m φ : ℝ} (hm : 1 < m)
    (hφ : φ ∈ Ioo 0 Real.pi) :
    0 < capCMNorm d m φ + Real.cos φ + (d : ℝ) * (m - 1) * capCMNorm d m φ := by
  let x₀ : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  let κ : ℝ := (bifurcationF d m φ)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (bifurcationF_pos hd hm hφ)
  have hs : 0 < capCMNorm d m φ := capCMNorm_pos d hm hφ
  obtain ⟨h1, hs_eq⟩ :=
    (strictSupport_consistency_iff hd hm hκ hs hφ).mpr ⟨rfl, inv_inv (bifurcationF d m φ)⟩
  exact strictSupport_denom_factor_pos hd hm hκ hs hφ x₀ h1 hs_eq

end Papers.arxiv_2608_26415
