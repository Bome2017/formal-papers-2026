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

public import Papers.arxiv_2608_26415.Moments

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotonicity and Asymptotics of the Full-Support Bifurcation Function

Continuity, differentiability, centre-of-mass ODE, far-field asymptotics as `η → -∞`, strict
monotonicity trichotomy (`1 < m < 2`, `m = 2`, `2 < m`), critical interaction ordering between
`κ₁` and `κ₂`, and unique branch inversion for the full-support axial bifurcation function
`H(η)` on the round unit sphere `S^d ⊆ ℝ^(d + 1)`, formalized in Lean under standard Lean axioms.

## Main declarations

* **Continuity and parametric derivatives**: `continuousOn_fullSupportDenom`,
  `continuousOn_fullSupportNumer`, `continuousOn_fullSupportCMNorm`, `continuousOn_bifurcationH`,
  `hasDerivAt_fullSupportDenom`, `hasDerivAt_fullSupportNumer`.
* **Centre-of-mass ODE and strict monotonicity**: `hasDerivAt_fullSupportCMNorm`,
  `deriv_fullSupportCMNorm_pos`, `strictMonoOn_fullSupportCMNorm`,
  `fullSupportCMNorm_lt_neg_one_val`.
* **Derivative of `bifurcationH` and auxiliary polynomial `fullSupportG`**: `fullSupportG`,
  `fullSupportG_def`, `fullSupportG_eq_neg_quad`, `hasDerivAt_bifurcationH`.
* **Asymptotics as `η → -∞`**: `tendsto_fullSupportCMNorm_atBot`, `tendsto_bifurcationH_atBot`.
* **Monotonicity trichotomy and branch inversion**: `fullSupportG_pos_of_two_lt`,
  `fullSupportG_neg_of_lt_two`, `bifurcationH_strictAntiOn_of_lt_two`,
  `bifurcationH_eq_inv_kappa1_two`, `bifurcationH_strictMonoOn_of_two_lt`,
  `fullSupport_stability_poly_neg`, `kappa1_lt_kappa2_of_lt_two`, `kappa2_lt_kappa1_of_two_lt`,
  `existsUnique_eta_bifurcationH_of_lt_two`, `existsUnique_eta_bifurcationH_of_two_lt`.

## Source correspondence

* `main.tex`, Sections 2.2 and 6.1:
  `\label{eqn:skappa-eta}`, Remark `\label{rmk:kappac}`, and the logarithmic-derivative sign chain
  leading to `(η + (m - 2) ‖c_ρ‖)(-‖c_ρ‖ - η - d(m - 1) ‖c_ρ‖) + η^2 - 1 < 0` in Section 6.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Interval

/-! ### 1. Continuity on `Iic (-1)` and Differentiability on `Iio (-1)` -/

/-- Continuity of `fullSupportDenom d m` on `ℝ` for `1 < m`. -/
theorem continuous_fullSupportDenom (d : ℕ) {m : ℝ} (hm : 1 < m) :
    Continuous (fullSupportDenom d m) := by
  have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
  have hf : Continuous (Function.uncurry fun η θ : ℝ ↦
      (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) :=
    (((Real.continuous_cos.comp continuous_snd).sub continuous_fst).rpow_const
      fun _ ↦ Or.inr hm1).mul (Continuous.pow (Real.continuous_sin.comp continuous_snd) _)
  rw [funext (fullSupportDenom_def d m)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf
    0 Real.pi

/-- Continuity of `fullSupportDenom d m` on `(-∞, -1]` for `1 < m`. -/
theorem continuousOn_fullSupportDenom (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (fullSupportDenom d m) (Iic (-1)) :=
  (continuous_fullSupportDenom d hm).continuousOn

/-- Continuity of `fullSupportNumer d m` on `ℝ` for `1 < m`. -/
theorem continuous_fullSupportNumer (d : ℕ) {m : ℝ} (hm : 1 < m) :
    Continuous (fullSupportNumer d m) := by
  have hm1 : 0 ≤ 1 / (m - 1) := one_div_nonneg.mpr (sub_pos.mpr hm).le
  have hf : Continuous (Function.uncurry fun η θ : ℝ ↦
      (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) :=
    ((((Real.continuous_cos.comp continuous_snd).sub continuous_fst).rpow_const
      fun _ ↦ Or.inr hm1).mul (Continuous.pow (Real.continuous_sin.comp continuous_snd) _)).mul
      (Real.continuous_cos.comp continuous_snd)
  rw [funext (fullSupportNumer_def d m)]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf
    0 Real.pi

/-- Continuity of `fullSupportNumer d m` on `(-∞, -1]` for `1 < m`. -/
theorem continuousOn_fullSupportNumer (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (fullSupportNumer d m) (Iic (-1)) :=
  (continuous_fullSupportNumer d hm).continuousOn

/-- Continuity of `fullSupportCMNorm d m` on `(-∞, -1]` for `1 < m`. -/
theorem continuousOn_fullSupportCMNorm (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (fullSupportCMNorm d m) (Iic (-1)) := by
  rw [funext (fullSupportCMNorm_def d m)]
  exact (continuousOn_fullSupportNumer d hm).div (continuousOn_fullSupportDenom d hm)
    fun η hη ↦ (fullSupportDenom_pos d hm hη).ne'

/-- Continuity of `bifurcationH d m` on `(-∞, -1]` for `1 < m`. -/
theorem continuousOn_bifurcationH (d : ℕ) {m : ℝ} (hm : 1 < m) :
    ContinuousOn (bifurcationH d m) (Iic (-1)) := by
  rw [funext (bifurcationH_def d m)]
  exact ((continuousOn_const.mul (continuousOn_fullSupportNumer d hm)).mul
    ((continuousOn_fullSupportDenom d hm).rpow_const
      fun η hη ↦ Or.inl (fullSupportDenom_pos d hm hη).ne'))

private theorem rpow_le_max_endpoints {a b t q : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    t ^ q ≤ max (a ^ q) (b ^ q) := by
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.rpow_le_rpow (ha.trans_le hat).le htb hq).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos ha hat hq.le).trans (le_max_left _ _)

private theorem hasDerivAt_cos_sub_rpow_integral {p η : ℝ} (hη : η < -1) {w : ℝ → ℝ}
    (hw : Continuous w) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - x) ^ p * w θ)
      (-p * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (p - 1) * w θ) η := by
  let δ : ℝ := (-1 - η) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let s : Set ℝ := Icc (η - δ) (η + δ)
  have hs_nhds : s ∈ 𝓝 η := Icc_mem_nhds (by linarith) (by linarith)
  have hlo : ∀ x ∈ s, ∀ θ : ℝ, δ ≤ Real.cos θ - x := fun x hx θ ↦ by
    linarith [Real.neg_one_le_cos θ, hx.2, show δ = (-1 - η) / 2 from rfl]
  have hhi : ∀ x ∈ s, ∀ θ : ℝ, Real.cos θ - x ≤ 1 - (η - δ) := fun x hx θ ↦ by
    linarith [Real.cos_le_one θ, hx.1]
  have hpos_s : ∀ x ∈ s, ∀ θ : ℝ, 0 < Real.cos θ - x := fun x hx θ ↦ hδ.trans_le (hlo x hx θ)
  obtain ⟨Cw, hCw⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (f := w) (s := uIcc 0 Real.pi) hw.continuousOn
  let R : ℝ := max (δ ^ (p - 1)) ((1 - (η - δ)) ^ (p - 1))
  let M : ℝ := |p| * (R * Cw)
  let F : ℝ → ℝ → ℝ := fun x θ ↦ (Real.cos θ - x) ^ p * w θ
  let F' : ℝ → ℝ → ℝ := fun x θ ↦ -p * ((Real.cos θ - x) ^ (p - 1) * w θ)
  have hF_cont : ∀ x ∈ s, Continuous (F x) := fun x hx ↦
    (((Real.continuous_cos.sub continuous_const).rpow_const
      fun θ ↦ Or.inl (hpos_s x hx θ).ne').mul hw)
  have hη_mem : η ∈ s := ⟨by linarith, by linarith⟩
  have hF'_cont_η : Continuous (F' η) :=
    continuous_const.mul (((Real.continuous_cos.sub continuous_const).rpow_const
      fun θ ↦ Or.inl (hpos_s η hη_mem θ).ne').mul hw)
  have hbound : ∀ θ ∈ Ι (0 : ℝ) Real.pi, ∀ x ∈ s, ‖F' x θ‖ ≤ M := fun θ hθ x hx ↦ by
    have hrpow_nn : 0 ≤ (Real.cos θ - x) ^ (p - 1) := Real.rpow_nonneg (hpos_s x hx θ).le _
    have hrpow_le : (Real.cos θ - x) ^ (p - 1) ≤ R :=
      rpow_le_max_endpoints hδ (hlo x hx θ) (hhi x hx θ)
    have hw_le : ‖w θ‖ ≤ Cw := hCw θ (uIoc_subset_uIcc hθ)
    dsimp only [F', M]
    rw [norm_mul, norm_mul, Real.norm_eq_abs (-p), abs_neg, Real.norm_of_nonneg hrpow_nn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hrpow_le hw_le (norm_nonneg _) (hrpow_nn.trans hrpow_le)) (abs_nonneg _)
  have hdiff : ∀ θ x : ℝ, x ∈ s → HasDerivAt (fun y ↦ F y θ) (F' x θ) x := fun θ x hx ↦ by
    have hsub : HasDerivAt (fun y ↦ Real.cos θ - y) (-1) x :=
      ((hasDerivAt_const x (Real.cos θ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    refine ((hsub.rpow_const (p := p) (Or.inl (hpos_s x hx θ).ne')).mul_const (w θ)).congr_deriv ?_
    dsimp only [F']; ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (F := F) (F' := F') (bound := fun _ ↦ M) hs_nhds
    (Filter.Eventually.mono hs_nhds fun x hx ↦ (hF_cont x hx).aestronglyMeasurable)
    ((hF_cont η hη_mem).intervalIntegrable 0 Real.pi)
    hF'_cont_η.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx ↦ hdiff θ x hx)).2
  rw [← intervalIntegral.integral_const_mul]
  exact hmain

/-- Derivative of `fullSupportDenom d m` at any `η < -1` (`1 < m`). -/
theorem hasDerivAt_fullSupportDenom (d : ℕ) {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (fullSupportDenom d m)
      (-(1 / (m - 1)) * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1)) η := by
  have hm1 : (m - 1) ≠ 0 := (sub_pos.mpr hm).ne'
  have hexp : 1 / (m - 1) - 1 = (2 - m) / (m - 1) := by field_simp [hm1]; ring
  rw [funext (fullSupportDenom_def d m), ← hexp]
  exact hasDerivAt_cos_sub_rpow_integral (p := 1 / (m - 1))
    (w := fun θ ↦ Real.sin θ ^ (d - 1)) hη (by fun_prop)

/-- Derivative of `fullSupportNumer d m` at any `η < -1` (`1 < m`). -/
theorem hasDerivAt_fullSupportNumer (d : ℕ) {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (fullSupportNumer d m)
      (-(1 / (m - 1)) * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) η := by
  have hm1 : (m - 1) ≠ 0 := (sub_pos.mpr hm).ne'
  have hexp : 1 / (m - 1) - 1 = (2 - m) / (m - 1) := by field_simp [hm1]; ring
  have hfun : fullSupportNumer d m = fun x ↦ ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos θ - x) ^ (1 / (m - 1)) * (Real.sin θ ^ (d - 1) * Real.cos θ) := by
    ext x; simp only [fullSupportNumer_def, mul_assoc]
  rw [hfun]
  refine (hasDerivAt_cos_sub_rpow_integral (p := 1 / (m - 1))
    (w := fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) hη (by fun_prop)).congr_deriv ?_
  rw [hexp]; simp only [mul_assoc]

/-! ### 2. ODE and Strict Monotonicity of `fullSupportCMNorm` -/

private theorem fullSupport_singular_ratios {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η < -1) :
    let κ := (bifurcationH d m η)⁻¹
    let s := fullSupportCMNorm d m η
    let ρ := fullSupportProfile d m κ s η (northPole d)
    (∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1)) /
          fullSupportDenom d m η =
        ((m - 1) * κ * s / m) * momentA d m ρ ∧
      (∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ) /
            fullSupportDenom d m η =
        ((m - 1) * κ * s / m) * momentB d m (northPole d) ρ := by
  intro κ s ρ
  have hd1 : 1 ≤ d := by omega
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hκ : 0 < κ := inv_pos.mpr (bifurcationH_pos hd1 hm hη.le)
  have hs : 0 < s := fullSupportCMNorm_pos d hm hη.le
  have hD : 0 < fullSupportDenom d m η := fullSupportDenom_pos d hm hη.le
  obtain ⟨h1, _⟩ :=
    (fullSupport_consistency_iff hd1 hm hκ hs hη.le).mpr ⟨rfl, inv_inv (bifurcationH d m η)⟩
  have hγ : 0 < (m - 1) * κ * s / m := div_pos (mul_pos (mul_pos hm1 hκ) hs) (by linarith)
  have hw : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ ((2 - m) / (m - 1)) =
      ((m - 1) * κ * s / m)⁻¹ / fullSupportDenom d m η := by
    have h1' : Metric.unitSphereArea d * ((m - 1) * κ * s / m) ^ (1 / (m - 1)) =
        1 / fullSupportDenom d m η := eq_one_div_of_mul_eq_one_left (by linarith)
    rw [show (2 - m) / (m - 1) = -1 + 1 / (m - 1) by field_simp [hm1.ne']; ring,
      Real.rpow_add hγ, Real.rpow_neg_one, ← mul_assoc,
      mul_comm (Metric.unitSphereArea d), mul_assoc, h1']; ring
  refine ⟨?_, ?_⟩
  · rw [momentA_fullSupportProfile hd1 hm hκ hs hη.le (northPole d), hw]
    field_simp [hγ.ne', hD.ne']
  · rw [momentB_fullSupportProfile hd1 hm hκ hs hη.le (northPole d), hw]
    field_simp [hγ.ne', hD.ne']

/-- Rational Riccati ODE satisfied by `fullSupportCMNorm d m` on `η < -1` (`2 ≤ d`, `1 < m`). -/
theorem hasDerivAt_fullSupportCMNorm {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η < -1) :
    HasDerivAt (fullSupportCMNorm d m)
      ((1 + (d : ℝ) * (m - 1) * η * fullSupportCMNorm d m η -
          (1 + (d : ℝ) * (m - 1)) * fullSupportCMNorm d m η ^ 2) /
        ((m - 1) * (η ^ 2 - 1))) η := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hη2 : 0 < η ^ 2 - 1 := by nlinarith
  have hD : 0 < fullSupportDenom d m η := fullSupportDenom_pos d hm hη.le
  have hH : 0 < bifurcationH d m η := bifurcationH_pos hd1 hm hη.le
  have hκ : 0 < (bifurcationH d m η)⁻¹ := inv_pos.mpr hH
  have hs : 0 < fullSupportCMNorm d m η := fullSupportCMNorm_pos d hm hη.le
  obtain ⟨h1, hs_eq⟩ :=
    (fullSupport_consistency_iff hd1 hm hκ hs hη.le).mpr ⟨rfl, inv_inv (bifurcationH d m η)⟩
  obtain ⟨hIA, hIB⟩ := fullSupport_singular_ratios hd hm hη
  obtain ⟨hB, _, _⟩ := lemma_ABC_fullSupport_system hd hm hκ hs hη.le (northPole d) h1 hs_eq
  have hA := lemma_ABC_fullSupport_momentA hd hm hκ hs hη (northPole d) h1 hs_eq
  conv => enter [1]; rw [funext (fullSupportCMNorm_def d m)]
  refine ((hasDerivAt_fullSupportNumer d hm hη).div (hasDerivAt_fullSupportDenom d hm hη)
    hD.ne').congr_deriv ?_
  set IA := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1)
  set IB := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ
  have hN_eq : fullSupportNumer d m η = fullSupportCMNorm d m η * fullSupportDenom d m η := by
    rw [fullSupportCMNorm_def, div_mul_cancel₀ _ hD.ne']
  have hq : (-(1 / (m - 1)) * IB * fullSupportDenom d m η -
        fullSupportNumer d m η * (-(1 / (m - 1)) * IA)) / fullSupportDenom d m η ^ 2 =
      -(1 / (m - 1)) *
        (IB / fullSupportDenom d m η -
          fullSupportCMNorm d m η * (IA / fullSupportDenom d m η)) := by
    rw [hN_eq]; field_simp [hD.ne']; ring
  rw [hq, hIA, hIB, hB, hA]
  field_simp [hm1.ne', hm0.ne', hH.ne', hκ.ne', hs.ne', hη2.ne']
  ring

/-- Strict positivity of `deriv (fullSupportCMNorm d m) η` for `1 < m` and `η < -1`. -/
theorem deriv_fullSupportCMNorm_pos (d : ℕ) {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    0 < deriv (fullSupportCMNorm d m) η := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hD : 0 < fullSupportDenom d m η := fullSupportDenom_pos d hm hη.le
  let q : ℝ := (2 - m) / (m - 1)
  let p : ℝ := 1 / (m - 1)
  have hqp : q + 1 = p := by dsimp only [p, q]; field_simp [hm1.ne']; ring
  let W : ℝ → ℝ := fun θ ↦ (Real.cos θ - η) ^ q * Real.sin θ ^ (d - 1)
  have hpos_c : ∀ θ : ℝ, 0 < Real.cos θ - η := fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hWc : Continuous W :=
    ((Real.continuous_cos.sub continuous_const).rpow_const
      fun θ ↦ Or.inl (hpos_c θ).ne').mul (by fun_prop)
  have hW_pos : ∀ θ ∈ Ioo 0 Real.pi, 0 < W θ := fun θ hθ ↦
    mul_pos (Real.rpow_pos_of_pos (hpos_c θ) _) (pow_pos (Real.sin_pos_of_mem_Ioo hθ) _)
  have hW_nn : ∀ θ ∈ Ioc 0 Real.pi, 0 ≤ W θ := fun θ hθ ↦
    mul_nonneg (Real.rpow_nonneg (hpos_c θ).le _)
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩) _)
  let IA : ℝ := ∫ θ in (0 : ℝ)..Real.pi, W θ
  let IB : ℝ := ∫ θ in (0 : ℝ)..Real.pi, W θ * Real.cos θ
  let IC : ℝ := ∫ θ in (0 : ℝ)..Real.pi, W θ * Real.cos θ ^ 2
  have hiA : IntervalIntegrable W volume 0 Real.pi := hWc.intervalIntegrable 0 Real.pi
  have hiB : IntervalIntegrable (fun θ ↦ W θ * Real.cos θ) volume 0 Real.pi :=
    (hWc.mul Real.continuous_cos).intervalIntegrable 0 Real.pi
  have hiC : IntervalIntegrable (fun θ ↦ W θ * Real.cos θ ^ 2) volume 0 Real.pi :=
    (hWc.mul (by fun_prop)).intervalIntegrable 0 Real.pi
  have hIA_pos : 0 < IA := intervalIntegral.integral_pos Real.pi_pos hWc.continuousOn hW_nn
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩,
      hW_pos _ ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  have hD_eq : fullSupportDenom d m η = IB - η * IA := by
    rw [fullSupportDenom_def]
    have heq : (fun θ ↦ (Real.cos θ - η) ^ p * Real.sin θ ^ (d - 1)) =
        fun θ ↦ W θ * Real.cos θ - η * W θ := by
      ext θ; dsimp only [W]; rw [← hqp, Real.rpow_add_one (hpos_c θ).ne']; ring
    rw [heq, intervalIntegral.integral_sub hiB (hiA.const_mul η),
      intervalIntegral.integral_const_mul]
  have hN_eq : fullSupportNumer d m η = IC - η * IB := by
    rw [fullSupportNumer_def]
    have heq : (fun θ ↦ (Real.cos θ - η) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) =
        fun θ ↦ W θ * Real.cos θ ^ 2 - η * (W θ * Real.cos θ) := by
      ext θ; dsimp only [W]; rw [← hqp, Real.rpow_add_one (hpos_c θ).ne']; ring
    rw [heq, intervalIntegral.integral_sub hiC (hiB.const_mul η),
      intervalIntegral.integral_const_mul]
  let c : ℝ := IB / IA
  have hvar_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, W θ * (Real.cos θ - c) ^ 2 := by
    have hfc : Continuous (fun θ ↦ W θ * (Real.cos θ - c) ^ 2) := hWc.mul (by fun_prop)
    have hθ1 : Real.pi / 3 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hθ2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hne : Real.cos (Real.pi / 3) ≠ Real.cos (Real.pi / 2) :=
      (Real.strictAntiOn_cos ⟨hθ1.1.le, hθ1.2.le⟩ ⟨hθ2.1.le, hθ2.2.le⟩
        (by linarith [Real.pi_pos])).ne'
    have hex : ∃ θ₀ ∈ Ioo 0 Real.pi, Real.cos θ₀ ≠ c := by
      by_cases hc : Real.cos (Real.pi / 3) = c
      · exact ⟨Real.pi / 2, hθ2, fun h2 ↦ hne (hc.trans h2.symm)⟩
      · exact ⟨Real.pi / 3, hθ1, hc⟩
    obtain ⟨θ₀, hθ₀, hcos_ne⟩ := hex
    exact intervalIntegral.integral_pos Real.pi_pos hfc.continuousOn
      (fun θ hθ ↦ mul_nonneg (hW_nn θ hθ) (sq_nonneg _))
      ⟨θ₀, ⟨hθ₀.1.le, hθ₀.2.le⟩,
        mul_pos (hW_pos θ₀ hθ₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hcos_ne))⟩
  have hvar_eq : (∫ θ in (0 : ℝ)..Real.pi, W θ * (Real.cos θ - c) ^ 2) =
      (IA * IC - IB ^ 2) / IA := by
    have heq : (fun θ ↦ W θ * (Real.cos θ - c) ^ 2) =
        fun θ ↦ W θ * Real.cos θ ^ 2 - (2 * c) * (W θ * Real.cos θ) + c ^ 2 * W θ := by
      ext θ; ring
    rw [heq, intervalIntegral.integral_add (hiC.sub (hiB.const_mul _)) (hiA.const_mul _),
      intervalIntegral.integral_sub hiC (hiB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change IC - 2 * c * IB + c ^ 2 * IA = (IA * IC - IB ^ 2) / IA
    dsimp only [c]; field_simp [hIA_pos.ne']; ring
  have hcs : 0 < IA * IC - IB ^ 2 := by
    rw [hvar_eq] at hvar_pos; exact (div_pos_iff_of_pos_right hIA_pos).mp hvar_pos
  have hd_cm : HasDerivAt (fullSupportCMNorm d m)
      ((-(1 / (m - 1)) * IB * fullSupportDenom d m η -
          fullSupportNumer d m η * (-(1 / (m - 1)) * IA)) /
        fullSupportDenom d m η ^ 2) η := by
    rw [funext (fullSupportCMNorm_def d m)]
    exact (hasDerivAt_fullSupportNumer d hm hη).div
      (hasDerivAt_fullSupportDenom d hm hη) hD.ne'
  rw [hd_cm.deriv]
  have hnum : -(1 / (m - 1)) * IB * fullSupportDenom d m η -
      fullSupportNumer d m η * (-(1 / (m - 1)) * IA) = (1 / (m - 1)) * (IA * IC - IB ^ 2) := by
    rw [hD_eq, hN_eq]; ring
  rw [hnum]
  exact div_pos (mul_pos (one_div_pos.mpr hm1) hcs) (sq_pos_of_pos hD)

/-- `fullSupportCMNorm d m` is strictly increasing on `(-∞, -1]` for `1 < m`. -/
theorem strictMonoOn_fullSupportCMNorm (d : ℕ) {m : ℝ} (hm : 1 < m) :
    StrictMonoOn (fullSupportCMNorm d m) (Iic (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic (-1)) (continuousOn_fullSupportCMNorm d hm) ?_
  rw [interior_Iic]
  exact fun η hη ↦ deriv_fullSupportCMNorm_pos d hm hη

/-- For `1 ≤ d`, `1 < m`, and `η < -1`, `fullSupportCMNorm d m η < 1 / (1 + d (m - 1))`. -/
theorem fullSupportCMNorm_lt_neg_one_val {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η < -1) :
    fullSupportCMNorm d m η < 1 / (1 + (d : ℝ) * (m - 1)) := by
  rw [← fullSupportCMNorm_neg_one hd hm]
  exact strictMonoOn_fullSupportCMNorm d hm hη.le le_rfl hη

/-! ### 3. Derivative of `bifurcationH` and Auxiliary Polynomial `fullSupportG` -/

/-- Auxiliary polynomial `G_fs(η) = 1 + (m - 1)(d + 1) η s(η) + (m - 2)(1 + d(m - 1)) s(η)^2`
governing the sign of `H'(η)`. -/
def fullSupportG (d : ℕ) (m η : ℝ) : ℝ :=
  1 + (m - 1) * ((d : ℝ) + 1) * η * fullSupportCMNorm d m η +
    (m - 2) * (1 + (d : ℝ) * (m - 1)) * fullSupportCMNorm d m η ^ 2

/-- Definitional unfolding of `fullSupportG`. -/
theorem fullSupportG_def (d : ℕ) (m η : ℝ) : fullSupportG d m η =
    1 + (m - 1) * ((d : ℝ) + 1) * η * fullSupportCMNorm d m η +
      (m - 2) * (1 + (d : ℝ) * (m - 1)) * fullSupportCMNorm d m η ^ 2 := (rfl)

/-- Factored quadratic identity relating `fullSupportG` to the full-support stability
polynomial. -/
theorem fullSupportG_eq_neg_quad (d : ℕ) (m η : ℝ) :
    fullSupportG d m η =
      -((η + (m - 2) * fullSupportCMNorm d m η) *
        (-fullSupportCMNorm d m η - η - fullSupportCMNorm d m η * (d : ℝ) * (m - 1)) +
        η ^ 2 - 1) := by
  rw [fullSupportG_def]; ring

/-- Derivative of `bifurcationH d m` on `η < -1` (`2 ≤ d`, `1 < m`) in terms of `fullSupportG`. -/
theorem hasDerivAt_bifurcationH {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (bifurcationH d m)
      (bifurcationH d m η * fullSupportG d m η /
        ((m - 1) * fullSupportCMNorm d m η * (η ^ 2 - 1))) η := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hη2 : 0 < η ^ 2 - 1 := by nlinarith
  have hD : 0 < fullSupportDenom d m η := fullSupportDenom_pos d hm hη.le
  have hH : 0 < bifurcationH d m η := bifurcationH_pos hd1 hm hη.le
  have hκ : 0 < (bifurcationH d m η)⁻¹ := inv_pos.mpr hH
  have hs : 0 < fullSupportCMNorm d m η := fullSupportCMNorm_pos d hm hη.le
  obtain ⟨h1, hs_eq⟩ :=
    (fullSupport_consistency_iff hd1 hm hκ hs hη.le).mpr ⟨rfl, inv_inv (bifurcationH d m η)⟩
  obtain ⟨hIA, hIB⟩ := fullSupport_singular_ratios hd hm hη
  obtain ⟨hB, _, _⟩ := lemma_ABC_fullSupport_system hd hm hκ hs hη.le (northPole d) h1 hs_eq
  have hA := lemma_ABC_fullSupport_momentA hd hm hκ hs hη (northPole d) h1 hs_eq
  let c₀ : ℝ := ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1)
  have hH_eq : bifurcationH d m =
      fun x ↦ c₀ * fullSupportNumer d m x * fullSupportDenom d m x ^ (m - 2) := by
    ext x; rw [bifurcationH_def]
  conv => enter [1]; rw [hH_eq]
  have hd_left := (hasDerivAt_fullSupportNumer d hm hη).const_mul c₀
  have hd_right := (hasDerivAt_fullSupportDenom d hm hη).rpow_const (p := m - 2) (Or.inl hD.ne')
  refine (hd_left.mul hd_right).congr_deriv ?_
  set IA := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1)
  set IB := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ ((2 - m) / (m - 1)) * Real.sin θ ^ (d - 1) * Real.cos θ
  have hrpow_sub : fullSupportDenom d m η ^ (m - 2 - 1) =
      fullSupportDenom d m η ^ (m - 2) / fullSupportDenom d m η :=
    Real.rpow_sub_one hD.ne' (m - 2)
  have hH_val : c₀ * fullSupportNumer d m η * fullSupportDenom d m η ^ (m - 2) =
      bifurcationH d m η := (bifurcationH_def d m η).symm
  have hN_eq : fullSupportNumer d m η = fullSupportCMNorm d m η * fullSupportDenom d m η := by
    rw [fullSupportCMNorm_def, div_mul_cancel₀ _ hD.ne']
  have hstep1 : c₀ * (-(1 / (m - 1)) * IB) * fullSupportDenom d m η ^ (m - 2) +
        c₀ * fullSupportNumer d m η *
          (-(1 / (m - 1)) * IA * (m - 2) * fullSupportDenom d m η ^ (m - 2 - 1)) =
      -(bifurcationH d m η / (m - 1)) *
        ((IB / fullSupportDenom d m η) / fullSupportCMNorm d m η +
          (m - 2) * (IA / fullSupportDenom d m η)) := by
    rw [hrpow_sub, ← hH_val, hN_eq]
    field_simp [hm1.ne', hs.ne', hD.ne']; ring
  rw [hstep1, hIA, hIB, hB, hA, fullSupportG_eq_neg_quad]
  field_simp [hm1.ne', hm0.ne', hH.ne', hκ.ne', hs.ne', hη2.ne']
  ring

/-! ### 4. Rescaled Colatitude Integrals and Asymptotics as `η → -∞` -/

private def rescaledParamIntegral (r : ℝ) (w : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (1 + u * Real.cos θ) ^ r * w θ

private theorem continuousOn_rescaledParamIntegral (r : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    ContinuousOn (rescaledParamIntegral r w) (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  let g : ℝ → ℝ := fun u ↦ max (-(1 / 2 : ℝ)) (min (1 / 2) u)
  have hg_cont : Continuous g := continuous_const.max (continuous_const.min continuous_id)
  have hg_pos : ∀ u θ : ℝ, 0 < 1 + g u * Real.cos θ := fun u θ ↦ by
    have hgu : |g u| ≤ 1 / 2 := abs_le.mpr ⟨le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩
    have hmul : |g u * Real.cos θ| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans
        (by linarith)
    linarith [(abs_le.mp hmul).1]
  have hf : Continuous (Function.uncurry fun u θ : ℝ ↦
      (1 + g u * Real.cos θ) ^ r * w θ) :=
    ((continuous_const.add ((hg_cont.comp continuous_fst).mul
      (Real.continuous_cos.comp continuous_snd))).rpow_const
      fun q ↦ Or.inl (hg_pos q.1 q.2).ne').mul (hw.comp continuous_snd)
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf 0 Real.pi
  refine hcont.continuousOn.congr fun u hu ↦ ?_
  have hgu : g u = u := by dsimp only [g]; rw [min_eq_right hu.2, max_eq_right hu.1]
  simp [rescaledParamIntegral, hgu]

private theorem hasDerivAt_rescaledParamIntegral (r : ℝ) {w : ℝ → ℝ} (hw : Continuous w) {u : ℝ}
    (hu : u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt (rescaledParamIntegral r w)
      (r * rescaledParamIntegral (r - 1) (fun θ ↦ w θ * Real.cos θ) u) u := by
  let δ : ℝ := min (u - -(1 / 2)) (1 / 2 - u) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
  let s : Set ℝ := Icc (u - δ) (u + δ)
  have hs_nhds : s ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  have hbnd_s : ∀ x ∈ s, ∀ θ : ℝ,
      1 / 2 ≤ 1 + x * Real.cos θ ∧ 1 + x * Real.cos θ ≤ 3 / 2 := fun x hx θ ↦ by
    have hx1 : -(1 / 2) < x := by
      have h1 : δ ≤ (u - -(1 / 2)) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
      linarith [hx.1]
    have hx2 : x < 1 / 2 := by
      have h2 : δ ≤ (1 / 2 - u) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
      linarith [hx.2]
    have hmul : |x * Real.cos θ| ≤ |x| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    have habs : |x| < 1 / 2 := abs_lt.mpr ⟨hx1, hx2⟩
    obtain ⟨hm1, hm2⟩ := abs_le.mp hmul
    exact ⟨by linarith, by linarith⟩
  have hpos_s : ∀ x ∈ s, ∀ θ : ℝ, 0 < 1 + x * Real.cos θ := fun x hx θ ↦
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hbnd_s x hx θ).1
  obtain ⟨Cw, hCw⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (f := fun θ ↦ w θ * Real.cos θ) (s := uIcc 0 Real.pi)
    (hw.mul Real.continuous_cos).continuousOn
  let R : ℝ := max ((1 / 2 : ℝ) ^ (r - 1)) ((3 / 2 : ℝ) ^ (r - 1))
  let M : ℝ := |r| * (R * Cw)
  let F : ℝ → ℝ → ℝ := fun x θ ↦ (1 + x * Real.cos θ) ^ r * w θ
  let F' : ℝ → ℝ → ℝ := fun x θ ↦ r * ((1 + x * Real.cos θ) ^ (r - 1) * (w θ * Real.cos θ))
  have hF_cont : ∀ x ∈ s, Continuous (F x) := fun x hx ↦
    (((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
      fun θ ↦ Or.inl (hpos_s x hx θ).ne').mul hw)
  have hu_mem : u ∈ s := ⟨by linarith, by linarith⟩
  have hF'_cont_u : Continuous (F' u) :=
    continuous_const.mul (((continuous_const.add
      (continuous_const.mul Real.continuous_cos)).rpow_const
      fun θ ↦ Or.inl (hpos_s u hu_mem θ).ne').mul (hw.mul Real.continuous_cos))
  have hbound : ∀ θ ∈ Ι (0 : ℝ) Real.pi, ∀ x ∈ s, ‖F' x θ‖ ≤ M := fun θ hθ x hx ↦ by
    have hrpow_nn : 0 ≤ (1 + x * Real.cos θ) ^ (r - 1) :=
      Real.rpow_nonneg (hpos_s x hx θ).le _
    have hrpow_le : (1 + x * Real.cos θ) ^ (r - 1) ≤ R :=
      rpow_le_max_endpoints (by norm_num) (hbnd_s x hx θ).1 (hbnd_s x hx θ).2
    have hw_le : ‖w θ * Real.cos θ‖ ≤ Cw := hCw θ (uIoc_subset_uIcc hθ)
    dsimp only [F', M]
    rw [norm_mul, norm_mul, Real.norm_eq_abs r, Real.norm_of_nonneg hrpow_nn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hrpow_le hw_le (norm_nonneg _) (hrpow_nn.trans hrpow_le)) (abs_nonneg _)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (μ := volume) (F := F) (F' := F') (bound := fun _ ↦ M) hs_nhds
    (Filter.Eventually.mono hs_nhds fun x hx ↦ (hF_cont x hx).aestronglyMeasurable)
    ((hF_cont u hu_mem).intervalIntegrable 0 Real.pi)
    hF'_cont_u.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx ↦ by
      refine ((((hasDerivAt_const x (1 : ℝ)).fun_add
        ((hasDerivAt_id' x).mul_const (Real.cos θ))).rpow_const (p := r)
        (Or.inl (hpos_s x hx θ).ne')).mul_const (w θ)).congr_deriv ?_
      dsimp only [F']; ring)).2
  have hdef : rescaledParamIntegral r w = fun x ↦ ∫ θ in (0 : ℝ)..Real.pi, F x θ := rfl
  rw [hdef, rescaledParamIntegral, ← intervalIntegral.integral_const_mul]
  exact hmain

private def rescaledJ0 (d : ℕ) (m u : ℝ) : ℝ :=
  rescaledParamIntegral (1 / (m - 1)) (fun θ ↦ Real.sin θ ^ (d - 1)) u

private def rescaledJ1 (d : ℕ) (m u : ℝ) : ℝ :=
  rescaledParamIntegral (1 / (m - 1)) (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) u

private def rescaledK1 (d : ℕ) (m u : ℝ) : ℝ :=
  rescaledParamIntegral ((2 - m) / (m - 1)) (fun θ ↦ Real.sin θ ^ (d + 1)) u

private theorem cos_sub_rpow_integral_eq_rescaled (p : ℝ) (w : ℝ → ℝ) {η : ℝ} (hη : η ≤ -2) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ p * w θ) =
      (-η) ^ p * rescaledParamIntegral p w (-η)⁻¹ := by
  have hneg : 0 < -η := by linarith
  have hη_ne : η ≠ 0 := by linarith
  have hu_le : (-η)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hneg (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; linarith
  rw [rescaledParamIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have h1u : 0 ≤ 1 + (-η)⁻¹ * Real.cos θ := by
    have h : |(-η)⁻¹ * Real.cos θ| ≤ (-η)⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hneg)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hneg.le) (Real.abs_cos_le_one θ)
    linarith [(abs_le.mp h).1, hu_le]
  have hsplit : Real.cos θ - η = (-η) * (1 + (-η)⁻¹ * Real.cos θ) := by
    field_simp [hη_ne]; ring
  rw [hsplit, Real.mul_rpow hneg.le h1u, mul_assoc]

private theorem fullSupportDenom_eq_rescaledJ0 (d : ℕ) (m : ℝ) {η : ℝ} (hη : η ≤ -2) :
    fullSupportDenom d m η = (-η) ^ (1 / (m - 1)) * rescaledJ0 d m (-η)⁻¹ :=
  cos_sub_rpow_integral_eq_rescaled (1 / (m - 1)) (fun θ ↦ Real.sin θ ^ (d - 1)) hη

private theorem fullSupportNumer_eq_rescaledJ1 (d : ℕ) (m : ℝ) {η : ℝ} (hη : η ≤ -2) :
    fullSupportNumer d m η = (-η) ^ (1 / (m - 1)) * rescaledJ1 d m (-η)⁻¹ := by
  simpa only [fullSupportNumer_def, rescaledJ1, mul_assoc] using
    cos_sub_rpow_integral_eq_rescaled (1 / (m - 1))
      (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) hη

private theorem rescaledJ1_eq_mul_rescaledK1 {d : ℕ} (hd : 1 ≤ d) {m u : ℝ} (hm : 1 < m)
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    rescaledJ1 d m u = (u / ((d : ℝ) * (m - 1))) * rescaledK1 d m u := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let p : ℝ := 1 / (m - 1)
  let q : ℝ := (2 - m) / (m - 1)
  have hpm1 : p - 1 = q := by dsimp only [p, q]; field_simp [hm1.ne']; ring
  have hpos_u : ∀ θ : ℝ, 0 < 1 + u * Real.cos θ := fun θ ↦ by
    have hmul : |u * Real.cos θ| ≤ |u| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    have habs : |u| < 1 := abs_lt.mpr hu
    linarith [(abs_le.mp hmul).1]
  let Φ : ℝ → ℝ := fun θ ↦ (1 / (d : ℝ)) * (1 + u * Real.cos θ) ^ p * Real.sin θ ^ d
  let f₁ : ℝ → ℝ := fun θ ↦ (1 + u * Real.cos θ) ^ p * (Real.sin θ ^ (d - 1) * Real.cos θ)
  let f₂ : ℝ → ℝ :=
    fun θ ↦ (u / ((d : ℝ) * (m - 1))) * ((1 + u * Real.cos θ) ^ q * Real.sin θ ^ (d + 1))
  have hf₁c : Continuous f₁ :=
    (((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
      fun θ ↦ Or.inl (hpos_u θ).ne').mul (by fun_prop))
  have hf₂c : Continuous f₂ :=
    continuous_const.mul (((continuous_const.add
      (continuous_const.mul Real.continuous_cos)).rpow_const
      fun θ ↦ Or.inl (hpos_u θ).ne').mul (by fun_prop))
  have hdΦ : ∀ θ ∈ uIcc 0 Real.pi, HasDerivAt Φ (f₁ θ - f₂ θ) θ := fun θ _ ↦ by
    have hdl : HasDerivAt (fun t ↦ (1 / (d : ℝ)) * (1 + u * Real.cos t) ^ p)
        ((1 / (d : ℝ)) * ((u * -Real.sin θ) * p * (1 + u * Real.cos θ) ^ (p - 1))) θ :=
      ((((hasDerivAt_const θ (1 : ℝ)).fun_add
        ((Real.hasDerivAt_cos θ).const_mul u)).rpow_const (p := p)
        (Or.inl (hpos_u θ).ne')).const_mul (1 / (d : ℝ))).congr_deriv (by ring)
    refine (hdl.mul ((Real.hasDerivAt_sin θ).fun_pow d)).congr_deriv ?_
    have hsin_pow : Real.sin θ * Real.sin θ ^ d = Real.sin θ ^ (d + 1) := (pow_succ' _ d).symm
    dsimp only [f₁, f₂, p]; rw [hpm1]
    calc (1 / (d : ℝ)) * (u * -Real.sin θ * (1 / (m - 1)) * (1 + u * Real.cos θ) ^ q) *
            Real.sin θ ^ d +
          (1 / (d : ℝ)) * (1 + u * Real.cos θ) ^ (1 / (m - 1)) *
            ((d : ℝ) * Real.sin θ ^ (d - 1) * Real.cos θ)
        = ((1 / (d : ℝ)) * (d : ℝ)) * (1 + u * Real.cos θ) ^ (1 / (m - 1)) *
            (Real.sin θ ^ (d - 1) * Real.cos θ) -
          (u / ((d : ℝ) * (m - 1))) *
            ((1 + u * Real.cos θ) ^ q * (Real.sin θ * Real.sin θ ^ d)) := by
            field_simp [hd_pos.ne', hm1.ne']; ring
      _ = f₁ θ - f₂ θ := by
          dsimp only [f₁, f₂, p]
          rw [one_div_mul_cancel hd_pos.ne', one_mul, hsin_pow]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdΦ
    ((hf₁c.sub hf₂c).intervalIntegrable 0 Real.pi)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, zero_pow (by omega : d ≠ 0)]
  have hΦpi : Φ Real.pi = 0 := by simp [Φ, zero_pow (by omega : d ≠ 0)]
  rw [hΦpi, hΦ0, sub_self, intervalIntegral.integral_sub (hf₁c.intervalIntegrable _ _)
    (hf₂c.intervalIntegrable _ _)] at hftc
  simpa only [rescaledJ1, rescaledK1, rescaledParamIntegral, f₁, f₂, p, q,
    intervalIntegral.integral_const_mul] using sub_eq_zero.mp hftc

private theorem integral_sin_pow_mul_cos_eq_zero (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k * Real.cos θ = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Real.sin θ ^ k * Real.cos θ) Real.pi (a := 0) (b := Real.pi)
  rw [sub_self, sub_zero] at h
  have hneg : (∫ θ in (0 : ℝ)..Real.pi, Real.sin (Real.pi - θ) ^ k * Real.cos (Real.pi - θ)) =
      -∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k * Real.cos θ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring
  linarith

private theorem integral_sin_pow_zero {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) =
      TauCeti.roundSphereVolume d / Metric.unitSphereArea d := by
  have hA : 0 < Metric.unitSphereArea d := Metric.unitSphereArea_pos hd
  have hz := integral_sphereMeasure_zonal hd (northPole d) (g := fun _ ↦ (1 : ℝ))
    measurable_const.aestronglyMeasurable
  simp only [one_mul, integral_const, smul_eq_mul, sphereMeasure_real_univ] at hz
  exact eq_div_of_mul_eq hA.ne' (by linarith)

private theorem integral_sin_pow_mul_cos_sq {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 =
      (1 / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  have hA : 0 < Metric.unitSphereArea d := Metric.unitSphereArea_pos hd
  have hz := integral_sphereMeasure_zonal hd (northPole d) (g := fun z ↦ z ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable
  rw [integral_sphereMeasure_inner_sq] at hz
  have hcomm : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm, integral_sin_pow_zero hd]
  have heq : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) =
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) / Metric.unitSphereArea d :=
    eq_div_of_mul_eq hA.ne' (by linarith)
  rw [heq]; ring

private theorem integral_sin_pow_succ_two {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d + 1) =
      ((d : ℝ) / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  have heq : (fun θ : ℝ ↦ Real.sin θ ^ (d + 1)) =
      fun θ ↦ Real.sin θ ^ (d - 1) - Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 := by
    ext θ
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linear_combination -(Real.sin_sq_add_cos_sq θ)
    rw [show Real.sin θ ^ (d - 1) - Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 =
      Real.sin θ ^ (d - 1) * (1 - Real.cos θ ^ 2) by ring, h1, ← pow_add,
      show d - 1 + 2 = d + 1 by omega]
  have hi1 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (d - 1)) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  have hi2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
  rw [heq, intervalIntegral.integral_sub hi1 hi2, integral_sin_pow_mul_cos_sq hd]
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hd1]; ring

private theorem integral_sin_pow_mul_cos_pow_four {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ ^ 4 =
      (3 / (((d : ℝ) + 1) * ((d : ℝ) + 3))) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  let Ψ : ℝ → ℝ := fun θ ↦ Real.cos θ ^ 3 * Real.sin θ ^ d
  let g₁ : ℝ → ℝ := fun θ ↦ ((d : ℝ) + 3) * (Real.sin θ ^ (d - 1) * Real.cos θ ^ 4)
  let g₂ : ℝ → ℝ := fun θ ↦ 3 * (Real.sin θ ^ (d - 1) * Real.cos θ ^ 2)
  have hg₁c : Continuous g₁ := by dsimp only [g₁]; fun_prop
  have hg₂c : Continuous g₂ := by dsimp only [g₂]; fun_prop
  have hdΨ : ∀ θ ∈ uIcc 0 Real.pi, HasDerivAt Ψ (g₁ θ - g₂ θ) θ := fun θ _ ↦ by
    refine (((Real.hasDerivAt_cos θ).fun_pow 3).mul
      ((Real.hasDerivAt_sin θ).fun_pow d)).congr_deriv ?_
    have hsin_pow : Real.sin θ * Real.sin θ ^ d = Real.sin θ ^ (d - 1) * Real.sin θ ^ 2 := by
      rw [← pow_succ', ← pow_add, show d - 1 + 2 = d + 1 by omega]
    have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq θ
    dsimp only [g₁, g₂]
    calc 3 * Real.cos θ ^ (3 - 1) * -Real.sin θ * Real.sin θ ^ d +
            Real.cos θ ^ 3 * ((d : ℝ) * Real.sin θ ^ (d - 1) * Real.cos θ)
        = -3 * Real.cos θ ^ 2 * (Real.sin θ * Real.sin θ ^ d) +
            (d : ℝ) * Real.sin θ ^ (d - 1) * Real.cos θ ^ 4 := by ring
      _ = g₁ θ - g₂ θ := by dsimp only [g₁, g₂]; rw [hsin_pow, h1]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdΨ
    ((hg₁c.sub hg₂c).intervalIntegrable 0 Real.pi)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, zero_pow (by omega : d ≠ 0)]
  have hΨpi : Ψ Real.pi = 0 := by simp [Ψ, zero_pow (by omega : d ≠ 0)]
  rw [hΨpi, hΨ0, sub_self, intervalIntegral.integral_sub (hg₁c.intervalIntegrable _ _)
    (hg₂c.intervalIntegrable _ _)] at hftc
  have heq := sub_eq_zero.mp hftc
  simp only [g₁, g₂, intervalIntegral.integral_const_mul] at heq
  have hd3 : ((d : ℝ) + 3) ≠ 0 := by positivity
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hlin : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ ^ 4) * ((d : ℝ) + 3) =
      3 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 := by linarith
  rw [eq_div_of_mul_eq hd3 hlin, integral_sin_pow_mul_cos_sq hd]
  field_simp [hd1, hd3]

private theorem rescaledJ0_zero (d : ℕ) (m : ℝ) :
    rescaledJ0 d m 0 = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  simp [rescaledJ0, rescaledParamIntegral]

private theorem rescaledK1_zero (d : ℕ) (m : ℝ) :
    rescaledK1 d m 0 = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d + 1) := by
  simp [rescaledK1, rescaledParamIntegral]

private theorem rescaledJ0_pos_of_mem_Icc (d : ℕ) (m : ℝ) {u : ℝ}
    (hu : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : 0 < rescaledJ0 d m u := by
  rw [rescaledJ0, rescaledParamIntegral]
  have hpos_u : ∀ θ : ℝ, 0 < 1 + u * Real.cos θ := fun θ ↦ by
    have hmul : |u * Real.cos θ| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans
        (by linarith [abs_le.mpr hu])
    linarith [(abs_le.mp hmul).1]
  have hfc : Continuous (fun θ ↦ (1 + u * Real.cos θ) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)) :=
    ((continuous_const.add (continuous_const.mul Real.continuous_cos)).rpow_const
      fun θ ↦ Or.inl (hpos_u θ).ne').mul (by fun_prop)
  exact intervalIntegral.integral_pos Real.pi_pos hfc.continuousOn
    (fun θ hθ ↦ mul_nonneg (Real.rpow_nonneg (hpos_u θ).le _)
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩) _))
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩,
      mul_pos (Real.rpow_pos_of_pos (hpos_u _) _)
        (pow_pos (Real.sin_pos_of_mem_Ioo ⟨by positivity, by linarith [Real.pi_pos]⟩) _)⟩

private theorem bifurcationH_eq_rescaled {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η ≤ -2) :
    bifurcationH d m η =
      (1 / (m * (d : ℝ))) * Metric.unitSphereArea d ^ (m - 1) *
        rescaledK1 d m (-η)⁻¹ * rescaledJ0 d m (-η)⁻¹ ^ (m - 2) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hneg : 0 < -η := by linarith
  have hu_le : (-η)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hneg (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; linarith
  have hu_Ioo : (-η)⁻¹ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [inv_pos.mpr hneg], by linarith⟩
  have hJ0_pos : 0 < rescaledJ0 d m (-η)⁻¹ :=
    rescaledJ0_pos_of_mem_Icc d m ⟨by linarith [inv_pos.mpr hneg], hu_le⟩
  rw [bifurcationH_def, fullSupportNumer_eq_rescaledJ1 d m hη,
    fullSupportDenom_eq_rescaledJ0 d m hη, rescaledJ1_eq_mul_rescaledK1 hd hm hu_Ioo,
    Real.mul_rpow (Real.rpow_nonneg hneg.le _) hJ0_pos.le,
    ← Real.rpow_mul hneg.le]
  have hrpow_combine : (-η) ^ (1 / (m - 1)) * (-η) ^ (1 / (m - 1) * (m - 2)) = -η := by
    rw [← Real.rpow_add hneg, show 1 / (m - 1) + 1 / (m - 1) * (m - 2) = 1 by
      field_simp [hm1.ne']; ring, Real.rpow_one]
  calc ((m - 1) / m) * Metric.unitSphereArea d ^ (m - 1) *
          ((-η) ^ (1 / (m - 1)) * ((-η)⁻¹ / ((d : ℝ) * (m - 1)) * rescaledK1 d m (-η)⁻¹)) *
          ((-η) ^ (1 / (m - 1) * (m - 2)) * rescaledJ0 d m (-η)⁻¹ ^ (m - 2))
      = ((-η) ^ (1 / (m - 1)) * (-η) ^ (1 / (m - 1) * (m - 2))) * (-η)⁻¹ *
          (((m - 1) / m) / ((d : ℝ) * (m - 1))) * Metric.unitSphereArea d ^ (m - 1) *
          rescaledK1 d m (-η)⁻¹ * rescaledJ0 d m (-η)⁻¹ ^ (m - 2) := by ring
    _ = (1 / (m * (d : ℝ))) * Metric.unitSphereArea d ^ (m - 1) *
          rescaledK1 d m (-η)⁻¹ * rescaledJ0 d m (-η)⁻¹ ^ (m - 2) := by
        rw [hrpow_combine, mul_inv_cancel₀ hneg.ne', one_mul]
        congr 3; field_simp [hm1.ne', hm0.ne', hd_pos.ne']

/-- As `η → -∞`, the full-support centre-of-mass norm `fullSupportCMNorm d m η` tends to `0`
(`1 ≤ d`, `1 < m`). -/
theorem tendsto_fullSupportCMNorm_atBot {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (fullSupportCMNorm d m) atBot (𝓝 0) := by
  have hu_tendsto : Tendsto (fun η : ℝ ↦ (-η)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  have hK1_cont : ContinuousAt (rescaledK1 d m) 0 :=
    (continuousOn_rescaledParamIntegral ((2 - m) / (m - 1))
      (w := fun θ ↦ Real.sin θ ^ (d + 1)) (by fun_prop)).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hJ0_cont : ContinuousAt (rescaledJ0 d m) 0 :=
    (continuousOn_rescaledParamIntegral (1 / (m - 1))
      (w := fun θ ↦ Real.sin θ ^ (d - 1)) (by fun_prop)).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hJ0_pos : 0 < rescaledJ0 d m 0 :=
    rescaledJ0_pos_of_mem_Icc d m (u := 0) ⟨by norm_num, by norm_num⟩
  have hzero : ((0 : ℝ) / ((d : ℝ) * (m - 1)) * rescaledK1 d m 0) / rescaledJ0 d m 0 = 0 := by
    simp
  have hlim : Tendsto (fun η : ℝ ↦
      ((-η)⁻¹ / ((d : ℝ) * (m - 1)) * rescaledK1 d m (-η)⁻¹) / rescaledJ0 d m (-η)⁻¹)
      atBot (𝓝 0) := by
    rw [← hzero]
    exact (((hu_tendsto.div_const _).mul (hK1_cont.tendsto.comp hu_tendsto)).div
      (hJ0_cont.tendsto.comp hu_tendsto) hJ0_pos.ne')
  refine hlim.congr' ?_
  filter_upwards [eventually_le_atBot (-2 : ℝ)] with η hη
  have hneg : 0 < -η := by linarith
  have hu_le : (-η)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hneg (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; linarith
  have hu_Ioo : (-η)⁻¹ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [inv_pos.mpr hneg], by linarith⟩
  have hrpow : (-η) ^ (1 / (m - 1)) ≠ 0 := (Real.rpow_pos_of_pos hneg _).ne'
  rw [fullSupportCMNorm_def, fullSupportNumer_eq_rescaledJ1 d m hη,
    fullSupportDenom_eq_rescaledJ0 d m hη, mul_div_mul_left _ _ hrpow,
    rescaledJ1_eq_mul_rescaledK1 hd hm hu_Ioo]

/-- As `η → -∞`, `bifurcationH d m η` tends to `(kappa1 d m)⁻¹` (`1 ≤ d`, `1 < m`). -/
theorem tendsto_bifurcationH_atBot {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (bifurcationH d m) atBot (𝓝 (kappa1 d m)⁻¹) := by
  have hm0 : 0 < m := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hA : 0 < Metric.unitSphereArea d := Metric.unitSphereArea_pos hd
  have hV : 0 < TauCeti.roundSphereVolume d := TauCeti.roundSphereVolume_pos d
  have hu_tendsto : Tendsto (fun η : ℝ ↦ (-η)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  have hK1_cont : ContinuousAt (rescaledK1 d m) 0 :=
    (continuousOn_rescaledParamIntegral ((2 - m) / (m - 1))
      (w := fun θ ↦ Real.sin θ ^ (d + 1)) (by fun_prop)).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hJ0_cont : ContinuousAt (rescaledJ0 d m) 0 :=
    (continuousOn_rescaledParamIntegral (1 / (m - 1))
      (w := fun θ ↦ Real.sin θ ^ (d - 1)) (by fun_prop)).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hJ0_pos : 0 < rescaledJ0 d m 0 :=
    rescaledJ0_pos_of_mem_Icc d m (u := 0) ⟨by norm_num, by norm_num⟩
  have hJ0_rpow : Tendsto (fun η : ℝ ↦ rescaledJ0 d m (-η)⁻¹ ^ (m - 2)) atBot
      (𝓝 (rescaledJ0 d m 0 ^ (m - 2))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hJ0_pos.ne')).tendsto.comp
      (hJ0_cont.tendsto.comp hu_tendsto)
  have hval : (1 / (m * (d : ℝ))) * Metric.unitSphereArea d ^ (m - 1) *
        rescaledK1 d m 0 * rescaledJ0 d m 0 ^ (m - 2) = (kappa1 d m)⁻¹ := by
    rw [rescaledK1_zero, rescaledJ0_zero, integral_sin_pow_succ_two hd, integral_sin_pow_zero hd]
    have hVA : 0 < TauCeti.roundSphereVolume d / Metric.unitSphereArea d := div_pos hV hA
    have hrpow_va : (TauCeti.roundSphereVolume d / Metric.unitSphereArea d) *
          (TauCeti.roundSphereVolume d / Metric.unitSphereArea d) ^ (m - 2) =
        (TauCeti.roundSphereVolume d / Metric.unitSphereArea d) ^ (m - 1) := by
      rw [show m - 1 = (m - 2) + 1 by ring, Real.rpow_add_one hVA.ne', mul_comm]
    have hmul_va : Metric.unitSphereArea d ^ (m - 1) *
          (TauCeti.roundSphereVolume d / Metric.unitSphereArea d) ^ (m - 1) =
        TauCeti.roundSphereVolume d ^ (m - 1) := by
      rw [← Real.mul_rpow hA.le hVA.le, mul_div_cancel₀ _ hA.ne']
    rw [show (1 / (m * (d : ℝ))) * Metric.unitSphereArea d ^ (m - 1) *
            ((d : ℝ) / ((d : ℝ) + 1) *
              (TauCeti.roundSphereVolume d / Metric.unitSphereArea d)) *
            (TauCeti.roundSphereVolume d / Metric.unitSphereArea d) ^ (m - 2) =
          ((1 / (m * (d : ℝ))) * ((d : ℝ) / ((d : ℝ) + 1))) *
            (Metric.unitSphereArea d ^ (m - 1) *
              ((TauCeti.roundSphereVolume d / Metric.unitSphereArea d) *
                (TauCeti.roundSphereVolume d / Metric.unitSphereArea d) ^ (m - 2))) by ring,
      hrpow_va, hmul_va, kappa1_def, inv_div]
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm0.ne', hd_pos.ne', hd1]
  have hlim : Tendsto (fun η : ℝ ↦ (1 / (m * (d : ℝ))) * Metric.unitSphereArea d ^ (m - 1) *
      rescaledK1 d m (-η)⁻¹ * rescaledJ0 d m (-η)⁻¹ ^ (m - 2)) atBot (𝓝 (kappa1 d m)⁻¹) := by
    rw [← hval]
    exact ((tendsto_const_nhds.mul (hK1_cont.tendsto.comp hu_tendsto)).mul hJ0_rpow)
  exact hlim.congr' (by filter_upwards [eventually_le_atBot (-2 : ℝ)] with η hη
                        exact (bifurcationH_eq_rescaled hd hm hη).symm)

/-! ### 5. Monotonicity Trichotomy of `bifurcationH` and Critical Interaction Corollaries -/

private theorem fullSupportG_root_deriv {d : ℕ} (hd : 2 ≤ d) {m η₀ : ℝ} (hm : 1 < m)
    (hη₀ : η₀ < -1) (hroot : fullSupportG d m η₀ = 0) :
    let s₀ := fullSupportCMNorm d m η₀
    0 < 1 - (m - 2) ^ 2 * s₀ ^ 2 ∧
      HasDerivAt (fullSupportG d m)
        ((m - 1) * ((d : ℝ) + 1) * (m - 2) * ((m - 1) * ((d : ℝ) - 1) + 2) * s₀ ^ 3 /
          (1 - (m - 2) ^ 2 * s₀ ^ 2)) η₀ := by
  intro s₀
  have hd1 : 1 ≤ d := by omega
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hη2 : 0 < η₀ ^ 2 - 1 := by nlinarith
  have hs₀_pos : 0 < s₀ := fullSupportCMNorm_pos d hm hη₀.le
  have hs₀_lt : s₀ < 1 / (1 + (d : ℝ) * (m - 1)) := fullSupportCMNorm_lt_neg_one_val hd1 hm hη₀
  let X : ℝ := m - 2
  let Y : ℝ := 1 + (d : ℝ) * (m - 1)
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have hYs_lt : Y * s₀ < 1 := (lt_div_iff₀' hY_pos).mp hs₀_lt
  have h1Y_pos : 0 < 1 - Y ^ 2 * s₀ ^ 2 := by
    have h0 : 0 < Y * s₀ := mul_pos hY_pos hs₀_pos
    nlinarith
  have hXY_sum : X + Y = (m - 1) * ((d : ℝ) + 1) := by dsimp only [X, Y]; ring
  have hG_eq : 1 + (X + Y) * η₀ * s₀ + X * Y * s₀ ^ 2 = 0 := by
    rw [hXY_sum]; simpa only [fullSupportG_def, X, Y] using hroot
  have hprod : (X + Y) ^ 2 * s₀ ^ 2 * (η₀ ^ 2 - 1) =
      (1 - X ^ 2 * s₀ ^ 2) * (1 - Y ^ 2 * s₀ ^ 2) := by
    linear_combination ((X + Y) * η₀ * s₀ - 1 - X * Y * s₀ ^ 2) * hG_eq
  have hlhs_pos : 0 < (X + Y) ^ 2 * s₀ ^ 2 * (η₀ ^ 2 - 1) := by
    rw [hXY_sum]; positivity
  have h1X_pos : 0 < 1 - X ^ 2 * s₀ ^ 2 := by
    rw [hprod] at hlhs_pos; nlinarith
  refine ⟨h1X_pos, ?_⟩
  have hd_cm := hasDerivAt_fullSupportCMNorm hd hm hη₀
  have hd_G : HasDerivAt (fullSupportG d m)
      ((X + Y) * (1 * s₀ + η₀ * ((1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2) /
          ((m - 1) * (η₀ ^ 2 - 1)))) +
        X * Y * (2 * s₀ ^ (2 - 1) * ((1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2) /
          ((m - 1) * (η₀ ^ 2 - 1))))) η₀ := by
    have hfun : fullSupportG d m = fun η ↦
        1 + (X + Y) * (η * fullSupportCMNorm d m η) + X * Y * fullSupportCMNorm d m η ^ 2 := by
      ext η; rw [fullSupportG_def, hXY_sum]; ring
    rw [hfun]
    exact (((hasDerivAt_const η₀ (1 : ℝ)).fun_add
      (((hasDerivAt_id' η₀).mul hd_cm).const_mul (X + Y))).fun_add
      ((hd_cm.fun_pow 2).const_mul (X * Y))).congr_deriv (by dsimp only [s₀, Y]; ring)
  refine hd_G.congr_deriv ?_
  have hnum_cm : (X + Y) * (1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2) =
      (m - 1) * (1 - Y ^ 2 * s₀ ^ 2) := by
    dsimp only [X, Y] at hG_eq ⊢
    linear_combination ((d : ℝ) * (m - 1)) * hG_eq
  have hXY_ne : X + Y ≠ 0 := by rw [hXY_sum]; positivity
  have hcm_val : (1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2) / ((m - 1) * (η₀ ^ 2 - 1)) =
      (X + Y) * s₀ ^ 2 / (1 - X ^ 2 * s₀ ^ 2) := by
    have h1 : (X + Y) * s₀ ^ 2 *
        ((X + Y) * (1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2)) =
        (X + Y) * s₀ ^ 2 * ((m - 1) * (1 - Y ^ 2 * s₀ ^ 2)) := by rw [hnum_cm]
    rw [div_eq_div_iff (mul_ne_zero hm1.ne' hη2.ne') h1X_pos.ne']
    have h2 : (1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2) * (1 - X ^ 2 * s₀ ^ 2) *
          ((X + Y) ^ 2 * s₀ ^ 2 * (1 - Y ^ 2 * s₀ ^ 2)) =
        (X + Y) * s₀ ^ 2 * ((m - 1) * (η₀ ^ 2 - 1)) *
          ((X + Y) ^ 2 * s₀ ^ 2 * (1 - Y ^ 2 * s₀ ^ 2)) := by
      calc (1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2) * (1 - X ^ 2 * s₀ ^ 2) *
              ((X + Y) ^ 2 * s₀ ^ 2 * (1 - Y ^ 2 * s₀ ^ 2))
          = (X + Y) * s₀ ^ 2 * ((X + Y) * (1 + (d : ℝ) * (m - 1) * η₀ * s₀ - Y * s₀ ^ 2)) *
              (1 - X ^ 2 * s₀ ^ 2) * (1 - Y ^ 2 * s₀ ^ 2) := by ring
        _ = (X + Y) * s₀ ^ 2 * ((m - 1) * (1 - Y ^ 2 * s₀ ^ 2)) *
              ((1 - X ^ 2 * s₀ ^ 2) * (1 - Y ^ 2 * s₀ ^ 2)) := by rw [h1]; ring
        _ = (X + Y) * s₀ ^ 2 * ((m - 1) * (η₀ ^ 2 - 1)) *
              ((X + Y) ^ 2 * s₀ ^ 2 * (1 - Y ^ 2 * s₀ ^ 2)) := by rw [← hprod]; ring
    exact mul_right_cancel₀ (by positivity) h2
  rw [hcm_val, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
  dsimp only [X, Y] at h1X_pos hG_eq ⊢
  field_simp [h1X_pos.ne']
  linear_combination ((m - 1) * ((d : ℝ) + 1)) * hG_eq

private theorem tendsto_sub_div_sq_nhdsGT_zero {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt f (f' t) t)
    (hf'0 : f' 0 = 0) (hf'' : HasDerivAt f' a 0) :
    Tendsto (fun u ↦ (f u - f 0) / u ^ 2) (𝓝[>] 0) (𝓝 ((1 / 2) * a)) := by
  have hslope : Tendsto (fun c ↦ (1 / 2) * (f' c / c)) (𝓝[≠] 0) (𝓝 ((1 / 2) * a)) := by
    have h0 := hf''.tendsto_slope_zero
    simpa only [hf'0, zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div] using
      h0.const_mul (1 / 2 : ℝ)
  rw [Metric.tendsto_nhds] at hslope ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hslope ε hε))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
  have hu_pos : 0 < u := hu.1
  have hu_half : u < 1 / 2 := hu.2.trans_le (min_le_right _ _)
  have hu_δ : u < δ := hu.2.trans_le (min_le_left _ _)
  have hfc : ContinuousOn f (Icc 0 u) := fun t ht ↦
    (hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun t ↦ f' t) hu_pos hfc (fun t ht ↦ hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
    (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t))
  have hc_ne : c ≠ 0 := hc.1.ne'
  have heq : (f u - f 0) / u ^ 2 = (1 / 2) * (f' c / c) := by
    rw [zero_pow two_ne_zero, sub_zero] at hratio
    field_simp [hu_pos.ne', hc_ne] at hratio ⊢; linarith
  rw [heq]
  exact hδ (by rw [Real.dist_0_eq_abs, abs_of_pos hc.1]; exact hc.2.trans hu_δ) hc_ne

private def rescaledS (d : ℕ) (m u : ℝ) : ℝ :=
  rescaledK1 d m u / ((d : ℝ) * (m - 1) * rescaledJ0 d m u)

private theorem tendsto_fullSupportG_inv_div_sq {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 1 < m) :
    Tendsto (fun u : ℝ ↦ fullSupportG d m (-1 / u) / u ^ 2) (𝓝[>] 0)
      (𝓝 ((m - 2) * (2 + ((d : ℝ) - 1) * (m - 1)) /
        ((m - 1) ^ 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 3)))) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hd3 : ((d : ℝ) + 3) ≠ 0 := by positivity
  let p : ℝ := 1 / (m - 1)
  let q : ℝ := (2 - m) / (m - 1)
  set I₀ : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) with hI₀_def
  have hI₀_pos : 0 < I₀ := by
    rw [hI₀_def, ← rescaledJ0_zero d m]
    exact rescaledJ0_pos_of_mem_Icc d m (u := 0) ⟨by norm_num, by norm_num⟩
  have hJ0_d1 : ∀ u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (rescaledJ0 d m)
        (p * rescaledParamIntegral (p - 1)
          (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) u) u :=
    fun u hu ↦ hasDerivAt_rescaledParamIntegral p
      (w := fun θ ↦ Real.sin θ ^ (d - 1)) (by fun_prop) hu
  have hJ0_d1_0 : p * rescaledParamIntegral (p - 1)
      (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) 0 = 0 := by
    simp [rescaledParamIntegral, integral_sin_pow_mul_cos_eq_zero]
  have hJ0_d2 : HasDerivAt
      (fun u ↦ p * rescaledParamIntegral (p - 1)
        (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) u)
      (p * (p - 1) * (1 / ((d : ℝ) + 1)) * I₀) 0 := by
    refine ((hasDerivAt_rescaledParamIntegral (p - 1)
      (w := fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) (by fun_prop)
      ⟨by norm_num, by norm_num⟩).const_mul p).congr_deriv ?_
    simp only [rescaledParamIntegral, zero_mul, add_zero, Real.one_rpow, one_mul, mul_assoc]
    simp_rw [← sq]
    rw [integral_sin_pow_mul_cos_sq hd, ← hI₀_def]
  have hJ0_lim := tendsto_sub_div_sq_nhdsGT_zero hJ0_d1 hJ0_d1_0 hJ0_d2
  have hK1_d1 : ∀ u ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt (rescaledK1 d m)
        (q * rescaledParamIntegral (q - 1)
          (fun θ ↦ Real.sin θ ^ (d + 1) * Real.cos θ) u) u :=
    fun u hu ↦ hasDerivAt_rescaledParamIntegral q
      (w := fun θ ↦ Real.sin θ ^ (d + 1)) (by fun_prop) hu
  have hK1_d1_0 : q * rescaledParamIntegral (q - 1)
      (fun θ ↦ Real.sin θ ^ (d + 1) * Real.cos θ) 0 = 0 := by
    simp [rescaledParamIntegral, integral_sin_pow_mul_cos_eq_zero]
  have hK1_d2 : HasDerivAt
      (fun u ↦ q * rescaledParamIntegral (q - 1)
        (fun θ ↦ Real.sin θ ^ (d + 1) * Real.cos θ) u)
      (q * (q - 1) * ((d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 3))) * I₀) 0 := by
    refine ((hasDerivAt_rescaledParamIntegral (q - 1)
      (w := fun θ ↦ Real.sin θ ^ (d + 1) * Real.cos θ) (by fun_prop)
      ⟨by norm_num, by norm_num⟩).const_mul q).congr_deriv ?_
    simp only [rescaledParamIntegral, zero_mul, add_zero, Real.one_rpow, one_mul, mul_assoc]
    have hsplit : (fun θ : ℝ ↦ Real.sin θ ^ (d + 1) * (Real.cos θ * Real.cos θ)) =
        fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 -
          Real.sin θ ^ (d - 1) * Real.cos θ ^ 4 := by
      ext θ
      have h1 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq θ
      have hpow : Real.sin θ ^ (d + 1) = Real.sin θ ^ (d - 1) * Real.sin θ ^ 2 := by
        rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
      rw [hpow, h1]; ring
    have hi2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ ^ 2)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hi4 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ ^ 4)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    rw [hsplit, intervalIntegral.integral_sub hi2 hi4,
      integral_sin_pow_mul_cos_sq hd, integral_sin_pow_mul_cos_pow_four hd, ← hI₀_def]
    field_simp [hd1, hd3]; ring
  have hK1_lim := tendsto_sub_div_sq_nhdsGT_zero hK1_d1 hK1_d1_0 hK1_d2
  have hJ0_0 : rescaledJ0 d m 0 = I₀ := by rw [rescaledJ0_zero, ← hI₀_def]
  have hK1_0 : rescaledK1 d m 0 = ((d : ℝ) / ((d : ℝ) + 1)) * I₀ := by
    rw [rescaledK1_zero, integral_sin_pow_succ_two hd, ← hI₀_def]
  have hJ0_cont : Tendsto (rescaledJ0 d m) (𝓝[>] 0) (𝓝 I₀) := by
    rw [← hJ0_0]
    exact ((continuousOn_rescaledParamIntegral p
      (w := fun θ ↦ Real.sin θ ^ (d - 1)) (by fun_prop)).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
  have hK1_cont : Tendsto (rescaledK1 d m) (𝓝[>] 0) (𝓝 (((d : ℝ) / ((d : ℝ) + 1)) * I₀)) := by
    rw [← hK1_0]
    exact ((continuousOn_rescaledParamIntegral q
      (w := fun θ ↦ Real.sin θ ^ (d + 1)) (by fun_prop)).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
  have hS0 : rescaledS d m 0 = 1 / ((m - 1) * ((d : ℝ) + 1)) := by
    rw [rescaledS, hK1_0, hJ0_0]
    field_simp [hd_pos.ne', hm1.ne', hI₀_pos.ne', hd1]
  have hS_cont : Tendsto (rescaledS d m) (𝓝[>] 0) (𝓝 (1 / ((m - 1) * ((d : ℝ) + 1)))) := by
    have hval : ((d : ℝ) / ((d : ℝ) + 1) * I₀) / ((d : ℝ) * (m - 1) * I₀) =
        1 / ((m - 1) * ((d : ℝ) + 1)) := by
      field_simp [hd_pos.ne', hm1.ne', hI₀_pos.ne', hd1]
    rw [← hval]
    exact hK1_cont.div (hJ0_cont.const_mul _) (by positivity)
  let aK : ℝ := (1 / 2) * (q * (q - 1) * ((d : ℝ) / (((d : ℝ) + 1) * ((d : ℝ) + 3))) * I₀)
  let aJ : ℝ := (1 / 2) * (p * (p - 1) * (1 / ((d : ℝ) + 1)) * I₀)
  have hS_diff_lim : Tendsto (fun u ↦ (rescaledS d m u - rescaledS d m 0) / u ^ 2) (𝓝[>] 0)
      (𝓝 ((aK * I₀ - ((d : ℝ) / ((d : ℝ) + 1) * I₀) * aJ) /
        ((d : ℝ) * (m - 1) * I₀ * I₀))) := by
    have hlim := ((hK1_lim.mul_const I₀).sub (hJ0_lim.const_mul
      ((d : ℝ) / ((d : ℝ) + 1) * I₀))).div
      ((hJ0_cont.const_mul ((d : ℝ) * (m - 1))).mul_const I₀) (by positivity)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    have hu_pos : 0 < u := hu.1
    have hJu_pos : 0 < rescaledJ0 d m u :=
      rescaledJ0_pos_of_mem_Icc d m ⟨by linarith, hu.2.le⟩
    change (((rescaledK1 d m u - rescaledK1 d m 0) / u ^ 2) * I₀ -
        ((d : ℝ) / ((d : ℝ) + 1) * I₀) * ((rescaledJ0 d m u - rescaledJ0 d m 0) / u ^ 2)) /
        ((d : ℝ) * (m - 1) * rescaledJ0 d m u * I₀) =
      (rescaledS d m u - rescaledS d m 0) / u ^ 2
    dsimp only [rescaledS]
    rw [hK1_0, hJ0_0]
    field_simp [hu_pos.ne', hd_pos.ne', hm1.ne', hJu_pos.ne', hI₀_pos.ne', hd1]; ring
  have htarget_eq : -(m - 1) * ((d : ℝ) + 1) *
        ((aK * I₀ - ((d : ℝ) / ((d : ℝ) + 1) * I₀) * aJ) / ((d : ℝ) * (m - 1) * I₀ * I₀)) +
      (m - 2) * (1 + (d : ℝ) * (m - 1)) * (1 / ((m - 1) * ((d : ℝ) + 1))) ^ 2 =
      (m - 2) * (2 + ((d : ℝ) - 1) * (m - 1)) /
        ((m - 1) ^ 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 3)) := by
    dsimp only [aK, aJ, p, q]
    field_simp [hm1.ne', hd_pos.ne', hI₀_pos.ne', hd1, hd3]
    ring
  rw [← htarget_eq]
  refine ((hS_diff_lim.const_mul (-(m - 1) * ((d : ℝ) + 1))).add
    ((hS_cont.pow 2).const_mul ((m - 2) * (1 + (d : ℝ) * (m - 1))))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  have hu_pos : 0 < u := hu.1
  have hη_le : -1 / u ≤ -2 := by
    have h2u : 2 ≤ 1 / u := (le_div_iff₀ hu_pos).mpr (by linarith [hu.2])
    linarith [show -1 / u = -(1 / u) by ring]
  have hneg_inv : (-(-1 / u))⁻¹ = u := by field_simp [hu_pos.ne']
  have hrpow : (-(-1 / u)) ^ (1 / (m - 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hcm : fullSupportCMNorm d m (-1 / u) = u * rescaledS d m u := by
    rw [fullSupportCMNorm_def, fullSupportNumer_eq_rescaledJ1 d m hη_le,
      fullSupportDenom_eq_rescaledJ0 d m hη_le, mul_div_mul_left _ _ hrpow, hneg_inv,
      rescaledJ1_eq_mul_rescaledK1 hd hm ⟨by linarith, by linarith [hu.2]⟩, rescaledS]
    field_simp [hd_pos.ne', hm1.ne']
  change -(m - 1) * ((d : ℝ) + 1) * ((rescaledS d m u - rescaledS d m 0) / u ^ 2) +
      (m - 2) * (1 + (d : ℝ) * (m - 1)) * rescaledS d m u ^ 2 =
    fullSupportG d m (-1 / u) / u ^ 2
  rw [fullSupportG_def, hcm, hS0]
  field_simp [hu_pos.ne', hm1.ne', hd1]; ring

private theorem exists_lt_neg_one_forall_le_of_nhdsGT {P : ℝ → Prop}
    (hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), P (-1 / u)) :
    ∃ η_neg < -1, ∀ x ≤ η_neg, P x := by
  have hlim : Tendsto (fun x : ℝ ↦ (-x)⁻¹) atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop,
      Filter.Eventually.mono (eventually_lt_atBot (0 : ℝ)) fun x hx ↦
        inv_pos.mpr (neg_pos.mpr hx)⟩
  obtain ⟨b, hb⟩ := eventually_atBot.mp
    ((eventually_lt_atBot (0 : ℝ)).and (hlim.eventually hev))
  refine ⟨min b (-2), lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun x hx ↦ ?_⟩
  obtain ⟨hx_neg, hP⟩ := hb x (hx.trans (min_le_left _ _))
  have hux : -1 / (-x)⁻¹ = x := by field_simp [(neg_pos.mpr hx_neg).ne']
  rwa [hux] at hP

private theorem pos_on_Iio_of_eventually_pos_of_deriv_pos_at_zero {f : ℝ → ℝ}
    (hdiff : ∀ η < -1, DifferentiableAt ℝ f η)
    (hev : ∃ η_neg < -1, ∀ η ≤ η_neg, 0 < f η)
    (hroot : ∀ η₀ < -1, f η₀ = 0 → 0 < deriv f η₀) :
    ∀ η < -1, 0 < f η := by
  intro η₁ hη₁
  by_contra! hf₁
  obtain ⟨η_neg, _, hpos_neg⟩ := hev
  have hlt : η_neg < η₁ := by
    by_contra! hle; linarith [hpos_neg η₁ hle]
  let S : Set ℝ := {η ∈ Icc η_neg η₁ | f η ≤ 0}
  have hS_ne : S.Nonempty := ⟨η₁, ⟨hlt.le, le_rfl⟩, hf₁⟩
  have hS_bdd : BddBelow S := ⟨η_neg, fun _ hη ↦ hη.1.1⟩
  let η₀ : ℝ := sInf S
  have hη₀_ge : η_neg ≤ η₀ := le_csInf hS_ne fun _ hη ↦ hη.1.1
  have hη₀_le : η₀ ≤ η₁ := csInf_le hS_bdd ⟨⟨hlt.le, le_rfl⟩, hf₁⟩
  have hη₀_lt : η₀ < -1 := hη₀_le.trans_lt hη₁
  have hcont₀ : ContinuousAt f η₀ := (hdiff η₀ hη₀_lt).continuousAt
  have hS_nhds : (𝓝[S] η₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hS_ne hS_bdd)
  have hle0 : f η₀ ≤ 0 := le_of_tendsto (x := 𝓝[S] η₀) (hcont₀.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hy ↦ (mem_sep_iff.mp hy).2)
  have hneg_lt : η_neg < η₀ := lt_of_le_of_ne hη₀_ge fun heq ↦ by
    linarith [heq ▸ hpos_neg η_neg le_rfl]
  have hpos_left : ∀ y ∈ Ioo η_neg η₀, 0 < f y := fun y hy ↦ by
    have hnot : y ∉ S := notMem_of_lt_csInf hy.2 hS_bdd
    by_contra! hfy
    exact hnot ⟨⟨hy.1.le, hy.2.le.trans hη₀_le⟩, hfy⟩
  have hlt_nhds : (𝓝[<] η₀).NeBot := nhdsLT_neBot η₀
  have hge0 : 0 ≤ f η₀ := ge_of_tendsto (hcont₀.mono_left nhdsWithin_le_nhds)
    (Filter.Eventually.mono (Ioo_mem_nhdsLT hneg_lt) fun y hy ↦ (hpos_left y hy).le)
  have hf₀ : f η₀ = 0 := le_antisymm hle0 hge0
  have hd_pos : 0 < deriv f η₀ := hroot η₀ hη₀_lt hf₀
  have hslope : Tendsto (slope f η₀) (𝓝[<] η₀) (𝓝 (deriv f η₀)) :=
    (hdiff η₀ hη₀_lt).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono η₀ fun _ hy ↦ ne_of_lt hy)
  have hev_pos : ∀ᶠ y in 𝓝[<] η₀, y ∈ Ioo η_neg η₀ ∧ 0 < slope f η₀ y :=
    Filter.Eventually.and (Ioo_mem_nhdsLT hneg_lt) (hslope.eventually (Ioi_mem_nhds hd_pos))
  obtain ⟨y, hy_mem, hy_slope⟩ := hev_pos.exists
  rw [slope_def_field, hf₀, sub_zero] at hy_slope
  have hneg_div : f y / (y - η₀) < 0 :=
    div_neg_of_pos_of_neg (hpos_left y hy_mem) (sub_neg.mpr hy_mem.2)
  linarith

private theorem differentiableAt_fullSupportG {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η < -1) : DifferentiableAt ℝ (fullSupportG d m) η := by
  have hd_cm := (hasDerivAt_fullSupportCMNorm hd hm hη).differentiableAt
  rw [funext (fullSupportG_def d m)]
  exact ((differentiableAt_const _).add
    (((differentiableAt_const _).mul differentiableAt_id).mul hd_cm)).add
    ((differentiableAt_const _).mul (hd_cm.pow 2))

/-- For `2 ≤ d`, `2 < m`, and `η < -1`, `0 < fullSupportG d m η`. -/
theorem fullSupportG_pos_of_two_lt {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 2 < m) (hη : η < -1) :
    0 < fullSupportG d m η := by
  have hd1 : 1 ≤ d := by omega
  have hm1 : 1 < m := by linarith
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hlim_pos : 0 < (m - 2) * (2 + ((d : ℝ) - 1) * (m - 1)) /
      ((m - 1) ^ 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 3)) := by
    have h1 : 0 < m - 2 := by linarith
    have h2 : 0 < 2 + ((d : ℝ) - 1) * (m - 1) := by nlinarith
    have h3 : 0 < m - 1 := by linarith
    positivity
  have hev_u : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < fullSupportG d m (-1 / u) := by
    filter_upwards [(tendsto_fullSupportG_inv_div_sq hd1 hm1).eventually (Ioi_mem_nhds hlim_pos),
      self_mem_nhdsWithin] with u hdiv hu_pos
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hu_pos)).mp hdiv
  refine pos_on_Iio_of_eventually_pos_of_deriv_pos_at_zero
    (fun x hx ↦ differentiableAt_fullSupportG hd hm1 hx)
    (exists_lt_neg_one_forall_le_of_nhdsGT hev_u)
    (fun η₀ hη₀ hroot ↦ ?_) η hη
  obtain ⟨h1X, hdG⟩ := fullSupportG_root_deriv hd hm1 hη₀ hroot
  rw [hdG.deriv]
  have hs₀ : 0 < fullSupportCMNorm d m η₀ := fullSupportCMNorm_pos d hm1 hη₀.le
  have hm2 : 0 < m - 2 := by linarith
  have hm1' : 0 < m - 1 := by linarith
  have hfac : 0 < (m - 1) * ((d : ℝ) - 1) + 2 := by nlinarith
  positivity

/-- For `2 ≤ d`, `1 < m < 2`, and `η < -1`, `fullSupportG d m η < 0`. -/
theorem fullSupportG_neg_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hη : η < -1) : fullSupportG d m η < 0 := by
  have hd1 : 1 ≤ d := by omega
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1
  have hlim_neg : (m - 2) * (2 + ((d : ℝ) - 1) * (m - 1)) /
      ((m - 1) ^ 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ) + 3)) < 0 := by
    have h1 : m - 2 < 0 := by linarith
    have h2 : 0 < 2 + ((d : ℝ) - 1) * (m - 1) := by nlinarith
    have h3 : 0 < m - 1 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 h2) (by positivity)
  have hev_u : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < -fullSupportG d m (-1 / u) := by
    filter_upwards [(tendsto_fullSupportG_inv_div_sq hd1 hm1).eventually (Iio_mem_nhds hlim_neg),
      self_mem_nhdsWithin] with u hdiv (hu_pos : 0 < u)
    have hgx : fullSupportG d m (-1 / u) < 0 := by
      by_contra! hge
      exact not_le_of_gt hdiv (div_nonneg hge (sq_nonneg u))
    linarith
  have hneg_pos := pos_on_Iio_of_eventually_pos_of_deriv_pos_at_zero
    (f := -fullSupportG d m)
    (fun x hx ↦ (differentiableAt_fullSupportG hd hm1 hx).neg)
    (exists_lt_neg_one_forall_le_of_nhdsGT (P := fun x ↦ 0 < (-fullSupportG d m) x) hev_u)
    (fun η₀ hη₀ hroot ↦ by
      have hroot' : fullSupportG d m η₀ = 0 := neg_eq_zero.mp hroot
      obtain ⟨h1X, hdG⟩ := fullSupportG_root_deriv hd hm1 hη₀ hroot'
      rw [hdG.neg.deriv]
      have hs₀ : 0 < fullSupportCMNorm d m η₀ := fullSupportCMNorm_pos d hm1 hη₀.le
      have hm2' : 0 < 2 - m := by linarith
      have hm1' : 0 < m - 1 := by linarith
      have hfac : 0 < (m - 1) * ((d : ℝ) - 1) + 2 := by nlinarith
      have hnum_neg : (m - 1) * ((d : ℝ) + 1) * (m - 2) *
          ((m - 1) * ((d : ℝ) - 1) + 2) * fullSupportCMNorm d m η₀ ^ 3 < 0 := by
        have hp : 0 < (m - 1) * ((d : ℝ) + 1) * (2 - m) *
            ((m - 1) * ((d : ℝ) - 1) + 2) * fullSupportCMNorm d m η₀ ^ 3 := by positivity
        linarith
      exact neg_pos.mpr (div_neg_of_neg_of_pos hnum_neg h1X)) η hη
  change 0 < -fullSupportG d m η at hneg_pos
  linarith

/-- For `2 ≤ d` and `1 < m < 2`, `bifurcationH d m` is strictly decreasing on `(-∞, -1]`. -/
theorem bifurcationH_strictAntiOn_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) : StrictAntiOn (bifurcationH d m) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) (continuousOn_bifurcationH d hm1) ?_
  rw [interior_Iic]
  intro η hη
  rw [(hasDerivAt_bifurcationH hd hm1 hη).deriv]
  have hH : 0 < bifurcationH d m η := bifurcationH_pos (by omega) hm1 hη.le
  have hs : 0 < fullSupportCMNorm d m η := fullSupportCMNorm_pos d hm1 hη.le
  have hG : fullSupportG d m η < 0 := fullSupportG_neg_of_lt_two hd hm1 hm2 hη
  have hη2 : 0 < η ^ 2 - 1 := by nlinarith [mem_Iio.mp hη]
  have hm1' : 0 < m - 1 := sub_pos.mpr hm1
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hH hG) (by positivity)

/-- For `1 ≤ d` and `m = 2`, `bifurcationH d 2 η` equals `(kappa1 d 2)⁻¹` for every `η`. -/
theorem bifurcationH_eq_inv_kappa1_two {d : ℕ} (hd : 1 ≤ d) (η : ℝ) :
    bifurcationH d 2 η = (kappa1 d 2)⁻¹ := by
  have hA : 0 < Metric.unitSphereArea d := Metric.unitSphereArea_pos hd
  have hnum : fullSupportNumer d 2 η =
      (1 / ((d : ℝ) + 1)) * (TauCeti.roundSphereVolume d / Metric.unitSphereArea d) := by
    rw [fullSupportNumer_def, show (1 : ℝ) / (2 - 1) = 1 by norm_num]
    have heq : (fun θ : ℝ ↦ (Real.cos θ - η) ^ (1 : ℝ) * Real.sin θ ^ (d - 1) * Real.cos θ) =
        fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 -
          η * (Real.sin θ ^ (d - 1) * Real.cos θ) := by
      ext θ; rw [Real.rpow_one]; ring
    have hi1 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ ^ 2)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    have hi2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ)
        volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi
    rw [heq, intervalIntegral.integral_sub hi1 (hi2.const_mul η),
      intervalIntegral.integral_const_mul, integral_sin_pow_mul_cos_eq_zero,
      mul_zero, sub_zero, integral_sin_pow_mul_cos_sq hd, integral_sin_pow_zero hd]
  rw [bifurcationH_def, hnum, show (2 : ℝ) - 1 = 1 by norm_num,
    show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_one, Real.rpow_zero, mul_one,
    kappa1_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, inv_div]
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hA.ne', hd1]

/-- For `2 ≤ d` and `2 < m`, `bifurcationH d m` is strictly increasing on `(-∞, -1]`. -/
theorem bifurcationH_strictMonoOn_of_two_lt {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (bifurcationH d m) (Iic (-1)) := by
  have hm1 : 1 < m := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Iic (-1)) (continuousOn_bifurcationH d hm1) ?_
  rw [interior_Iic]
  intro η hη
  rw [(hasDerivAt_bifurcationH hd hm1 hη).deriv]
  have hH : 0 < bifurcationH d m η := bifurcationH_pos (by omega) hm1 hη.le
  have hs : 0 < fullSupportCMNorm d m η := fullSupportCMNorm_pos d hm1 hη.le
  have hG : 0 < fullSupportG d m η := fullSupportG_pos_of_two_lt hd hm hη
  have hη2 : 0 < η ^ 2 - 1 := by nlinarith [mem_Iio.mp hη]
  have hm1' : 0 < m - 1 := sub_pos.mpr hm1
  positivity

/-- Negativity of the full-support axial stability polynomial for `2 ≤ d`, `2 < m`, and
`η < -1`. -/
theorem fullSupport_stability_poly_neg {d : ℕ} (hd : 2 ≤ d) {m η : ℝ} (hm : 2 < m)
    (hη : η < -1) :
    (η + (m - 2) * fullSupportCMNorm d m η) *
      (-fullSupportCMNorm d m η - η - fullSupportCMNorm d m η * (d : ℝ) * (m - 1)) +
      η ^ 2 - 1 < 0 := by
  have hG := fullSupportG_pos_of_two_lt hd hm hη
  rw [fullSupportG_eq_neg_quad] at hG
  linarith

/-- For `2 ≤ d` and `1 < m < 2`, the critical interaction strengths satisfy
`kappa1 d m < kappa2 d m`. -/
theorem kappa1_lt_kappa2_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    kappa1 d m < kappa2 d m := by
  have hanti := bifurcationH_strictAntiOn_of_lt_two hd hm1 hm2
  have hlt : bifurcationH d m (-1) < bifurcationH d m (-2) :=
    hanti (by norm_num) le_rfl (by norm_num)
  have hge : bifurcationH d m (-2) ≤ (kappa1 d m)⁻¹ :=
    ge_of_tendsto (tendsto_bifurcationH_atBot (by omega) hm1)
      (Filter.Eventually.mono (eventually_le_atBot (-2 : ℝ)) fun η hη ↦
        hanti.antitoneOn (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by norm_num)) hη)
  have hinv : (kappa2 d m)⁻¹ < (kappa1 d m)⁻¹ := by
    rw [kappa2_def, inv_inv]; exact hlt.trans_le hge
  exact (inv_lt_inv₀ (kappa2_pos (by omega) hm1) (kappa1_pos d hm1)).mp hinv

/-- For `2 ≤ d` and `2 < m`, the critical interaction strengths satisfy
`kappa2 d m < kappa1 d m`. -/
theorem kappa2_lt_kappa1_of_two_lt {d : ℕ} (hd : 2 ≤ d) {m : ℝ} (hm : 2 < m) :
    kappa2 d m < kappa1 d m := by
  have hm1 : 1 < m := by linarith
  have hmono := bifurcationH_strictMonoOn_of_two_lt hd hm
  have hlt : bifurcationH d m (-2) < bifurcationH d m (-1) :=
    hmono (by norm_num) le_rfl (by norm_num)
  have hle : (kappa1 d m)⁻¹ ≤ bifurcationH d m (-2) :=
    le_of_tendsto (tendsto_bifurcationH_atBot (by omega) hm1)
      (Filter.Eventually.mono (eventually_le_atBot (-2 : ℝ)) fun η hη ↦
        hmono.monotoneOn (mem_Iic.mpr (by linarith)) (mem_Iic.mpr (by norm_num)) hη)
  have hinv : (kappa1 d m)⁻¹ < (kappa2 d m)⁻¹ := by
    rw [kappa2_def, inv_inv]; exact hle.trans_lt hlt
  exact (inv_lt_inv₀ (kappa1_pos d hm1) (kappa2_pos (by omega) hm1)).mp hinv

/-- Unique existence of `η < -1` solving `bifurcationH d m η = κ⁻¹` for `2 ≤ d`, `1 < m < 2`,
and `κ ∈ (kappa1 d m, kappa2 d m)`. -/
theorem existsUnique_eta_bifurcationH_of_lt_two {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm1 : 1 < m)
    (hm2 : m < 2) (hκ : κ ∈ Ioo (kappa1 d m) (kappa2 d m)) :
    ∃! η, η < -1 ∧ bifurcationH d m η = κ⁻¹ := by
  have hκ1_pos : 0 < kappa1 d m := kappa1_pos d hm1
  have hκ_pos : 0 < κ := hκ1_pos.trans hκ.1
  have hinv_lt : bifurcationH d m (-1) < κ⁻¹ := by
    have h := (inv_lt_inv₀ (kappa2_pos (by omega) hm1) hκ_pos).mpr hκ.2
    rwa [kappa2_def, inv_inv] at h
  have hinv_gt : κ⁻¹ < (kappa1 d m)⁻¹ := (inv_lt_inv₀ hκ_pos hκ1_pos).mpr hκ.1
  have hev := (eventually_lt_atBot (-1 : ℝ)).and
    ((tendsto_bifurcationH_atBot (by omega) hm1).eventually (Ioi_mem_nhds hinv_gt))
  obtain ⟨η_low, hη_low_lt, hη_low_H⟩ := hev.exists
  have hanti := bifurcationH_strictAntiOn_of_lt_two hd hm1 hm2
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc' hη_low_lt.le
    ((continuousOn_bifurcationH d hm1).mono (Icc_subset_Iic_self))
    ⟨hinv_lt.le, hη_low_H.le⟩
  have hη_lt : η < -1 := lt_of_le_of_ne hη_mem.2 fun heq ↦ by
    rw [heq] at hη_eq; linarith
  refine ⟨η, ⟨hη_lt, hη_eq⟩, fun y hy ↦ ?_⟩
  exact hanti.injOn hy.1.le hη_lt.le (hy.2.trans hη_eq.symm)

/-- Unique existence of `η < -1` solving `bifurcationH d m η = κ⁻¹` for `2 ≤ d`, `2 < m`,
and `κ ∈ (kappa2 d m, kappa1 d m)`. -/
theorem existsUnique_eta_bifurcationH_of_two_lt {d : ℕ} (hd : 2 ≤ d) {m κ : ℝ} (hm : 2 < m)
    (hκ : κ ∈ Ioo (kappa2 d m) (kappa1 d m)) :
    ∃! η, η < -1 ∧ bifurcationH d m η = κ⁻¹ := by
  have hm1 : 1 < m := by linarith
  have hκ2_pos : 0 < kappa2 d m := kappa2_pos (by omega) hm1
  have hκ_pos : 0 < κ := hκ2_pos.trans hκ.1
  have hinv_gt : κ⁻¹ < bifurcationH d m (-1) := by
    have h := (inv_lt_inv₀ hκ_pos hκ2_pos).mpr hκ.1
    rwa [kappa2_def, inv_inv] at h
  have hinv_lt : (kappa1 d m)⁻¹ < κ⁻¹ :=
    (inv_lt_inv₀ (kappa1_pos d hm1) hκ_pos).mpr hκ.2
  have hev := (eventually_lt_atBot (-1 : ℝ)).and
    ((tendsto_bifurcationH_atBot (by omega) hm1).eventually (Iio_mem_nhds hinv_lt))
  obtain ⟨η_low, hη_low_lt, hη_low_H⟩ := hev.exists
  have hmono := bifurcationH_strictMonoOn_of_two_lt hd hm
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc hη_low_lt.le
    ((continuousOn_bifurcationH d hm1).mono (Icc_subset_Iic_self))
    ⟨hη_low_H.le, hinv_gt.le⟩
  have hη_lt : η < -1 := lt_of_le_of_ne hη_mem.2 fun heq ↦ by
    rw [heq] at hη_eq; linarith
  refine ⟨η, ⟨hη_lt, hη_eq⟩, fun y hy ↦ ?_⟩
  exact hmono.injOn hy.1.le hη_lt.le (hy.2.trans hη_eq.symm)

end Papers.arxiv_2608_26415
