module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael Grabchak, "Exact Simulation from Tempered Stable Distributions with Infinite
Variation ($\alpha\ge1$)", arXiv:2604.17732 (v1), https://arxiv.org/abs/2604.17732v1.
Original paper copyright (c) 2026 Michael Grabchak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2604_17732/README.md.
-/

public import Papers.arxiv_2604_17732.EnvelopeBounds
public import Papers.arxiv_2604_17732.TemperedStableClosure
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Exact Simulation Algorithms for Infinite-Variation Tempered Stable Distributions

This module formalizes Algorithms 1--5, Proposition 2, the bivariate half-normal mixture
representation, the rejection sampling guarantees, and the Section 5 expected proposal cost
analysis from Sections 3 and 5 (`\label{sec: sim alg}` and `\label{sec: ref}`, lines 366--454
and 498--503) of Michael Grabchak, *Exact Simulation from Tempered Stable Distributions with
Infinite Variation ($\alpha \ge 1$)*, `arXiv:2604.17732v1`:

1. **Algorithm 1 and Proposition 2**: Chambers--Mallows--Stuck simulation
   `cmsSample` from the bivariate stable joint law `stableJointMeasure α` for $\alpha \in [1, 2)$,
   proved via slicewise one-dimensional Jacobian change of variables on $(0, \infty)$.
2. **Algorithm 2 and Half-Normal Mixture**: exact simulation `h2Sample`
   from `proposalH2Measure α ℓ ε` via `hasLaw_halfNormalMixture`, together with the
   erratum counterexample `not_hasLaw_h2Sample_unscaled_xi` showing that dividing $|Z|$ by
   $\xi_\epsilon(\Theta)$ rather than $\sqrt{\xi_\epsilon(\Theta)}$ fails to recover
   `proposalH2Measure`.
3. **Algorithm 3**: two-component uniform selector `hSample` realizing the
   bivariate proposal mixture `proposalHMeasure α ℓ ε p₁ p₂`.
4. **Algorithm 4**: von Neumann rejection sampling with acceptance ratio
   `tsAcceptanceRatio`, proving the unit envelope bound, acceptance probability $1 / K$, exact
   conditional target law `tsJointMeasure α ℓ`, geometric trial expectation $K$, and canonical
   infinite-product trial stream properties.
5. **Algorithm 5 and Section 5 Expected Proposal Cost**: location-scale
   post-processing `tsPostProcess` yielding `tsLeftMeasure α ℓ σ`, and the $m$-fold aggregated
   expected proposal count `aggregatedExpectedProposals m α ℓ ε p₁ p₂ = m K(m^{1/\alpha} \ell)`.

## Main declarations

- `cmsSample`, `cmsSample_def`, `cmsSample_one`, `cmsSample_of_ne_one`, `measurable_cmsSample`,
  `map_cmsSample_eq_stableJointMeasure`, `hasLaw_cmsSample`, `hasLaw_cmsSample_fst`.
- `h2Sample`, `h2Sample_def`, `measurable_h2Sample`, `proposalH2Measure`, `proposalH2Measure_def`,
  `proposalH2Measure_eq_halfNormalMixtureMeasure`, `isProbabilityMeasure_proposalH2Measure`,
  `hasLaw_h2Sample`, `not_hasLaw_h2Sample_unscaled_xi`.
- `hSample`, `hSample_def`, `hSample_of_le`, `hSample_of_gt`, `hasLaw_hSample`.
- `tsAcceptanceRatio`, `tsAcceptanceRatio_def`, `measurable_tsAcceptanceRatio`,
  `isRejectionEnvelope_tsAcceptanceRatio`, `rejectionAcceptProb_tsAcceptanceRatio`,
  `rejectionAcceptedLaw_tsAcceptanceRatio`, `integral_trial_count_tsAcceptanceRatio`,
  `tsRejectionTrialMeasure`, `isProbabilityMeasure_tsRejectionTrialMeasure`,
  `iIndepFun_tsRejectionTrial`, `mem_support_of_mem_tsRejectionExtractor`.
- `tsPostProcess`, `tsPostProcess_def`, `tsPostProcess_one`, `tsPostProcess_of_ne_one`,
  `tsJointMeasure_map_tsPostProcess`, `hasLaw_tsPostProcess`,
  `rejectionAcceptedLaw_map_tsPostProcess`, `aggregatedExpectedProposals`,
  `aggregatedExpectedProposals_def`, `aggregatedExpectedProposals_one`,
  `aggregatedExpectedProposals_eq_sum_trial_counts`,
  `aggregatedExpectedProposals_lt_direct_benchmark`.

## Source correspondence

- `SimInfVar.tex`:
  - Algorithm 1 (`\label{alg: h1}`, lines 368--379) & Proposition 2 (lines 390--400):
    `cmsSample`, `map_cmsSample_eq_stableJointMeasure`, `hasLaw_cmsSample`, `hasLaw_cmsSample_fst`.
  - Algorithm 2 (`\label{alg: h2}`, lines 381--388) & Half-Normal Mixture (lines 402--406):
    `h2Sample`, `proposalH2Measure`, `hasLaw_h2Sample`, `not_hasLaw_h2Sample_unscaled_xi`.
  - Algorithm 3 (`\label{alg: h}`, lines 408--419): `hSample`, `hasLaw_hSample`.
  - Algorithm 4 (`\label{alg: g}`, lines 425--440) & line 423: `tsAcceptanceRatio`,
    `isRejectionEnvelope_tsAcceptanceRatio`, `rejectionAcceptProb_tsAcceptanceRatio`,
    `rejectionAcceptedLaw_tsAcceptanceRatio`, `integral_trial_count_tsAcceptanceRatio`,
    `tsRejectionTrialMeasure`, `iIndepFun_tsRejectionTrial`,
    `mem_support_of_mem_tsRejectionExtractor`.
  - Algorithm 5 (`\label{alg: TS}`, lines 442--453): `tsPostProcess`,
    `tsJointMeasure_map_tsPostProcess`, `hasLaw_tsPostProcess`,
    `rejectionAcceptedLaw_map_tsPostProcess`.
  - Section 5 (`\label{sec: ref}`, line 502): `aggregatedExpectedProposals`,
    `aggregatedExpectedProposals_eq_sum_trial_counts`,
    `aggregatedExpectedProposals_lt_direct_benchmark`.

## Formalization Notes

- Statement discrepancy in Step 2 of Algorithm 2 (`\label{alg: h2}`, `SimInfVar.tex` line 385,
  `arXiv:2604.17732v1`): Step 2 prints $X = m_\epsilon(\Theta) + |Z| / \xi_\epsilon(\Theta)$
  without the square root on $\xi_\epsilon(\Theta)$, whereas line 406 and Eq. (4) specify scale
  $\sigma = 1 / \sqrt{\xi_\epsilon(\Theta)}$. We prove exactness for
  $X = m_\epsilon(\Theta) + |Z| / \sqrt{\xi_\epsilon(\Theta)}$ in `hasLaw_h2Sample` and give a
  concrete counterexample to the unscaled formula at $\alpha = 1$, $\ell = \pi / 8$,
  $\varepsilon = 1 / 2$ in `not_hasLaw_h2Sample_unscaled_xi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17732

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Algorithm 1 and Proposition 2 -/

section Algorithm1

/-- Chambers--Mallows--Stuck transformation `cmsSample α θ w` mapping an angle
$\theta \in (-\pi / 2, \pi / 2)$ and exponential draw $w > 0$ to a pair $(X, \theta)$ distributed
according to the bivariate stable joint law $f^*(x, \theta)$ (`Algorithm 1` / `Proposition 2`). -/
def cmsSample (α θ w : ℝ) : ℝ × ℝ :=
  if α = 1 then
    ((2 / Real.pi) *
      ((Real.pi / 2 - θ) * Real.tan θ +
        Real.log (Real.pi * w * Real.cos θ / (Real.pi - 2 * θ))), θ)
  else
    ((if 0 < zolotarevTheta0 α + θ then 1
      else if zolotarevTheta0 α + θ < 0 then -1 else 0) *
      (zolotarevV α θ / w) ^ ((1 - α) / α), θ)

/-- Definitional unfolding of `cmsSample`. -/
theorem cmsSample_def (α θ w : ℝ) :
    cmsSample α θ w =
      if α = 1 then
        ((2 / Real.pi) *
          ((Real.pi / 2 - θ) * Real.tan θ +
            Real.log (Real.pi * w * Real.cos θ / (Real.pi - 2 * θ))), θ)
      else
        ((if 0 < zolotarevTheta0 α + θ then 1
          else if zolotarevTheta0 α + θ < 0 then -1 else 0) *
          (zolotarevV α θ / w) ^ ((1 - α) / α), θ) := by
  unfold cmsSample; rfl

/-- Evaluation of `cmsSample` at $\alpha = 1$. -/
@[simp, grind =]
theorem cmsSample_one (θ w : ℝ) :
    cmsSample 1 θ w =
      ((2 / Real.pi) *
        ((Real.pi / 2 - θ) * Real.tan θ +
          Real.log (Real.pi * w * Real.cos θ / (Real.pi - 2 * θ))), θ) := by
  rw [cmsSample_def]
  simp only [↓reduceIte]

/-- Evaluation of `cmsSample` for $\alpha \ne 1$. -/
theorem cmsSample_of_ne_one {α : ℝ} (hα : α ≠ 1) (θ w : ℝ) :
    cmsSample α θ w =
      ((if 0 < zolotarevTheta0 α + θ then 1
        else if zolotarevTheta0 α + θ < 0 then -1 else 0) *
        (zolotarevV α θ / w) ^ ((1 - α) / α), θ) := by
  rw [cmsSample_def]
  simp only [hα, ↓reduceIte]

/-- Joint Borel measurability of `cmsSample α` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_cmsSample (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ cmsSample α p.1 p.2) := by
  by_cases hα : α = 1
  · subst hα
    have heq : (fun p : ℝ × ℝ ↦ cmsSample 1 p.1 p.2) =
        fun p ↦ ((2 / Real.pi) *
          ((Real.pi / 2 - p.1) * (Real.sin p.1 / Real.cos p.1) +
            Real.log (Real.pi * p.2 * Real.cos p.1 / (Real.pi - 2 * p.1))), p.1) := by
      funext p
      rw [cmsSample_one, Real.tan_eq_sin_div_cos]
    rw [heq]
    fun_prop
  · have hV : Measurable (fun p : ℝ × ℝ ↦ zolotarevV α p.1) := by
      have hV0 : Measurable (zolotarevV α) := by
        rw [show zolotarevV α = _ from funext (zolotarevV_def α)]
        exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
      exact hV0.comp measurable_fst
    have hsign : Measurable (fun p : ℝ × ℝ ↦
        if 0 < zolotarevTheta0 α + p.1 then (1 : ℝ)
        else if zolotarevTheta0 α + p.1 < 0 then -1 else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_const.add measurable_fst))
        measurable_const
        (Measurable.ite (measurableSet_lt (measurable_const.add measurable_fst) measurable_const)
          measurable_const measurable_const)
    have heq : (fun p : ℝ × ℝ ↦ cmsSample α p.1 p.2) =
        fun p ↦ ((if 0 < zolotarevTheta0 α + p.1 then 1
          else if zolotarevTheta0 α + p.1 < 0 then -1 else 0) *
          (zolotarevV α p.1 / p.2) ^ ((1 - α) / α), p.1) := by
      funext p
      exact cmsSample_of_ne_one hα p.1 p.2
    rw [heq]
    fun_prop

private lemma cms_one_log_eq {θ w : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hw : 0 < w) :
    (cmsSample 1 θ w).1 = (2 / Real.pi) * Real.log (w / zolotarevV1 θ) := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hpi2 : 0 < Real.pi - 2 * θ := by linarith [hθ.2]
  have hV : 0 < zolotarevV1 θ := zolotarevV1_pos ⟨hθ.1, hθ.2.le⟩
  have hfrac : w / zolotarevV1 θ =
      (Real.pi * w * Real.cos θ / (Real.pi - 2 * θ)) *
        Real.exp ((Real.pi / 2 - θ) * Real.tan θ) := by
    rw [zolotarevV1_of_ne_pi_div_two hθ.2.ne,
      show (θ - Real.pi / 2) * Real.tan θ = -((Real.pi / 2 - θ) * Real.tan θ) by ring,
      Real.exp_neg]
    field_simp [Real.pi_ne_zero, hcos.ne', hpi2.ne', (Real.exp_pos _).ne']
  rw [cmsSample_one, hfrac, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma cms_one_inv_eq {θ w : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hw : 0 < w) :
    Real.exp (Real.pi * (cmsSample 1 θ w).1 / 2) * zolotarevV1 θ = w := by
  have hV : 0 < zolotarevV1 θ := zolotarevV1_pos ⟨hθ.1, hθ.2.le⟩
  rw [cms_one_log_eq hθ hw,
    show Real.pi * ((2 / Real.pi) * Real.log (w / zolotarevV1 θ)) / 2 =
      Real.log (w / zolotarevV1 θ) by field_simp [Real.pi_ne_zero],
    Real.exp_log (div_pos hw hV), div_mul_cancel₀ _ hV.ne']

private lemma hasDerivAt_cms_one {θ w : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hw : 0 < w) :
    HasDerivAt (fun t : ℝ ↦ (cmsSample 1 θ t).1) (2 / (Real.pi * w)) w := by
  have hV : 0 < zolotarevV1 θ := zolotarevV1_pos ⟨hθ.1, hθ.2.le⟩
  have hd : HasDerivAt (fun t : ℝ ↦ (2 / Real.pi) * Real.log (t / zolotarevV1 θ))
      (2 / (Real.pi * w)) w := by
    have hlog := ((hasDerivAt_id' w).div_const (zolotarevV1 θ)).log (div_pos hw hV).ne'
    refine (hlog.const_mul (2 / Real.pi)).congr_deriv ?_
    field_simp [Real.pi_ne_zero, hV.ne', hw.ne']
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hw] with t ht
  exact cms_one_log_eq hθ ht

private lemma expMeasure_preimage_eq_of_jacobian {α θ : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    {B : Set ℝ} (hB : MeasurableSet B) {J : ℝ → ℝ}
    (hcov : ∫⁻ x : ℝ,
      B.indicator (fun x ↦ ENNReal.ofReal (Real.pi * stableJointPDFReal α x θ)) x =
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal |J w| *
        B.indicator (fun x ↦ ENNReal.ofReal (Real.pi * stableJointPDFReal α x θ)) (f w))
    (hval : ∀ w ∈ Ioi (0 : ℝ),
      |J w| * (Real.pi * stableJointPDFReal α (f w) θ) = Real.exp (-w)) :
    expMeasure 1 (f ⁻¹' B) =
      ∫⁻ x : ℝ, B.indicator (fun x ↦ ENNReal.ofReal (Real.pi * stableJointPDFReal α x θ)) x := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1,
    withDensity_apply _ (hB.preimage hf), ← lintegral_indicator (hB.preimage hf)]
  change ∫⁻ a in Ioi (0 : ℝ), (f ⁻¹' B).indicator (exponentialPDF 1) a = _
  rw [hcov]
  refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  by_cases hmem : w ∈ f ⁻¹' B
  · have hmemB : f w ∈ B := hmem
    rw [indicator_of_mem hmem, indicator_of_mem hmemB,
      ProbabilityTheory.exponentialPDF_of_nonneg hw.le]
    simp only [one_mul, ← ENNReal.ofReal_mul (abs_nonneg _), hval w hw]
  · have hnmemB : f w ∉ B := hmem
    rw [indicator_of_notMem hmem, indicator_of_notMem hnmemB, mul_zero]

private lemma expMeasure_cms_one_slice {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    expMeasure 1 {w : ℝ | cmsSample 1 θ w ∈ A} =
      ∫⁻ x : ℝ, A.indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.pi * stableJointPDFReal 1 p.1 p.2)) (x, θ)
        ∂volume := by
  have hV : 0 < zolotarevV1 θ := zolotarevV1_pos ⟨hθ.1, hθ.2.le⟩
  let f : ℝ → ℝ := fun w ↦ (cmsSample 1 θ w).1
  let B : Set ℝ := {x : ℝ | (x, θ) ∈ A}
  have hB : MeasurableSet B := hA.preimage (measurable_id.prodMk measurable_const)
  have hpre : {w : ℝ | cmsSample 1 θ w ∈ A} = f ⁻¹' B := by
    ext w
    have hcms : cmsSample 1 θ w = (f w, θ) := Prod.ext rfl (by rw [cmsSample_one])
    simp only [mem_ofPred_eq, mem_preimage, B, hcms]
  have himg : f '' Ioi (0 : ℝ) = univ := by
    ext x
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hw : 0 < Real.exp (Real.pi * x / 2) * zolotarevV1 θ := mul_pos (Real.exp_pos _) hV
    refine ⟨Real.exp (Real.pi * x / 2) * zolotarevV1 θ, hw, ?_⟩
    dsimp only [f]
    rw [cms_one_log_eq hθ hw, mul_div_cancel_right₀ _ hV.ne', Real.log_exp]
    field_simp [Real.pi_ne_zero]
  have hinj : InjOn f (Ioi 0) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [← cms_one_inv_eq hθ hw₁, ← cms_one_inv_eq hθ hw₂]
    dsimp only [f] at heq
    rw [heq]
  let g : ℝ → ℝ≥0∞ := B.indicator fun x ↦
    ENNReal.ofReal (Real.pi * stableJointPDFReal 1 x θ)
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun w hw ↦ (hasDerivAt_cms_one hθ hw).hasDerivWithinAt) hinj g
  rw [himg, setLIntegral_univ] at hcov
  rw [hpre]
  refine expMeasure_preimage_eq_of_jacobian (by fun_prop) hB hcov fun w hw ↦ ?_
  have hderiv_pos : 0 < 2 / (Real.pi * w) := div_pos two_pos (mul_pos Real.pi_pos hw)
  have h1n : (1 : ℝ) ∉ Ioo 1 2 := by norm_num
  dsimp only [f]
  rw [abs_of_pos hderiv_pos, stableJointPDFReal_def]
  simp only [h1n, hθ, ↓reduceIte]
  have hinv := cms_one_inv_eq hθ hw
  calc
    (2 / (Real.pi * w)) * (Real.pi * ((1 / 2) * Real.exp (Real.pi * (cmsSample 1 θ w).1 / 2) *
        zolotarevV1 θ * Real.exp (-Real.exp (Real.pi * (cmsSample 1 θ w).1 / 2) *
          zolotarevV1 θ)))
      = (2 / (Real.pi * w)) * (Real.pi * ((1 / 2) *
          (Real.exp (Real.pi * (cmsSample 1 θ w).1 / 2) * zolotarevV1 θ) *
          Real.exp (-(Real.exp (Real.pi * (cmsSample 1 θ w).1 / 2) * zolotarevV1 θ)))) := by
        rw [show -(Real.exp (Real.pi * (cmsSample 1 θ w).1 / 2) * zolotarevV1 θ) =
          -Real.exp (Real.pi * (cmsSample 1 θ w).1 / 2) * zolotarevV1 θ by ring]
        ring
    _ = (2 / (Real.pi * w)) * (Real.pi * ((1 / 2) * w * Real.exp (-w))) := by rw [hinv]
    _ = Real.exp (-w) := by field_simp [Real.pi_ne_zero, hw.ne']

private lemma cms_gt_one_pos_eq {α θ w : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2)) (hw : 0 < w) :
    (cmsSample α θ w).1 = (zolotarevV α θ) ^ ((1 - α) / α) * w ^ ((α - 1) / α) := by
  have hV : 0 < zolotarevV α θ := zolotarevV_pos_of_mem_Ioc_right hα ⟨hθ.1, hθ.2.le⟩
  have hpos : 0 < zolotarevTheta0 α + θ := by linarith [hθ.1]
  rw [cmsSample_of_ne_one hα.1.ne']
  simp only [hpos, ↓reduceIte, one_mul]
  rw [Real.div_rpow hV.le hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
    show -((1 - α) / α) = (α - 1) / α by ring]

private lemma cms_gt_one_neg_eq {α θ w : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α)) (hw : 0 < w) :
    (cmsSample α θ w).1 = -((zolotarevV α θ) ^ ((1 - α) / α) * w ^ ((α - 1) / α)) := by
  have hV : 0 < zolotarevV α θ := zolotarevV_pos_of_mem_Ioo_left hα hθ
  have hnot : ¬ 0 < zolotarevTheta0 α + θ := by linarith [hθ.2]
  have hlt : zolotarevTheta0 α + θ < 0 := by linarith [hθ.2]
  rw [cmsSample_of_ne_one hα.1.ne']
  simp only [hnot, hlt, ↓reduceIte, neg_one_mul]
  rw [Real.div_rpow hV.le hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
    show -((1 - α) / α) = (α - 1) / α by ring]

private lemma cms_rpow_inv_eq {α V w : ℝ} (hα : α ∈ Ioo 1 2) (hV : 0 < V) (hw : 0 < w) :
    (V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (α / (α - 1)) * V = w := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  rw [Real.mul_rpow (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hw.le _),
    ← Real.rpow_mul hV.le, ← Real.rpow_mul hw.le,
    show ((1 - α) / α) * (α / (α - 1)) = -1 by field_simp [hα0.ne', hα1.ne']; ring,
    show ((α - 1) / α) * (α / (α - 1)) = 1 by field_simp [hα0.ne', hα1.ne'],
    Real.rpow_neg_one, Real.rpow_one, mul_comm (V⁻¹), mul_assoc, inv_mul_cancel₀ hV.ne', mul_one]

private lemma hasDerivAt_cms_rpow {α V w : ℝ} (hα : α ∈ Ioo 1 2) (hw : 0 < w) :
    HasDerivAt (fun t : ℝ ↦ V ^ ((1 - α) / α) * t ^ ((α - 1) / α))
      (V ^ ((1 - α) / α) * (((α - 1) / α) * w ^ (-1 / α))) w := by
  have hd := ((hasDerivAt_id' w).rpow_const (p := (α - 1) / α) (Or.inl hw.ne')).const_mul
    (V ^ ((1 - α) / α))
  refine hd.congr_deriv ?_
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hexp : (α - 1) / α - 1 = -1 / α := by field_simp [hα0.ne']; ring
  simp only [one_mul, hexp]

private lemma cms_gt_one_jacobian_eq {α V w : ℝ} (hα : α ∈ Ioo 1 2) (hV : 0 < V) (hw : 0 < w) :
    (V ^ ((1 - α) / α) * (((α - 1) / α) * w ^ (-1 / α))) *
        ((α / (α - 1)) * (V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (1 / (α - 1)) * V *
          Real.exp (-((V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (α / (α - 1)) * V))) =
      Real.exp (-w) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  have hinv := cms_rpow_inv_eq hα hV hw
  have hpow : (V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (1 / (α - 1)) =
      V ^ (-1 / α) * w ^ (1 / α) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hw.le _),
      ← Real.rpow_mul hV.le, ← Real.rpow_mul hw.le,
      show ((1 - α) / α) * (1 / (α - 1)) = -1 / α by field_simp [hα0.ne', hα1.ne']; ring,
      show ((α - 1) / α) * (1 / (α - 1)) = 1 / α by field_simp [hα0.ne', hα1.ne']]
  have hVcomb : V ^ ((1 - α) / α) * V ^ (-1 / α) * V = 1 := by
    nth_rw 3 [← Real.rpow_one V]
    rw [← Real.rpow_add hV, ← Real.rpow_add hV,
      show (1 - α) / α + -1 / α + 1 = 0 by field_simp [hα0.ne']; ring, Real.rpow_zero]
  have hwcomb : w ^ (-1 / α) * w ^ (1 / α) = 1 := by
    rw [← Real.rpow_add hw, neg_div, neg_add_cancel, Real.rpow_zero]
  have hcoeff : ((α - 1) / α) * (α / (α - 1)) = 1 := by field_simp [hα0.ne', hα1.ne']
  rw [hinv, hpow]
  calc
    (V ^ ((1 - α) / α) * (((α - 1) / α) * w ^ (-1 / α))) *
        ((α / (α - 1)) * (V ^ (-1 / α) * w ^ (1 / α)) * V * Real.exp (-w))
      = (((α - 1) / α) * (α / (α - 1))) * (V ^ ((1 - α) / α) * V ^ (-1 / α) * V) *
          (w ^ (-1 / α) * w ^ (1 / α)) * Real.exp (-w) := by ring
    _ = Real.exp (-w) := by rw [hcoeff, hVcomb, hwcomb]; ring

private lemma expMeasure_cms_gt_one_pos_slice {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-zolotarevTheta0 α) (Real.pi / 2)) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    expMeasure 1 {w : ℝ | cmsSample α θ w ∈ A} =
      ∫⁻ x : ℝ, A.indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.pi * stableJointPDFReal α p.1 p.2)) (x, θ)
        ∂volume := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  set V := zolotarevV α θ
  have hV : 0 < V := zolotarevV_pos_of_mem_Ioc_right hα ⟨hθ.1, hθ.2.le⟩
  let f : ℝ → ℝ := fun w ↦ (V / w) ^ ((1 - α) / α)
  let B : Set ℝ := {x : ℝ | (x, θ) ∈ A}
  have hB : MeasurableSet B := hA.preimage (measurable_id.prodMk measurable_const)
  have hpos : 0 < zolotarevTheta0 α + θ := by linarith [hθ.1]
  have hpre : {w : ℝ | cmsSample α θ w ∈ A} = f ⁻¹' B := by
    ext w
    have hcms : cmsSample α θ w = (f w, θ) := by
      rw [cmsSample_of_ne_one hα.1.ne']
      simp only [hpos, ↓reduceIte, one_mul, f, V]
    simp only [mem_ofPred_eq, mem_preimage, B, hcms]
  have hf_eq_on : ∀ w ∈ Ioi (0 : ℝ), f w = V ^ ((1 - α) / α) * w ^ ((α - 1) / α) := by
    intro w hw
    dsimp only [f]
    rw [Real.div_rpow hV.le hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
      show -((1 - α) / α) = (α - 1) / α by ring]
  have himg : f '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hf_eq_on w hw]
      exact mul_pos (Real.rpow_pos_of_pos hV _) (Real.rpow_pos_of_pos hw _)
    · intro hx
      have hw : 0 < x ^ (α / (α - 1)) * V := mul_pos (Real.rpow_pos_of_pos hx _) hV
      refine ⟨x ^ (α / (α - 1)) * V, hw, ?_⟩
      rw [hf_eq_on (x ^ (α / (α - 1)) * V) hw,
        Real.mul_rpow (Real.rpow_nonneg hx.le _) hV.le, ← Real.rpow_mul hx.le,
        show (α / (α - 1)) * ((α - 1) / α) = 1 by field_simp [hα0.ne', hα1.ne'], Real.rpow_one,
        ← mul_assoc, mul_right_comm, ← Real.rpow_add hV,
        show (1 - α) / α + (α - 1) / α = 0 by ring, Real.rpow_zero, one_mul]
  have hinj : InjOn f (Ioi 0) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hf_eq_on w₁ hw₁, hf_eq_on w₂ hw₂] at heq
    rw [← cms_rpow_inv_eq hα hV hw₁, ← cms_rpow_inv_eq hα hV hw₂, heq]
  have hderiv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (V ^ ((1 - α) / α) * (((α - 1) / α) * w ^ (-1 / α))) (Ioi 0) w := by
    intro w hw
    refine ((hasDerivAt_cms_rpow hα hw).hasDerivWithinAt).congr (fun t ht ↦ hf_eq_on t ht)
      (hf_eq_on w hw)
  let g : ℝ → ℝ≥0∞ := B.indicator fun x ↦
    ENNReal.ofReal (Real.pi * stableJointPDFReal α x θ)
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    hderiv hinj g
  have hIoi : ∫⁻ x in Ioi (0 : ℝ), g x = ∫⁻ x : ℝ, g x := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp [indicator_of_mem hx]
    · have hle : x ≤ 0 := not_lt.mp hx
      have hθnot : θ ∉ Ioo (-Real.pi / 2) (-zolotarevTheta0 α) := by
        rintro ⟨_, hlt⟩; linarith [hθ.1]
      have hst0 : stableJointPDFReal α x θ = 0 := by
        rw [stableJointPDFReal_def]
        simp only [hα, not_lt.mpr hle, hθnot, false_and, and_false, ↓reduceIte]
      by_cases hBmem : x ∈ B <;> simp [indicator_of_notMem hx, g, hBmem, hst0]
  rw [himg, hIoi] at hcov
  rw [hpre]
  refine expMeasure_preimage_eq_of_jacobian (by fun_prop) hB hcov fun w hw ↦ ?_
  have hderiv_pos : 0 < V ^ ((1 - α) / α) * (((α - 1) / α) * w ^ (-1 / α)) :=
    mul_pos (Real.rpow_pos_of_pos hV _) (mul_pos (div_pos hα1 hα0) (Real.rpow_pos_of_pos hw _))
  have hfw_pos : 0 < f w := by
    rw [hf_eq_on w hw]
    exact mul_pos (Real.rpow_pos_of_pos hV _) (Real.rpow_pos_of_pos hw _)
  rw [abs_of_pos hderiv_pos, stableJointPDFReal_def]
  simp only [hα, hfw_pos, hθ, and_self, ↓reduceIte, abs_of_pos hfw_pos]
  rw [hf_eq_on w hw,
    show Real.pi * ((1 / Real.pi) * (α / (α - 1)) *
      (V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (1 / (α - 1)) * V *
      Real.exp (-(V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (α / (α - 1)) * V)) =
      (α / (α - 1)) * (V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (1 / (α - 1)) * V *
        Real.exp (-((V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (α / (α - 1)) * V)) by
      field_simp [Real.pi_ne_zero]]
  exact cms_gt_one_jacobian_eq hα hV hw

private lemma expMeasure_cms_gt_one_neg_slice {α θ : ℝ} (hα : α ∈ Ioo 1 2)
    (hθ : θ ∈ Ioo (-Real.pi / 2) (-zolotarevTheta0 α)) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    expMeasure 1 {w : ℝ | cmsSample α θ w ∈ A} =
      ∫⁻ x : ℝ, A.indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.pi * stableJointPDFReal α p.1 p.2)) (x, θ)
        ∂volume := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hα1 : 0 < α - 1 := sub_pos.mpr hα.1
  set V := zolotarevV α θ
  have hV : 0 < V := zolotarevV_pos_of_mem_Ioo_left hα hθ
  let f : ℝ → ℝ := fun w ↦ -((V / w) ^ ((1 - α) / α))
  let B : Set ℝ := {x : ℝ | (x, θ) ∈ A}
  have hB : MeasurableSet B := hA.preimage (measurable_id.prodMk measurable_const)
  have hnot : ¬ 0 < zolotarevTheta0 α + θ := by linarith [hθ.2]
  have hlt : zolotarevTheta0 α + θ < 0 := by linarith [hθ.2]
  have hpre : {w : ℝ | cmsSample α θ w ∈ A} = f ⁻¹' B := by
    ext w
    have hcms : cmsSample α θ w = (f w, θ) := by
      rw [cmsSample_of_ne_one hα.1.ne']
      simp only [hnot, hlt, ↓reduceIte, neg_one_mul, f, V]
    simp only [mem_ofPred_eq, mem_preimage, B, hcms]
  have hf_eq_on : ∀ w ∈ Ioi (0 : ℝ), f w = -(V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) := by
    intro w hw
    dsimp only [f]
    rw [Real.div_rpow hV.le hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
      show -((1 - α) / α) = (α - 1) / α by ring]
  have himg : f '' Ioi (0 : ℝ) = Iio 0 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Iio]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hf_eq_on w hw]
      exact neg_lt_zero.mpr (mul_pos (Real.rpow_pos_of_pos hV _) (Real.rpow_pos_of_pos hw _))
    · intro hx
      have hnegx : 0 < -x := neg_pos.mpr hx
      have hw : 0 < (-x) ^ (α / (α - 1)) * V := mul_pos (Real.rpow_pos_of_pos hnegx _) hV
      refine ⟨(-x) ^ (α / (α - 1)) * V, hw, ?_⟩
      rw [hf_eq_on ((-x) ^ (α / (α - 1)) * V) hw,
        Real.mul_rpow (Real.rpow_nonneg hnegx.le _) hV.le, ← Real.rpow_mul hnegx.le,
        show (α / (α - 1)) * ((α - 1) / α) = 1 by field_simp [hα0.ne', hα1.ne'], Real.rpow_one,
        ← mul_assoc, mul_right_comm, ← Real.rpow_add hV,
        show (1 - α) / α + (α - 1) / α = 0 by ring, Real.rpow_zero, one_mul, neg_neg]
  have hinj : InjOn f (Ioi 0) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hf_eq_on w₁ hw₁, hf_eq_on w₂ hw₂] at heq
    have heq' : V ^ ((1 - α) / α) * w₁ ^ ((α - 1) / α) =
        V ^ ((1 - α) / α) * w₂ ^ ((α - 1) / α) := neg_injective heq
    rw [← cms_rpow_inv_eq hα hV hw₁, ← cms_rpow_inv_eq hα hV hw₂, heq']
  have hderiv : ∀ w ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (-(V ^ ((1 - α) / α) * (((α - 1) / α) * w ^ (-1 / α)))) (Ioi 0) w := by
    intro w hw
    refine (((hasDerivAt_cms_rpow hα hw).neg).hasDerivWithinAt).congr
      (fun t ht ↦ hf_eq_on t ht) (hf_eq_on w hw)
  let g : ℝ → ℝ≥0∞ := B.indicator fun x ↦
    ENNReal.ofReal (Real.pi * stableJointPDFReal α x θ)
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    hderiv hinj g
  have hIio : ∫⁻ x in Iio (0 : ℝ), g x = ∫⁻ x : ℝ, g x := by
    rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Iio (0 : ℝ)
    · simp [indicator_of_mem hx]
    · have hge : 0 ≤ x := not_lt.mp hx
      have hθnot : θ ∉ Ioo (-zolotarevTheta0 α) (Real.pi / 2) := by
        rintro ⟨hgt, _⟩; linarith [hθ.2]
      have hst0 : stableJointPDFReal α x θ = 0 := by
        rw [stableJointPDFReal_def]
        simp only [hα, not_lt.mpr hge, hθnot, false_and, and_false, ↓reduceIte]
      by_cases hBmem : x ∈ B <;> simp [indicator_of_notMem hx, g, hBmem, hst0]
  rw [himg, hIio] at hcov
  rw [hpre]
  refine expMeasure_preimage_eq_of_jacobian (by fun_prop) hB hcov fun w hw ↦ ?_
  have hderiv_pos : 0 < V ^ ((1 - α) / α) * (((α - 1) / α) * w ^ (-1 / α)) :=
    mul_pos (Real.rpow_pos_of_pos hV _) (mul_pos (div_pos hα1 hα0) (Real.rpow_pos_of_pos hw _))
  have hpos_val : 0 < V ^ ((1 - α) / α) * w ^ ((α - 1) / α) :=
    mul_pos (Real.rpow_pos_of_pos hV _) (Real.rpow_pos_of_pos hw _)
  have hfw_neg : f w < 0 := by
    rw [hf_eq_on w hw]
    exact neg_lt_zero.mpr hpos_val
  have habs_fw : |f w| = V ^ ((1 - α) / α) * w ^ ((α - 1) / α) := by
    rw [hf_eq_on w hw, abs_neg, abs_of_pos hpos_val]
  rw [abs_neg, abs_of_pos hderiv_pos, stableJointPDFReal_def]
  simp only [hα, hfw_neg, hfw_neg.not_gt, hθ, false_and, and_self, ↓reduceIte, habs_fw]
  rw [show Real.pi * ((1 / Real.pi) * (α / (α - 1)) *
      (V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (1 / (α - 1)) * V *
      Real.exp (-(V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (α / (α - 1)) * V)) =
      (α / (α - 1)) * (V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (1 / (α - 1)) * V *
        Real.exp (-((V ^ ((1 - α) / α) * w ^ ((α - 1) / α)) ^ (α / (α - 1)) * V)) by
      field_simp [Real.pi_ne_zero]]
  exact cms_gt_one_jacobian_eq hα hV hw

/-- Measure-level pushforward identity for Algorithm 1: pushing forward
$U(-\pi / 2, \pi / 2) \otimes \mathrm{Exp}(1)$ along `cmsSample α` recovers
`stableJointMeasure α` for $\alpha \in [1, 2)$. -/
theorem map_cmsSample_eq_stableJointMeasure {α : ℝ} (hα : α ∈ Ico 1 2) :
    ((TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2)).prod
      (expMeasure 1)).map
        (fun q : ℝ × ℝ ↦ cmsSample α q.1 q.2) =
      stableJointMeasure α := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ cmsSample α q.1 q.2
  have hT : Measurable T := measurable_cmsSample α
  have hlen : Real.pi / 2 - -Real.pi / 2 = Real.pi := by ring
  have hpi_inv : (ENNReal.ofReal (Real.pi / 2 - -Real.pi / 2))⁻¹ = ENNReal.ofReal Real.pi⁻¹ := by
    rw [hlen, ← ENNReal.ofReal_inv_of_pos Real.pi_pos]
  ext A hA
  rw [Measure.map_apply hT hA, Measure.prod_apply (hT hA),
    TauCeti.Probability.uniformMeasure_eq_smul, lintegral_smul_measure, smul_eq_mul, hpi_inv,
    stableJointMeasure_def, withDensity_apply _ hA]
  have hnull : volume ({-Real.pi / 2, Real.pi / 2, -zolotarevTheta0 α} : Set ℝ) = 0 :=
    (Set.toFinite _).measure_zero volume
  have hslice : ∀ᵐ θ ∂(volume.restrict (Ioc (-Real.pi / 2) (Real.pi / 2))),
      expMeasure 1 (Prod.mk θ ⁻¹' (T ⁻¹' A)) =
        ∫⁻ x : ℝ, A.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.pi * stableJointPDFReal α p.1 p.2)) (x, θ)
          ∂volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with θ hθ hne
    have hθ_ne_lo : θ ≠ -Real.pi / 2 := fun h ↦ hne (by simp [h])
    have hθ_ne_hi : θ ≠ Real.pi / 2 := fun h ↦ hne (by simp [h])
    have hθ_ne_mid : θ ≠ -zolotarevTheta0 α := fun h ↦ hne (by simp [h])
    have hθ_ioo : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨lt_of_le_of_ne hθ.1.le hθ_ne_lo.symm, lt_of_le_of_ne hθ.2 hθ_ne_hi⟩
    have hset : Prod.mk θ ⁻¹' (T ⁻¹' A) = {w : ℝ | cmsSample α θ w ∈ A} := rfl
    rw [hset]
    rcases eq_or_lt_of_le hα.1 with rfl | hgt
    · exact expMeasure_cms_one_slice hθ_ioo hA
    · have hα' : α ∈ Ioo 1 2 := ⟨hgt, hα.2⟩
      rcases lt_or_gt_of_ne hθ_ne_mid with hleft | hright
      · exact expMeasure_cms_gt_one_neg_slice hα' ⟨hθ_ioo.1, hleft⟩ hA
      · exact expMeasure_cms_gt_one_pos_slice hα' ⟨hright, hθ_ioo.2⟩ hA
  rw [setLIntegral_congr_fun_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hslice),
    ← lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_left ?_
      exact ((measurable_stableJointPDFReal α).const_mul Real.pi).ennreal_ofReal.indicator hA),
    ← lintegral_indicator measurableSet_Ioc]
  have hswap :
      (∫⁻ θ : ℝ, (Ioc (-Real.pi / 2) (Real.pi / 2)).indicator
        (fun θ ↦ ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ x : ℝ, A.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (Real.pi * stableJointPDFReal α p.1 p.2)) (x, θ) ∂volume)
        θ ∂volume) =
      ∫⁻ θ : ℝ, ∫⁻ x : ℝ,
        A.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (stableJointPDFReal α p.1 p.2)) (x, θ) ∂volume ∂volume := by
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioc (-Real.pi / 2) (Real.pi / 2)
    · rw [indicator_of_mem hθ, ← lintegral_const_mul _ (by
        have hm : Measurable fun p : ℝ × ℝ ↦
            A.indicator (fun p : ℝ × ℝ ↦
              ENNReal.ofReal (Real.pi * stableJointPDFReal α p.1 p.2)) p :=
          (((measurable_stableJointPDFReal α).const_mul Real.pi).ennreal_ofReal).indicator hA
        exact hm.comp (measurable_id.prodMk measurable_const))]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : (x, θ) ∈ A
      · simp only [indicator_of_mem hx,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
          ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
      · simp [indicator_of_notMem hx]
    · rw [indicator_of_notMem hθ]
      have hst0 : ∀ x : ℝ, stableJointPDFReal α x θ = 0 := fun x ↦ by
        rw [stableJointPDFReal_def]
        split_ifs with hα_if hpos hneg h1 hθ1 <;> try rfl
        · exfalso; exact hθ ⟨(by linarith [zolotarevTheta0_lt_pi_div_two hα_if] :
            -Real.pi / 2 < -zolotarevTheta0 α).trans hpos.2.1, hpos.2.2.le⟩
        · exfalso; exact hθ ⟨hneg.2.1, hneg.2.2.le.trans
            (by linarith [zolotarevTheta0_pos hα_if, Real.pi_pos])⟩
        · exfalso; exact hθ ⟨hθ1.1, hθ1.2.le⟩
      symm
      calc
        ∫⁻ x : ℝ, A.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (stableJointPDFReal α p.1 p.2)) (x, θ) ∂volume
          = ∫⁻ _x : ℝ, 0 ∂volume := by
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : (x, θ) ∈ A <;> simp [hx, hst0 x]
        _ = 0 := lintegral_zero
  rw [hswap, ← lintegral_prod_symm' _
    (((measurable_stableJointPDFReal α).ennreal_ofReal).indicator hA),
    lintegral_indicator hA]

/-- **Proposition 2 (Exactness of Algorithm 1)**: If $\Theta \sim U(-\pi / 2, \pi / 2)$ and
$W \sim \mathrm{Exp}(1)$ are independent on $(\Omega, P)$ and $\alpha \in [1, 2)$, then
`cmsSample α (Θ ω) (W ω)` has law `stableJointMeasure α`. -/
theorem hasLaw_cmsSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ W : Ω → ℝ} {α : ℝ} (hα : α ∈ Ico 1 2)
    (hindep : IndepFun Θ W P)
    (hΘ : HasLaw Θ (TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2)) P)
    (hW : HasLaw W (expMeasure 1) P) :
    HasLaw (fun ω ↦ cmsSample α (Θ ω) (W ω)) (stableJointMeasure α) P := by
  have hpair : HasLaw (fun ω ↦ (Θ ω, W ω))
      ((TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2)).prod
        (expMeasure 1)) P :=
    hindep.hasLaw_prod hΘ hW
  have hmap : HasLaw (fun q : ℝ × ℝ ↦ cmsSample α q.1 q.2) (stableJointMeasure α)
      ((TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2)).prod
        (expMeasure 1)) :=
    ⟨(measurable_cmsSample α).aemeasurable, map_cmsSample_eq_stableJointMeasure hα⟩
  exact hmap.fun_comp hpair

/-- **Chambers--Mallows--Stuck univariate marginal law**: Under the hypotheses of Proposition 2,
the first coordinate `(cmsSample α (Θ ω) (W ω)).1` has law `leftStableMeasure α 1`. -/
theorem hasLaw_cmsSample_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ W : Ω → ℝ} {α : ℝ} (hα : α ∈ Ico 1 2)
    (hindep : IndepFun Θ W P)
    (hΘ : HasLaw Θ (TauCeti.Probability.uniformMeasure (-Real.pi / 2) (Real.pi / 2)) P)
    (hW : HasLaw W (expMeasure 1) P) :
    HasLaw (fun ω ↦ (cmsSample α (Θ ω) (W ω)).1) (leftStableMeasure α 1) P := by
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (leftStableMeasure α 1) (stableJointMeasure α) :=
    ⟨measurable_fst.aemeasurable, stableJointMeasure_map_fst_eq_leftStableMeasure hα⟩
  exact hfst.fun_comp (hasLaw_cmsSample hα hindep hΘ hW)

end Algorithm1

/-! ### 2. Algorithm 2, Half-Normal Mixture, and Erratum Counterexample -/

section Algorithm2

/-- Algorithm 2 transformation mapping an angle
$\theta \in (-\theta_0, \pi / 2)$ and standard normal variate $z \in \mathbb{R}$ to
$(m_\epsilon(\theta) + |z| / \sqrt{\xi_\epsilon(\theta)}, \theta)$. -/
def h2Sample (α ℓ ε θ z : ℝ) : ℝ × ℝ :=
  (modeTheta α ℓ ε θ + |z| / Real.sqrt (precisionXi α ℓ ε θ), θ)

/-- Definitional unfolding of `h2Sample`. -/
theorem h2Sample_def (α ℓ ε θ z : ℝ) :
    h2Sample α ℓ ε θ z = (modeTheta α ℓ ε θ + |z| / Real.sqrt (precisionXi α ℓ ε θ), θ) := by
  unfold h2Sample; rfl

private lemma measurable_zolotarevV_alg2 (α : ℝ) : Measurable (zolotarevV α) := by
  rw [show zolotarevV α = _ from funext (zolotarevV_def α)]
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

private lemma measurable_modeTheta_alg2 (α ℓ ε : ℝ) : Measurable (modeTheta α ℓ ε) := by
  have hV := measurable_zolotarevV_alg2 α
  have hV1 : Measurable zolotarevV1 := by
    rw [show zolotarevV1 = _ from funext fun θ ↦ by rw [zolotarevV1_def, Real.tan_eq_sin_div_cos]]
    exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
  by_cases hα : α = 1
  · rw [show modeTheta α ℓ ε = _ from funext fun θ ↦ by rw [hα, modeTheta_def, ite_eq_left rfl]]
    fun_prop
  · rw [show modeTheta α ℓ ε = _ from funext fun θ ↦ by rw [modeTheta_def, ite_eq_right hα]]
    fun_prop

private lemma measurable_precisionXi_alg2 (α ℓ ε : ℝ) : Measurable (precisionXi α ℓ ε) := by
  have hV := measurable_zolotarevV_alg2 α
  by_cases hα : α = 1
  · rw [show precisionXi α ℓ ε = _ from
      funext fun θ ↦ by rw [hα, precisionXi_def, ite_eq_left rfl]]
    exact measurable_const
  · rw [show precisionXi α ℓ ε = _ from funext fun θ ↦ by rw [precisionXi_def, ite_eq_right hα]]
    fun_prop

/-- Joint Borel measurability of `h2Sample α ℓ ε` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_h2Sample (α ℓ ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ h2Sample α ℓ ε p.1 p.2) := by
  have hμ := measurable_modeTheta_alg2 α ℓ ε
  have hξ := measurable_precisionXi_alg2 α ℓ ε
  rw [show (fun p : ℝ × ℝ ↦ h2Sample α ℓ ε p.1 p.2) =
      fun p ↦ (modeTheta α ℓ ε p.1 + |p.2| / Real.sqrt (precisionXi α ℓ ε p.1), p.1) from
    funext fun p ↦ h2Sample_def α ℓ ε p.1 p.2]
  fun_prop

/-- Bivariate probability measure on $\mathbb{R} \times \mathbb{R}$ with product Lebesgue density
`proposalH2PDFReal α ℓ ε` (`Algorithm 2`). -/
def proposalH2Measure (α ℓ ε : ℝ) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (proposalH2PDFReal α ℓ ε p.1 p.2))

/-- Definitional unfolding of `proposalH2Measure`. -/
theorem proposalH2Measure_def (α ℓ ε : ℝ) :
    proposalH2Measure α ℓ ε =
      (volume.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (proposalH2PDFReal α ℓ ε p.1 p.2)) := by
  unfold proposalH2Measure; rfl

private lemma inv_sqrt_precisionXi_pos {α ℓ ε θ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : 0 < ε) (hθ : θ ∈ Set.Ioc (-zolotarevTheta0 α) (Real.pi / 2)) :
    0 < 1 / Real.sqrt (precisionXi α ℓ ε θ) := by
  refine one_div_pos.mpr (Real.sqrt_pos.mpr ?_)
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · rw [precisionXi_def, ite_eq_left rfl]; positivity
  · rw [precisionXi_def, ite_eq_right hgt.ne']
    have hα1 : 0 < α - 1 := sub_pos.mpr hgt
    have hα0 : 0 < α := zero_lt_one.trans hgt
    have hV : 0 < zolotarevV α θ := zolotarevV_pos_of_mem_Ioc_right ⟨hgt, hα.2⟩ hθ
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hV _)
      (div_pos (Real.rpow_pos_of_pos (mul_pos hε hα0) _) (Real.rpow_pos_of_pos hα1 _)))
      (Real.rpow_pos_of_pos hℓ _)

/-- For $\alpha \in [1, 2)$, $\ell > 0$, and $\varepsilon \in (0, 1)$, `proposalH2Measure α ℓ ε`
coincides with the conditional location-scale half-normal mixture measure
`halfNormalMixtureMeasure (-zolotarevTheta0 α) (π / 2) (modeTheta α ℓ ε) (fun θ ↦ 1 / √(ξ(θ)))`. -/
theorem proposalH2Measure_eq_halfNormalMixtureMeasure {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2)
    (hℓ : 0 < ℓ) (hε : ε ∈ Ioo 0 1) :
    proposalH2Measure α ℓ ε =
      halfNormalMixtureMeasure (-zolotarevTheta0 α) (Real.pi / 2)
        (modeTheta α ℓ ε) (fun θ ↦ 1 / Real.sqrt (precisionXi α ℓ ε θ)) := by
  rw [proposalH2Measure_def, halfNormalMixtureMeasure_def]
  refine withDensity_congr_ae ?_
  have hnull : (volume.prod volume) {p : ℝ × ℝ | p.2 = Real.pi / 2} = 0 := by
    rw [show {p : ℝ × ℝ | p.2 = Real.pi / 2} = univ ×ˢ {Real.pi / 2} by ext p; simp,
      Measure.prod_prod, measure_singleton, mul_zero]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  rw [proposalH2PDFReal_eq_halfNormalMixturePDFReal hα hℓ hε hp]

/-- For $\alpha \in [1, 2)$, $\ell > 0$, and $\varepsilon \in (0, 1)$, `proposalH2Measure α ℓ ε`
is a probability measure on $\mathbb{R} \times \mathbb{R}$. -/
theorem isProbabilityMeasure_proposalH2Measure {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) :
    IsProbabilityMeasure (proposalH2Measure α ℓ ε) := by
  have hθ₀ : 0 < zolotarevTheta0 α := by
    rcases eq_or_lt_of_le hα.1 with rfl | hgt
    · rw [zolotarevTheta0_one]; exact Real.pi_div_two_pos
    · exact zolotarevTheta0_pos ⟨hgt, hα.2⟩
  have hab : -zolotarevTheta0 α < Real.pi / 2 := by linarith [Real.pi_div_two_pos]
  have hξ_meas := measurable_precisionXi_alg2 α ℓ ε
  rw [proposalH2Measure_eq_halfNormalMixtureMeasure hα hℓ hε]
  exact isProbabilityMeasure_halfNormalMixtureMeasure hab
    (measurable_modeTheta_alg2 α ℓ ε)
    (by fun_prop : Measurable fun θ : ℝ ↦ 1 / Real.sqrt (precisionXi α ℓ ε θ))
    (fun θ hθ ↦ inv_sqrt_precisionXi_pos hα hℓ hε.1 hθ)

/-- **Exactness of Algorithm 2**: For $\alpha \in [1, 2)$, $\ell > 0$, $\varepsilon \in (0, 1)$, and
independent $\Theta \sim U(-\theta_0, \pi / 2)$ and $Z \sim N(0, 1)$,
`h2Sample α ℓ ε (Θ ω) (Z ω)` has law `proposalH2Measure α ℓ ε`. -/
theorem hasLaw_h2Sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ Z : Ω → ℝ} {α ℓ ε : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hindep : IndepFun Θ Z P)
    (hΘ : HasLaw Θ (TauCeti.Probability.uniformMeasure (-zolotarevTheta0 α) (Real.pi / 2)) P)
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ h2Sample α ℓ ε (Θ ω) (Z ω)) (proposalH2Measure α ℓ ε) P := by
  have hθ₀ : 0 < zolotarevTheta0 α := by
    rcases eq_or_lt_of_le hα.1 with rfl | hgt
    · rw [zolotarevTheta0_one]; exact Real.pi_div_two_pos
    · exact zolotarevTheta0_pos ⟨hgt, hα.2⟩
  have hab : -zolotarevTheta0 α < Real.pi / 2 := by linarith [Real.pi_div_two_pos]
  have hξ_meas := measurable_precisionXi_alg2 α ℓ ε
  have hmix := hasLaw_halfNormalMixture hab (measurable_modeTheta_alg2 α ℓ ε)
    (by fun_prop : Measurable fun θ : ℝ ↦ 1 / Real.sqrt (precisionXi α ℓ ε θ))
    (fun θ hθ ↦ inv_sqrt_precisionXi_pos hα hℓ hε.1 hθ) hindep hΘ hZ
  rw [← proposalH2Measure_eq_halfNormalMixtureMeasure hα hℓ hε] at hmix
  refine hmix.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [h2Sample_def, mul_one_div]

/-- **Erratum counterexample to Step 2 of Algorithm 2**: At $\alpha = 1$, $\ell = \pi / 8$,
$\varepsilon = 1 / 2$, where $\xi_\epsilon(\Theta) = 4$ and $\sqrt{\xi_\epsilon(\Theta)} = 2$,
the unscaled formula $(m_\epsilon(\Theta) + |Z| / \xi_\epsilon(\Theta), \Theta)$ does not follow
`proposalH2Measure 1 (π / 8) (1 / 2)`. -/
theorem not_hasLaw_h2Sample_unscaled_xi :
    let P := (TauCeti.Probability.uniformMeasure (-zolotarevTheta0 1) (Real.pi / 2)).prod
      (ProbabilityTheory.gaussianReal 0 1)
    let Θ : ℝ × ℝ → ℝ := Prod.fst
    let Z : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧
      IndepFun Θ Z P ∧
      HasLaw Θ (TauCeti.Probability.uniformMeasure (-zolotarevTheta0 1) (Real.pi / 2)) P ∧
      HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P ∧
      ¬ HasLaw
        (fun ω ↦ (modeTheta 1 (Real.pi / 8) (1 / 2) (Θ ω) +
          |Z ω| / precisionXi 1 (Real.pi / 8) (1 / 2) (Θ ω), Θ ω))
        (proposalH2Measure 1 (Real.pi / 8) (1 / 2)) P := by
  have hab : -zolotarevTheta0 1 < Real.pi / 2 := by
    rw [zolotarevTheta0_one]; linarith [Real.pi_div_two_pos]
  have hprobU : IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-zolotarevTheta0 1) (Real.pi / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let P := (TauCeti.Probability.uniformMeasure (-zolotarevTheta0 1) (Real.pi / 2)).prod
    (ProbabilityTheory.gaussianReal 0 1)
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hΘ : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (TauCeti.Probability.uniformMeasure (-zolotarevTheta0 1) (Real.pi / 2)) P :=
    measurePreserving_fst.hasLaw
  have hZ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1) P :=
    measurePreserving_snd.hasLaw
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hΘ hZ).mpr HasLaw.id
  refine ⟨hprobP, hindep, hΘ, hZ, fun hbad ↦ ?_⟩
  have hα : (1 : ℝ) ∈ Ico 1 2 := ⟨le_rfl, one_lt_two⟩
  have hℓ : (0 : ℝ) < Real.pi / 8 := by positivity
  have hε : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hgood := hasLaw_h2Sample hα hℓ hε hindep hΘ hZ
  have hξ_eq : ∀ θ : ℝ, precisionXi 1 (Real.pi / 8) (1 / 2) θ = 4 := fun θ ↦ by
    rw [precisionXi_def, ite_eq_left rfl]
    field_simp [Real.pi_ne_zero]; norm_num
  have hsqrt_eq : ∀ θ : ℝ, Real.sqrt (precisionXi 1 (Real.pi / 8) (1 / 2) θ) = 2 := fun θ ↦ by
    rw [hξ_eq θ, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let φ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - modeTheta 1 (Real.pi / 8) (1 / 2) p.2) ^ 2
  have hφ_meas : Measurable φ := by
    have hm := measurable_modeTheta_alg2 1 (Real.pi / 8) (1 / 2)
    dsimp only [φ]
    fun_prop
  have hpush_eq : (P.map (fun ω : ℝ × ℝ ↦ (|ω.2| / 4) ^ 2)) =
      P.map (fun ω : ℝ × ℝ ↦ (|ω.2| / 2) ^ 2) := by
    have h1 : (P.map (fun ω : ℝ × ℝ ↦ (|ω.2| / 4) ^ 2)) =
        (proposalH2Measure 1 (Real.pi / 8) (1 / 2)).map φ := by
      rw [← hbad.map_eq, Measure.map_map hφ_meas (by
        have hm := measurable_modeTheta_alg2 1 (Real.pi / 8) (1 / 2)
        have hξ := measurable_precisionXi_alg2 1 (Real.pi / 8) (1 / 2)
        fun_prop)]
      congr 1; ext ω
      simp only [Function.comp_apply, φ, hξ_eq, add_sub_cancel_left]
    have h2 : (P.map (fun ω : ℝ × ℝ ↦ (|ω.2| / 2) ^ 2)) =
        (proposalH2Measure 1 (Real.pi / 8) (1 / 2)).map φ := by
      rw [← hgood.map_eq, Measure.map_map hφ_meas (measurable_h2Sample 1 (Real.pi / 8) (1 / 2))]
      congr 1; ext ω
      simp only [Function.comp_apply, φ, h2Sample_def, hsqrt_eq, add_sub_cancel_left]
    exact h1.trans h2.symm
  have hlin := congrArg (fun μ : Measure ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal y ∂μ) hpush_eq
  rw [lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal y) measurable_id.ennreal_ofReal (by fun_prop),
    lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal y) measurable_id.ennreal_ofReal (by fun_prop)]
    at hlin
  let I : ℝ≥0∞ := ∫⁻ ω : ℝ × ℝ, ENNReal.ofReal ((|ω.2| / 4) ^ 2) ∂P
  have h4 : ∫⁻ ω : ℝ × ℝ, ENNReal.ofReal ((|ω.2| / 2) ^ 2) ∂P = 4 * I := by
    dsimp only [I]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun ω ↦ ?_
    rw [show (|ω.2| / 2) ^ 2 = 4 * ((|ω.2| / 4) ^ 2) by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hI_eq : I = 4 * I := hlin.trans h4
  have hI_pos : 0 < I := by
    have hsub : {ω : ℝ × ℝ | 1 ≤ |ω.2|} ⊆ {ω : ℝ × ℝ | 0 < (|ω.2| / 4) ^ 2} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      positivity
    have hpos_meas : 0 < P {ω : ℝ × ℝ | 1 ≤ |ω.2|} := by
      rw [show {ω : ℝ × ℝ | 1 ≤ |ω.2|} = (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {z : ℝ | 1 ≤ |z|} by ext; simp,
        ← Measure.map_apply measurable_snd
          (measurableSet_le measurable_const continuous_abs.measurable), hZ.map_eq]
      have hsub_z : Icc (1 : ℝ) 2 ⊆ {z : ℝ | 1 ≤ |z|} := fun z hz ↦ by
        simp only [mem_Icc, mem_ofPred_eq] at hz ⊢
        linarith [le_abs_self z]
      refine lt_of_lt_of_le ?_ (measure_mono hsub_z)
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ measurableSet_Icc]
      have h_ae : ∀ z ∈ Icc (1 : ℝ) 2, (0 : ℝ≥0∞) < gaussianPDF 0 1 z := fun z _ ↦ by
        rw [gaussianPDF_def, ENNReal.ofReal_pos]
        exact gaussianPDFReal_pos 0 1 z one_ne_zero
      rw [setLIntegral_pos_iff (by fun_prop),
        inter_eq_right.mpr (fun z hz ↦ (h_ae z hz).ne'), Real.volume_Icc]
      norm_num
    rw [lintegral_pos_iff_support (by fun_prop)]
    refine lt_of_lt_of_le hpos_meas (measure_mono fun ω hω ↦ ?_)
    have hlt := hsub hω
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hlt
  have hI_top : I ≠ ⊤ := by
    have hint_z : Integrable (fun z : ℝ ↦ (|z| / 4) ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
      have hid : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 1) :=
        memLp_id_gaussianReal 2
      have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
        simpa [Real.norm_eq_abs, sq_abs] using hid.integrable_norm_rpow two_ne_zero (by norm_num)
      refine (hsq.div_const 16).congr (ae_of_all _ fun z ↦ ?_)
      simp [div_pow, sq_abs]; norm_num
    have hint_P : Integrable (fun ω : ℝ × ℝ ↦ (|ω.2| / 4) ^ 2) P := hZ.integrable_comp hint_z
    dsimp only [I]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_P (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hI_val : I.toReal = 4 * I.toReal := by
    have h := congrArg ENNReal.toReal hI_eq
    simpa [ENNReal.toReal_mul] using h
  have hpos_real : 0 < I.toReal := ENNReal.toReal_pos hI_pos.ne' hI_top
  linarith

end Algorithm2

/-! ### 3. Algorithm 3 Proposal Mixture Simulation -/

section Algorithm3

/-- Algorithm 3 mixture selector returning $y_1$ when $u \le p_1$ and $y_2$
otherwise. -/
def hSample (p₁ u : ℝ) (y₁ y₂ : ℝ × ℝ) : ℝ × ℝ :=
  if u ≤ p₁ then y₁ else y₂

/-- Definitional unfolding of `hSample`. -/
theorem hSample_def (p₁ u : ℝ) (y₁ y₂ : ℝ × ℝ) :
    hSample p₁ u y₁ y₂ = if u ≤ p₁ then y₁ else y₂ := by
  unfold hSample; rfl

/-- Evaluation of `hSample` when $u \le p_1$. -/
@[simp, grind =]
theorem hSample_of_le {p₁ u : ℝ} (hu : u ≤ p₁) (y₁ y₂ : ℝ × ℝ) :
    hSample p₁ u y₁ y₂ = y₁ := by
  rw [hSample_def]
  split_ifs
  rfl

/-- Evaluation of `hSample` when $p_1 < u$. -/
@[simp, grind =]
theorem hSample_of_gt {p₁ u : ℝ} (hu : p₁ < u) (y₁ y₂ : ℝ × ℝ) :
    hSample p₁ u y₁ y₂ = y₂ := by
  rw [hSample_def]
  split_ifs with hle
  · exact (not_le.mpr hu hle).elim
  · rfl

/-- **Exactness of Algorithm 3**: For $p_1, p_2 > 0$ with $p_1 + p_2 = 1$, $U \sim U(0, 1)$,
$Y_1 \sim \mathrm{stableJointMeasure}(\alpha)$, and
$Y_2 \sim \mathrm{proposalH2Measure}(\alpha, \ell, \varepsilon)$ with $U$ independent of each
$Y_i$, `hSample p₁ (U ω) (Y₁ ω) (Y₂ ω)` has law `proposalHMeasure α ℓ ε p₁ p₂`. -/
theorem hasLaw_hSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {Y₁ Y₂ : Ω → ℝ × ℝ}
    {α ℓ ε p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hY₁ : HasLaw Y₁ (stableJointMeasure α) P)
    (hY₂ : HasLaw Y₂ (proposalH2Measure α ℓ ε) P)
    (hindep₁ : IndepFun U Y₁ P) (hindep₂ : IndepFun U Y₂ P) :
    HasLaw (fun ω ↦ hSample p₁ (U ω) (Y₁ ω) (Y₂ ω)) (proposalHMeasure α ℓ ε p₁ p₂) P := by
  have hmix := hasLaw_ite_uniform_le
    (measurable_stableJointPDFReal α) (measurable_proposalH2PDFReal α ℓ ε)
    (fun p ↦ stableJointPDFReal_nonneg α p.1 p.2)
    (fun p ↦ proposalH2PDFReal_nonneg α ℓ ε p.1 p.2)
    hp₁ hp₂ hp hU
    (by rwa [stableJointMeasure_def] at hY₁)
    (by rwa [proposalH2Measure_def] at hY₂)
    hindep₁ hindep₂
  have heq : (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p₁ * stableJointPDFReal α p.1 p.2 + p₂ * proposalH2PDFReal α ℓ ε p.1 p.2)) =
      proposalHMeasure α ℓ ε p₁ p₂ := by
    rw [proposalHMeasure_def]
    refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [proposalHPDFReal_def, proposalH1PDFReal_apply]
  rwa [heq] at hmix

end Algorithm3

/-! ### 4. Algorithm 4 Rejection Sampling & Infinite-Trial Stream -/

section Algorithm4

/-- Pointwise acceptance probability $\varphi(x, \theta) = g^*(x, \theta) / (K h(x, \theta))$ in
Algorithm 4, totalized to $0$ when $h(x, \theta) \le 0$. -/
def tsAcceptanceRatio (α ℓ ε p₁ p₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  densityRejectionRatio (fun q : ℝ × ℝ ↦ tsJointPDFReal α ℓ q.1 q.2)
    (fun q : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ q.1 q.2)
    (rejectionConstK α ℓ ε p₁ p₂) p

/-- Definitional unfolding of `tsAcceptanceRatio`. -/
theorem tsAcceptanceRatio_def (α ℓ ε p₁ p₂ : ℝ) (p : ℝ × ℝ) :
    tsAcceptanceRatio α ℓ ε p₁ p₂ p =
      densityRejectionRatio (fun q : ℝ × ℝ ↦ tsJointPDFReal α ℓ q.1 q.2)
        (fun q : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ q.1 q.2)
        (rejectionConstK α ℓ ε p₁ p₂) p := by
  unfold tsAcceptanceRatio; rfl

/-- Joint Borel measurability of `tsAcceptanceRatio α ℓ ε p₁ p₂` on
$\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_tsAcceptanceRatio (α ℓ ε p₁ p₂ : ℝ) :
    Measurable (tsAcceptanceRatio α ℓ ε p₁ p₂) :=
  measurable_densityRejectionRatio (measurable_tsJointPDFReal α ℓ)
    (measurable_proposalHPDFReal α ℓ ε p₁ p₂)

private lemma rejectionConstK_pos {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) :
    0 < rejectionConstK α ℓ ε p₁ p₂ :=
  zero_lt_one.trans_le (one_le_rejectionConstK hα hℓ hε hp₁ hp₂ hp)

/-- **Algorithm 4 valid rejection envelope**: For $\alpha \in [1, 2)$, $\ell > 0$,
$\varepsilon \in (0, 1)$, and $p_1, p_2 > 0$ with $p_1 + p_2 = 1$, the constant $1$ is a global
rejection envelope for `tsAcceptanceRatio α ℓ ε p₁ p₂` on `Set.univ`. -/
theorem isRejectionEnvelope_tsAcceptanceRatio {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) :
    ProbabilityTheory.IsRejectionEnvelope Set.univ (tsAcceptanceRatio α ℓ ε p₁ p₂) 1 :=
  isRejectionEnvelope_densityRejectionRatio
    (fun p ↦ tsJointPDFReal_nonneg α ℓ p.1 p.2)
    (rejectionConstK_pos hα hℓ hε hp₁ hp₂ hp)
    (fun _ ↦ tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal hα hℓ hε hp₁ hp₂)

/-- **Algorithm 4 acceptance probability**: On each iteration of Algorithm 4, the probability of
accepting the proposal is $1 / K$. -/
theorem rejectionAcceptProb_tsAcceptanceRatio {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) :
    ProbabilityTheory.rejectionAcceptProb (proposalHMeasure α ℓ ε p₁ p₂)
        (tsAcceptanceRatio α ℓ ε p₁ p₂) 1 =
      1 / rejectionConstK α ℓ ε p₁ p₂ := by
  have heq : tsAcceptanceRatio α ℓ ε p₁ p₂ =
      densityRejectionRatio (fun q : ℝ × ℝ ↦ tsJointPDFReal α ℓ q.1 q.2)
        (fun q : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ q.1 q.2)
        (rejectionConstK α ℓ ε p₁ p₂) := funext (tsAcceptanceRatio_def α ℓ ε p₁ p₂)
  rw [proposalHMeasure_def, heq]
  exact rejectionAcceptProb_densityRejectionRatio
    (measurable_tsJointPDFReal α ℓ) (measurable_proposalHPDFReal α ℓ ε p₁ p₂)
    (fun p ↦ tsJointPDFReal_nonneg α ℓ p.1 p.2)
    (fun p ↦ proposalHPDFReal_nonneg hp₁.le hp₂.le p.1 p.2)
    ((Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ integrable_proposalHPDFReal hα hℓ hε p₁ p₂)
    (integral_tsJointPDFReal hα hℓ)
    (rejectionConstK_pos hα hℓ hε hp₁ hp₂ hp)
    (fun _ ↦ tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal hα hℓ hε hp₁ hp₂)

/-- **Algorithm 4 exact accepted law**: Conditioning a proposal-uniform pair from
`proposalHMeasure α ℓ ε p₁ p₂ ⊗ U(0, 1)` on acceptance under `tsAcceptanceRatio α ℓ ε p₁ p₂`
recovers `tsJointMeasure α ℓ`. -/
theorem rejectionAcceptedLaw_tsAcceptanceRatio {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) :
    ProbabilityTheory.rejectionAcceptedLaw (proposalHMeasure α ℓ ε p₁ p₂)
        (tsAcceptanceRatio α ℓ ε p₁ p₂) 1 =
      tsJointMeasure α ℓ := by
  have heq : tsAcceptanceRatio α ℓ ε p₁ p₂ =
      densityRejectionRatio (fun q : ℝ × ℝ ↦ tsJointPDFReal α ℓ q.1 q.2)
        (fun q : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ q.1 q.2)
        (rejectionConstK α ℓ ε p₁ p₂) := funext (tsAcceptanceRatio_def α ℓ ε p₁ p₂)
  rw [proposalHMeasure_def, heq, tsJointMeasure_def]
  exact rejectionAcceptedLaw_densityRejectionRatio
    (measurable_tsJointPDFReal α ℓ) (measurable_proposalHPDFReal α ℓ ε p₁ p₂)
    (fun p ↦ tsJointPDFReal_nonneg α ℓ p.1 p.2)
    (fun p ↦ proposalHPDFReal_nonneg hp₁.le hp₂.le p.1 p.2)
    ((Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ integrable_tsJointPDFReal hα hℓ)
    (integral_tsJointPDFReal hα hℓ)
    (rejectionConstK_pos hα hℓ hε hp₁ hp₂ hp)
    (fun _ ↦ tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal hα hℓ hε hp₁ hp₂)

/-- **Algorithm 4 expected number of trials**: The expected number of iterations until first
acceptance under `ProbabilityTheory.geometricMeasure` at the Algorithm 4 acceptance probability
equals $K$. -/
theorem integral_trial_count_tsAcceptanceRatio {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1) :
    (∫ k : ℕ, ((k : ℝ) + 1) ∂(ProbabilityTheory.geometricMeasure
      ⟨ProbabilityTheory.rejectionAcceptProb (proposalHMeasure α ℓ ε p₁ p₂)
          (tsAcceptanceRatio α ℓ ε p₁ p₂) 1,
        ProbabilityTheory.rejectionAcceptProb_nonneg _ _ _,
        (rejectionAcceptProb_tsAcceptanceRatio hα hℓ hε hp₁ hp₂ hp).le.trans
          ((div_le_one (zero_lt_one.trans_le (one_le_rejectionConstK hα hℓ hε hp₁ hp₂ hp))).mpr
            (one_le_rejectionConstK hα hℓ hε hp₁ hp₂ hp))⟩)) =
      rejectionConstK α ℓ ε p₁ p₂ := by
  have heq : tsAcceptanceRatio α ℓ ε p₁ p₂ =
      densityRejectionRatio (fun q : ℝ × ℝ ↦ tsJointPDFReal α ℓ q.1 q.2)
        (fun q : ℝ × ℝ ↦ proposalHPDFReal α ℓ ε p₁ p₂ q.1 q.2)
        (rejectionConstK α ℓ ε p₁ p₂) := funext (tsAcceptanceRatio_def α ℓ ε p₁ p₂)
  have h := integral_trial_count_densityRejectionRatio
    (measurable_tsJointPDFReal α ℓ) (measurable_proposalHPDFReal α ℓ ε p₁ p₂)
    (fun p ↦ tsJointPDFReal_nonneg α ℓ p.1 p.2)
    (fun p ↦ proposalHPDFReal_nonneg hp₁.le hp₂.le p.1 p.2)
    ((Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸ integrable_proposalHPDFReal hα hℓ hε p₁ p₂)
    (integral_tsJointPDFReal hα hℓ)
    (rejectionConstK_pos hα hℓ hε hp₁ hp₂ hp)
    (fun _ ↦ tsJointPDFReal_le_rejectionConstK_mul_proposalHPDFReal hα hℓ hε hp₁ hp₂)
    (one_le_rejectionConstK hα hℓ hε hp₁ hp₂ hp)
  simpa only [← proposalHMeasure_def, ← heq] using h

/-- Canonical infinite-product probability measure modeling an infinite i.i.d. sequence of
Algorithm 4 proposal-uniform trials $((X_n, \Theta_n), U_n)_{n \in \mathbb{N}}$. -/
def tsRejectionTrialMeasure (α ℓ ε p₁ p₂ : ℝ) : Measure (ℕ → (ℝ × ℝ) × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦
    (proposalHMeasure α ℓ ε p₁ p₂).prod (TauCeti.Probability.uniformMeasure 0 1))

/-- Definitional unfolding of `tsRejectionTrialMeasure`. -/
theorem tsRejectionTrialMeasure_def (α ℓ ε p₁ p₂ : ℝ) :
    tsRejectionTrialMeasure α ℓ ε p₁ p₂ =
      Measure.infinitePi (fun _ : ℕ ↦
        (proposalHMeasure α ℓ ε p₁ p₂).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  unfold tsRejectionTrialMeasure; rfl

/-- For $\alpha \in [1, 2)$, $\ell > 0$, $\varepsilon \in (0, 1)$, and $p_1, p_2 \ge 0$ with
$p_1 + p_2 = 1$, `tsRejectionTrialMeasure α ℓ ε p₁ p₂` is a probability measure. -/
theorem isProbabilityMeasure_tsRejectionTrialMeasure {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2)
    (hℓ : 0 < ℓ) (hε : ε ∈ Ioo 0 1) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) :
    IsProbabilityMeasure (tsRejectionTrialMeasure α ℓ ε p₁ p₂) := by
  have := isProbabilityMeasure_proposalHMeasure hα hℓ hε hp₁ hp₂ hp
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (zero_lt_one : (0 : ℝ) < 1)
  rw [tsRejectionTrialMeasure_def]
  infer_instance

/-- Under `tsRejectionTrialMeasure α ℓ ε p₁ p₂`, the coordinate trials
$\omega \mapsto \omega\,n$ form an independent family with common law
`proposalHMeasure α ℓ ε p₁ p₂ ⊗ U(0, 1)`. -/
theorem iIndepFun_tsRejectionTrial {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp : p₁ + p₂ = 1) :
    iIndepFun (fun (n : ℕ) (ω : ℕ → (ℝ × ℝ) × ℝ) ↦ ω n)
      (tsRejectionTrialMeasure α ℓ ε p₁ p₂) ∧
      ∀ n : ℕ, HasLaw (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ ω n)
        ((proposalHMeasure α ℓ ε p₁ p₂).prod (TauCeti.Probability.uniformMeasure 0 1))
        (tsRejectionTrialMeasure α ℓ ε p₁ p₂) := by
  have := isProbabilityMeasure_proposalHMeasure hα hℓ hε hp₁ hp₂ hp
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (zero_lt_one : (0 : ℝ) < 1)
  have hlaw : ∀ n : ℕ, HasLaw (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ ω n)
      ((proposalHMeasure α ℓ ε p₁ p₂).prod (TauCeti.Probability.uniformMeasure 0 1))
      (tsRejectionTrialMeasure α ℓ ε p₁ p₂) := by
    intro n
    refine ⟨(measurable_pi_apply n).aemeasurable, Measure.ext fun A hA ↦ ?_⟩
    have hpre : ((fun f : ℕ → (ℝ × ℝ) × ℝ ↦ f n) ⁻¹' A) =
        (({n} : Finset ℕ) : Set ℕ).pi (fun _ ↦ A) := by
      ext f
      simp
    rw [Measure.map_apply (measurable_pi_apply n) hA, hpre, tsRejectionTrialMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ hA), Finset.prod_singleton]
  refine ⟨?_, hlaw⟩
  have := isProbabilityMeasure_tsRejectionTrialMeasure hα hℓ hε hp₁ hp₂ hp
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw (by fun_prop)).mpr ?_
  change HasLaw id (Measure.infinitePi fun _ : ℕ ↦
    (proposalHMeasure α ℓ ε p₁ p₂).prod (TauCeti.Probability.uniformMeasure 0 1))
    (tsRejectionTrialMeasure α ℓ ε p₁ p₂)
  exact ⟨aemeasurable_id, by rw [Measure.map_id, tsRejectionTrialMeasure_def]⟩

/-- Every sample $x \in \mathbb{R} \times \mathbb{R}$ extracted from a sequence of positive-uniform
trials by `ProbabilityTheory.rejectionSampleExtractor (tsAcceptanceRatio α ℓ ε p₁ p₂) 1 N ω`
lies in the strict positivity locus $\{x \mid 0 < g^*(x.1, x.2)\}$ of the target density. -/
theorem mem_support_of_mem_tsRejectionExtractor {α ℓ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ)
    (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    {N : ℕ} {ω : ℕ → (ℝ × ℝ) × ℝ} (hω : ∀ j, 0 < (ω j).2)
    {x : ℝ × ℝ}
    (hx : x ∈ ProbabilityTheory.rejectionSampleExtractor (tsAcceptanceRatio α ℓ ε p₁ p₂) 1 N ω) :
    0 < tsJointPDFReal α ℓ x.1 x.2 := by
  obtain ⟨j, r, hj, _, _, hr_le⟩ :=
    ProbabilityTheory.exists_mem_of_mem_rejectionSampleExtractor hx
  have hr_pos : 0 < r := by
    have h := hω j
    rw [hj] at h
    exact h
  have hratio_pos : 0 < tsAcceptanceRatio α ℓ ε p₁ p₂ x := by
    have habs : 0 < |tsAcceptanceRatio α ℓ ε p₁ p₂ x| := hr_pos.trans_le hr_le
    rw [tsAcceptanceRatio_def] at habs ⊢
    rwa [abs_of_nonneg (densityRejectionRatio_nonneg
      (fun p ↦ tsJointPDFReal_nonneg α ℓ p.1 p.2)
      (rejectionConstK_pos hα hℓ hε hp₁ hp₂ hp) x)] at habs
  rw [tsAcceptanceRatio_def, densityRejectionRatio_def] at hratio_pos
  split_ifs at hratio_pos with hh_pos
  · exact (div_pos_iff_of_pos_right
      (mul_pos (rejectionConstK_pos hα hℓ hε hp₁ hp₂ hp) hh_pos)).mp hratio_pos
  · exact (lt_irrefl 0 hratio_pos).elim

end Algorithm4

/-! ### 5. Algorithm 5 and Section 5 Expected Proposal Cost -/

section Algorithm5

/-- Algorithm 5 location-scale transformation sending a draw $x$ from
$\mathrm{TS}_-(\alpha, \ell / \sigma, 1)$ to $\sigma x - (2 / \pi) \sigma \log \sigma$ when
$\alpha = 1$ and $\sigma x$ when $\alpha \ne 1$. -/
def tsPostProcess (α σ x : ℝ) : ℝ :=
  if α = 1 then σ * x - (2 / Real.pi) * σ * Real.log σ else σ * x

/-- Definitional unfolding of `tsPostProcess`. -/
theorem tsPostProcess_def (α σ x : ℝ) :
    tsPostProcess α σ x =
      if α = 1 then σ * x - (2 / Real.pi) * σ * Real.log σ else σ * x := by
  unfold tsPostProcess; rfl

/-- Evaluation of `tsPostProcess` at $\alpha = 1$. -/
@[simp, grind =]
theorem tsPostProcess_one (σ x : ℝ) :
    tsPostProcess 1 σ x = σ * x - (2 / Real.pi) * σ * Real.log σ := by
  rw [tsPostProcess_def]
  split_ifs with h1
  · rfl
  · exact (h1 rfl).elim

/-- Evaluation of `tsPostProcess` for $\alpha \ne 1$. -/
theorem tsPostProcess_of_ne_one {α : ℝ} (hα : α ≠ 1) (σ x : ℝ) :
    tsPostProcess α σ x = σ * x := by
  rw [tsPostProcess_def]
  split_ifs with h1
  · exact (hα h1).elim
  · rfl

/-- Measure-level exactness of Algorithm 5: pushing forward `tsJointMeasure α (ℓ / σ)` along
$(x, \theta) \mapsto \mathrm{tsPostProcess}(\alpha, \sigma, x)$ yields `tsLeftMeasure α ℓ σ`. -/
theorem tsJointMeasure_map_tsPostProcess {α ℓ σ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) (hσ : 0 < σ) :
    (tsJointMeasure α (ℓ / σ)).map (fun p : ℝ × ℝ ↦ tsPostProcess α σ p.1) =
      tsLeftMeasure α ℓ σ := by
  have hcomp : (fun p : ℝ × ℝ ↦ tsPostProcess α σ p.1) =
      (fun x : ℝ ↦ tsPostProcess α σ x) ∘ Prod.fst := rfl
  have hmeas : Measurable (fun x : ℝ ↦ tsPostProcess α σ x) := by
    by_cases hα1 : α = 1
    · subst hα1
      rw [show (fun x : ℝ ↦ tsPostProcess 1 σ x) =
          fun x ↦ σ * x - (2 / Real.pi) * σ * Real.log σ from funext (tsPostProcess_one σ)]
      fun_prop
    · rw [show (fun x : ℝ ↦ tsPostProcess α σ x) = fun x ↦ σ * x from
        funext (tsPostProcess_of_ne_one hα1 σ)]
      fun_prop
  rw [hcomp, ← Measure.map_map hmeas measurable_fst,
    tsJointMeasure_map_fst_eq_tsLeftMeasure hα (div_pos hℓ hσ)]
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · rw [show (fun x : ℝ ↦ tsPostProcess 1 σ x) =
        fun x ↦ σ * x - (2 / Real.pi) * σ * Real.log σ from funext (tsPostProcess_one σ)]
    exact tsLeftMeasure_one_map_affine hℓ hσ
  · rw [show (fun x : ℝ ↦ tsPostProcess α σ x) = fun x ↦ σ * x from
      funext (tsPostProcess_of_ne_one hgt.ne' σ)]
    exact tsLeftMeasure_map_mul_of_ne_one ⟨zero_lt_one.trans hgt, hα.2⟩ hgt.ne' hℓ hσ

/-- **Exactness of Algorithm 5**: If $Y = (X, \Theta)$ has law `tsJointMeasure α (ℓ / σ)` with
$\alpha \in [1, 2)$, $\ell > 0$, and $\sigma > 0$, then `tsPostProcess α σ (Y ω).1` has law
`tsLeftMeasure α ℓ σ`. -/
theorem hasLaw_tsPostProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ × ℝ} {α ℓ σ : ℝ} (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hY : HasLaw Y (tsJointMeasure α (ℓ / σ)) P) :
    HasLaw (fun ω ↦ tsPostProcess α σ (Y ω).1) (tsLeftMeasure α ℓ σ) P := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ tsPostProcess α σ p.1) := by
    by_cases hα1 : α = 1
    · subst hα1
      rw [show (fun p : ℝ × ℝ ↦ tsPostProcess 1 σ p.1) =
          fun p ↦ σ * p.1 - (2 / Real.pi) * σ * Real.log σ from
        funext fun p ↦ tsPostProcess_one σ p.1]
      fun_prop
    · rw [show (fun p : ℝ × ℝ ↦ tsPostProcess α σ p.1) = fun p ↦ σ * p.1 from
        funext fun p ↦ tsPostProcess_of_ne_one hα1 σ p.1]
      fun_prop
  exact (HasLaw.mk hmeas.aemeasurable (tsJointMeasure_map_tsPostProcess hα hℓ hσ)).fun_comp hY

/-- **End-to-end exactness of Algorithms 4 and 5**: Applying `tsPostProcess α σ` to the first
coordinate of the accepted sample law from Algorithm 4 at tempering scale $\ell / \sigma$ yields
$\mathrm{TS}_-(\alpha, \ell, \sigma)$. -/
theorem rejectionAcceptedLaw_map_tsPostProcess {α ℓ σ ε p₁ p₂ : ℝ} (hα : α ∈ Ico 1 2)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp : p₁ + p₂ = 1) :
    (ProbabilityTheory.rejectionAcceptedLaw (proposalHMeasure α (ℓ / σ) ε p₁ p₂)
        (tsAcceptanceRatio α (ℓ / σ) ε p₁ p₂) 1).map
      (fun p : ℝ × ℝ ↦ tsPostProcess α σ p.1) =
      tsLeftMeasure α ℓ σ := by
  rw [rejectionAcceptedLaw_tsAcceptanceRatio hα (div_pos hℓ hσ) hε hp₁ hp₂ hp,
    tsJointMeasure_map_tsPostProcess hα hℓ hσ]

/-- Expected total number of proposal draws $m K(m^{1/\alpha} \ell)$ required to obtain $m$
i.i.d. draws from $\mathrm{TS}_-(\alpha, m^{1/\alpha} \ell, 1)$ in the Section 5 aggregation
refinement (`\label{sec: ref}`, line 502). -/
def aggregatedExpectedProposals (m : ℕ) (α ℓ ε p₁ p₂ : ℝ) : ℝ :=
  (m : ℝ) * rejectionConstK α ((m : ℝ) ^ (1 / α) * ℓ) ε p₁ p₂

/-- Definitional unfolding of `aggregatedExpectedProposals`. -/
theorem aggregatedExpectedProposals_def (m : ℕ) (α ℓ ε p₁ p₂ : ℝ) :
    aggregatedExpectedProposals m α ℓ ε p₁ p₂ =
      (m : ℝ) * rejectionConstK α ((m : ℝ) ^ (1 / α) * ℓ) ε p₁ p₂ := by
  unfold aggregatedExpectedProposals; rfl

/-- For $m = 1$, `aggregatedExpectedProposals 1 α ℓ ε p₁ p₂` reduces to $K(\ell)$. -/
@[simp, grind =]
theorem aggregatedExpectedProposals_one (α ℓ ε p₁ p₂ : ℝ) :
    aggregatedExpectedProposals 1 α ℓ ε p₁ p₂ = rejectionConstK α ℓ ε p₁ p₂ := by
  rw [aggregatedExpectedProposals_def, Nat.cast_one, Real.one_rpow, one_mul, one_mul]

/-- **Section 5 expected proposal cost identity**: For $m \ge 1$, $\alpha \in [1, 2)$,
$\ell > 0$, $\varepsilon \in (0, 1)$, and $p_1, p_2 > 0$ with $p_1 + p_2 = 1$, the sum of
expected geometric trial counts across $m$ independent draws from
$\mathrm{TS}_-(\alpha, m^{1/\alpha} \ell, 1)$ equals `aggregatedExpectedProposals m α ℓ ε p₁ p₂`. -/
theorem aggregatedExpectedProposals_eq_sum_trial_counts {m : ℕ} (hm : 1 ≤ m) {α ℓ ε p₁ p₂ : ℝ}
    (hα : α ∈ Ico 1 2) (hℓ : 0 < ℓ) (hε : ε ∈ Ioo 0 1) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hp : p₁ + p₂ = 1) :
    (∑ _ ∈ Finset.range m, ∫ k : ℕ, ((k : ℝ) + 1) ∂(ProbabilityTheory.geometricMeasure
      ⟨ProbabilityTheory.rejectionAcceptProb
          (proposalHMeasure α ((m : ℝ) ^ (1 / α) * ℓ) ε p₁ p₂)
          (tsAcceptanceRatio α ((m : ℝ) ^ (1 / α) * ℓ) ε p₁ p₂) 1,
        ProbabilityTheory.rejectionAcceptProb_nonneg _ _ _,
        (rejectionAcceptProb_tsAcceptanceRatio hα
          (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hℓ)
          hε hp₁ hp₂ hp).le.trans
          ((div_le_one (zero_lt_one.trans_le (one_le_rejectionConstK hα
            (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hℓ)
            hε hp₁ hp₂ hp))).mpr
            (one_le_rejectionConstK hα
              (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hℓ)
              hε hp₁ hp₂ hp))⟩)) =
      aggregatedExpectedProposals m α ℓ ε p₁ p₂ := by
  have hℓm : 0 < (m : ℝ) ^ (1 / α) * ℓ :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hℓ
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    integral_trial_count_tsAcceptanceRatio hα hℓm hε hp₁ hp₂ hp,
    aggregatedExpectedProposals_def]

/-- **Section 5 strict efficiency improvement benchmark**: At $\alpha = 3 / 2$, $\ell = 3 / 10$,
$\varepsilon = 19 / 20$, and $p_1 = p_2 = 1 / 2$, two-fold aggregation ($m = 2$) strictly reduces
expected proposal draws compared to direct simulation ($2 K(2^{2/3} \cdot 0.3) < K(0.3)$). -/
theorem aggregatedExpectedProposals_lt_direct_benchmark :
    aggregatedExpectedProposals 2 (3 / 2) (3 / 10) (19 / 20) (1 / 2) (1 / 2) <
      rejectionConstK (3 / 2) (3 / 10) (19 / 20) (1 / 2) (1 / 2) := by
  obtain ⟨hdirect, hagg⟩ := aggregation_refinement_benchmark
  rw [aggregatedExpectedProposals_def, Nat.cast_ofNat,
    show (1 : ℝ) / (3 / 2 : ℝ) = (2 : ℝ) / 3 by norm_num]
  linarith

end Algorithm5

end Papers.arxiv_2604_17732

end
