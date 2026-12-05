module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11872.Model
public import Papers.arxiv_2610_11872.PathSegments
public import Papers.arxiv_2610_11872.SibuyaSteps
public import Papers.arxiv_2610_11872.MonotonePathSecondMoment

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Explicit Threshold Upper Bounds, Cauchy-Schwarz Sharpness, and Non-Attainment

Bridges the Sibuya step distribution to `MonotonePathSecondMoment`, proves `cor:bound`
(`eq:CU`, `eq:Ccf`, `eq:simple`), establishes the §7 Cauchy–Schwarz barrier
$C > \zeta(1 + \sigma)^{-1}$, and proves non-attainment of the infimum in `cCf` near $\sigma = 1$
together with $C^{\mathrm{cf}}(1/4) < 1$.

## Source correspondence (`lr_upper_bound_arxiv.tex`)
- `\label{lem:sibuya}` (S3)–(S4): `pathSpaceMeasure_sibuyaStep_visitsSite`,
  `overlapSum_sibuyaStep_eq_gamma`, `tsum_ennreal_sibuyaRenewalSeq_sq_eq_top`.
- `\label{cor:bound}` (`eq:CU`, `eq:Ccf`, `eq:simple`): `sibuyaDenom`, `cUAlpha`, `cU`,
  `cCfAlpha`, `cCf`, `simpleBound`, `critC_le_critCOriented_le_cU`, `cU_le_cCf`,
  `cCf_le_simpleBound`.
- Section 7 Cauchy–Schwarz: `tsum_step_sq_le_one_sub_inv_overlapSum`,
  `inv_mul_zeta_le_tsum_sq_div_lrProb`, `second_moment_requires_gt_inv_zeta`.

## Formalization Notes
- Corollary `cor:bound` writes $\min_{\sigma/2 < \alpha < 1/2}$ in `\label{eq:Ccf}` for all
  $0 < \sigma < 1$, whereas for $\sigma$ close to $1$ the infimum `cCf σ` is approached strictly
  from above as $\alpha \to (1/2)^-$ and is unattained (`exists_cCf_not_attained`).
-/

public section

namespace Papers.arxiv_2610_11872

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal Nat Papers.arxiv_2610_11872

/-! ### Private helpers -/

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {f : α → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i : α, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  let g : α → NNReal := fun i ↦ ⟨f i, hf i⟩
  have hcoe : (∑' i : α, (g i : ℝ≥0∞)) ≠ ⊤ := by
    rwa [show (fun i : α ↦ (g i : ℝ≥0∞)) = fun i ↦ ENNReal.ofReal (f i) from
      funext fun i ↦ ENNReal.ofReal_coe_nnreal.symm]
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    nlinarith [ih hs, mul_nonneg (hf a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hs)]

private lemma riemannZeta_re_pos_of_one_lt {s : ℝ} (hs : 1 < s) :
    0 < (riemannZeta (s : ℂ)).re := by
  have h := riemannZeta_one_add_re_pos (sub_pos.mpr hs)
  rwa [show (1 + ((s - 1 : ℝ) : ℂ)) = (s : ℂ) by push_cast; ring] at h

/-! ### Section 1: Sibuya–PathSpace and overlap bridges -/

/-- Probability under `pathSpaceMeasure (sibuyaStep α)` that a path visits site $x$. -/
theorem pathSpaceMeasure_sibuyaStep_visitsSite {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℕ) :
    (pathSpaceMeasure (sibuyaStep α) (fun r ↦ sibuyaStep_nonneg hα0.le hα1.le r)
        (hasSum_sibuyaStep hα0 hα1.le)).real {γ | visitsSite γ x} =
      Real.Gamma ((x : ℝ) + α) / (Real.Gamma α * (x ! : ℝ)) := by
  rw [pathSpaceMeasure_visitsSite, ← sibuyaRenewalSeq_def, sibuyaRenewalSeq_eq_gamma hα0 x]

/-- Summability of $\sum_{x \ge 0} u(x)^2$ for Sibuya steps with $\alpha < 1 / 2$. -/
theorem summable_renewalSeq_sibuyaStep_sq {α : ℝ} (hα : α < 1 / 2) :
    Summable (fun x : ℕ ↦ renewalSeq (sibuyaStep α) x ^ 2) :=
  (summable_sibuyaRenewalSeq_sq hα).congr fun x ↦ by rw [sibuyaRenewalSeq_def]

/-- Closed-form overlap sum $W(\pi_\alpha) = \Gamma(1 - 2\alpha) / \Gamma(1 - \alpha)^2$. -/
theorem overlapSum_sibuyaStep_eq_gamma {α : ℝ} (hα : α < 1 / 2) :
    overlapSum (sibuyaStep α) = Real.Gamma (1 - 2 * α) / Real.Gamma (1 - α) ^ 2 := by
  rw [overlapSum_def]; simp_rw [← sibuyaRenewalSeq_def]; exact tsum_sibuyaRenewalSeq_sq hα

/-- Lower bound $1 \le W(\pi_\alpha)$ for $\alpha < 1 / 2$. -/
theorem one_le_overlapSum_sibuyaStep {α : ℝ} (hα : α < 1 / 2) : 1 ≤ overlapSum (sibuyaStep α) :=
  one_le_overlapSum (summable_renewalSeq_sibuyaStep_sq hα)

/-- Strict positivity $0 < W(\pi_\alpha)$ for $\alpha < 1 / 2$. -/
theorem overlapSum_sibuyaStep_pos {α : ℝ} (hα : α < 1 / 2) : 0 < overlapSum (sibuyaStep α) :=
  zero_lt_one.trans_le (one_le_overlapSum_sibuyaStep hα)

/-- Divergence of the extended-real overlap sum for Sibuya steps when $\alpha \ge 1 / 2$. -/
theorem tsum_ennreal_sibuyaRenewalSeq_sq_eq_top {α : ℝ} (hα : 1 / 2 ≤ α) :
    ∑' x : ℕ, ENNReal.ofReal (sibuyaRenewalSeq α x ^ 2) = ⊤ := by
  by_contra hne
  exact not_summable_sibuyaRenewalSeq_sq hα
    (summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) hne)

/-- Summability of the shared-bond cost series for Sibuya steps. -/
theorem lrSharedCost_sibuyaStep_summable {σ α C : ℝ} (hσ0 : 0 < σ) (hα0 : σ / 2 < α)
    (hα1 : α < 1) (hC0 : 0 < C) :
    Summable (fun r : ℕ+ ↦ sibuyaStep α r ^ 2 * (1 / lrProb σ C r - 1)) := by
  have _ := hC0; have hα_pos : 0 < α := by linarith
  refine (((summable_sibuyaStep_sq_mul_rpow hσ0 hα0 hα1).mul_left C⁻¹).sub
    (summable_sibuyaStep_sq hα_pos)).congr fun r ↦ ?_
  rw [lrProb_def, one_div_div]; ring

/-- Closed-form decomposition of the shared-bond cost for Sibuya steps. -/
theorem lrSharedCost_sibuyaStep_eq {σ α C : ℝ} (hσ0 : 0 < σ) (hα0 : σ / 2 < α)
    (hα1 : α < 1) (hC0 : 0 < C) :
    lrSharedCost σ C (sibuyaStep α) =
      C⁻¹ * (∑' r : ℕ+, sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) -
        (Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α) ^ 2 - 1) := by
  have _ := hC0; have hα_pos : 0 < α := by linarith
  have h1 := (summable_sibuyaStep_sq_mul_rpow hσ0 hα0 hα1).mul_left C⁻¹
  rw [lrSharedCost_def, show (fun r : ℕ+ ↦ sibuyaStep α r ^ 2 * (1 / lrProb σ C r - 1)) =
      fun r : ℕ+ ↦ C⁻¹ * (sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) - sibuyaStep α r ^ 2 by
    ext r; rw [lrProb_def, one_div_div]; ring, h1.tsum_sub (summable_sibuyaStep_sq hα_pos),
    tsum_mul_left, tsum_sibuyaStep_sq hα_pos]

/-! ### Section 2: Explicit threshold upper bounds (`cor:bound`) -/

/-- Denominator $W(\alpha)^{-1} + \sum_{r \ge 1} \pi_\alpha(r)^2$ in `eq:CU` and `eq:Ccf`. -/
noncomputable def sibuyaDenom (α : ℝ) : ℝ :=
  Real.Gamma (1 - α) ^ 2 / Real.Gamma (1 - 2 * α) +
    Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α) ^ 2 - 1

/-- Definitional expansion of `sibuyaDenom`. -/
theorem sibuyaDenom_def (α : ℝ) :
    sibuyaDenom α = Real.Gamma (1 - α) ^ 2 / Real.Gamma (1 - 2 * α) +
      Real.Gamma (1 + 2 * α) / Real.Gamma (1 + α) ^ 2 - 1 := by rfl

/-- Decomposition of `sibuyaDenom α` as $W(\pi_\alpha)^{-1} + \sum_{r \ge 1} \pi_\alpha(r)^2$. -/
theorem sibuyaDenom_eq_inv_overlapSum_add {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    sibuyaDenom α = (overlapSum (sibuyaStep α))⁻¹ + ∑' r : ℕ+, sibuyaStep α r ^ 2 := by
  rw [sibuyaDenom_def, overlapSum_sibuyaStep_eq_gamma hα1, inv_div, tsum_sibuyaStep_sq hα0]; ring

/-- Lower bound $W(\pi_\alpha)^{-1} \le \mathrm{sibuyaDenom}(\alpha)$ for $0 < \alpha < 1 / 2$. -/
theorem inv_overlapSum_le_sibuyaDenom {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    (overlapSum (sibuyaStep α))⁻¹ ≤ sibuyaDenom α := by
  rw [sibuyaDenom_eq_inv_overlapSum_add hα0 hα1]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Strict positivity of `sibuyaDenom α` for $0 < \alpha < 1 / 2$. -/
theorem sibuyaDenom_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) : 0 < sibuyaDenom α :=
  (inv_pos.mpr (overlapSum_sibuyaStep_pos hα1)).trans_le (inv_overlapSum_le_sibuyaDenom hα0 hα1)

/-- Single-parameter ratio appearing inside the infimum for $C^U(\sigma)$ in `eq:CU`. -/
noncomputable def cUAlpha (σ α : ℝ) : ℝ :=
  (∑' r : ℕ+, sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) / sibuyaDenom α

/-- Definitional expansion of `cUAlpha`. -/
theorem cUAlpha_def (σ α : ℝ) :
    cUAlpha σ α = (∑' r : ℕ+, sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) / sibuyaDenom α := by rfl

/-- Nonnegativity of `cUAlpha σ α` for $0 < \alpha < 1 / 2$. -/
theorem cUAlpha_nonneg {σ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) : 0 ≤ cUAlpha σ α :=
  cUAlpha_def σ α ▸ div_nonneg (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity))
    (sibuyaDenom_pos hα0 hα1).le

/-- Explicit Sibuya threshold upper bound $C^U(\sigma)$ from `eq:CU`. -/
noncomputable def cU (σ : ℝ) : ℝ := sInf (cUAlpha σ '' Set.Ioo (σ / 2) (1 / 2))

/-- Definitional expansion of `cU`. -/
theorem cU_def (σ : ℝ) : cU σ = sInf (cUAlpha σ '' Set.Ioo (σ / 2) (1 / 2)) := by rfl

/-- Nonnegativity of `cU σ` for $0 < \sigma < 1$. -/
theorem cU_nonneg {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : 0 ≤ cU σ :=
  cU_def σ ▸ le_csInf ⟨_, (σ + 1) / 4, ⟨by linarith, by linarith⟩, rfl⟩
    (by rintro _ ⟨α, hα, rfl⟩; exact cUAlpha_nonneg (by linarith [hα.1]) hα.2)

/-- Closed-form single-parameter ratio inside the infimum for $C^{\mathrm{cf}}(\sigma)$. -/
noncomputable def cCfAlpha (σ α : ℝ) : ℝ :=
  (α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re) / sibuyaDenom α

/-- Definitional expansion of `cCfAlpha`. -/
theorem cCfAlpha_def (σ α : ℝ) :
    cCfAlpha σ α = (α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re) / sibuyaDenom α := by rfl

/-- Nonnegativity of `cCfAlpha σ α` for $\sigma > 0$ and $\sigma / 2 < \alpha < 1 / 2$. -/
theorem cCfAlpha_nonneg {σ α : ℝ} (hσ0 : 0 < σ) (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) :
    0 ≤ cCfAlpha σ α := by
  rw [cCfAlpha_def]
  have hzeta := riemannZeta_re_pos_of_one_lt (by linarith : 1 < 1 + 2 * α - σ)
  rw [show ((1 + 2 * α - σ : ℝ) : ℂ) = (1 + 2 * α - σ : ℂ) by push_cast; ring] at hzeta
  exact div_nonneg (mul_nonneg (sq_nonneg _) hzeta.le) (sibuyaDenom_pos (by linarith) hα1).le

/-- Closed-form explicit upper bound $C^{\mathrm{cf}}(\sigma)$ from `eq:Ccf`. -/
noncomputable def cCf (σ : ℝ) : ℝ := sInf (cCfAlpha σ '' Set.Ioo (σ / 2) (1 / 2))

/-- Definitional expansion of `cCf`. -/
theorem cCf_def (σ : ℝ) : cCf σ = sInf (cCfAlpha σ '' Set.Ioo (σ / 2) (1 / 2)) := by rfl

/-- Nonnegativity of `cCf σ` for $0 < \sigma < 1$. -/
theorem cCf_nonneg {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : 0 ≤ cCf σ :=
  cCf_def σ ▸ le_csInf ⟨_, (σ + 1) / 4, ⟨by linarith, by linarith⟩, rfl⟩
    (by rintro _ ⟨α, hα, rfl⟩; exact cCfAlpha_nonneg hσ0 hα.1 hα.2)

/-- Simplified explicit upper bound from `eq:simple` for $0 < \sigma < 1 / 2$. -/
noncomputable def simpleBound (σ : ℝ) : ℝ :=
  σ ^ 2 * (riemannZeta (1 + σ : ℂ)).re * (Real.Gamma (1 - 2 * σ) / Real.Gamma (1 - σ) ^ 2)

/-- Definitional expansion of `simpleBound`. -/
theorem simpleBound_def (σ : ℝ) :
    simpleBound σ = σ ^ 2 * (riemannZeta (1 + σ : ℂ)).re *
      (Real.Gamma (1 - 2 * σ) / Real.Gamma (1 - σ) ^ 2) := by rfl

/-- Nonnegativity of `simpleBound σ` for $0 < \sigma < 1 / 2$. -/
theorem simpleBound_nonneg {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) : 0 ≤ simpleBound σ :=
  simpleBound_def σ ▸ mul_nonneg (mul_nonneg (sq_nonneg _) (riemannZeta_one_add_re_pos hσ0).le)
    (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (sq_nonneg _))

/-- If $0 < \sigma < 1$, $\sigma / 2 < \alpha < 1 / 2$, and $C^U_\alpha(\sigma) < C \le 1$, then
$\theta_{\mathrm{or}}(\sigma, C) > 0$. -/
theorem thetaOriented_pos_of_gt_cUAlpha {σ α C : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) (hC_gt : cUAlpha σ α < C) (hC1 : C ≤ 1) :
    0 < thetaOriented σ C := by
  have _ := hσ1; have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := by linarith
  have hC0 : 0 < C := (cUAlpha_nonneg hα_pos hα1).trans_lt hC_gt
  have hinv_lt : C⁻¹ * (∑' r : ℕ+, sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) < sibuyaDenom α :=
    (mul_lt_mul_of_pos_left ((div_lt_iff₀ (sibuyaDenom_pos hα_pos hα1)).mp
      (cUAlpha_def σ α ▸ hC_gt)) (inv_pos.mpr hC0)).trans_eq (inv_mul_cancel_left₀ hC0.ne' _)
  have hcost_lt : lrSharedCost σ C (sibuyaStep α) < (overlapSum (sibuyaStep α))⁻¹ := by
    rw [lrSharedCost_sibuyaStep_eq hσ0 hα0 hα_lt1 hC0]
    have hD := sibuyaDenom_eq_inv_overlapSum_add hα_pos hα1
    rw [tsum_sibuyaStep_sq hα_pos] at hD; linarith
  have hW_pos := overlapSum_sibuyaStep_pos hα1
  exact (sub_pos.mpr ((mul_lt_mul_of_pos_left hcost_lt hW_pos).trans_eq
    (mul_inv_cancel₀ hW_pos.ne'))).trans_le (thetaOriented_ge_second_moment hσ0 hC0 hC1
    (fun r ↦ sibuyaStep_nonneg hα_pos.le hα_lt1.le r) (hasSum_sibuyaStep hα_pos hα_lt1.le)
    (summable_renewalSeq_sibuyaStep_sq hα1) (lrSharedCost_sibuyaStep_summable hσ0 hα0 hα_lt1 hC0))

/-- For $0 < \sigma < 1$ and $\sigma / 2 < \alpha < 1 / 2$,
$C_{\mathrm{or}}(\sigma) \le C^U_\alpha(\sigma)$. -/
theorem critCOriented_le_cUAlpha {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) : critCOriented σ ≤ cUAlpha σ α := by
  rcases le_or_gt 1 (cUAlpha σ α) with hge | hlt
  · exact (critCOriented_le_one σ).trans hge
  · by_contra hgt
    have hgt' : cUAlpha σ α < critCOriented σ := lt_of_not_ge hgt
    let C := min 1 ((cUAlpha σ α + critCOriented σ) / 2)
    have hC_gt : cUAlpha σ α < C := lt_min hlt (by linarith)
    have hle : critCOriented σ ≤ C := critCOriented_def σ ▸ csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩
      ⟨⟨(cUAlpha_nonneg (by linarith) hα1).trans_lt hC_gt, min_le_left _ _⟩,
        thetaOriented_pos_of_gt_cUAlpha hσ0 hσ1 hα0 hα1 hC_gt (min_le_left _ _)⟩
    exact absurd hle (not_le_of_gt ((min_le_right _ _).trans_lt (by linarith)))

/-- Main explicit threshold bound from `cor:bound` (`eq:CU`): for $0 < \sigma < 1$,
$C_c(\sigma) \le C_{\mathrm{or}}(\sigma) \le C^U(\sigma)$. -/
theorem critC_le_critCOriented_le_cU {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    critC σ ≤ critCOriented σ ∧ critCOriented σ ≤ cU σ :=
  ⟨critC_le_critCOriented σ, cU_def σ ▸ le_csInf
    ⟨_, (σ + 1) / 4, ⟨by linarith, by linarith⟩, rfl⟩
    (by rintro _ ⟨α, hα, rfl⟩; exact critCOriented_le_cUAlpha hσ0 hσ1 hα.1 hα.2)⟩

/-- Pointwise closed-form upper bound $C^U_\alpha(\sigma) \le C^{\mathrm{cf}}_\alpha(\sigma)$. -/
theorem cUAlpha_le_cCfAlpha {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) : cUAlpha σ α ≤ cCfAlpha σ α := by
  have _ := hσ1; rw [cUAlpha_def, cCfAlpha_def]
  exact div_le_div_of_nonneg_right (tsum_sibuyaStep_sq_mul_rpow_le hσ0 hα0 (by linarith))
    (sibuyaDenom_pos (by linarith) hα1).le

/-- Closed-form explicit upper bound $C^U(\sigma) \le C^{\mathrm{cf}}(\sigma)$ from `eq:Ccf`. -/
theorem cU_le_cCf {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : cU σ ≤ cCf σ := by
  rw [cU_def, cCf_def]
  have hbdd : BddBelow (cUAlpha σ '' Set.Ioo (σ / 2) (1 / 2)) :=
    ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact cUAlpha_nonneg (by linarith [ha.1]) ha.2⟩
  refine le_csInf ⟨_, (σ + 1) / 4, ⟨by linarith, by linarith⟩, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  exact (csInf_le hbdd ⟨α, hα, rfl⟩).trans (cUAlpha_le_cCfAlpha hσ0 hσ1 hα.1 hα.2)

/-- Simplified bound from `eq:simple`: for $0 < \sigma < 1 / 2$,
$C^{\mathrm{cf}}(\sigma) \le \sigma^2 \zeta(1 + \sigma) \Gamma(1 - 2\sigma) /
\Gamma(1 - \sigma)^2$. -/
theorem cCf_le_simpleBound {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    cCf σ ≤ simpleBound σ := by
  have hbdd : BddBelow (cCfAlpha σ '' Set.Ioo (σ / 2) (1 / 2)) :=
    ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact cCfAlpha_nonneg hσ0 ha.1 ha.2⟩
  refine (cCf_def σ ▸ csInf_le hbdd ⟨σ, ⟨by linarith, hσ1⟩, rfl⟩).trans ?_
  rw [cCfAlpha_def, simpleBound_def, show (1 + 2 * (σ : ℂ) - (σ : ℂ)) = (1 + (σ : ℂ)) by ring]
  have hdiv := div_le_div_of_nonneg_left
    (mul_nonneg (sq_nonneg σ) (riemannZeta_one_add_re_pos hσ0).le)
    (inv_pos.mpr (overlapSum_sibuyaStep_pos hσ1)) (inv_overlapSum_le_sibuyaDenom hσ0 hσ1)
  rw [overlapSum_sibuyaStep_eq_gamma hσ1, inv_div] at hdiv
  exact hdiv.trans_eq (by rw [div_eq_mul_inv, inv_div, mul_assoc])

/-! ### Section 3: Cauchy–Schwarz sharpness bound (§7 Discussion) -/

/-- Step $L^2$ upper bound from the renewal recursion: if $\pi \ge 0$ and
$\sum_{x \ge 0} u(x)^2 < \infty$, then $\sum_{r \ge 1} \pi(r)^2 \le 1 - W(\pi)^{-1}$. -/
theorem tsum_step_sq_le_one_sub_inv_overlapSum {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2)) :
    Summable (fun r : ℕ+ ↦ π r ^ 2) ∧ ∑' r : ℕ+, π r ^ 2 ≤ 1 - (overlapSum π)⁻¹ := by
  let e : (Σ y : ℕ, Fin (y + 1)) ≃ ℕ+ × ℕ :=
    { toFun := fun ⟨y, k⟩ ↦ (⟨k.1 + 1, Nat.succ_pos k.1⟩, y - k.1)
      invFun := fun ⟨r, z⟩ ↦ ⟨(r : ℕ) - 1 + z, ⟨(r : ℕ) - 1, by omega⟩⟩
      left_inv := fun ⟨y, k⟩ ↦ by
        have hsum : (⟨k.1 + 1, Nat.succ_pos k.1⟩ : ℕ+).1 - 1 + (y - k.1) = y := by
          rw [show (⟨k.1 + 1, Nat.succ_pos k.1⟩ : ℕ+).1 = k.1 + 1 from rfl,
            Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)]
        exact Sigma.ext hsum
          ((Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr (Nat.add_sub_cancel k.1 1))
      right_inv := fun ⟨r, z⟩ ↦ Prod.ext (PNat.eq (Nat.sub_add_cancel r.pos))
        (Nat.add_sub_cancel_left _ _) }
  let f : ℕ+ × ℕ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (π p.1 ^ 2 * renewalSeq π p.2 ^ 2)
  have hprod_eval : (∑' p : ℕ+ × ℕ, f p) =
      (∑' r : ℕ+, ENNReal.ofReal (π r ^ 2)) * ENNReal.ofReal (overlapSum π) := by
    simp_rw [show ∀ p : ℕ+ × ℕ, f p = ENNReal.ofReal (π p.1 ^ 2) *
        ENNReal.ofReal (renewalSeq π p.2 ^ 2) from fun p ↦ ENNReal.ofReal_mul (sq_nonneg _),
      _root_.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hW_sum, overlapSum_def]
  have hfiber_le : (∑' p : ℕ+ × ℕ, f p) ≤ ENNReal.ofReal (overlapSum π - 1) := by
    rw [← e.tsum_eq, tsum_sigma']
    refine (tsum_le_tsum fun y ↦ ?_).trans_eq <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        ((summable_nat_add_iff 1).mpr hW_sum), overlapSum_eq_one_add hW_sum, add_sub_cancel_left]
    rw [tsum_fintype, show ∑ k : Fin (y + 1), f (e ⟨y, k⟩) = ENNReal.ofReal (∑ k : Fin (y + 1),
        (π ⟨k.1 + 1, Nat.succ_pos k.1⟩ * renewalSeq π (y - k.1)) ^ 2) from by
      simp_rw [f, e, Equiv.coe_fn_mk, mul_pow]
      exact (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show renewalSeq π (y + 1) = ∑ k : Fin (y + 1),
        π ⟨k.1 + 1, Nat.succ_pos k.1⟩ * renewalSeq π (y - k.1) from by
      rw [renewalSeq_succ_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range (fun r ↦ π ⟨r + 1, Nat.succ_pos r⟩ * renewalSeq π (y - r))]]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ
      fun k _ ↦ mul_nonneg (hπ_nn _) (renewalSeq_nonneg hπ_nn _)
  have hmul_le : (∑' r : ℕ+, ENNReal.ofReal (π r ^ 2)) * ENNReal.ofReal (overlapSum π) ≤
      ENNReal.ofReal (overlapSum π - 1) := hprod_eval ▸ hfiber_le
  have hW_ge1 := one_le_overlapSum hW_sum; have hW_pos : 0 < overlapSum π := by linarith
  have hSq_sum := summable_of_tsum_ofReal_ne_top (fun _ ↦ sq_nonneg _) fun htop ↦ by
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hW_pos).ne'] at hmul_le
    exact absurd (lt_of_le_of_lt hmul_le ENNReal.ofReal_lt_top) (lt_irrefl ⊤)
  refine ⟨hSq_sum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hSq_sum,
    ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hW_ge1)] at hmul_le
  have hdiv := (le_div_iff₀ hW_pos).mpr hmul_le
  rwa [sub_div, div_self hW_pos.ne', one_div] at hdiv

/-- Cauchy–Schwarz lower bound from §7: for $\pi \ge 0$ summing to $1$ and $0 < C \le 1$,
$(C \zeta(1 + \sigma))^{-1} \le \sum_{r \ge 1} \pi(r)^2 / p_r$. -/
theorem inv_mul_zeta_le_tsum_sq_div_lrProb {σ C : ℝ} (hσ0 : 0 < σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hS : Summable (fun r : ℕ+ ↦ π r ^ 2 / lrProb σ C r)) :
    (C * (riemannZeta (1 + σ : ℂ)).re)⁻¹ ≤ ∑' r : ℕ+, π r ^ 2 / lrProb σ C r := by
  have _ := hC1; have _ := hπ_nn
  have hp_pos : ∀ r : ℕ+, 0 < lrProb σ C r := fun r ↦ by
    rw [lrProb_def]; exact div_pos hC0 (by positivity)
  have hp_sum := hasSum_lrProb (C := C) hσ0
  refine (inv_le_iff_one_le_mul₀ (mul_pos hC0 (riemannZeta_one_add_re_pos hσ0))).mpr ?_
  simpa only [one_pow] using le_of_tendsto (hπ_sum.pow 2) (Eventually.of_forall fun s ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun r ↦ π r / Real.sqrt (lrProb σ C r))
      (fun r ↦ Real.sqrt (lrProb σ C r))
    simp_rw [show ∀ r : ℕ+, π r / Real.sqrt (lrProb σ C r) * Real.sqrt (lrProb σ C r) = π r from
        fun r ↦ div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp_pos r)).ne',
      show ∀ r : ℕ+, (π r / Real.sqrt (lrProb σ C r)) ^ 2 = π r ^ 2 / lrProb σ C r from
        fun r ↦ by rw [div_pow, Real.sq_sqrt (hp_pos r).le],
      show ∀ r : ℕ+, Real.sqrt (lrProb σ C r) ^ 2 = lrProb σ C r from
        fun r ↦ Real.sq_sqrt (hp_pos r).le] at hcs
    exact hcs.trans (mul_le_mul
      (hS.sum_le_tsum s fun r _ ↦ div_nonneg (sq_nonneg _) (hp_pos r).le)
      (hp_sum.tsum_eq ▸ hp_sum.summable.sum_le_tsum s fun r _ ↦ (hp_pos r).le)
      (Finset.sum_nonneg fun r _ ↦ (hp_pos r).le)
      (tsum_nonneg fun r ↦ div_nonneg (sq_nonneg _) (hp_pos r).le)))

/-- Second-moment sharpness barrier (§7): `thm:main` cannot yield a positive bound unless
$C > \zeta(1 + \sigma)^{-1}$. -/
theorem second_moment_requires_gt_inv_zeta {σ C : ℝ} (hσ0 : 0 < σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / lrProb σ C r - 1)))
    (hPos : 0 < 1 - overlapSum π * lrSharedCost σ C π) :
    (riemannZeta (1 + σ : ℂ)).re⁻¹ < C := by
  obtain ⟨hSq_sum, hSq_le⟩ := tsum_step_sq_le_one_sub_inv_overlapSum hπ_nn hW_sum
  have hDiv_eq : (fun r : ℕ+ ↦ π r ^ 2 / lrProb σ C r) =
      fun r : ℕ+ ↦ π r ^ 2 * (1 / lrProb σ C r - 1) + π r ^ 2 := by ext r; ring
  have hcost_lt : lrSharedCost σ C π < (overlapSum π)⁻¹ := by
    rw [← one_div, lt_div_iff₀' (zero_lt_one.trans_le (one_le_overlapSum hW_sum))]; linarith
  have hsum_lt_one : ∑' r : ℕ+, π r ^ 2 / lrProb σ C r < 1 := by
    rw [hDiv_eq, hS_sum.tsum_add hSq_sum, ← lrSharedCost_def]; linarith
  have hcs := (inv_mul_zeta_le_tsum_sq_div_lrProb hσ0 hC0 hC1 hπ_nn hπ_sum
    (hDiv_eq ▸ hS_sum.add hSq_sum)).trans_lt hsum_lt_one
  have hzeta_pos := riemannZeta_one_add_re_pos hσ0
  exact (inv_lt_iff_one_lt_mul₀ hzeta_pos).mpr
    (by linarith [(inv_lt_one_iff₀.mp hcs).resolve_left (not_le_of_gt (mul_pos hC0 hzeta_pos))])

/-! ### Section 4: Non-attainment of the infimum in `cCf` and concrete witness -/

private noncomputable def sibuyaDenomSmooth (z : ℂ) : ℂ :=
  (1 - 2 * z) * Complex.Gamma (1 - z) ^ 2 / Complex.Gamma (2 - 2 * z) +
    Complex.Gamma (1 + 2 * z) / Complex.Gamma (1 + z) ^ 2 - 1

private lemma sibuyaDenomSmooth_def (z : ℂ) :
    sibuyaDenomSmooth z = (1 - 2 * z) * Complex.Gamma (1 - z) ^ 2 / Complex.Gamma (2 - 2 * z) +
      Complex.Gamma (1 + 2 * z) / Complex.Gamma (1 + z) ^ 2 - 1 := by rfl

private lemma sibuyaDenomSmooth_one_half :
    sibuyaDenomSmooth ((1 / 2 : ℝ) : ℂ) = ((4 / Real.pi - 1 : ℝ) : ℂ) := by
  have hG12 : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
      Complex.Gamma_one, mul_one]
  rw [sibuyaDenomSmooth_def, show (1 : ℂ) - 2 * ((1 / 2 : ℝ) : ℂ) = 0 by norm_num, zero_mul,
    zero_div, zero_add, show (1 : ℂ) + 2 * ((1 / 2 : ℝ) : ℂ) = 2 by norm_num, hG2,
    show (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
    Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num), hG12, mul_pow,
    show ((Real.sqrt Real.pi : ℂ)) ^ 2 = (Real.pi : ℂ) from
      by norm_cast; exact Real.sq_sqrt Real.pi_pos.le]
  push_cast; field_simp [Real.pi_ne_zero]; norm_num

private lemma sibuyaDenomSmooth_ofReal_eq {α : ℝ} (hα : α < 1 / 2) :
    sibuyaDenomSmooth (α : ℂ) = (sibuyaDenom α : ℂ) := by
  have hne : 1 - 2 * α ≠ 0 := by linarith
  have hG : Real.Gamma (2 - 2 * α) = (1 - 2 * α) * Real.Gamma (1 - 2 * α) := by
    rw [show 2 - 2 * α = (1 - 2 * α) + 1 by ring]; exact Real.Gamma_add_one hne
  rw [sibuyaDenomSmooth_def, sibuyaDenom_def,
    show (1 : ℂ) - 2 * (α : ℂ) = ((1 - 2 * α : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) by push_cast; ring,
    show (2 : ℂ) - 2 * (α : ℂ) = ((2 - 2 * α : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) + 2 * (α : ℂ) = ((1 + 2 * α : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, hG]
  push_cast; rw [mul_div_mul_left _ _ (by exact_mod_cast hne : (1 : ℂ) - 2 * (α : ℂ) ≠ 0)]

private lemma differentiableOn_sibuyaDenomSmooth :
    DifferentiableOn ℂ sibuyaDenomSmooth {z : ℂ | 0 < z.re ∧ z.re < 3 / 4} := fun z hz ↦ by
  have hγ : ∀ {g : ℂ → ℂ}, DifferentiableAt ℂ g z → 0 < (g z).re →
      DifferentiableAt ℂ (fun w ↦ Complex.Gamma (g w)) z := fun {g} hg hr ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp z hg
  have hr2 : 0 < (2 - 2 * z).re := by simp [Complex.sub_re, Complex.mul_re]; linarith [hz.2]
  have hr4 : 0 < (1 + z).re := by simp [Complex.add_re]; linarith [hz.1]
  rw [show sibuyaDenomSmooth = fun w : ℂ ↦ (1 - 2 * w) * Complex.Gamma (1 - w) ^ 2 /
      Complex.Gamma (2 - 2 * w) + Complex.Gamma (1 + 2 * w) / Complex.Gamma (1 + w) ^ 2 - 1 from
    funext sibuyaDenomSmooth_def]
  exact (((((differentiableAt_const 1 |>.sub ((differentiableAt_const 2).mul
      differentiableAt_id)).mul ((hγ (differentiableAt_const 1 |>.sub differentiableAt_id)
      (by simp [Complex.sub_re]; linarith [hz.2])).pow 2)).div
      (hγ (differentiableAt_const 2 |>.sub ((differentiableAt_const 2).mul differentiableAt_id))
        hr2) (Complex.Gamma_ne_zero_of_re_pos hr2)).add
    ((hγ (differentiableAt_const 1 |>.add ((differentiableAt_const 2).mul differentiableAt_id))
      (by simp [Complex.add_re, Complex.mul_re]; linarith [hz.1])).div
      ((hγ (differentiableAt_const 1 |>.add differentiableAt_id) hr4).pow 2)
      (pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos hr4)))).sub
    (differentiableAt_const 1)).differentiableWithinAt

private lemma exists_sibuyaDenom_lip_bound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α ∈ Set.Ico (1 / 4 : ℝ) (1 / 2),
      |sibuyaDenom α - (4 / Real.pi - 1)| ≤ L * (1 / 2 - α) := by
  have hAn := differentiableOn_sibuyaDenomSmooth.analyticOnNhd
    ((Complex.isOpen_re_gt 0).inter (isOpen_lt Complex.continuous_re continuous_const))
  let K : Set ℂ := Metric.closedBall (3 / 8 : ℂ) (1 / 4)
  have hKU : K ⊆ {z : ℂ | 0 < z.re ∧ z.re < 3 / 4} := fun z hz ↦ by
    have hre : |z.re - 3 / 8| ≤ 1 / 4 :=
      (show |z.re - 3 / 8| = |(z - (3 / 8 : ℂ)).re| by simp [Complex.sub_re]) ▸
        (Complex.abs_re_le_norm _).trans (dist_eq_norm z _ ▸ Metric.mem_closedBall.mp hz)
    rcases abs_le.mp hre with ⟨hl, hr⟩; exact ⟨by linarith, by linarith⟩
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (3 / 8 : ℂ) (1 / 4)).exists_bound_of_continuousOn
    (hAn.deriv.continuousOn.mono hKU)
  have hmemK : ∀ t : ℝ, 1 / 4 ≤ t → t ≤ 1 / 2 → (t : ℂ) ∈ K := fun t _ _ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, show (t : ℂ) - (3 / 8 : ℂ) = ((t - 3 / 8 : ℝ) : ℂ)
      by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  refine ⟨max L₀ 0, le_max_right _ _, fun α hα ↦ ?_⟩
  have hlip := (convex_closedBall (3 / 8 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hAn z (hKU hz)).differentiableAt) (fun z hz ↦ (hL₀ z hz).trans (le_max_left _ 0))
    (hmemK (1 / 2) (by norm_num) le_rfl) (hmemK α hα.1 hα.2.le)
  rwa [sibuyaDenomSmooth_ofReal_eq hα.2, sibuyaDenomSmooth_one_half,
    show ((sibuyaDenom α : ℂ) - ((4 / Real.pi - 1 : ℝ) : ℂ)) =
      ((sibuyaDenom α - (4 / Real.pi - 1) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs,
    show ((α : ℂ) - ((1 / 2 : ℝ) : ℂ)) = ((α - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hα.2.le), neg_sub] at hlip

private lemma exists_riemannZeta₀_bounds :
    ∃ K₀ M₀ : ℝ, 0 ≤ K₀ ∧ 0 ≤ M₀ ∧
      (∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2), ‖riemannZeta₀ z‖ ≤ K₀) ∧
      (∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 2), ∀ w ∈ Metric.closedBall (1 : ℂ) (1 / 2),
        ‖riemannZeta₀ z - riemannZeta₀ w‖ ≤ M₀ * ‖z - w‖) := by
  have hAn := differentiable_riemannZeta₀.differentiableOn.analyticOnNhd isOpen_univ
  obtain ⟨K₀', hK₀'⟩ := (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (differentiable_riemannZeta₀.continuous.continuousOn.mono (Set.subset_univ _))
  obtain ⟨M₀', hM₀'⟩ := (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hAn.deriv.continuousOn.mono (Set.subset_univ _))
  refine ⟨max K₀' 0, max M₀' 0, le_max_right _ _, le_max_right _ _,
    fun z hz ↦ (hK₀' z hz).trans (le_max_left _ _), fun z hz w hw ↦
      (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ differentiable_riemannZeta₀ u)
        (fun u hu ↦ (hM₀' u hu).trans (le_max_left _ _)) hw hz⟩

/-- Non-attainment counterexample for the $\min$ in `\label{eq:Ccf}` of `cor:bound`: there exists
$\sigma \in (0, 1)$ such that `cCf σ < cCfAlpha σ α` for all $\alpha \in (\sigma / 2, 1 / 2)$. -/
theorem exists_cCf_not_attained :
    ∃ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (σ / 2) (1 / 2), cCf σ < cCfAlpha σ α := by
  obtain ⟨L_D, hL_D0, hD_lip⟩ := exists_sibuyaDenom_lip_bound
  obtain ⟨K₀, M₀, hK₀0, hM₀0, hZ₀_bnd, hZ₀_lip⟩ := exists_riemannZeta₀_bounds
  let D₀ := 4 / Real.pi - 1
  have hD₀_pos : 0 < D₀ := sub_pos.mpr ((one_lt_div Real.pi_pos).mpr Real.pi_lt_four)
  let C₁ := L_D / 4; let C₂ := D₀ * (M₀ / 2 + K₀) + K₀ * L_D / 4
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  let δ := min (1 / 8) (D₀ / (8 * (C₁ + C₂ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hD₀_pos (by positivity))
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  let σ := 1 - δ; have hσ_mem : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let cCfHalf := (1 / 4 * (riemannZeta (2 - σ : ℂ)).re) / D₀
  have hcCf_le_half : cCf σ ≤ cCfHalf := by
    have hz_cont : ContinuousAt
        (fun α : ℝ ↦ (riemannZeta (1 + 2 * (α : ℂ) - (σ : ℂ))).re) (1 / 2) :=
      Complex.continuous_re.continuousAt.comp
        ((differentiableAt_riemannZeta fun h ↦ by
          have hre := congrArg Complex.re h; simp at hre; linarith [hσ_mem.2]).continuousAt.comp
          (f := fun α : ℝ ↦ (1 + 2 * (α : ℂ) - (σ : ℂ)))
          (by fun_prop : Continuous _).continuousAt)
    have hnum_tend : Tendsto (fun α : ℝ ↦ α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re)
        (𝓝[<] (1 / 2)) (𝓝 (1 / 4 * (riemannZeta (2 - σ : ℂ)).re)) := by
      have hlim := ((continuous_pow 2).continuousAt.mul hz_cont).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
      dsimp only [Pi.mul_apply] at hlim
      rwa [show (1 / 2 : ℝ) ^ 2 * (riemannZeta (1 + 2 * ((1 / 2 : ℝ) : ℂ) - (σ : ℂ))).re =
          1 / 4 * (riemannZeta (2 - σ : ℂ)).re by
        rw [show 1 + 2 * ((1 / 2 : ℝ) : ℂ) - (σ : ℂ) = (2 - σ : ℂ) by norm_num]; norm_num] at hlim
    have hden_tend : Tendsto sibuyaDenom (𝓝[<] (1 / 2)) (𝓝 D₀) := by
      rw [Metric.tendsto_nhds]; intro τ hτ; have hLp : 0 < L_D + 1 := by linarith
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 4 : ℝ) < 1 / 2),
        Ioo_mem_nhdsLT (sub_lt_self (1 / 2) (div_pos hτ hLp))] with α h₁ h₂
      rw [Real.dist_eq]
      exact (hD_lip α ⟨h₁.1.le, h₁.2⟩).trans_lt <| (mul_le_mul_of_nonneg_right
        (by linarith) (by linarith [h₂.2])).trans_lt <|
        (mul_lt_mul_of_pos_left (by linarith [h₂.1]) hLp).trans_eq (mul_div_cancel₀ _ hLp.ne')
    have hbdd : BddBelow (cCfAlpha σ '' Set.Ioo (σ / 2) (1 / 2)) :=
      ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact cCfAlpha_nonneg hσ_mem.1 ha.1 ha.2⟩
    refine ge_of_tendsto ((hnum_tend.div hden_tend hD₀_pos.ne').congr
      fun α ↦ (cCfAlpha_def σ α).symm) ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith [hσ_mem.2] : σ / 2 < 1 / 2)] with α hα
    exact cCf_def σ ▸ csInf_le hbdd ⟨α, hα, rfl⟩
  refine ⟨σ, hσ_mem, fun α hα ↦ hcCf_le_half.trans_lt ?_⟩
  let ε := 1 / 2 - α; let s₀ := 2 - σ; let s := 1 + 2 * α - σ
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hα.2]
  have hε_lt : ε < δ / 2 := by dsimp only [ε, δ, σ]; linarith [hα.1]
  have hα_ge : 1 / 4 ≤ α := by dsimp only [σ] at hα; linarith [hα.1, hδ_le8]
  have hs₀_eq : s₀ = 1 + δ := by dsimp only [s₀, σ]; ring
  have hs_eq : s = 1 + δ - 2 * ε := by dsimp only [s, ε, σ]; ring
  have hmem : ∀ t : ℝ, 1 < t → t ≤ 3 / 2 → (t : ℂ) ∈ Metric.closedBall (1 : ℂ) (1 / 2) :=
    fun t _ _ ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hs_mem := hmem s (by rw [hs_eq]; linarith) (by rw [hs_eq]; linarith)
  have hs₀_mem := hmem s₀ (by rw [hs₀_eq]; linarith) (by rw [hs₀_eq]; linarith)
  let z₀ := (riemannZeta₀ (s₀ : ℂ)).re; let z := (riemannZeta₀ (s : ℂ)).re
  have hz_bnd : |z| ≤ K₀ := (Complex.abs_re_le_norm _).trans (hZ₀_bnd (s : ℂ) hs_mem)
  have hz_diff : |z - z₀| ≤ M₀ * (2 * ε) :=
    (show |z - z₀| = |(riemannZeta₀ (s : ℂ) - riemannZeta₀ (s₀ : ℂ)).re| by simp [z, z₀]) ▸
      ((Complex.abs_re_le_norm _).trans (hZ₀_lip (s : ℂ) hs_mem (s₀ : ℂ) hs₀_mem)).trans_eq <| by
        rw [show (s : ℂ) - (s₀ : ℂ) = ((-(2 * ε) : ℝ) : ℂ) by rw [hs_eq, hs₀_eq]; push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
  have hzeta_of : ∀ (t d : ℝ), 0 < d → t = 1 + d →
      (riemannZeta (t : ℂ)).re = d⁻¹ + (riemannZeta₀ (t : ℂ)).re := fun t d _ ht ↦ by
    rw [riemannZeta_eq_inv_sub_add fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre; linarith,
      Complex.add_re, show ((t : ℂ) - 1)⁻¹ = ((d⁻¹ : ℝ) : ℂ) by rw [ht]; push_cast; ring_nf,
      Complex.ofReal_re]
  let N := α ^ 2 * (riemannZeta (s : ℂ)).re; let N₀ := 1 / 4 * (riemannZeta (s₀ : ℂ)).re
  have hN₀_nn : 0 ≤ N₀ := mul_nonneg (by norm_num)
    (riemannZeta_re_pos_of_one_lt (by rw [hs₀_eq]; linarith)).le
  have hN₀_le : N₀ ≤ 1 / 4 * (δ⁻¹ + K₀) := by
    dsimp only [N₀]; rw [hzeta_of s₀ δ hδ_pos hs₀_eq]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm _).trans (hZ₀_bnd (s₀ : ℂ) hs₀_mem))).2]
  have hα_eq : α = 1 / 2 - ε := by dsimp only [ε]; ring
  have hpole_lb : ε / (4 * δ ^ 2) ≤ α ^ 2 * (δ - 2 * ε)⁻¹ - 1 / 4 * δ⁻¹ := by
    have hδm : 0 < δ - 2 * ε := by linarith
    rw [show α ^ 2 * (δ - 2 * ε)⁻¹ - 1 / 4 * δ⁻¹ =
        (ε * (1 / 2 - δ + ε * δ)) / (δ * (δ - 2 * ε)) by
      rw [hα_eq]; field_simp [hδm.ne', hδ_pos.ne']; ring]
    exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hδ_pos hδm)
      (by nlinarith only [hδ_pos, hε_pos])).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith only [hδ_le8, hε_pos, hδ_pos]) hε_pos.le)
        (by positivity)) |>.trans'
      (le_of_eq (by ring : ε / (4 * δ ^ 2) = (ε * (1 / 4)) / δ ^ 2))
  have hz_lb : -(M₀ / 2 + K₀) * ε ≤ α ^ 2 * z - 1 / 4 * z₀ := by
    have h2 : |ε * (ε - 1) * z| ≤ ε * K₀ := by
      rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_nonpos (by linarith)]
      nlinarith only [hε_pos,
        (mul_le_of_le_one_left (abs_nonneg z) (by linarith : -(ε - 1) ≤ 1)).trans hz_bnd]
    rw [show α ^ 2 * z - 1 / 4 * z₀ = 1 / 4 * (z - z₀) + ε * (ε - 1) * z by rw [hα_eq]; ring]
    linarith only [(abs_le.mp hz_diff).1, (abs_le.mp h2).1]
  have hN_diff : ε / (4 * δ ^ 2) - (M₀ / 2 + K₀) * ε ≤ N - N₀ := by
    linarith only [show N - N₀ = (α ^ 2 * (δ - 2 * ε)⁻¹ - 1 / 4 * δ⁻¹) + (α ^ 2 * z - 1 / 4 * z₀)
      by dsimp only [N, N₀]; rw [hzeta_of s (δ - 2 * ε) (by linarith) (by rw [hs_eq]; ring),
        hzeta_of s₀ δ hδ_pos hs₀_eq]; ring, hpole_lb, hz_lb]
  have hD_ub : sibuyaDenom α ≤ D₀ + L_D * ε := by
    have hlip := (abs_le.mp (hD_lip α ⟨hα_ge, hα.2⟩)).2
    change sibuyaDenom α - D₀ ≤ L_D * ε at hlip; linarith only [hlip]
  have hP_pos : 0 < D₀ / 4 - C₁ * δ - C₂ * δ ^ 2 := by
    have hmul := (le_div_iff₀ (by linarith only [hC₁0, hC₂0] : 0 < C₁ + C₂ + 1)).mp
      ((min_le_right (1 / 8) (D₀ / (8 * (C₁ + C₂ + 1)))).trans_eq (div_div D₀ 8 _).symm)
    linarith only [hmul, hδ_pos, show (C₁ + C₂) * δ = δ * (C₁ + C₂ + 1) - δ by ring,
      mul_le_mul_of_nonneg_left (by nlinarith only [hδ_pos, hδ_le8] : δ ^ 2 ≤ δ) hC₂0, hD₀_pos]
  have hnum_pos : 0 < N * D₀ - N₀ * sibuyaDenom α := by
    have h1 : D₀ * (N - N₀) - N₀ * (L_D * ε) ≤ N * D₀ - N₀ * sibuyaDenom α := by
      nlinarith only [show N * D₀ - N₀ * sibuyaDenom α - (D₀ * (N - N₀) - N₀ * (L_D * ε)) =
        N₀ * (D₀ + L_D * ε - sibuyaDenom α) by ring, hN₀_nn, hD_ub]
    have h2 : ε / δ ^ 2 * (D₀ / 4 - C₁ * δ - C₂ * δ ^ 2) ≤ D₀ * (N - N₀) - N₀ * (L_D * ε) := by
      linarith only [show D₀ * (ε / (4 * δ ^ 2) - (M₀ / 2 + K₀) * ε) -
          (1 / 4 * (δ⁻¹ + K₀)) * (L_D * ε) = ε / δ ^ 2 * (D₀ / 4 - C₁ * δ - C₂ * δ ^ 2) by
        dsimp only [C₁, C₂]; field_simp [hδ_pos.ne']; ring,
        mul_le_mul_of_nonneg_left hN_diff hD₀_pos.le,
        mul_le_mul_of_nonneg_right hN₀_le (mul_nonneg hL_D0 hε_pos.le)]
    exact (mul_pos (div_pos hε_pos (sq_pos_of_pos hδ_pos)) hP_pos).trans_le (h2.trans h1)
  rw [show cCfAlpha σ α = N / sibuyaDenom α by
      rw [cCfAlpha_def, show 1 + 2 * (α : ℂ) - (σ : ℂ) = (s : ℂ) by
        dsimp only [s]; push_cast; ring],
    show cCfHalf = N₀ / D₀ by
      dsimp only [cCfHalf, N₀, s₀]; rw [show 2 - (σ : ℂ) = ((2 - σ : ℝ) : ℂ) by push_cast; ring],
    div_lt_div_iff₀ hD₀_pos (sibuyaDenom_pos (by linarith) hα.2)]
  linarith only [hnum_pos]

/-- Concrete non-vacuity check: $C^{\mathrm{cf}}(1 / 4) < 1$. -/
theorem cCf_quarter_lt_one : cCf (1 / 4) < 1 := by
  have hzeta_le : (riemannZeta (5 / 4 : ℂ)).re ≤ 5 := by
    have hsum' : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(5 / 4 : ℝ)))
        (riemannZeta (5 / 4 : ℂ)).re := by
      simpa [show ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) by norm_num] using
        TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 5 / 4) (by norm_num)
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(5 / 4 : ℝ))) (Set.Ici ((1 : ℕ) : ℝ)) :=
      fun x hx y hy hxy ↦ by
        have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
        dsimp only; rw [Real.rpow_neg hx0.le, Real.rpow_neg (hx0.trans_le hxy).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (Real.rpow_le_rpow hx0.le hxy (by norm_num))
    have hint_le := hanti.tsum_comp_add_le_integral 1
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)) fun t ht ↦
        Real.rpow_nonneg (lt_of_lt_of_le (by norm_num) (Set.mem_Ioi.mp ht).le).le _
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at hint_le
    rw [← hsum'.tsum_eq, hsum'.summable.tsum_eq_zero_add]
    norm_num at hint_le ⊢; linarith only [hint_le]
  have hG_lt2 : Real.Gamma (1 / 2) / Real.Gamma (3 / 4) ^ 2 < 2 := by
    have hconv := Real.convexOn_Gamma.2 (by norm_num : (0 : ℝ) < 3 / 4)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num)
    rw [show (4 / 5 : ℝ) • (3 / 4 : ℝ) + (1 / 5 : ℝ) • (2 : ℝ) = 1 by norm_num, Real.Gamma_one,
      smul_eq_mul, smul_eq_mul, Real.Gamma_two] at hconv
    have hG34_sq : 1 ≤ Real.Gamma (3 / 4) ^ 2 := by nlinarith
    rw [Real.Gamma_one_half_eq]
    exact (div_le_self (Real.sqrt_nonneg _) hG34_sq).trans_lt
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num; exact Real.pi_lt_four))
  have hsb_lt : simpleBound (1 / 4) < 1 := by
    rw [simpleBound_def, show (1 + ((1 / 4 : ℝ) : ℂ)) = (5 / 4 : ℂ) by norm_num,
      show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
    nlinarith only [hzeta_le, hG_lt2,
      riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4),
      div_nonneg (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).le
        (sq_nonneg (Real.Gamma (3 / 4)))]
  exact (cCf_le_simpleBound (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1 / 2)).trans_lt hsb_lt

end Papers.arxiv_2610_11872
