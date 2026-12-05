module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.ContinuousDRP
public import Mathlib.Data.List.TFAE
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.TFAE

/-!
# Unit-Slope Rigidity and Continuous-Time Characterization of Poisson Resetting

This module formalizes unit-slope rigidity of general linear Laplace shifts (`Remark 5.6`),
continuous-time derivative reduction and single-point sufficiency, `k = 1` Möbius rigidity on
two-point mixtures, and the four-way equivalence characterizing Poisson resetting among
continuous-time age-based catastrophe mechanisms (`Theorem 5.7`) under standard Lean axioms
(`arXiv:2609.16566`, §5.4).

## Main declarations

* `Papers.arxiv_2609_16566.contSurvival_eq_exp_of_singlePointSufficiency`,
  `unit_slope_of_general_affineLaplace` — Remark 5.6.
* `Papers.arxiv_2609_16566.HasContDerivativeReduction`, `HasContSinglePointSufficiency` —
  conditions (c) and (d) of Theorem 5.7.
* `Papers.arxiv_2609_16566.contSurvival_eq_exp_of_first_moment_jet` — `k = 1` Möbius rigidity
  (`(c) ⇒ (a)`).
* `Papers.arxiv_2609_16566.contSurvival_eq_exp_iff_ae_const`,
  `contHazardMech_poisson_tfae`, `contHazardMech_ae_const_tfae` — Theorem 5.7.

## Source correspondence

* `arXiv:2609.16566`, §5.4 Remark 5.6, Theorem 5.7, Remark.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Unit-Slope Rigidity of Linear Laplace Shifts (§5.4, Remark 5.6) -/

private lemma measure_Iio_zero_of_measure_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

private lemma dirac_Iic_zero {x : ℝ} (hx : 0 < x) :
    (Measure.dirac x : Measure ℝ) (Iic 0) = 0 := by
  simp [not_le.mpr hx]

/-- **Remark 5.6, Part 1**: single-point sufficiency `p = f̂₀(b)` across
positive base laws forces exponential survival `S(x) = exp(-b x)` for all `x > 0` via Dirac test
laws `T₀ = δ_x`. -/
theorem contSurvival_eq_exp_of_singlePointSufficiency {h : ℝ → ℝ} {b : ℝ}
    (hsuff : ∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
      contGenSuccessProb h μ₀ = contLaplace μ₀ b) :
    ∀ x > 0, contSurvival h x = Real.exp (-b * x) := by
  intro x hx
  have h1 := hsuff (Measure.dirac x) inferInstance (dirac_Iic_zero hx)
  simpa only [contGenSuccessProb_dirac, contLaplace_dirac] using h1

private lemma exp_neg_dyadic_point {r : ℝ} (hr : 0 < r) (m : ℕ) :
    Real.exp (-r * ((m : ℝ) * Real.log 2 / r)) = (1 / 2 : ℝ) ^ m := by
  have hmul : -r * ((m : ℝ) * Real.log 2 / r) = (m : ℝ) * (-Real.log 2) := by field_simp [hr.ne']
  rw [hmul, Real.exp_nat_mul, Real.exp_neg, Real.exp_log zero_lt_two, one_div]

/-- **Remark 5.6, Part 2**: under exponential survival
`S(x) = exp(-r x)` (`r > 0`), any uniform affine Laplace representation on Dirac base laws `δ_x`
with general linear shift `σ(λ) = r + κ * λ` forces unit slope `κ = 1`. -/
theorem unit_slope_of_general_affineLaplace {h a₁ b₁ c₁ d₁ : ℝ → ℝ} {r κ : ℝ}
    (hr : 0 < r)
    (hS : ∀ x > 0, contSurvival h x = Real.exp (-r * x))
    (ha₁ : AnalyticAt ℝ a₁ 0) (hb₁ : AnalyticAt ℝ b₁ 0)
    (hc₁ : AnalyticAt ℝ c₁ 0) (hd₁ : AnalyticAt ℝ d₁ 0)
    (hrep : ∀ x > 0, c₁ 0 * contLaplace (Measure.dirac x) r + d₁ 0 ≠ 0 ∧
      ∃ δ > 0, ∀ lam ∈ Icc 0 δ,
        contLaplace (contGenCompletionLaw h (Measure.dirac x)) lam =
          affineRatio a₁ b₁ c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 lam) :
    κ = 1 := by
  have hS_eq : contSurvival h = contSurvival (poissonHazard r) := by
    ext y; rcases le_or_gt y 0 with hy | hy
    · rw [contSurvival_of_nonpos h hy, contSurvival_of_nonpos _ hy]
    · rw [hS y hy, contSurvival_poissonHazard hy.le]
  have hlaw_eq : ∀ x > 0, contGenCompletionLaw h (Measure.dirac x) =
      poissonCompletionLaw (Measure.dirac x) r := fun x hx ↦ by
    rw [contGenCompletionLaw_congr_contSurvival hS_eq,
      contGenCompletionLaw_poissonHazard (dirac_Iic_zero hx) hr]
  have hcd_dirac : ∀ (x : ℝ) (n : WithTop ℕ∞),
      ContDiffAt ℝ n (contLaplace (Measure.dirac x)) r := fun x n ↦ by
    have hfn : contLaplace (Measure.dirac x) = fun s : ℝ ↦ Real.exp (-s * x) :=
      funext fun s ↦ contLaplace_dirac x s
    rw [hfn]; exact (Real.contDiff_exp.comp (contDiff_id.neg.mul contDiff_const)).contDiffAt
  have hiter_eq : ∀ x > 0, ∀ k : ℕ,
      iteratedDeriv k (affineRatio a₁ b₁ c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0) 0 =
        iteratedDeriv k
          (affineRatio (fun lam ↦ lam + r) 0 (fun _ ↦ r) id
            (contLaplace (Measure.dirac x)) r 1 0) 0 := fun x hx k ↦ by
    obtain ⟨hden, δ, hδ, hlap⟩ := hrep x hx
    let _ := isProbabilityMeasure_poissonCompletionLaw (dirac_Iic_zero hx) hr
    have hR₁_cd : ContDiffAt ℝ (⊤ : ℕ∞)
        (affineRatio a₁ b₁ c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0) 0 :=
      contDiffAt_affineRatio ha₁.contDiffAt hb₁.contDiffAt hc₁.contDiffAt hd₁.contDiffAt
        (hcd_dirac x (⊤ : ℕ∞)) hden
    have hlap' : ∀ lam ∈ Icc 0 δ, contLaplace (poissonCompletionLaw (Measure.dirac x) r) lam =
        affineRatio a₁ b₁ c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 lam :=
      fun lam hlam ↦ hlaw_eq x hx ▸ hlap lam hlam
    have hm₁ := (moments_of_contLaplace_eq_Icc
      (measure_Iio_zero_of_measure_Iic_zero (poissonCompletionLaw_Iic_zero (dirac_Iic_zero hx) hr))
      hR₁_cd hδ hlap' k).2.2
    have hm₀ := (moments_of_contLaplace_eq_contDiffAt
      (measure_Iio_zero_of_measure_Iic_zero (poissonCompletionLaw_Iic_zero (dirac_Iic_zero hx) hr))
      (contDiffAt_poissonAffineRatio (dirac_Iic_zero hx) hr)
      (contLaplace_poissonCompletionLaw_eq_affineRatio (dirac_Iic_zero hx) hr).1 k).2.2
    exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)) (hm₁.symm.trans hm₀)
  obtain ⟨hb0, ha0⟩ := affineLaplace_coeff_match_at_zero (a := a₁) (b := b₁) (c := c₁) (d := d₁)
    (κ := κ) hr (fun x hx ↦ (hrep x hx).1)
    (fun x hx ↦ by
      have h0 := hiter_eq x hx 0
      simp only [iteratedDeriv_zero] at h0
      rw [h0]; refine affineRatio_eval_base (by ring) rfl ?_
      simp [hr.ne', (Real.exp_pos _).ne'])
  have hg_d1 : ∀ x : ℝ, iteratedDeriv 1 (contLaplace (Measure.dirac x)) r =
      -x * Real.exp (-r * x) := fun x ↦ by
    have hfn : contLaplace (Measure.dirac x) = fun s : ℝ ↦ Real.exp (-s * x) :=
      funext fun s ↦ contLaplace_dirac x s
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * x)) (-x * Real.exp (-r * x)) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s * x) (-1 * x) r :=
        (hasDerivAt_id r).neg.mul_const x
      simpa only [neg_one_mul, mul_comm (Real.exp _)] using hlin.exp
    rw [iteratedDeriv_one, hfn, hd.deriv]
  have hN_eq : ∀ x : ℝ, affineNum a₁ b₁ (contLaplace (Measure.dirac x)) r κ 0 =
      (a₁ * fun z ↦ contLaplace (Measure.dirac x) (r + κ * (z - 0))) + b₁ :=
    fun x ↦ funext fun z ↦ affineNum_apply _ _ _ _ _ _ z
  have hD_eq : ∀ x : ℝ, affineDen c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 =
      (c₁ * fun z ↦ contLaplace (Measure.dirac x) (r + κ * (z - 0))) + d₁ :=
    fun x ↦ funext fun z ↦ affineDen_apply _ _ _ _ _ _ z
  have hk1_poly : ∀ x > 0,
      let p := Real.exp (-r * x)
      (r * (iteratedDeriv 1 a₁ 0 - iteratedDeriv 1 c₁ 0) - c₁ 0) * p ^ 2 +
        (r * (iteratedDeriv 1 b₁ 0 - iteratedDeriv 1 d₁ 0) + c₁ 0 - d₁ 0) * p + d₁ 0 = 0 := by
    intro x hx; dsimp only
    set p := Real.exp (-r * x)
    have hp_pos : 0 < p := Real.exp_pos _
    have hden₁ : affineDen c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 0 ≠ 0 := by
      simpa only [affineDen_apply, sub_self, mul_zero, add_zero] using (hrep x hx).1
    have hden₀ : affineDen (fun _ ↦ r) id (contLaplace (Measure.dirac x)) r 1 0 0 ≠ 0 := by
      simp [hr.ne']
    have ha₀_cd : ContDiffAt ℝ (1 : ℕ) (fun lam : ℝ ↦ lam + r) 0 :=
      contDiffAt_id.add contDiffAt_const
    have hb₀_cd : ContDiffAt ℝ (1 : ℕ) (0 : ℝ → ℝ) 0 := contDiffAt_const
    have heq1 := hiter_eq x hx 1
    rw [iteratedDeriv_affineRatio_recursion le_rfl ha₁.contDiffAt hb₁.contDiffAt hc₁.contDiffAt
        hd₁.contDiffAt (hcd_dirac x (1 : ℕ)) ha0 hb0 hden₁,
      iteratedDeriv_affineRatio_recursion le_rfl ha₀_cd hb₀_cd
        contDiffAt_const contDiffAt_id (hcd_dirac x (1 : ℕ))
        (by ring) rfl hden₀] at heq1
    simp only [Nat.sub_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty,
      sub_zero] at heq1
    have hD₁_0 : affineDen c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 0 = c₁ 0 * p + d₁ 0 := by
      simp [p]
    have hD₀_0 : affineDen (fun _ ↦ r) id (contLaplace (Measure.dirac x)) r 1 0 0 = r * p := by
      simp [p]
    have hΔ₀ : affineDrpDelta (fun lam ↦ lam + r) 0 (fun _ ↦ r) id
        (contLaplace (Measure.dirac x)) r 1 0 1 = -(1 - p) := by
      rw [← contDrpDelta_eq_affineDrpDelta, contDrpDelta_one (dirac_Iic_zero hx) hr]
      simp [p, poissonSuccessProb_apply]
    have hΔ₁ : affineDrpDelta a₁ b₁ c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 1 =
        (iteratedDeriv 1 a₁ 0 - iteratedDeriv 1 c₁ 0) * p +
          (iteratedDeriv 1 b₁ 0 - iteratedDeriv 1 d₁ 0) := by
      have hsh : ContDiffAt ℝ (1 : ℕ)
          (fun lam ↦ contLaplace (Measure.dirac x) (r + κ * (lam - 0))) 0 := by
        have h0 : r + κ * ((0 : ℝ) - 0) = r := by ring
        have hd := hcd_dirac x (1 : ℕ); rw [← h0] at hd
        exact hd.comp 0 (contDiffAt_const.add
          (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)))
      have ha_mul : ContDiffAt ℝ (1 : ℕ)
          (a₁ * fun z ↦ contLaplace (Measure.dirac x) (r + κ * (z - 0))) 0 :=
        ha₁.contDiffAt.mul hsh
      have hc_mul : ContDiffAt ℝ (1 : ℕ)
          (c₁ * fun z ↦ contLaplace (Measure.dirac x) (r + κ * (z - 0))) 0 :=
        hc₁.contDiffAt.mul hsh
      rw [affineDrpDelta_apply, hN_eq x, hD_eq x,
        iteratedDeriv_add ha_mul hb₁.contDiffAt, iteratedDeriv_add hc_mul hd₁.contDiffAt,
        iteratedDeriv_mul ha₁.contDiffAt hsh, iteratedDeriv_mul hc₁.contDiffAt hsh]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
        iteratedDeriv_zero, iteratedDeriv_comp_affineLinearShift_self, pow_zero, pow_one, ha0]
      rw [contLaplace_dirac]; dsimp only [p]; ring
    rw [hD₁_0, hD₀_0, hΔ₁, hΔ₀] at heq1
    have hden₁' : c₁ 0 * p + d₁ 0 ≠ 0 := hD₁_0 ▸ hden₁
    have hden₀' : r * p ≠ 0 := mul_ne_zero hr.ne' hp_pos.ne'
    have hcross : r * p * ((iteratedDeriv 1 a₁ 0 - iteratedDeriv 1 c₁ 0) * p +
        (iteratedDeriv 1 b₁ 0 - iteratedDeriv 1 d₁ 0)) = -(1 - p) * (c₁ 0 * p + d₁ 0) := by
      field_simp [hden₁', hden₀'] at heq1; linarith
    linarith [show r * p * ((iteratedDeriv 1 a₁ 0 - iteratedDeriv 1 c₁ 0) * p +
          (iteratedDeriv 1 b₁ 0 - iteratedDeriv 1 d₁ 0)) + (1 - p) * (c₁ 0 * p + d₁ 0) =
        (r * (iteratedDeriv 1 a₁ 0 - iteratedDeriv 1 c₁ 0) - c₁ 0) * p ^ 2 +
          (r * (iteratedDeriv 1 b₁ 0 - iteratedDeriv 1 d₁ 0) + c₁ 0 - d₁ 0) * p + d₁ 0 by ring]
  let xPt : ℕ → ℝ := fun m ↦ (m : ℝ) * Real.log 2 / r
  have hxPt_pos : ∀ m ≥ 1, 0 < xPt m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    exact div_pos (mul_pos hm_pos (Real.log_pos one_lt_two)) hr
  have hq1 := hk1_poly (xPt 1) (hxPt_pos 1 le_rfl)
  have hq2 := hk1_poly (xPt 2) (hxPt_pos 2 (by omega))
  have hq3 := hk1_poly (xPt 3) (hxPt_pos 3 (by omega))
  simp only [xPt, exp_neg_dyadic_point hr] at hq1 hq2 hq3
  have hd0 : d₁ 0 = 0 := by linarith
  have hc0_ne : c₁ 0 ≠ 0 := by
    have hnd := (hrep (xPt 1) (hxPt_pos 1 le_rfl)).1
    rw [contLaplace_dirac, hd0, add_zero] at hnd
    exact left_ne_zero_of_mul hnd
  have hac1 : iteratedDeriv 1 a₁ 0 - iteratedDeriv 1 c₁ 0 = c₁ 0 / r := by
    have : r * (iteratedDeriv 1 a₁ 0 - iteratedDeriv 1 c₁ 0) - c₁ 0 = 0 := by linarith
    field_simp [hr.ne']; linarith
  let C₀ : ℝ := 2 * c₁ 0 - 2 * r * iteratedDeriv 1 d₁ 0
  let C₁ : ℝ := -2 * c₁ 0 - r ^ 2 * (iteratedDeriv 2 b₁ 0 - iteratedDeriv 2 d₁ 0) -
    2 * r * (iteratedDeriv 1 c₁ 0 - iteratedDeriv 1 d₁ 0)
  let C₂ : ℝ := -r ^ 2 * (iteratedDeriv 2 a₁ 0 - iteratedDeriv 2 c₁ 0) +
    2 * r * iteratedDeriv 1 c₁ 0
  have hk2_poly : ∀ x > 0,
      let p := Real.exp (-r * x)
      2 * c₁ 0 * (κ - 1) * (r * x) * p + C₀ + C₁ * p + C₂ * p ^ 2 = 0 := by
    intro x hx; dsimp only
    set p := Real.exp (-r * x)
    have hp_pos : 0 < p := Real.exp_pos _
    let _ := isProbabilityMeasure_poissonCompletionLaw (dirac_Iic_zero hx) hr
    have hden₁ : affineDen c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 0 ≠ 0 := by
      simpa only [affineDen_apply, sub_self, mul_zero, add_zero] using (hrep x hx).1
    have hden₀ : affineDen (fun _ ↦ r) id (contLaplace (Measure.dirac x)) r 1 0 0 ≠ 0 := by
      simp [hr.ne']
    have ha₀_cd2 : ContDiffAt ℝ (2 : ℕ) (fun lam : ℝ ↦ lam + r) 0 :=
      contDiffAt_id.add contDiffAt_const
    have hb₀_cd2 : ContDiffAt ℝ (2 : ℕ) (0 : ℝ → ℝ) 0 := contDiffAt_const
    have heq2 := hiter_eq x hx 2
    rw [iteratedDeriv_affineRatio_recursion (by omega) ha₁.contDiffAt hb₁.contDiffAt hc₁.contDiffAt
        hd₁.contDiffAt (hcd_dirac x (2 : ℕ)) ha0 hb0 hden₁,
      iteratedDeriv_affineRatio_recursion (by omega) ha₀_cd2 hb₀_cd2
        contDiffAt_const contDiffAt_id (hcd_dirac x (2 : ℕ))
        (by ring) rfl hden₀] at heq2
    simp only [show 2 - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_one_right, Nat.cast_ofNat] at heq2
    have hR₁_1 : iteratedDeriv 1
        (affineRatio a₁ b₁ c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0) 0 =
        -(1 - p) / (r * p) := by
      rw [hiter_eq x hx 1]
      have hm₀ := (moments_of_contLaplace_eq_contDiffAt
        (measure_Iio_zero_of_measure_Iic_zero
          (poissonCompletionLaw_Iic_zero (dirac_Iic_zero hx) hr))
        (contDiffAt_poissonAffineRatio (dirac_Iic_zero hx) hr)
        (contLaplace_poissonCompletionLaw_eq_affineRatio (dirac_Iic_zero hx) hr).1 1).2.2
      simp only [pow_one, neg_one_mul] at hm₀
      rw [integral_id_poissonCompletionLaw (dirac_Iic_zero hx) hr] at hm₀
      simp only [poissonSuccessProb_apply, contLaplace_dirac] at hm₀
      rw [neg_div]; dsimp only [p]; linarith
    have hR₀_1 : iteratedDeriv 1
        (affineRatio (fun lam ↦ lam + r) 0 (fun _ ↦ r) id
          (contLaplace (Measure.dirac x)) r 1 0) 0 = -(1 - p) / (r * p) :=
      (hiter_eq x hx 1).symm.trans hR₁_1
    have hD₁_1 : iteratedDeriv 1 (affineDen c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0) 0 =
        iteratedDeriv 1 c₁ 0 * p - c₁ 0 * κ * x * p + iteratedDeriv 1 d₁ 0 := by
      have hsh : ContDiffAt ℝ (1 : ℕ)
          (fun lam ↦ contLaplace (Measure.dirac x) (r + κ * (lam - 0))) 0 := by
        have h0 : r + κ * ((0 : ℝ) - 0) = r := by ring
        have hd := hcd_dirac x (1 : ℕ); rw [← h0] at hd
        exact hd.comp 0 (contDiffAt_const.add
          (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)))
      have hc_mul : ContDiffAt ℝ (1 : ℕ)
          (c₁ * fun z ↦ contLaplace (Measure.dirac x) (r + κ * (z - 0))) 0 :=
        hc₁.contDiffAt.mul hsh
      rw [hD_eq x, iteratedDeriv_add hc_mul hd₁.contDiffAt,
        iteratedDeriv_mul hc₁.contDiffAt hsh]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.sub_zero, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
        iteratedDeriv_zero, iteratedDeriv_comp_affineLinearShift_self, pow_zero, pow_one]
      rw [hg_d1, contLaplace_dirac]; dsimp only [p]; ring
    have hD₀_1 : iteratedDeriv 1
        (affineDen (fun _ ↦ r) id (contLaplace (Measure.dirac x)) r 1 0) 0 = 1 - r * x * p := by
      rw [← contLaplaceDen_eq_affineDen,
        iteratedDeriv_contLaplaceDen_zero_one (dirac_Iic_zero hx) hr, contJet_apply, hg_d1]
      ring
    have hΔ₀_2 : affineDrpDelta (fun lam ↦ lam + r) 0 (fun _ ↦ r) id
        (contLaplace (Measure.dirac x)) r 1 0 2 = -2 * x * p := by
      rw [← contDrpDelta_eq_affineDrpDelta,
        contDrpDelta_of_two_le (dirac_Iic_zero hx) hr le_rfl,
        show 2 - 1 = 1 from rfl, contJet_apply, hg_d1]
      ring
    have hΔ₁_2 : affineDrpDelta a₁ b₁ c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 2 =
        (iteratedDeriv 2 b₁ 0 - iteratedDeriv 2 d₁ 0) -
          2 * (c₁ 0 / r) * κ * x * p +
          (iteratedDeriv 2 a₁ 0 - iteratedDeriv 2 c₁ 0) * p := by
      have hsh : ContDiffAt ℝ (2 : ℕ)
          (fun lam ↦ contLaplace (Measure.dirac x) (r + κ * (lam - 0))) 0 := by
        have h0 : r + κ * ((0 : ℝ) - 0) = r := by ring
        have hd := hcd_dirac x (2 : ℕ); rw [← h0] at hd
        exact hd.comp 0 (contDiffAt_const.add
          (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)))
      have ha_mul : ContDiffAt ℝ (2 : ℕ)
          (a₁ * fun z ↦ contLaplace (Measure.dirac x) (r + κ * (z - 0))) 0 :=
        ha₁.contDiffAt.mul hsh
      have hc_mul : ContDiffAt ℝ (2 : ℕ)
          (c₁ * fun z ↦ contLaplace (Measure.dirac x) (r + κ * (z - 0))) 0 :=
        hc₁.contDiffAt.mul hsh
      rw [affineDrpDelta_apply, hN_eq x, hD_eq x,
        iteratedDeriv_add ha_mul hb₁.contDiffAt, iteratedDeriv_add hc_mul hd₁.contDiffAt,
        iteratedDeriv_mul ha₁.contDiffAt hsh, iteratedDeriv_mul hc₁.contDiffAt hsh]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.sub_zero, Nat.choose_one_right, Nat.choose_self, Nat.sub_self,
        show 2 - 1 = 1 from rfl, Nat.cast_one, Nat.cast_ofNat, one_mul, iteratedDeriv_zero,
        iteratedDeriv_comp_affineLinearShift_self, pow_zero, pow_one, ha0]
      have hlin_a : iteratedDeriv 1 a₁ 0 = iteratedDeriv 1 c₁ 0 + c₁ 0 / r := by linarith
      rw [hg_d1, contLaplace_dirac, hlin_a]; dsimp only [p]; ring
    have hD₁_0 : affineDen c₁ d₁ (contLaplace (Measure.dirac x)) r κ 0 0 = c₁ 0 * p := by
      simp [p, hd0]
    have hD₀_0 : affineDen (fun _ ↦ r) id (contLaplace (Measure.dirac x)) r 1 0 0 = r * p := by
      simp [p]
    rw [hD₁_0, hD₀_0, hR₁_1, hR₀_1, hD₁_1, hD₀_1, hΔ₁_2, hΔ₀_2] at heq2
    have hrp_ne : r * p ≠ 0 := mul_ne_zero hr.ne' hp_pos.ne'
    have hcp_ne : c₁ 0 * p ≠ 0 := mul_ne_zero hc0_ne hp_pos.ne'
    field_simp [hr.ne', hp_pos.ne', hc0_ne, hrp_ne, hcp_ne] at heq2
    have hident : 2 * c₁ 0 * (κ - 1) * (r * x) * p + C₀ + C₁ * p + C₂ * p ^ 2 =
        c₁ 0 * 2 * (-(p ^ 2 * r * x) - -((1 - p) * (1 - p * r * x))) -
          r * (p * ((iteratedDeriv 2 b₁ 0 - iteratedDeriv 2 d₁ 0) * r - c₁ 0 * p * 2 * κ * x +
            p * r * (iteratedDeriv 2 a₁ 0 - iteratedDeriv 2 c₁ 0)) -
            -(2 * (p * (iteratedDeriv 1 c₁ 0 - c₁ 0 * κ * x) + iteratedDeriv 1 d₁ 0) *
              (1 - p))) := by
      dsimp only [C₀, C₁, C₂]; ring
    linarith
  have hs1 := hk2_poly (xPt 1) (hxPt_pos 1 le_rfl)
  have hs2 := hk2_poly (xPt 2) (hxPt_pos 2 (by omega))
  have hs3 := hk2_poly (xPt 3) (hxPt_pos 3 (by omega))
  have hs4 := hk2_poly (xPt 4) (hxPt_pos 4 (by omega))
  have hr_mul : ∀ m : ℕ, r * xPt m = (m : ℝ) * Real.log 2 := fun m ↦ by
    dsimp [xPt]; field_simp [hr.ne']
  simp only [hr_mul] at hs1 hs2 hs3 hs4
  simp only [xPt, exp_neg_dyadic_point hr] at hs1 hs2 hs3 hs4
  have hzero_coeff : 2 * c₁ 0 * (κ - 1) * Real.log 2 = 0 := by linarith
  have hne_prod : 2 * c₁ 0 * Real.log 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hc0_ne) (Real.log_pos one_lt_two).ne'
  have hκ_sub : κ - 1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hne_prod
    linarith
  linarith

/-! ### 2. Continuous-Time Characterization of Poisson Resetting (§5.4, Theorem 5.7) -/

/-- Condition (c) of Theorem 5.7: continuous-time derivative reduction at
some rate `r₀ > 0`, asserting that for every positive base probability law `μ₀` and every `k ≥ 1`,
`t ^ k` is integrable under `contGenCompletionLaw h μ₀` and `E[T^k]` is determined by the
`(k - 1)`-jet `{f̂₀^{(j)}(r₀)}_{j = 0}^{k - 1}`. -/
def HasContDerivativeReduction (h : ℝ → ℝ) : Prop :=
  ∃ r₀ > 0, ∀ k ≥ 1,
    (∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
      Integrable (fun t ↦ t ^ k) (contGenCompletionLaw h μ₀)) ∧
    ∀ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      μ₁ (Iic 0) = 0 → μ₂ (Iic 0) = 0 →
      (∀ j < k, contJet μ₁ r₀ j = contJet μ₂ r₀ j) →
      ∫ t, t ^ k ∂(contGenCompletionLaw h μ₁) = ∫ t, t ^ k ∂(contGenCompletionLaw h μ₂)

/-- Unapplied defining equation for `HasContDerivativeReduction`. -/
theorem hasContDerivativeReduction_def :
    HasContDerivativeReduction = fun h : ℝ → ℝ ↦
      ∃ r₀ > 0, ∀ k ≥ 1,
        (∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
          Integrable (fun t ↦ t ^ k) (contGenCompletionLaw h μ₀)) ∧
        ∀ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
          μ₁ (Iic 0) = 0 → μ₂ (Iic 0) = 0 →
          (∀ j < k, contJet μ₁ r₀ j = contJet μ₂ r₀ j) →
          ∫ t, t ^ k ∂(contGenCompletionLaw h μ₁) =
            ∫ t, t ^ k ∂(contGenCompletionLaw h μ₂) := by rfl

/-- Characterization equivalence for `HasContDerivativeReduction`. -/
@[simp]
theorem hasContDerivativeReduction_iff (h : ℝ → ℝ) :
    HasContDerivativeReduction h ↔
      ∃ r₀ > 0, ∀ k ≥ 1,
        (∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
          Integrable (fun t ↦ t ^ k) (contGenCompletionLaw h μ₀)) ∧
        ∀ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
          μ₁ (Iic 0) = 0 → μ₂ (Iic 0) = 0 →
          (∀ j < k, contJet μ₁ r₀ j = contJet μ₂ r₀ j) →
          ∫ t, t ^ k ∂(contGenCompletionLaw h μ₁) =
            ∫ t, t ^ k ∂(contGenCompletionLaw h μ₂) := by rfl

/-- Condition (d) of Theorem 5.7: single-point sufficiency, asserting that
there exists `r₀ > 0` such that `p = f̂₀(r₀)` for every positive base probability law `μ₀`. -/
def HasContSinglePointSufficiency (h : ℝ → ℝ) : Prop :=
  ∃ r₀ > 0, ∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
    contGenSuccessProb h μ₀ = contLaplace μ₀ r₀

/-- Unapplied defining equation for `HasContSinglePointSufficiency`. -/
theorem hasContSinglePointSufficiency_def :
    HasContSinglePointSufficiency = fun h : ℝ → ℝ ↦
      ∃ r₀ > 0, ∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
        contGenSuccessProb h μ₀ = contLaplace μ₀ r₀ := by rfl

/-- Characterization equivalence for `HasContSinglePointSufficiency`. -/
@[simp]
theorem hasContSinglePointSufficiency_iff (h : ℝ → ℝ) :
    HasContSinglePointSufficiency h ↔
      ∃ r₀ > 0, ∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
        contGenSuccessProb h μ₀ = contLaplace μ₀ r₀ := by rfl

private def twoPointPosLaw (a b α : ℝ) : Measure ℝ :=
  ENNReal.ofReal α • Measure.dirac a + ENNReal.ofReal (1 - α) • Measure.dirac b

private lemma isProbabilityMeasure_twoPointPosLaw {a b α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointPosLaw a b α) := by
  refine ⟨?_⟩
  simp only [twoPointPosLaw, add_apply, smul_apply, Measure.dirac_apply' _
    MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2), add_sub_cancel, ENNReal.ofReal_one]

private lemma twoPointPosLaw_Iic_zero {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    twoPointPosLaw a b α (Iic 0) = 0 := by
  simp [twoPointPosLaw, not_le.mpr ha, not_le.mpr hb]

private lemma integrable_twoPointPosLaw {a b α : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (twoPointPosLaw a b α) := by
  have hda : Integrable g (Measure.dirac a) :=
    ⟨hg.aestronglyMeasurable, by simp [hasFiniteIntegral_def]⟩
  have hdb : Integrable g (Measure.dirac b) :=
    ⟨hg.aestronglyMeasurable, by simp [hasFiniteIntegral_def]⟩
  exact (hda.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hdb.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_twoPointPosLaw {a b α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂(twoPointPosLaw a b α) = α * g a + (1 - α) * g b := by
  have hda : Integrable g (Measure.dirac a) :=
    ⟨hg.aestronglyMeasurable, by simp [hasFiniteIntegral_def]⟩
  have hdb : Integrable g (Measure.dirac b) :=
    ⟨hg.aestronglyMeasurable, by simp [hasFiniteIntegral_def]⟩
  rw [twoPointPosLaw, integral_add_measure (hda.smul_measure ENNReal.ofReal_ne_top)
      (hdb.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2),
    smul_eq_mul, smul_eq_mul]

/-- **`k = 1` Möbius Rigidity (`(c) ⇒ (a)` of Theorem 5.7)**: if `E[T]`
depends on positive base probability laws `μ₀` solely through `f̂₀(r₀)` (`r₀ > 0`), then `h` has
exponential survival `S(x) = exp(-r x)` for some `r > 0` (without any integrability hypothesis on
unbounded base laws). -/
theorem contSurvival_eq_exp_of_first_moment_jet {h : ℝ → ℝ} (hh : IsContHazardMech h)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmean : ∀ μ₁ μ₂ : Measure ℝ, IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      μ₁ (Iic 0) = 0 → μ₂ (Iic 0) = 0 → contLaplace μ₁ r₀ = contLaplace μ₂ r₀ →
      ∫ t, t ∂(contGenCompletionLaw h μ₁) = ∫ t, t ∂(contGenCompletionLaw h μ₂)) :
    ∃ r > 0, ∀ x > 0, contSurvival h x = Real.exp (-r * x) := by
  let S := contSurvival h
  let F := contCumSurvival h
  have hS_meas : Measurable S := (continuous_contSurvival hh).measurable
  have hF_meas : Measurable F := (continuous_contCumSurvival hh).measurable
  let ψ : ℝ → ℝ := fun v ↦ F (-Real.log v / r₀) / S (-Real.log v / r₀)
  have hψ_dirac : ∀ v ∈ Ioo (0 : ℝ) 1,
      ∫ t, t ∂(contGenCompletionLaw h (Measure.dirac (-Real.log v / r₀))) = ψ v := fun v hv ↦ by
    have hx : 0 < -Real.log v / r₀ :=
      div_pos (neg_pos.mpr (Real.log_neg hv.1 hv.2)) hr₀
    have hF_int : Integrable F (Measure.dirac (-Real.log v / r₀)) :=
      ⟨hF_meas.aestronglyMeasurable, by simp [hasFiniteIntegral_def]⟩
    rw [integral_id_contGenCompletionLaw hh (dirac_Iic_zero hx) hF_int,
      contGenAttemptMean_dirac, contGenSuccessProb_dirac]
  have hmobius : ∀ {a b : ℝ}, 0 < a → a < b →
      ∀ v ∈ Icc (Real.exp (-r₀ * b)) (Real.exp (-r₀ * a)),
        ψ v * ((S a - S b) * v + (S b * Real.exp (-r₀ * a) - S a * Real.exp (-r₀ * b))) =
          (F a - F b) * v + (F b * Real.exp (-r₀ * a) - F a * Real.exp (-r₀ * b)) := by
    intro a b ha hab v hv
    set ua := Real.exp (-r₀ * a)
    set ub := Real.exp (-r₀ * b)
    have hb_pos : 0 < b := ha.trans hab
    have hub_pos : 0 < ub := Real.exp_pos _
    have hub_lt_ua : ub < ua := Real.exp_lt_exp.mpr (by nlinarith)
    have hua_lt_one : ua < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hub_pos.trans_le hv.1, hv.2.trans_lt hua_lt_one⟩
    let α : ℝ := (v - ub) / (ua - ub)
    have hα_mem : α ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hv.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hv.2])⟩
    let _ := isProbabilityMeasure_twoPointPosLaw (a := a) (b := b) hα_mem
    have hlap_dirac : contLaplace (Measure.dirac (-Real.log v / r₀)) r₀ = v := by
      rw [contLaplace_dirac, show -r₀ * (-Real.log v / r₀) = Real.log v by field_simp [hr₀.ne'],
        Real.exp_log hv_Ioo.1]
    have hlap_2pt : contLaplace (twoPointPosLaw a b α) r₀ = v := by
      rw [contLaplace_def, integral_twoPointPosLaw hα_mem (by fun_prop)]
      change α * ua + (1 - α) * ub = v
      dsimp only [α]; field_simp [(sub_pos.mpr hub_lt_ua).ne']; ring
    have hx_pos : 0 < -Real.log v / r₀ :=
      div_pos (neg_pos.mpr (Real.log_neg hv_Ioo.1 hv_Ioo.2)) hr₀
    have heq_ET := hmean (Measure.dirac (-Real.log v / r₀)) (twoPointPosLaw a b α)
      inferInstance inferInstance (dirac_Iic_zero hx_pos) (twoPointPosLaw_Iic_zero ha hb_pos)
      (hlap_dirac.trans hlap_2pt.symm)
    rw [hψ_dirac v hv_Ioo,
      integral_id_contGenCompletionLaw hh (twoPointPosLaw_Iic_zero ha hb_pos)
        (integrable_twoPointPosLaw hF_meas),
      contGenAttemptMean_def, integral_twoPointPosLaw hα_mem hF_meas,
      contGenSuccessProb_def, integral_twoPointPosLaw hα_mem hS_meas] at heq_ET
    have hS_mix_pos : 0 < α * S a + (1 - α) * S b := by
      rcases eq_or_lt_of_le hα_mem.1 with hα0 | hα_pos
      · rw [← hα0]; simpa using contSurvival_pos h b
      · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos (contSurvival_pos h a))
          (mul_nonneg (by linarith [hα_mem.2]) (contSurvival_pos h b).le)
    have hden_lin : (α * S a + (1 - α) * S b) * (ua - ub) =
        (S a - S b) * v + (S b * ua - S a * ub) := by
      dsimp only [α]; field_simp [(sub_pos.mpr hub_lt_ua).ne']; ring
    have hnum_lin : (α * F a + (1 - α) * F b) * (ua - ub) =
        (F a - F b) * v + (F b * ua - F a * ub) := by
      dsimp only [α]; field_simp [(sub_pos.mpr hub_lt_ua).ne']; ring
    rw [← hden_lin, ← hnum_lin, ← mul_assoc, heq_ET, div_mul_cancel₀ _ hS_mix_pos.ne']
  have hslope_sub : ∀ {a b A B : ℝ}, 0 < A → A ≤ a → a < b → b ≤ B →
      (F a - F b) / (S a - S b) = (F A - F B) / (S A - S B) := by
    intro a b A B hA hAa hab hbB
    have ha : 0 < a := hA.trans_le hAa
    have hAB : A < B := hAa.trans_lt (hab.trans_le hbB)
    set v₁ := Real.exp (-r₀ * b)
    set v₂ := Real.exp (-r₀ * a)
    have hv₁₂ : v₁ < v₂ := Real.exp_lt_exp.mpr (by nlinarith)
    have hsub : Icc v₁ v₂ ⊆ Icc (Real.exp (-r₀ * B)) (Real.exp (-r₀ * A)) :=
      Icc_subset_Icc (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_le_exp.mpr (by nlinarith))
    let p₁ := F a - F b
    let q₁ := F b * v₂ - F a * v₁
    let r₁ := S a - S b
    let s₁ := S b * v₂ - S a * v₁
    let p₂ := F A - F B
    let q₂ := F B * Real.exp (-r₀ * A) - F A * Real.exp (-r₀ * B)
    let r₂ := S A - S B
    let s₂ := S B * Real.exp (-r₀ * A) - S A * Real.exp (-r₀ * B)
    have hcross : ∀ v ∈ Icc v₁ v₂,
        (p₁ * v + q₁) * (r₂ * v + s₂) - (p₂ * v + q₂) * (r₁ * v + s₁) = 0 := fun v hv ↦ by
      have hm₁ : ψ v * (r₁ * v + s₁) = p₁ * v + q₁ := hmobius ha hab v hv
      have hm₂ : ψ v * (r₂ * v + s₂) = p₂ * v + q₂ := hmobius hA hAB v (hsub hv)
      calc (p₁ * v + q₁) * (r₂ * v + s₂) - (p₂ * v + q₂) * (r₁ * v + s₁)
        _ = (ψ v * (r₁ * v + s₁)) * (r₂ * v + s₂) - (ψ v * (r₂ * v + s₂)) * (r₁ * v + s₁) := by
            rw [hm₁, hm₂]
        _ = 0 := by ring
    have hc1 := hcross v₁ ⟨le_rfl, hv₁₂.le⟩
    have hc2 := hcross v₂ ⟨hv₁₂.le, le_rfl⟩
    have hcm := hcross ((v₁ + v₂) / 2) ⟨by linarith, by linarith⟩
    have hquad : (p₁ * r₂ - p₂ * r₁) * (v₂ - v₁) ^ 2 / 2 =
        ((p₁ * v₁ + q₁) * (r₂ * v₁ + s₂) - (p₂ * v₁ + q₂) * (r₁ * v₁ + s₁)) +
        ((p₁ * v₂ + q₁) * (r₂ * v₂ + s₂) - (p₂ * v₂ + q₂) * (r₁ * v₂ + s₁)) -
        2 * ((p₁ * ((v₁ + v₂) / 2) + q₁) * (r₂ * ((v₁ + v₂) / 2) + s₂) -
          (p₂ * ((v₁ + v₂) / 2) + q₂) * (r₁ * ((v₁ + v₂) / 2) + s₁)) := by ring
    rw [hc1, hc2, hcm] at hquad
    have hpr : p₁ * r₂ - p₂ * r₁ = 0 := by
      have hmul0 : (p₁ * r₂ - p₂ * r₁) * (v₂ - v₁) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hv₁₂.ne'))
    have hr₁_pos : 0 < r₁ := sub_pos.mpr (strictAntiOn_contSurvival hh ha.le (ha.trans hab).le hab)
    have hr₂_pos : 0 < r₂ :=
      sub_pos.mpr (strictAntiOn_contSurvival hh hA.le (hA.trans hAB).le hAB)
    rw [div_eq_div_iff hr₁_pos.ne' hr₂_pos.ne']
    linarith
  let ρ : ℝ := (F 1 - F 2) / (S 1 - S 2)
  have hslope_const : ∀ {a b : ℝ}, 0 < a → a < b → (F a - F b) / (S a - S b) = ρ := by
    intro a b ha hab
    let A := min a 1
    let B := max b 2
    have hA : 0 < A := lt_min ha zero_lt_one
    exact (hslope_sub hA (min_le_left a 1) hab (le_max_left b 2)).trans
      (hslope_sub hA (min_le_right a 1) one_lt_two (le_max_right b 2)).symm
  have hρ_neg : ρ < 0 := by
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope F S one_lt_two
      (continuous_contCumSurvival hh).continuousOn
      fun x hx ↦ hasDerivAt_contCumSurvival hh (by linarith [hx.1])
    have hF12 : F 1 - F 2 < 0 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hc_slope
      linarith [contSurvival_pos h c]
    have hS12 : 0 < S 1 - S 2 :=
      sub_pos.mpr (strictAntiOn_contSurvival hh zero_le_one (by norm_num) one_lt_two)
    exact div_neg_of_neg_of_pos hF12 hS12
  have hlin_FS : ∀ x > 0, S x = (F x - F 1) / ρ + S 1 := fun x hx ↦ by
    have hrel : F x - F 1 = ρ * (S x - S 1) := by
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · have hs := hslope_const hx hlt
        have hne : S x - S 1 ≠ 0 :=
          (sub_pos.mpr (strictAntiOn_contSurvival hh hx.le zero_le_one hlt)).ne'
        exact (div_eq_iff hne).mp hs
      · ring
      · have hs := hslope_const zero_lt_one hgt
        have hne : S 1 - S x ≠ 0 :=
          (sub_pos.mpr (strictAntiOn_contSurvival hh zero_le_one hx.le hgt)).ne'
        have h1x := (div_eq_iff hne).mp hs
        linarith
    rw [hrel, mul_div_cancel_left₀ _ hρ_neg.ne, sub_add_cancel]
  let r : ℝ := -1 / ρ
  have hr_pos : 0 < r := div_pos_of_neg_of_neg (by norm_num) hρ_neg
  have hderiv_S : ∀ y > 0, HasDerivAt S (-r * S y) y := fun y hy ↦ by
    have heq_nhd : S =ᶠ[𝓝 y] fun z ↦ (F z - F 1) / ρ + S 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz using hlin_FS z hz
    have hdF : HasDerivAt (fun z ↦ (F z - F 1) / ρ + S 1) (S y / ρ) y := by
      simpa using (((hasDerivAt_contCumSurvival hh hy).sub_const (F 1)).div_const ρ).add_const (S 1)
    have hrate : S y / ρ = -r * S y := by dsimp [r]; field_simp [hρ_neg.ne]
    exact (hrate ▸ hdF).congr_of_eventuallyEq heq_nhd
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  let g : ℝ → ℝ := fun y ↦ S y * Real.exp (r * y)
  have hg_cont : ContinuousOn g (Icc 0 x) :=
    ((continuous_contSurvival hh).mul (by fun_prop)).continuousOn
  have hg_deriv : ∀ y ∈ Ioo 0 x, HasDerivAt g 0 y := fun y hy ↦ by
    have hd_exp : HasDerivAt (fun z ↦ Real.exp (r * z)) (r * Real.exp (r * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul r).exp
    convert (hderiv_S y hy.1).mul hd_exp using 1; ring
  obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hx hg_cont hg_deriv
  have hg_eq : g x = g 0 := by
    have h0 : (g x - g 0) / x = 0 := by simpa using hc_eq.symm
    have hsub0 : g x - g 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right hx.ne'
    linarith
  have hg0 : g 0 = 1 := by simp [g, S]
  rw [hg0] at hg_eq
  calc S x = g x * Real.exp (-r * x) := by
        dsimp [g]; rw [mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-r * x) := by rw [hg_eq, one_mul]

/-- Equivalence between exponential survival `S(x) = exp(-r x)` (`x > 0`) and constant hazard
`h(t) = r` for a.e. `t > 0`. -/
theorem contSurvival_eq_exp_iff_ae_const {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    (∃ r > 0, ∀ x > 0, contSurvival h x = Real.exp (-r * x)) ↔
      ∃ r > 0, h =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ r :=
  ⟨fun ⟨r, hr, hS⟩ ↦ ⟨r, hr, (contSurvival_eq_exp_iff_ae_eq hh hr).mp hS⟩,
    fun ⟨r, hr, hae⟩ ↦ ⟨r, hr, (contSurvival_eq_exp_iff_ae_eq hh hr).mpr hae⟩⟩

/-- **Theorem 5.7**: among continuous-time age-based catastrophe mechanisms
`IsContHazardMech h`, Poisson resetting (`S(x) = exp(-r x)` for all `x > 0`), uniform affine Laplace
structure, continuous-time derivative reduction, and single-point sufficiency are mutually
equivalent. -/
theorem contHazardMech_poisson_tfae {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    List.TFAE
      [∃ r > 0, ∀ x > 0, contSurvival h x = Real.exp (-r * x),
       HasUniformAffineLaplace (contGenCompletionLaw h),
       HasContDerivativeReduction h,
       HasContSinglePointSufficiency h] := by
  tfae_have 1 → 2
  | ⟨r, hr, hS⟩ => by
    have hS_eq : contSurvival h = contSurvival (poissonHazard r) := by
      ext y; rcases le_or_gt y 0 with hy | hy
      · rw [contSurvival_of_nonpos h hy, contSurvival_of_nonpos _ hy]
      · rw [hS y hy, contSurvival_poissonHazard hy.le]
    obtain ⟨a, b, c, d, r₀, hr₀, ha, hb, hc, hd, ha0, hc0, hrep⟩ :=
      (hasUniformAffineLaplace_iff _).mp (hasUniformAffineLaplace_poissonCompletionLaw hr)
    rw [hasUniformAffineLaplace_iff]
    refine ⟨a, b, c, d, r₀, hr₀, ha, hb, hc, hd, ha0, hc0, fun μ₀ hμ₀_prob hμ₀ ↦ ?_⟩
    have hlaw : contGenCompletionLaw h μ₀ = poissonCompletionLaw μ₀ r := by
      rw [contGenCompletionLaw_congr_contSurvival hS_eq, contGenCompletionLaw_poissonHazard hμ₀ hr]
    simpa only [hlaw] using hrep μ₀ hμ₀_prob hμ₀
  tfae_have 2 → 3
  | h2 => by
    obtain ⟨a, b, c, d, r₀, hr₀, ha, hb, hc, hd, _, _, hrep⟩ :=
      (hasUniformAffineLaplace_iff _).mp h2
    have hmatch := affineLaplace_coeff_match_at_zero (a := a) (b := b) (c := c) (d := d) (κ := 1)
      hr₀ (fun x hx ↦ (hrep (Measure.dirac x) inferInstance (dirac_Iic_zero hx)).1)
      (fun x hx ↦ by
        let _ := isProbabilityMeasure_contGenCompletionLaw hh (dirac_Iic_zero hx)
        obtain ⟨_, δ, hδ, hlap⟩ := hrep (Measure.dirac x) inferInstance (dirac_Iic_zero hx)
        have h0 := hlap 0 ⟨le_rfl, hδ.le⟩
        rw [contLaplace_zero] at h0; exact h0.symm)
    refine ⟨r₀, hr₀, fun k hk ↦ ⟨fun μ₀ hμ₀_prob hμ₀ ↦ ?_,
      fun μ₁ μ₂ hμ₁_prob hμ₂_prob hμ₁ hμ₂ hjet ↦ ?_⟩⟩
    · let _ := isProbabilityMeasure_contGenCompletionLaw hh hμ₀
      obtain ⟨hden, δ, hδ, hlap⟩ := hrep μ₀ hμ₀_prob hμ₀
      have hR_cd := contDiffAt_affineRatio (κ := 1) (n := (⊤ : ℕ∞)) ha.contDiffAt hb.contDiffAt
        hc.contDiffAt hd.contDiffAt
        (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr₀).contDiffAt hden
      exact (moments_of_contLaplace_eq_Icc
        (measure_Iio_zero_of_measure_Iic_zero (contGenCompletionLaw_Iic_zero hh hμ₀))
        hR_cd hδ hlap k).2.1
    · let _ := isProbabilityMeasure_contGenCompletionLaw hh hμ₁
      let _ := isProbabilityMeasure_contGenCompletionLaw hh hμ₂
      obtain ⟨hden₁, δ₁, hδ₁, hlap₁⟩ := hrep μ₁ hμ₁_prob hμ₁
      obtain ⟨hden₂, δ₂, hδ₂, hlap₂⟩ := hrep μ₂ hμ₂_prob hμ₂
      have hR₁_cd := contDiffAt_affineRatio (κ := 1) (n := (⊤ : ℕ∞)) ha.contDiffAt hb.contDiffAt
        hc.contDiffAt hd.contDiffAt
        (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₁) hr₀).contDiffAt hden₁
      have hR₂_cd := contDiffAt_affineRatio (κ := 1) (n := (⊤ : ℕ∞)) ha.contDiffAt hb.contDiffAt
        hc.contDiffAt hd.contDiffAt
        (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₂) hr₀).contDiffAt hden₂
      have hm₁ := (moments_of_contLaplace_eq_Icc
        (measure_Iio_zero_of_measure_Iic_zero (contGenCompletionLaw_Iic_zero hh hμ₁))
        hR₁_cd hδ₁ hlap₁ k).2.2
      have hm₂ := (moments_of_contLaplace_eq_Icc
        (measure_Iio_zero_of_measure_Iic_zero (contGenCompletionLaw_Iic_zero hh hμ₂))
        hR₂_cd hδ₂ hlap₂ k).2.2
      rw [hm₁, hm₂]
      congr 1
      exact iteratedDeriv_affineRatio_eq_of_jet_eq hk
        ha.contDiffAt hb.contDiffAt hc.contDiffAt hd.contDiffAt
        (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₁) hr₀).contDiffAt
        (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₂) hr₀).contDiffAt
        hmatch.2 hmatch.1
        (by simpa only [affineDen_apply, sub_self, mul_zero, add_zero] using hden₁)
        (fun j hj ↦ by simpa only [contJet_apply] using hjet j hj)
  tfae_have 3 → 1
  | ⟨r₀, hr₀, hdrp⟩ => by
    refine contSurvival_eq_exp_of_first_moment_jet hh hr₀
      fun μ₁ μ₂ hμ₁_p hμ₂_p hμ₁ hμ₂ hlap_eq ↦ ?_
    simpa only [pow_one] using (hdrp 1 le_rfl).2 μ₁ μ₂ hμ₁_p hμ₂_p hμ₁ hμ₂ fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa only [contJet_apply, iteratedDeriv_zero] using hlap_eq
  tfae_have 1 → 4
  | ⟨r, hr, hS⟩ => by
    have hS_eq : contSurvival h = contSurvival (poissonHazard r) := by
      ext y; rcases le_or_gt y 0 with hy | hy
      · rw [contSurvival_of_nonpos h hy, contSurvival_of_nonpos _ hy]
      · rw [hS y hy, contSurvival_poissonHazard hy.le]
    refine ⟨r, hr, fun μ₀ _ hμ₀ ↦ ?_⟩
    rw [contGenSuccessProb_congr_contSurvival hS_eq, contGenSuccessProb_poissonHazard hμ₀,
      poissonSuccessProb_apply]
  tfae_have 4 → 1
  | ⟨r₀, hr₀, hsuff⟩ => ⟨r₀, hr₀, contSurvival_eq_exp_of_singlePointSufficiency hsuff⟩
  tfae_finish

/-- Five-way equivalence form of **Theorem 5.7** explicitly including
almost-everywhere constant hazard `h =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ r`. -/
theorem contHazardMech_ae_const_tfae {h : ℝ → ℝ} (hh : IsContHazardMech h) :
    List.TFAE
      [∃ r > 0, h =ᵐ[volume.restrict (Ioi 0)] fun _ ↦ r,
       ∃ r > 0, ∀ x > 0, contSurvival h x = Real.exp (-r * x),
       HasUniformAffineLaplace (contGenCompletionLaw h),
       HasContDerivativeReduction h,
       HasContSinglePointSufficiency h] := by
  have ht := contHazardMech_poisson_tfae hh
  have hae := (contSurvival_eq_exp_iff_ae_const hh).symm
  tfae_have 1 ↔ 2 := hae
  tfae_have 2 ↔ 3 := ht.out 1 2
  tfae_have 2 ↔ 4 := ht.out 1 3
  tfae_have 2 ↔ 5 := ht.out 1 4
  tfae_finish

end Papers.arxiv_2609_16566
