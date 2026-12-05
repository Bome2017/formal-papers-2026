module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, David Šiška, Lukasz Szpruch,
   "Mirror descent actor-critic methods for entropy regularised MDPs in general spaces:
   stability and convergence", arXiv:2602.10838, https://arxiv.org/abs/2602.10838. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10838.SingleLoop

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Counterexamples to Unamended `thm:single_loop_conv` (`arXiv:2602.10838`)

Constructs two concrete `S = Unit`, `A = Bool` MDPs demonstrating that when the convergence
constant `C` of Theorem `thm:single_loop_conv` (`L370-380`, `L998-1102`) is quantified
uniformly over the step sizes `(h, λ)` (matching the paper's timescale-separation discussion at
`L370` and proof at `L1094-1099`):

1. `exists_not_thm_single_loop_conv_without_lam_n`: even under all standing assumptions,
   `IsQRealizable` (`as:linearmdp`), `32 γ^2 / Γ^2 < 1`, finite action space with positive
   reference weights, and `0 < τ * lam < 1`, the literal rate `C₁ / √(n h) + C₂ (λ / h)`
   without the `C₀ / (λ n)` initial-KL term fails uniformly in `(h, λ)`.
2. `exists_not_thm_single_loop_conv_without_realizable`: without `IsQRealizable` (`as:linearmdp`),
   even with the `C₀ / (λ n)` term restored and all hypotheses of both `thm:KL_BDD_small_gamma`
   and `cor:finite_action_space` satisfied, no uniform-in-`(h, λ)` convergence rate
   `C₀ / (λ n) + C₁ / √(n h) + C₂ (λ / h)` holds.

## Main declarations

* `Papers.arxiv_2602_10838.exists_not_thm_single_loop_conv_without_lam_n`
* `Papers.arxiv_2602_10838.exists_not_thm_single_loop_conv_without_realizable`

## Source correspondence

* `arxiv_11_02-3.tex`: Section 3 (`thm:single_loop_conv` at
  `L370-380`) and Appendix C (`L998-1102`).

## Formalization Notes

See `README.md#formalization-notes` item 8.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_10838

section SingleLoopConvCounterexamples

private noncomputable def unifBoolSLC : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true

private local instance instIsProbabilityMeasureUnifBoolSLC :
    IsProbabilityMeasure unifBoolSLC :=
  ⟨by
    rw [unifBoolSLC, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
      ← one_div]
    exact ENNReal.add_halves 1⟩

private noncomputable def unifUnitBoolSLC : Measure (Unit × Bool) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac ((), false) + (2⁻¹ : ℝ≥0) • Measure.dirac ((), true)

private local instance instIsProbabilityMeasureUnifUnitBoolSLC :
    IsProbabilityMeasure unifUnitBoolSLC :=
  ⟨by
    rw [unifUnitBoolSLC, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
      ← one_div]
    exact ENNReal.add_halves 1⟩

private noncomputable def unitConstKernelBool : Kernel (Unit × Bool) Unit :=
  Kernel.const (Unit × Bool) (Measure.dirac ())

private local instance instIsMarkovKernelUnitConstKernelBool :
    IsMarkovKernel unitConstKernelBool := by
  rw [unitConstKernelBool]; infer_instance

private theorem unifBoolSLC_real_singleton (b : Bool) : unifBoolSLC.real {b} = (2 : ℝ)⁻¹ := by
  cases b <;> simp [unifBoolSLC, Measure.real, ENNReal.smul_def]

private theorem integral_unifBoolSLC (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂unifBoolSLC = (g false + g true) / 2 := by
  rw [integral_fintype (Integrable.of_finite (μ := unifBoolSLC)), Fintype.sum_bool]
  simp [unifBoolSLC_real_singleton, smul_eq_mul]; ring

private theorem integral_bool_tilted_slc {S : Type*} [MeasurableSpace S]
    (pi : AdmissiblePolicy S Bool unifBoolSLC) (s : S) (g : Bool → ℝ) :
    ∫ a : Bool, g a ∂(pi.toKernel s) =
      (Real.exp (pi.potential (s, false)) /
          (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) * g false +
        (1 - Real.exp (pi.potential (s, false)) /
            (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) *
          g true := by
  rw [AdmissiblePolicy.toKernel_apply, integral_tilted, integral_unifBoolSLC,
    integral_unifBoolSLC]
  simp only [smul_eq_mul]
  have hpos : 0 < Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)) := by
    positivity
  field_simp [hpos.ne']; ring

private theorem exp_div_add_le_inv_two_pow_slc {a b : ℝ} {n : ℕ} (h : (n : ℝ) ≤ b - a) :
    Real.exp a / (Real.exp a + Real.exp b) ≤ (2⁻¹ : ℝ) ^ n := by
  have h1 := div_le_div_of_nonneg_left (Real.exp_pos a).le (Real.exp_pos b)
    (le_add_of_nonneg_left (Real.exp_pos a).le)
  have h2 : Real.exp a / Real.exp b = (Real.exp (b - a))⁻¹ := by
    rw [← Real.exp_sub, ← Real.exp_neg, neg_sub]
  have h3 : (2 : ℝ) ^ n ≤ Real.exp (b - a) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n :
        (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n).trans
      (by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr h)
  exact h1.trans (h2 ▸ inv_pow (2 : ℝ) n ▸ inv_anti₀ (by positivity) h3)

private theorem tilted_add_const_self_slc {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (V : α → ℝ) (c : ℝ) : ν.tilted (fun x ↦ V x + c) = ν.tilted V := by
  simp only [Measure.tilted, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos c).ne']

private noncomputable def unitBoolPotSLC (t : ℝ) : BoundedBorelMap (Unit × Bool) ℝ :=
  BoundedBorelMap.ofFunction (fun p : Unit × Bool ↦ if p.2 then t else -t) .of_discrete
    ⟨|t|, abs_nonneg t, fun p ↦ by cases p.2 <;> simp⟩

private noncomputable def unitBoolPolicySLC (t : ℝ) : AdmissiblePolicy Unit Bool unifBoolSLC :=
  ⟨unitBoolPotSLC t⟩

private theorem unitBoolPolicySLC_normalizedLogDensity (t : ℝ) (b : Bool) :
    (unitBoolPolicySLC t).normalizedLogDensity () b = if b then t else -t := by
  rw [(unitBoolPolicySLC t).normalizedLogDensity_eq_potential_sub_mean () b]
  have hmean : ∫ a' : Bool, (unitBoolPolicySLC t).potential ((), a') ∂unifBoolSLC = 0 := by
    rw [integral_unifBoolSLC]; simp [unitBoolPolicySLC, unitBoolPotSLC]
  rw [hmean, sub_zero]; simp [unitBoolPolicySLC, unitBoolPotSLC]

private theorem integral_sign_of_normalizedLogDensity_bool_slc
    (pi : AdmissiblePolicy Unit Bool unifBoolSLC) {t : ℝ}
    (hnorm : ∀ b : Bool, pi.normalizedLogDensity () b = if b then t else -t) :
    ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂(pi.toKernel ()) =
      (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) := by
  have htilted :
      pi.toKernel () = unifBoolSLC.tilted (fun b : Bool ↦ if b then t else -t) := by
    let C : ℝ := ∫ a' : Bool, pi.potential ((), a') ∂unifBoolSLC
    have hpot : (fun b : Bool ↦ pi.potential ((), b)) =
        fun b : Bool ↦ (if b then t else -t) + C := by
      ext b; have h1 := pi.normalizedLogDensity_eq_potential_sub_mean () b
      rw [hnorm b] at h1; dsimp [C]; linarith
    rw [AdmissiblePolicy.toKernel_apply, hpot, tilted_add_const_self_slc]
  rw [htilted, integral_tilted, integral_unifBoolSLC, integral_unifBoolSLC]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  have hpos1 : 0 < Real.exp (-t) + Real.exp t := by positivity
  have hpos2 : 0 < Real.exp t + Real.exp (-t) := by positivity
  field_simp [hpos1.ne', hpos2.ne']; ring

private theorem klDiv_tilted_unifBoolSLC_ge_of_abs {t : ℝ} (ht : |t| ≤ 1)
    (pi : AdmissiblePolicy Unit Bool unifBoolSLC)
    (hnorm : ∀ b : Bool, pi.normalizedLogDensity () b = if b then t else -t) :
    (2 / 289 : ℝ) * t ^ 2 ≤ (klDiv (pi.toKernel ()) unifBoolSLC).toReal := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hf_unif : ∫ b : Bool, f b ∂unifBoolSLC = 0 := by
    rw [integral_unifBoolSLC]; norm_num [f]
  let u : ℝ := |t|
  have hu₀ : 0 ≤ u := abs_nonneg t
  have hrat (v : ℝ) (hv : 0 ≤ v) :
      |(Real.exp v - Real.exp (-v)) / (Real.exp v + Real.exp (-v))| =
        (Real.exp (2 * v) - 1) / (Real.exp (2 * v) + 1) := by
    have heq : (Real.exp v - Real.exp (-v)) / (Real.exp v + Real.exp (-v)) =
        (Real.exp (2 * v) - 1) / (Real.exp (2 * v) + 1) := by
      rw [Real.exp_neg, show (2 : ℝ) * v = v + v by ring, Real.exp_add]
      have hd1 : Real.exp v + (Real.exp v)⁻¹ ≠ 0 := by positivity
      have hd2 : Real.exp v * Real.exp v + 1 ≠ 0 := by positivity
      field_simp [(Real.exp_pos v).ne', hd1, hd2]
    rw [heq]
    exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
      (by positivity))
  have habs_pi : |∫ b : Bool, f b ∂(pi.toKernel ())| =
      (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    rw [integral_sign_of_normalizedLogDensity_bool_slc pi hnorm]
    rcases le_total 0 t with ht_nn | ht_np
    · rw [show u = t from abs_of_nonneg ht_nn]; exact hrat t ht_nn
    · rw [show u = -t from abs_of_nonpos ht_np, ← abs_neg,
        show -((Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t))) =
          (Real.exp (-t) - Real.exp (-(-t))) / (Real.exp (-t) + Real.exp (-(-t))) by
          rw [neg_neg]; ring]
      exact hrat (-t) (neg_nonneg.mpr ht_np)
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h2 : Real.exp 1 ≤ Real.exp (2 * Real.log 2) := Real.exp_le_exp.mpr
      (by linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two])
    rw [two_mul, Real.exp_add, Real.exp_log zero_lt_two] at h2; linarith
  have hexp2u_le : Real.exp (2 * u) ≤ 16 := by
    have h1 : Real.exp (2 * u) ≤ Real.exp (1 + 1) := Real.exp_le_exp.mpr (by linarith [ht])
    rw [Real.exp_add] at h1; nlinarith [Real.exp_pos (1 : ℝ)]
  have hratio_ge : (2 * u / 17 : ℝ) ≤ (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.add_one_le_exp (2 * u)]
  have hpinsker := abs_integral_sub_integral_le_sqrt_two_mul_klDiv (f := f) .of_discrete
    (M := 1) (fun b ↦ by cases b <;> norm_num [f]) (pi.klDiv_toKernel_ne_top ())
  rw [hf_unif, sub_zero, one_mul, habs_pi] at hpinsker
  have hsq := pow_le_pow_left₀ (by positivity) (hratio_ge.trans hpinsker) 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hsq_u : (2 / 289 : ℝ) * u ^ 2 ≤ (klDiv (pi.toKernel ()) unifBoolSLC).toReal := by linarith
  simpa [u, sq_abs] using hsq_u

private noncomputable def unitE0SLC : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1

private theorem unitE0SLC_norm_sq : ‖unitE0SLC‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [unitE0SLC]

private noncomputable def constFeatureMapSLC : Unit × Bool → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ unitE0SLC

private theorem hasBoundedFeatures_constFeatureMapSLC :
    HasBoundedFeatures constFeatureMapSLC :=
  hasBoundedFeatures_iff.mpr ⟨fun _ ↦ measurable_const, fun sa ↦ by
    have hsq : ‖constFeatureMapSLC sa‖ ^ 2 = 1 := unitE0SLC_norm_sq
    nlinarith [norm_nonneg (constFeatureMapSLC sa)]⟩

private theorem lambdaBeta_constFeatureMapSLC :
    lambdaBeta constFeatureMapSLC unifUnitBoolSLC = 1 := by
  rw [lambdaBeta_def]
  have heig : ∀ i : Fin 1,
      (isHermitian_featureCovMatrix constFeatureMapSLC unifUnitBoolSLC).eigenvalues i = 1 := by
    intro i
    let hB := isHermitian_featureCovMatrix constFeatureMapSLC unifUnitBoolSLC
    let w := hB.eigenvectorBasis i
    have hinn : inner ℝ w ((featureCovMatrix constFeatureMapSLC unifUnitBoolSLC).toEuclideanLin w) =
        hB.eigenvalues i := by
      rw [hB.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
        hB.eigenvectorBasis.inner_eq_one i, mul_one]; simp
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      simpa only [real_inner_self_eq_norm_sq] using hB.eigenvectorBasis.inner_eq_one i
    have hw0 : (w 0) ^ 2 = 1 := by simpa [PiLp.norm_sq_eq_of_L2] using hw_sq
    rw [← hinn, inner_toEuclideanLin_featureCovMatrix hasBoundedFeatures_constFeatureMapSLC
        unifUnitBoolSLC w]
    have hpt : ∀ sa : Unit × Bool, (linearQApprox constFeatureMapSLC w sa) ^ 2 = 1 := fun _ ↦ by
      rw [linearQApprox_def, PiLp.inner_apply]
      simpa [constFeatureMapSLC, unitE0SLC, RCLike.inner_apply] using hw0
    simp_rw [hpt]; simp
  simp_rw [heig]; exact ciInf_const

private theorem hasPositiveFeatureCov_constFeatureMapSLC :
    HasPositiveFeatureCov constFeatureMapSLC unifUnitBoolSLC := by
  rw [hasPositiveFeatureCov_iff, lambdaBeta_constFeatureMapSLC]; exact zero_lt_one

private theorem gammaConst_constFeatureMapSLC (γ : ℝ) :
    gammaConst γ constFeatureMapSLC unifUnitBoolSLC = (1 - γ) * (1 - Real.sqrt γ) := by
  rw [gammaConst_def, lambdaBeta_constFeatureMapSLC, mul_one]

private theorem unit_zeroCost_smallGamma_step_bounds_slc :
    32 * (1 / 100 : ℝ) ^ 2 / (gammaConst (1 / 100) constFeatureMapSLC unifUnitBoolSLC) ^ 2 < 1 ∧
    (1 / 100 : ℝ) ≤
      gammaConst (1 / 100) constFeatureMapSLC unifUnitBoolSLC / (6 * (1 + 1 / 100) ^ 2) ∧
    (1 / 100 : ℝ) ≤ (1 / 2) * min
      (gammaConst (1 / 100) constFeatureMapSLC unifUnitBoolSLC / (3 * (1 + 1 / 100) ^ 2))
      (((gammaConst (1 / 100) constFeatureMapSLC unifUnitBoolSLC) ^ 2 - 16 * (1 / 100) ^ 2) /
        (gammaConst (1 / 100) constFeatureMapSLC unifUnitBoolSLC *
          (24 * (1 / 100) ^ 2 + 3 * (1 + 1 / 100) ^ 2))) := by
  have hΓ : gammaConst (1 / 100 : ℝ) constFeatureMapSLC unifUnitBoolSLC = 891 / 1000 := by
    rw [gammaConst_constFeatureMapSLC, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  rw [hΓ]; refine ⟨by norm_num, by norm_num, by norm_num⟩

private theorem unit_const_policyV_eq_slc (c : BoundedBorelMap (Unit × Bool) ℝ)
    {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (pi : AdmissiblePolicy Unit Bool unifBoolSLC) :
    policyVValueBB unitConstKernelBool c unifBoolSLC γ τ hγ₀ hγ₁ pi () =
      (∫ a : Bool, c ((), a) ∂(pi.toKernel ()) +
        τ * (klDiv (pi.toKernel ()) unifBoolSLC).toReal) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have heq := policyVValueBB_apply unitConstKernelBool c unifBoolSLC γ τ hγ₀ hγ₁ pi ()
  rw [policyBellmanVFun_def] at heq
  have hconst (a : Bool) :
      c ((), a) + γ * ∫ s' : Unit, policyVValueBB unitConstKernelBool c unifBoolSLC γ τ hγ₀ hγ₁
          pi s' ∂(unitConstKernelBool ((), a)) =
        c ((), a) + γ * policyVValueBB unitConstKernelBool c unifBoolSLC γ τ hγ₀ hγ₁ pi () := by
    rw [show (fun s' : Unit ↦ policyVValueBB unitConstKernelBool c unifBoolSLC γ τ hγ₀ hγ₁ pi s') =
        fun _ ↦ policyVValueBB unitConstKernelBool c unifBoolSLC γ τ hγ₀ hγ₁ pi () from rfl,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hconst] at heq
  have hint_c : Integrable (fun a : Bool ↦ c ((), a)) (pi.toKernel ()) :=
    Integrable.of_finite
  rw [integral_add hint_c (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at heq
  exact (eq_div_iff h1γ.ne').mpr (by linarith)

private theorem unit_zeroCost_policyQ_eq_slc {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (pi : AdmissiblePolicy Unit Bool unifBoolSLC) (sa : Unit × Bool) :
    policyQValueBB unitConstKernelBool 0 unifBoolSLC γ τ hγ₀ hγ₁ pi sa =
      (τ * γ / (1 - γ)) * (klDiv (pi.toKernel ()) unifBoolSLC).toReal := by
  rw [policyQValueBB_eq_qFromVFun, qFromVFun_def,
    show (fun s' : Unit ↦ policyVValueBB unitConstKernelBool 0 unifBoolSLC γ τ hγ₀ hγ₁ pi s') =
      fun _ ↦ policyVValueBB unitConstKernelBool 0 unifBoolSLC γ τ hγ₀ hγ₁ pi () from rfl,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    unit_const_policyV_eq_slc 0 hγ₀ hγ₁ pi]
  simp only [BoundedBorelMap.zero_apply, integral_zero, zero_add]; ring

private theorem isQRealizable_unit_zeroCost_slc {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsQRealizable unitConstKernelBool 0 unifBoolSLC γ τ hγ₀ hγ₁ constFeatureMapSLC := by
  refine (isQRealizable_iff _ _ _ _ _ hγ₀ hγ₁ _).mpr fun pi ↦ ?_
  refine ⟨((τ * γ / (1 - γ)) * (klDiv (pi.toKernel ()) unifBoolSLC).toReal) • unitE0SLC,
    fun sa ↦ ?_⟩
  rw [unit_zeroCost_policyQ_eq_slc hγ₀ hγ₁ pi sa, linearQApprox_def, inner_smul_left,
    RCLike.conj_to_real]
  simp [constFeatureMapSLC, unitE0SLC_norm_sq]

private theorem unit_zeroCost_optValue_eq_zero_slc {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) :
    policyVValueBB unitConstKernelBool 0 unifBoolSLC γ τ hγ₀ hγ₁
      (optPolicy unitConstKernelBool 0 unifBoolSLC γ τ hγ₀ hγ₁ hτ) = 0 := by
  rw [policyVValueBB_optPolicy_eq]
  have hfix : optSoftBellmanVOp unitConstKernelBool 0 unifBoolSLC γ hτ 0 = 0 := by
    ext s
    have hint : (fun a : Bool ↦ Real.exp (-((0 : BoundedBorelMap (Unit × Bool) ℝ) (s, a) +
        γ * ∫ s' : Unit, (0 : BoundedBorelMap Unit ℝ) s' ∂(unitConstKernelBool (s, a))) /
          τ)) = fun _ ↦ 1 := by ext a; simp
    rw [optSoftBellmanVOp_apply, optSoftBellmanVFun_def, hint, integral_const, probReal_univ]
    simp
  exact (optValueBB_unique unitConstKernelBool 0 unifBoolSLC γ τ hγ₀ hγ₁ hτ hfix).symm

private theorem mdNextPolicy_normalizedLogDensity_constFeatureMapSLC
    (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (pi : AdmissiblePolicy Unit Bool unifBoolSLC)
    (a : Bool) :
    (mdNextPolicy constFeatureMapSLC hasBoundedFeatures_constFeatureMapSLC τ lam θ pi
        |>.normalizedLogDensity () a) =
      (1 - τ * lam) * pi.normalizedLogDensity () a := by
  rw [mdNextPolicy_normalizedLogDensity_eq, show (fun a' : Bool ↦
      linearQApprox constFeatureMapSLC θ ((), a')) = fun _ ↦
      linearQApprox constFeatureMapSLC θ ((), a) from funext fun _ ↦ by
        simp [linearQApprox_def, constFeatureMapSLC],
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, sub_zero]

private theorem singleLoopPolicy_normalizedLogDensity_constFeatureMapSLC
    (c : BoundedBorelMap (Unit × Bool) ℝ) (γ τ h lam : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 1))
    (pi₀ : AdmissiblePolicy Unit Bool unifBoolSLC) (r : ℕ) (a : Bool) :
    (singleLoopPolicy unitConstKernelBool c unifBoolSLC unifUnitBoolSLC γ τ h lam
        hasBoundedFeatures_constFeatureMapSLC θ₀ pi₀ r |>.normalizedLogDensity () a) =
      (1 - τ * lam) ^ r * pi₀.normalizedLogDensity () a := by
  induction r with
  | zero => simp [singleLoopPolicy_zero]
  | succ k ih =>
    rw [singleLoopPolicy_succ, mdNextPolicy_normalizedLogDensity_constFeatureMapSLC, ih, pow_succ']
    ring

private theorem bernoulli_sub_le_pow {x : ℝ} (hx₁ : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx₁)
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    push_cast
    nlinarith

/-- Counterexample showing that when `C₁, C₂` are uniform in `(h, λ)`, `thm:single_loop_conv`
cannot hold without the initial-KL `C₀ / (λ n)` term even under `IsQRealizable` (`as:linearmdp`),
small `γ`, finite action space with positive `μ`, and `0 < τ * lam < 1`. -/
theorem exists_not_thm_single_loop_conv_without_lam_n :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (hτ : 0 < τ)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (_ : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1)
      (_ : ∀ a : Bool, 0 < μ.real {a})
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ)
      (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ),
      ∀ C₁ ≥ 0, ∀ C₂ ≥ 0, ∃ (h lam : ℝ) (n : ℕ),
        0 < h ∧
        h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) ∧
        h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
          (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
            (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) ∧
        0 < lam ∧ τ * lam < 1 ∧ 0 < n ∧
        ∀ hn : 0 < n,
          C₁ / Real.sqrt (n * h) + C₂ * (lam / h) <
            Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
              (fun r ↦ ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s ∂ρ -
                ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) := by
  let P := unitConstKernelBool; let c : BoundedBorelMap (Unit × Bool) ℝ := 0
  let γ : ℝ := 1 / 100; let τ : ℝ := 1
  have ⟨hγ₀, hγ₁, hγ_pos, hτ⟩ : 0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < τ := by norm_num [γ, τ]
  have ⟨hsmall, hh_sixth, hh_min⟩ := unit_zeroCost_smallGamma_step_bounds_slc
  have hμ_pos : ∀ a : Bool, 0 < unifBoolSLC.real {a} := fun a ↦ by
    rw [unifBoolSLC_real_singleton a]; norm_num
  let pi₀ := unitBoolPolicySLC 1
  let ρ : Measure Unit := Measure.dirac ()
  have hopt := unit_zeroCost_optValue_eq_zero_slc hγ₀ hγ₁ hτ
  refine ⟨P, inferInstance, c, unifBoolSLC, inferInstance, unifUnitBoolSLC, inferInstance, γ, τ,
    hγ₀, hγ₁, hγ_pos, hτ, constFeatureMapSLC, hasBoundedFeatures_constFeatureMapSLC,
    hasPositiveFeatureCov_constFeatureMapSLC, isQRealizable_unit_zeroCost_slc hγ₀ hγ₁, hsmall,
    hμ_pos, 0, pi₀, ρ, inferInstance, fun C₁ hC₁ C₂ hC₂ ↦ ?_⟩
  let m : ℕ := Nat.ceil (300 * (10 * C₁ + 25 * C₂)) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
  have hm_gt : 300 * (10 * C₁ + 25 * C₂) < m := by
    dsimp [m]; push_cast
    linarith [Nat.le_ceil (300 * (10 * C₁ + 25 * C₂))]
  let h : ℝ := 1 / 100
  let n : ℕ := m ^ 2
  have hn_pos : 0 < n := pow_pos hm_pos 2
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let lam : ℝ := 1 / (4 * (n : ℝ))
  have hh_pos : 0 < h := by norm_num [h]
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_quarter : lam ≤ 1 / 4 := by
    have h1_le_n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hτlam : τ * lam < 1 := by dsimp [τ]; linarith
  refine ⟨h, lam, n, hh_pos, hh_sixth, hh_min, hlam_pos, hτlam, hn_pos, fun hn ↦ ?_⟩
  have hsqrt_eq : Real.sqrt ((n : ℝ) * h) = (m : ℝ) / 10 := by
    dsimp [n, h]
    rw [show ((m ^ 2 : ℕ) : ℝ) * (1 / 100) = ((m : ℝ) / 10) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hdiv_le : C₂ * (lam / h) ≤ 25 * C₂ / (m : ℝ) := by
    have heq : C₂ * (lam / h) = 25 * C₂ / (m : ℝ) ^ 2 := by
      dsimp [lam, h, n]; push_cast; field_simp [hm_real_pos.ne']; ring
    rw [heq]
    have hpow : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) hm_real_pos hpow
  have hrhs_lt : C₁ / Real.sqrt ((n : ℝ) * h) + C₂ * (lam / h) < 1 / 300 := by
    have h1 : C₁ / Real.sqrt ((n : ℝ) * h) = 10 * C₁ / (m : ℝ) := by
      rw [hsqrt_eq]; ring
    have hsum : (10 * C₁ + 25 * C₂) / (m : ℝ) < 1 / 300 := by
      rw [div_lt_div_iff₀ hm_real_pos (by norm_num)]; linarith
    have hsum_eq : 10 * C₁ / (m : ℝ) + 25 * C₂ / (m : ℝ) = (10 * C₁ + 25 * C₂) / (m : ℝ) := by
      ring
    linarith
  have hlhs_ge : (9 / 2312 : ℝ) ≤
      Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
        (fun r ↦ ∫ s : Unit, policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁
            (singleLoopPolicy P c unifBoolSLC unifUnitBoolSLC γ τ h lam
              hasBoundedFeatures_constFeatureMapSLC 0 pi₀ r) s ∂ρ -
          ∫ s : Unit, policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁
            (optPolicy P c unifBoolSLC γ τ hγ₀ hγ₁ hτ) s ∂ρ) := by
    refine (Finset.le_inf'_iff _ _).mpr fun r hr ↦ ?_
    have hr_lt : r < n := Finset.mem_range.mp hr
    let piR := singleLoopPolicy P c unifBoolSLC unifUnitBoolSLC γ τ h lam
      hasBoundedFeatures_constFeatureMapSLC 0 pi₀ r
    have hval_eq :
        ∫ s : Unit, policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁ piR s ∂ρ -
          ∫ s : Unit, policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁
            (optPolicy P c unifBoolSLC γ τ hγ₀ hγ₁ hτ) s ∂ρ =
          (τ / (1 - γ)) * (klDiv (piR.toKernel ()) unifBoolSLC).toReal := by
      dsimp [ρ]
      rw [integral_dirac' _ () (policyVValueBB _ _ _ _ _ _ _ _).measurable.stronglyMeasurable,
        integral_dirac' _ () (policyVValueBB _ _ _ _ _ _ _ _).measurable.stronglyMeasurable,
        hopt, BoundedBorelMap.zero_apply, sub_zero,
        unit_const_policyV_eq_slc c hγ₀ hγ₁ piR]
      simp only [c, BoundedBorelMap.zero_apply, integral_zero, zero_add]; ring
    rw [hval_eq]
    let t : ℝ := (1 - τ * lam) ^ r
    have hnorm_r : ∀ b : Bool, piR.normalizedLogDensity () b = if b then t else -t := fun b ↦ by
      dsimp [piR]
      rw [singleLoopPolicy_normalizedLogDensity_constFeatureMapSLC,
        unitBoolPolicySLC_normalizedLogDensity]
      cases b <;> simp [t, mul_neg]
    have h1mlam_nn : 0 ≤ 1 - τ * lam := by linarith
    have h1mlam_le1 : 1 - τ * lam ≤ 1 := by linarith [mul_pos hτ hlam_pos]
    have ht_le1 : t ≤ 1 := pow_le_one₀ h1mlam_nn h1mlam_le1
    have ht_nn : 0 ≤ t := pow_nonneg h1mlam_nn r
    have ht_ge_pow : (1 - τ * lam) ^ n ≤ t :=
      pow_le_pow_of_le_one h1mlam_nn h1mlam_le1 hr_lt.le
    have ht_ge : 3 / 4 ≤ t := by
      have hbern := bernoulli_sub_le_pow (x := lam) (by linarith) n
      have hprod : (n : ℝ) * lam = 1 / 4 := by
        dsimp [lam]; field_simp [hn_real_pos.ne']
      dsimp [τ] at ht_ge_pow
      rw [one_mul] at ht_ge_pow
      linarith
    have hkl := klDiv_tilted_unifBoolSLC_ge_of_abs
      (by rw [abs_of_nonneg ht_nn]; exact ht_le1) piR hnorm_r
    have ht_sq : (9 / 16 : ℝ) ≤ t ^ 2 := by nlinarith
    have hkl_ge : (9 / 2312 : ℝ) ≤ (klDiv (piR.toKernel ()) unifBoolSLC).toReal := by linarith
    have hcoeff : (1 : ℝ) ≤ τ / (1 - γ) := by norm_num [τ, γ]
    nlinarith [ENNReal.toReal_nonneg (a := klDiv (piR.toKernel ()) unifBoolSLC)]
  linarith

/-- Counterexample showing that without `IsQRealizable` (`as:linearmdp`), no uniform-in-`(h, λ)`
convergence rate `C₀ / (λ n) + C₁ / √(n h) + C₂ (λ / h)` can hold even under all remaining
hypotheses of `thm:KL_BDD_small_gamma` and `cor:finite_action_space`. -/
theorem exists_not_thm_single_loop_conv_without_realizable :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (hτ : 0 < τ)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β)
      (_ : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1)
      (_ : ∀ a : Bool, 0 < μ.real {a})
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ)
      (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ),
      ∀ C₀ ≥ 0, ∀ C₁ ≥ 0, ∀ C₂ ≥ 0, ∃ (h lam : ℝ) (n : ℕ),
        0 < h ∧
        h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) ∧
        h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
          (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
            (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) ∧
        0 < lam ∧ τ * lam < 1 ∧ 0 < n ∧
        ∀ hn : 0 < n,
          C₀ / (lam * n) + C₁ / Real.sqrt (n * h) + C₂ * (lam / h) <
            Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
              (fun r ↦ ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s ∂ρ -
                ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) := by
  let P := unitConstKernelBool
  let c : BoundedBorelMap (Unit × Bool) ℝ :=
    BoundedBorelMap.ofFunction (fun p : Unit × Bool ↦ if p.2 then (10 : ℝ) else 0) .of_discrete
      ⟨10, by norm_num, fun p ↦ by cases p.2 <;> norm_num⟩
  let γ : ℝ := 1 / 100; let τ : ℝ := 1
  have ⟨hγ₀, hγ₁, hγ_pos, hτ⟩ : 0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < τ := by norm_num [γ, τ]
  have ⟨hsmall, hh_sixth, hh_min⟩ := unit_zeroCost_smallGamma_step_bounds_slc
  have hμ_pos : ∀ a : Bool, 0 < unifBoolSLC.real {a} := fun a ↦ by
    rw [unifBoolSLC_real_singleton a]; norm_num
  let pi₀ : AdmissiblePolicy Unit Bool unifBoolSLC := ⟨0⟩
  let ρ : Measure Unit := Measure.dirac ()
  let piTest := unitBoolPolicySLC (-1)
  have hpiTest_c : ∫ a : Bool, c ((), a) ∂(piTest.toKernel ()) ≤ 5 / 2 := by
    rw [integral_bool_tilted_slc]
    have hpot_f : piTest.potential ((), false) = 1 := by
      simp [piTest, unitBoolPolicySLC, unitBoolPotSLC]
    have hpot_t : piTest.potential ((), true) = -1 := by
      simp [piTest, unitBoolPolicySLC, unitBoolPotSLC]
    have hc_f : c ((), false) = 0 := by simp [c]
    have hc_t : c ((), true) = 10 := by simp [c]
    rw [hpot_f, hpot_t, hc_f, hc_t, mul_zero, zero_add]
    have hprob_eq : 1 - Real.exp 1 / (Real.exp 1 + Real.exp (-1)) =
        Real.exp (-1) / (Real.exp (-1) + Real.exp 1) := by
      have hpos : 0 < Real.exp 1 + Real.exp (-1) := by positivity
      have hpos' : 0 < Real.exp (-1) + Real.exp 1 := by positivity
      field_simp [hpos.ne', hpos'.ne']; ring
    rw [hprob_eq]
    have hle := exp_div_add_le_inv_two_pow_slc (a := (-1 : ℝ)) (b := 1) (n := 2) (by norm_num)
    norm_num at hle
    linarith
  have hpiTest_kl : (klDiv (piTest.toKernel ()) unifBoolSLC).toReal ≤ 1 := by
    refine piTest.toReal_klDiv_toKernel_le_of_abs_le () fun b ↦ ?_
    rw [unitBoolPolicySLC_normalizedLogDensity]
    cases b <;> norm_num
  have hpiTest_V : policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁ piTest () ≤ (7 / 2) / (1 - γ) := by
    rw [unit_const_policyV_eq_slc c hγ₀ hγ₁ piTest]
    exact div_le_div_of_nonneg_right (by dsimp [τ]; linarith) (sub_pos.mpr hγ₁).le
  have hopt_V_le :
      policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁
          (optPolicy P c unifBoolSLC γ τ hγ₀ hγ₁ hτ) () ≤ (7 / 2) / (1 - γ) :=
    (policyVValueBB_optPolicy_le P c unifBoolSLC γ τ hγ₀ hγ₁ hτ piTest ()).trans hpiTest_V
  refine ⟨P, inferInstance, c, unifBoolSLC, inferInstance, unifUnitBoolSLC, inferInstance, γ, τ,
    hγ₀, hγ₁, hγ_pos, hτ, constFeatureMapSLC, hasBoundedFeatures_constFeatureMapSLC,
    hasPositiveFeatureCov_constFeatureMapSLC, hsmall, hμ_pos, 0, pi₀, ρ, inferInstance,
    fun C₀ hC₀ C₁ hC₁ C₂ hC₂ ↦ ?_⟩
  let h : ℝ := 1 / 100
  let lam : ℝ := 1 / (4 * (100 * C₂ + 1))
  have hh_pos : 0 < h := by norm_num [h]
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_quarter : lam ≤ 1 / 4 := by
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hτlam : τ * lam < 1 := by dsimp [τ]; linarith
  let m : ℕ := Nat.ceil (4 * (C₀ / lam + 10 * C₁)) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_gt : 4 * (C₀ / lam + 10 * C₁) < m := by
    dsimp [m]; push_cast
    linarith [Nat.le_ceil (4 * (C₀ / lam + 10 * C₁))]
  let n : ℕ := m ^ 2
  have hn_pos : 0 < n := pow_pos hm_pos 2
  refine ⟨h, lam, n, hh_pos, hh_sixth, hh_min, hlam_pos, hτlam, hn_pos, fun hn ↦ ?_⟩
  have hsqrt_eq : Real.sqrt ((n : ℝ) * h) = (m : ℝ) / 10 := by
    dsimp [n, h]
    rw [show ((m ^ 2 : ℕ) : ℝ) * (1 / 100) = ((m : ℝ) / 10) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hterm1 : C₀ / (lam * (n : ℝ)) ≤ (C₀ / lam) / (m : ℝ) := by
    have heq : C₀ / (lam * (n : ℝ)) = (C₀ / lam) / (m : ℝ) ^ 2 := by
      dsimp [n]; push_cast; ring
    rw [heq]
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
    have hpow : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) hm_real_pos hpow
  have hterm2 : C₁ / Real.sqrt ((n : ℝ) * h) = 10 * C₁ / (m : ℝ) := by
    rw [hsqrt_eq]; ring
  have hterm12 : C₀ / (lam * (n : ℝ)) + C₁ / Real.sqrt ((n : ℝ) * h) < 1 / 4 := by
    have hsum : (C₀ / lam + 10 * C₁) / (m : ℝ) < 1 / 4 := by
      rw [div_lt_div_iff₀ hm_real_pos (by norm_num)]; linarith
    have hsum_eq : (C₀ / lam) / (m : ℝ) + 10 * C₁ / (m : ℝ) = (C₀ / lam + 10 * C₁) / (m : ℝ) := by
      ring
    linarith
  have hterm3 : C₂ * (lam / h) ≤ 1 / 4 := by
    have heq : C₂ * (lam / h) = 100 * C₂ / (4 * (100 * C₂ + 1)) := by
      dsimp [lam, h]; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlhs_ge : (3 / 2 : ℝ) ≤
      Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
        (fun r ↦ ∫ s : Unit, policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁
            (singleLoopPolicy P c unifBoolSLC unifUnitBoolSLC γ τ h lam
              hasBoundedFeatures_constFeatureMapSLC 0 pi₀ r) s ∂ρ -
          ∫ s : Unit, policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁
            (optPolicy P c unifBoolSLC γ τ hγ₀ hγ₁ hτ) s ∂ρ) := by
    refine (Finset.le_inf'_iff _ _).mpr fun r _ ↦ ?_
    let piR := singleLoopPolicy P c unifBoolSLC unifUnitBoolSLC γ τ h lam
      hasBoundedFeatures_constFeatureMapSLC 0 pi₀ r
    have hnorm_r : ∀ b : Bool, piR.normalizedLogDensity () b = 0 := fun b ↦ by
      dsimp [piR]
      rw [singleLoopPolicy_normalizedLogDensity_constFeatureMapSLC]
      have hpi0_norm : pi₀.normalizedLogDensity () b = 0 := by
        rw [pi₀.normalizedLogDensity_eq_potential_sub_mean () b]; simp [pi₀]
      rw [hpi0_norm, mul_zero]
    have hpot_eq : piR.potential ((), false) = piR.potential ((), true) := by
      have hf := piR.normalizedLogDensity_eq_potential_sub_mean () false
      have ht := piR.normalizedLogDensity_eq_potential_sub_mean () true
      rw [hnorm_r false] at hf
      rw [hnorm_r true] at ht
      linarith
    have hpiR_c : ∫ a : Bool, c ((), a) ∂(piR.toKernel ()) = 5 := by
      rw [integral_bool_tilted_slc, hpot_eq]
      have hpos : 0 < Real.exp (piR.potential ((), true)) +
          Real.exp (piR.potential ((), true)) := by positivity
      have hhalf : Real.exp (piR.potential ((), true)) /
          (Real.exp (piR.potential ((), true)) + Real.exp (piR.potential ((), true))) = 1 / 2 := by
        field_simp [hpos.ne']; ring
      have hc_f : c ((), false) = 0 := by simp [c]
      have hc_t : c ((), true) = 10 := by simp [c]
      rw [hhalf, hc_f, hc_t]
      norm_num
    have hpiR_kl : (klDiv (piR.toKernel ()) unifBoolSLC).toReal = 0 :=
      le_antisymm
        (piR.toReal_klDiv_toKernel_le_of_abs_le () fun b ↦ by rw [hnorm_r b]; simp)
        ENNReal.toReal_nonneg
    have hpiR_V : policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁ piR () = 5 / (1 - γ) := by
      rw [unit_const_policyV_eq_slc c hγ₀ hγ₁ piR, hpiR_c, hpiR_kl, mul_zero, add_zero]
    have hgap : (3 / 2 : ℝ) / (1 - γ) ≤
        policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁ piR () -
          policyVValueBB P c unifBoolSLC γ τ hγ₀ hγ₁
            (optPolicy P c unifBoolSLC γ τ hγ₀ hγ₁ hτ) () := by
      linarith [show (5 : ℝ) / (1 - γ) - (7 / 2) / (1 - γ) = (3 / 2) / (1 - γ) by ring]
    have hgap_ge : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) / (1 - γ) := by norm_num [γ]
    dsimp [ρ]
    rw [integral_dirac' _ () (policyVValueBB _ _ _ _ _ _ _ _).measurable.stronglyMeasurable,
      integral_dirac' _ () (policyVValueBB _ _ _ _ _ _ _ _).measurable.stronglyMeasurable]
    exact hgap_ge.trans hgap
  linarith

end SingleLoopConvCounterexamples

end Papers.arxiv_2602_10838
