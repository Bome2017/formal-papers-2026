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

public import Papers.arxiv_2602_10838.Defs
public import Papers.arxiv_2602_10838.OccupancyAndKL
public import Papers.arxiv_2602_10838.MirrorDescentTools
public import Papers.arxiv_2602_10838.BellmanAndDPP
public import Papers.arxiv_2602_10838.MirrorDescentAndTD
public import Papers.arxiv_2602_10838.SingleLoop
public import Papers.arxiv_2602_10838.DoubleLoop

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Integral
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Formal Errata Counterexamples and Joint Non-Vacuity (`arXiv:2602.10838`)

Formal genuine-carrier counterexamples demonstrating that the unamended statements in
`arXiv:2602.10838` fail under all standing assumptions, together with a single non-degenerate
2-state, 2-action MDP witnessing joint non-vacuity across all main theorems under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2602_10838.exists_singleLoop_lt_consecutive_KL_unamended`:
  full-MDP trajectory of Algorithm 1 (`algo:single_loop_ac`) with `θ^1 = 0` violating the
  unamended bound of `lemma:consecutive_KL_bounded`.
* `Papers.arxiv_2602_10838.exists_not_lemma_log_recursion_without_step_cond`:
  counterexample on `S = Unit`, `A = Bool` showing `lemma:log_recursion` fails for `τ * lam > 1`
  without `|·|` around `1 - τ * lam`.
* `Papers.arxiv_2602_10838.exists_not_thm_lipschitz_holder_unamended`:
  counterexample on `S = Unit`, `A = ℕ` showing `KL(π^n | μ) ≤ R` does not imply `Q`-value
  Hölder-Lipschitz continuity (`thm:lipschitz_holder`).
* `Papers.arxiv_2602_10838.exists_not_lemma_value_bound_without_step_cond`:
  counterexample on `S = Unit`, `A = Bool` showing `lemma:value_bound` fails without
  `τ * lam ≤ 1`.
* `Papers.arxiv_2602_10838.exists_not_thm_linear_convergence_log_growth_without_tau_lam`:
  counterexample on `S = Unit`, `A = Bool` showing `thm:linear_convergence_log_growth` fails for
  `τ * lam > 1` without `τ * lam < 1`.
* `Papers.arxiv_2602_10838.exists_not_thm_exponential_conv_unamended`:
  counterexample showing the unamended rate `exp(-min (1/ξ) c * n)` of `thm:exponential_conv`
  fails even when `(1 - γ) / ξ ≤ τ * lam ≤ (ξ - 1) / ξ`.
* `Papers.arxiv_2602_10838.exists_not_thm_exponential_conv_rate_of_small_lam`:
  counterexample showing `0 ≤ τ * lam ≤ (ξ - 1) / ξ` is insufficient even for the repaired rate
  `exp(-min ((1 - γ)/ξ) c * n)` of `thm:exponential_conv`.
* `Papers.arxiv_2602_10838.exists_joint_nondegenerate_witness`:
  single concrete non-degenerate 2-state, 2-action MDP jointly satisfying and instantiating
  `thm_KL_BDD_small_gamma`, uniform-in-`(h, lam)` `thm_single_loop_conv_small_gamma`,
  `thm_bounded_under_log_growth`, `thm_linear_convergence_log_growth`, and
  `thm_exponential_conv`.

## Source correspondence

* `arxiv_11_02-3.tex`: `lemma:log_recursion` (`L332-338`,
  `L860-863`), `thm:lipschitz_holder` (`L364-368`, `L954-995`), `lemma:consecutive_KL_bounded`
  (`L1002-1007`), `lemma:value_bound` (`L436-442`, `L1184-1216`),
  `thm:linear_convergence_log_growth` (`L473-479`, `L1325-1356`), and `thm:exponential_conv`
  (`L482-493`, `L1358-1463`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_10838

section ErrataScope

private noncomputable def unifBool : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true

private local instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBool := ⟨by
  rw [unifBool, add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ENNReal.smul_def,
    smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← one_div]
  exact ENNReal.add_halves 1⟩

private noncomputable def unifUnitBool : Measure (Unit × Bool) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac ((), false) + (2⁻¹ : ℝ≥0) • Measure.dirac ((), true)

private local instance instIsProbabilityMeasureUnifUnitBool :
    IsProbabilityMeasure unifUnitBool := ⟨by
  rw [unifUnitBool, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
    ← one_div]
  exact ENNReal.add_halves 1⟩

private noncomputable def unitConstKernel (A : Type*) [MeasurableSpace A] :
    Kernel (Unit × A) Unit :=
  Kernel.const (Unit × A) (Measure.dirac ())

private local instance instIsMarkovKernelUnitConstKernel (A : Type*) [MeasurableSpace A] :
    IsMarkovKernel (unitConstKernel A) := by
  rw [unitConstKernel]; infer_instance

private noncomputable def geomNatMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac k

private local instance instIsProbabilityMeasureGeomNat :
    IsProbabilityMeasure geomNatMeasure := ⟨by
  rw [geomNatMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by
    rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by rw [← ENNReal.one_sub_inv_two]; norm_num]
    simp
  rw [h1]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

section SharedCounterexampleHelpers

private theorem unifBool_real_singleton (b : Bool) : unifBool.real {b} = (2 : ℝ)⁻¹ := by
  cases b <;> simp [unifBool, Measure.real, ENNReal.smul_def]

private theorem integral_unifBool (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂unifBool = (g false + g true) / 2 := by
  rw [integral_fintype (Integrable.of_finite (μ := unifBool)), Fintype.sum_bool]
  simp [unifBool_real_singleton, smul_eq_mul]; ring

private theorem integral_bool_tilted {S : Type*} [MeasurableSpace S]
    (pi : AdmissiblePolicy S Bool unifBool) (s : S) (g : Bool → ℝ) :
    ∫ a : Bool, g a ∂(pi.toKernel s) =
      (Real.exp (pi.potential (s, false)) /
          (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) * g false +
        (1 - Real.exp (pi.potential (s, false)) /
            (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) *
          g true := by
  rw [AdmissiblePolicy.toKernel_apply, integral_tilted, integral_unifBool, integral_unifBool]
  simp only [smul_eq_mul]
  have hpos : 0 < Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)) := by
    positivity
  field_simp [hpos.ne']; ring

private theorem exp_div_add_le_inv_two_pow {a b : ℝ} {n : ℕ} (h : (n : ℝ) ≤ b - a) :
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

private theorem tilted_add_const_self {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (V : α → ℝ) (c : ℝ) : ν.tilted (fun x ↦ V x + c) = ν.tilted V := by
  simp only [Measure.tilted, Real.exp_add, integral_mul_const,
    mul_div_mul_right _ _ (Real.exp_pos c).ne']

private noncomputable def unitBoolPot (t : ℝ) : BoundedBorelMap (Unit × Bool) ℝ :=
  BoundedBorelMap.ofFunction (fun p : Unit × Bool ↦ if p.2 then t else -t) .of_discrete
    ⟨|t|, abs_nonneg t, fun p ↦ by cases p.2 <;> simp⟩

private noncomputable def unitBoolPolicy (t : ℝ) : AdmissiblePolicy Unit Bool unifBool :=
  ⟨unitBoolPot t⟩

private theorem unitBoolPolicy_normalizedLogDensity (t : ℝ) (b : Bool) :
    (unitBoolPolicy t).normalizedLogDensity () b = if b then t else -t := by
  rw [(unitBoolPolicy t).normalizedLogDensity_eq_potential_sub_mean () b]
  have hmean : ∫ a' : Bool, (unitBoolPolicy t).potential ((), a') ∂unifBool = 0 := by
    rw [integral_unifBool]; simp [unitBoolPolicy, unitBoolPot]
  rw [hmean, sub_zero]; simp [unitBoolPolicy, unitBoolPot]

private theorem integral_sign_of_normalizedLogDensity_bool
    (pi : AdmissiblePolicy Unit Bool unifBool) {t : ℝ}
    (hnorm : ∀ b : Bool, pi.normalizedLogDensity () b = if b then t else -t) :
    ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂(pi.toKernel ()) =
      (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) := by
  have htilted : pi.toKernel () = unifBool.tilted (fun b : Bool ↦ if b then t else -t) := by
    let C : ℝ := ∫ a' : Bool, pi.potential ((), a') ∂unifBool
    have hpot : (fun b : Bool ↦ pi.potential ((), b)) =
        fun b : Bool ↦ (if b then t else -t) + C := by
      ext b; have h1 := pi.normalizedLogDensity_eq_potential_sub_mean () b
      rw [hnorm b] at h1; dsimp [C]; linarith
    rw [AdmissiblePolicy.toKernel_apply, hpot, tilted_add_const_self]
  rw [htilted, integral_tilted, integral_unifBool, integral_unifBool]
  simp only [Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  have hpos1 : 0 < Real.exp (-t) + Real.exp t := by positivity
  have hpos2 : 0 < Real.exp t + Real.exp (-t) := by positivity
  field_simp [hpos1.ne', hpos2.ne']; ring

private theorem klDiv_tilted_unifBool_ge_of_abs {t : ℝ} (ht : |t| ≤ 1)
    (pi : AdmissiblePolicy Unit Bool unifBool)
    (hnorm : ∀ b : Bool, pi.normalizedLogDensity () b = if b then t else -t) :
    (2 / 289 : ℝ) * t ^ 2 ≤ (klDiv (pi.toKernel ()) unifBool).toReal := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hf_unif : ∫ b : Bool, f b ∂unifBool = 0 := by rw [integral_unifBool]; norm_num [f]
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
    rw [integral_sign_of_normalizedLogDensity_bool pi hnorm]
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
  have hsq_u : (2 / 289 : ℝ) * u ^ 2 ≤ (klDiv (pi.toKernel ()) unifBool).toReal := by linarith
  simpa [u, sq_abs] using hsq_u

private noncomputable def unitE0 : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1

private theorem unitE0_zero : unitE0 0 = 1 := rfl

private theorem unitE0_norm_sq : ‖unitE0‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [unitE0]

private noncomputable def constFeatureMap : Unit × Bool → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ unitE0

private theorem hasBoundedFeatures_constFeatureMap : HasBoundedFeatures constFeatureMap :=
  hasBoundedFeatures_iff.mpr ⟨fun _ ↦ measurable_const, fun sa ↦ by
    have hsq : ‖constFeatureMap sa‖ ^ 2 = 1 := unitE0_norm_sq
    nlinarith [norm_nonneg (constFeatureMap sa)]⟩

private theorem lambdaBeta_constFeatureMap : lambdaBeta constFeatureMap unifUnitBool = 1 := by
  rw [lambdaBeta_def]
  have heig : ∀ i : Fin 1,
      (isHermitian_featureCovMatrix constFeatureMap unifUnitBool).eigenvalues i = 1 := by
    intro i
    let hB := isHermitian_featureCovMatrix constFeatureMap unifUnitBool
    let w := hB.eigenvectorBasis i
    have hinn : inner ℝ w ((featureCovMatrix constFeatureMap unifUnitBool).toEuclideanLin w) =
        hB.eigenvalues i := by
      rw [hB.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
        hB.eigenvectorBasis.inner_eq_one i, mul_one]; simp
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      simpa only [real_inner_self_eq_norm_sq] using hB.eigenvectorBasis.inner_eq_one i
    have hw0 : (w 0) ^ 2 = 1 := by simpa [PiLp.norm_sq_eq_of_L2] using hw_sq
    rw [← hinn, inner_toEuclideanLin_featureCovMatrix hasBoundedFeatures_constFeatureMap
        unifUnitBool w]
    have hpt : ∀ sa : Unit × Bool, (linearQApprox constFeatureMap w sa) ^ 2 = 1 := fun _ ↦ by
      rw [linearQApprox_def, PiLp.inner_apply]
      simpa [constFeatureMap, unitE0, RCLike.inner_apply] using hw0
    simp_rw [hpt]; simp
  simp_rw [heig]; exact ciInf_const

private theorem hasPositiveFeatureCov_constFeatureMap :
    HasPositiveFeatureCov constFeatureMap unifUnitBool := by
  rw [hasPositiveFeatureCov_iff, lambdaBeta_constFeatureMap]; exact zero_lt_one

private theorem gammaConst_constFeatureMap (γ : ℝ) :
    gammaConst γ constFeatureMap unifUnitBool = (1 - γ) * (1 - Real.sqrt γ) := by
  rw [gammaConst_def, lambdaBeta_constFeatureMap, mul_one]

private theorem constFeatureMap_step_lt {γ h s : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hh₀ : 0 < h) (hsqrt : Real.sqrt γ < s)
    (hh_div : h * (2 * (1 + γ)) < (1 - γ) * (1 - s)) (hh_inv : h < 1) :
    h < min (gammaConst γ constFeatureMap unifUnitBool / (2 * (1 + γ)))
      (1 / gammaConst γ constFeatureMap unifUnitBool) := by
  have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hasPositiveFeatureCov_constFeatureMap
  have hΓ_le : gammaConst γ constFeatureMap unifUnitBool ≤ 1 := by
    have := gammaConst_le_one_sub_sqrt hγ₀ hγ₁ hasBoundedFeatures_constFeatureMap
      hasPositiveFeatureCov_constFeatureMap
    linarith [Real.sqrt_nonneg γ]
  have hΓ_gt : (1 - γ) * (1 - s) < gammaConst γ constFeatureMap unifUnitBool := by
    rw [gammaConst_constFeatureMap]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hsqrt 1) (sub_pos.mpr hγ₁)
  refine lt_min ?_ ?_
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ hΓ_pos]; nlinarith

private theorem unit_zeroCost_policyV_eq {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (pi : AdmissiblePolicy Unit A μ) :
    policyVValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi () =
      (τ / (1 - γ)) * (klDiv (pi.toKernel ()) μ).toReal := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have heq := policyVValueBB_apply (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi ()
  rw [policyBellmanVFun_def] at heq
  have hconst (a : A) :
      (0 : BoundedBorelMap (Unit × A) ℝ) ((), a) +
          γ * ∫ s' : Unit, policyVValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi s'
            ∂((unitConstKernel A) ((), a)) =
        γ * policyVValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi () := by
    rw [show (fun s' : Unit ↦ policyVValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi s') =
        fun _ ↦ policyVValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi () from rfl,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; simp
  simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul] at heq
  rw [div_mul_eq_mul_div]; exact (eq_div_iff h1γ.ne').mpr (by linarith)

private theorem unit_zeroCost_policyQ_eq {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (pi : AdmissiblePolicy Unit A μ) (sa : Unit × A) :
    policyQValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi sa =
      (τ * γ / (1 - γ)) * (klDiv (pi.toKernel ()) μ).toReal := by
  rw [policyQValueBB_eq_qFromVFun, qFromVFun_def,
    show (fun s' : Unit ↦ policyVValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi s') =
      fun _ ↦ policyVValueBB (unitConstKernel A) 0 μ γ τ hγ₀ hγ₁ pi () from rfl,
    integral_const, probReal_univ, smul_eq_mul, one_mul, unit_zeroCost_policyV_eq μ hγ₀ hγ₁ pi]
  simp only [BoundedBorelMap.zero_apply, zero_add]; ring

private theorem isQRealizable_unit_zeroCost {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsQRealizable (unitConstKernel Bool) 0 unifBool γ τ hγ₀ hγ₁ constFeatureMap := by
  refine (isQRealizable_iff _ _ _ _ _ hγ₀ hγ₁ _).mpr fun pi ↦ ?_
  refine ⟨((τ * γ / (1 - γ)) * (klDiv (pi.toKernel ()) unifBool).toReal) • unitE0, fun sa ↦ ?_⟩
  rw [unit_zeroCost_policyQ_eq unifBool hγ₀ hγ₁ pi sa, linearQApprox_def, inner_smul_left,
    RCLike.conj_to_real]
  simp [constFeatureMap, unitE0_norm_sq]

private theorem unit_zeroCost_optValue_eq_zero {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) :
    policyVValueBB (unitConstKernel Bool) 0 unifBool γ τ hγ₀ hγ₁
      (optPolicy (unitConstKernel Bool) 0 unifBool γ τ hγ₀ hγ₁ hτ) = 0 := by
  rw [policyVValueBB_optPolicy_eq]
  have hfix : optSoftBellmanVOp (unitConstKernel Bool) 0 unifBool γ hτ 0 = 0 := by
    ext s
    have hint : (fun a : Bool ↦ Real.exp (-((0 : BoundedBorelMap (Unit × Bool) ℝ) (s, a) +
        γ * ∫ s' : Unit, (0 : BoundedBorelMap Unit ℝ) s' ∂((unitConstKernel Bool) (s, a))) /
          τ)) = fun _ ↦ 1 := by ext a; simp
    rw [optSoftBellmanVOp_apply, optSoftBellmanVFun_def, hint, integral_const, probReal_univ]
    simp
  exact (optValueBB_unique (unitConstKernel Bool) 0 unifBool γ τ hγ₀ hγ₁ hτ hfix).symm

private theorem semiGradient_unit_zeroCost {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (θ : EuclideanSpace ℝ (Fin 1)) (pi : AdmissiblePolicy Unit Bool unifBool) :
    semiGradient (unitConstKernel Bool) 0 unifBool unifUnitBool γ τ
        hasBoundedFeatures_constFeatureMap θ pi.toKernel =
      ((1 - γ) * θ 0 - τ * γ * (klDiv (pi.toKernel ()) unifBool).toReal) • unitE0 := by
  have := isProbabilityMeasure_jointOccupancyMeasure (unitConstKernel Bool) pi.toKernel hγ₀ hγ₁
    unifUnitBool
  have hlin (sa : Unit × Bool) : linearQApprox constFeatureMap θ sa = θ 0 := by
    rw [linearQApprox_def, PiLp.inner_apply]; simp [constFeatureMap, unitE0, RCLike.inner_apply]
  have hbell (sa : Unit × Bool) :
      policyBellmanQFun (unitConstKernel Bool) 0 unifBool γ τ pi.toKernel
          (linearQApproxBB hasBoundedFeatures_constFeatureMap θ) sa =
        γ * θ 0 + τ * γ * (klDiv (pi.toKernel ()) unifBool).toReal := by
    rw [policyBellmanQFun_def, show (fun p : Unit × Bool ↦
        linearQApproxBB hasBoundedFeatures_constFeatureMap θ p) = fun _ ↦ θ 0 from
      funext fun p ↦ by simp [hlin p], show (fun s' : Unit ↦
        (klDiv (pi.toKernel s') unifBool).toReal) = fun _ ↦
        (klDiv (pi.toKernel ()) unifBool).toReal from rfl,
      integral_const, integral_const, probReal_univ, probReal_univ]
    simp
  rw [semiGradient_def]
  have hint : (fun sa : Unit × Bool ↦
      (linearQApprox constFeatureMap θ sa -
        policyBellmanQFun (unitConstKernel Bool) 0 unifBool γ τ pi.toKernel
          (linearQApproxBB hasBoundedFeatures_constFeatureMap θ) sa) • constFeatureMap sa) =
      fun _ ↦ ((1 - γ) * θ 0 - τ * γ * (klDiv (pi.toKernel ()) unifBool).toReal) • unitE0 := by
    ext sa i; rw [hlin sa, hbell sa]; simp only [constFeatureMap, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hint, integral_const, probReal_univ, one_smul]

private theorem mdNextPolicy_normalizedLogDensity_constFeatureMap
    (τ lam : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (pi : AdmissiblePolicy Unit Bool unifBool)
    (a : Bool) :
    (mdNextPolicy constFeatureMap hasBoundedFeatures_constFeatureMap τ lam θ pi
        |>.normalizedLogDensity () a) =
      (1 - τ * lam) * pi.normalizedLogDensity () a := by
  rw [mdNextPolicy_normalizedLogDensity_eq, show (fun a' : Bool ↦
      linearQApprox constFeatureMap θ ((), a')) = fun _ ↦
      linearQApprox constFeatureMap θ ((), a) from funext fun _ ↦ by
        simp [linearQApprox_def, constFeatureMap],
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, sub_zero]

private theorem doubleLoopPolicy_normalizedLogDensity_constFeatureMap
    (γ τ h lam : ℝ) (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin 1))
    (pi₀ : AdmissiblePolicy Unit Bool unifBool) (n : ℕ) (a : Bool) :
    (doubleLoopPolicy (unitConstKernel Bool) 0 unifBool unifUnitBool γ τ h lam
        hasBoundedFeatures_constFeatureMap M θ₀ pi₀ n |>.normalizedLogDensity () a) =
      (1 - τ * lam) ^ n * pi₀.normalizedLogDensity () a := by
  induction n with
  | zero => simp [doubleLoopPolicy_zero]
  | succ k ih =>
    rw [doubleLoopPolicy_succ, mdNextPolicy_normalizedLogDensity_constFeatureMap, ih, pow_succ']
    ring

private theorem unit_zeroCost_smallGamma_step_bounds :
    32 * (1 / 100 : ℝ) ^ 2 / (gammaConst (1 / 100) constFeatureMap unifUnitBool) ^ 2 < 1 ∧
    (1 / 100 : ℝ) ≤ gammaConst (1 / 100) constFeatureMap unifUnitBool / (6 * (1 + 1 / 100) ^ 2) ∧
    (1 / 100 : ℝ) ≤ (1 / 2) * min
      (gammaConst (1 / 100) constFeatureMap unifUnitBool / (3 * (1 + 1 / 100) ^ 2))
      (((gammaConst (1 / 100) constFeatureMap unifUnitBool) ^ 2 - 16 * (1 / 100) ^ 2) /
        (gammaConst (1 / 100) constFeatureMap unifUnitBool *
          (24 * (1 / 100) ^ 2 + 3 * (1 + 1 / 100) ^ 2))) := by
  have hΓ : gammaConst (1 / 100 : ℝ) constFeatureMap unifUnitBool = 891 / 1000 := by
    rw [gammaConst_constFeatureMap, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  rw [hΓ]; refine ⟨by norm_num, by norm_num, by norm_num⟩

private theorem unit_zeroCost_const_theta1_eq_zero (lam : ℝ) :
    singleLoopTheta (unitConstKernel Bool) 0 unifBool unifUnitBool (1 / 100) 1 (1 / 100) lam
      hasBoundedFeatures_constFeatureMap
      (-((klDiv ((unitBoolPolicy 1).toKernel ()) unifBool).toReal / 9901) • unitE0)
      (unitBoolPolicy 1) 1 = 0 := by
  rw [singleLoopTheta_succ, singleLoopTheta_zero, singleLoopPolicy_zero,
    semiGradient_unit_zeroCost (by norm_num) (by norm_num) _ (unitBoolPolicy 1)]
  ext i; fin_cases i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, unitE0_zero]
  norm_num; ring

end SharedCounterexampleHelpers

section SingleLoopConsecutiveKLCounterexample

/-- Full-MDP trajectory counterexample strengthening
`exists_lt_klDiv_mdNextPolicy_self_of_zero` to Algorithm 1 (`singleLoopTheta`,
`singleLoopPolicy`): under all standing assumptions, `0 < γ < 1`, `0 < τ`, `0 < lam`,
`lam * τ < 1`, `32 * γ^2 / Γ^2 < 1`, and small `h`, choosing `θ₀` so that `θ^1 = 0` yields
`KL(π^1(·|()) | π^0(·|())) > 0 = (lam / (1 - lam * τ)) * ‖θ^1‖`, refuting
`lemma:consecutive_KL_bounded` (`L1002-1007` of `arXiv:2602.10838`). -/
theorem exists_singleLoop_lt_consecutive_KL_unamended :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (_ : 0 < τ) (_ : 0 < lam)
      (_ : lam * τ < 1)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (_ : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1) (_ : 0 < h)
      (_ : h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2))
      (_ : h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
        (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
          (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ),
      singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ 1 = 0 ∧
      (lam / (1 - lam * τ)) * ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ 1‖ <
        (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ 1).toKernel ())
          ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ 0).toKernel ())).toReal := by
  let P := unitConstKernel Bool; let c : BoundedBorelMap (Unit × Bool) ℝ := 0
  let γ : ℝ := 1 / 100; let τ : ℝ := 1; let h : ℝ := 1 / 100; let lam : ℝ := 1 / 2
  have ⟨hγ₀, hγ₁, hγ_pos, hτ, hlam, hlamτ, hh_pos⟩ :
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < τ ∧ 0 < lam ∧ lam * τ < 1 ∧ 0 < h := by
    norm_num [γ, τ, h, lam]
  have ⟨hsmall, hh_sixth, hh_min⟩ := unit_zeroCost_smallGamma_step_bounds
  let pi₀ := unitBoolPolicy 1
  let θ₀ : EuclideanSpace ℝ (Fin 1) :=
    -((klDiv (pi₀.toKernel ()) unifBool).toReal / 9901) • unitE0
  have hθ1 := unit_zeroCost_const_theta1_eq_zero lam
  refine ⟨P, inferInstance, c, unifBool, inferInstance, unifUnitBool, inferInstance, γ, τ, h, lam,
    hγ₀, hγ₁, hγ_pos, hτ, hlam, hlamτ, constFeatureMap, hasBoundedFeatures_constFeatureMap,
    hasPositiveFeatureCov_constFeatureMap, isQRealizable_unit_zeroCost hγ₀ hγ₁, hsmall, hh_pos,
    hh_sixth, hh_min, θ₀, pi₀, hθ1, ?_⟩
  rw [hθ1, norm_zero, mul_zero]
  let pi₁ := singleLoopPolicy P c unifBool unifUnitBool γ τ h lam
    hasBoundedFeatures_constFeatureMap θ₀ pi₀ 1
  have hpi₀_norm := unitBoolPolicy_normalizedLogDensity 1
  have hpi₁_norm : ∀ b : Bool, pi₁.normalizedLogDensity () b = if b then 1 / 2 else -(1 / 2) :=
    fun b ↦ by
      rw [show pi₁ = mdNextPolicy constFeatureMap hasBoundedFeatures_constFeatureMap τ lam 0 pi₀
        by dsimp [pi₁]; rw [singleLoopPolicy_succ, hθ1, singleLoopPolicy_zero],
        mdNextPolicy_normalizedLogDensity_constFeatureMap, hpi₀_norm b]
      cases b <;> norm_num [τ, lam]
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hdiff_ne : ∫ b : Bool, f b ∂(pi₁.toKernel ()) ≠ ∫ b : Bool, f b ∂(pi₀.toKernel ()) := by
    rw [integral_sign_of_normalizedLogDensity_bool pi₁ hpi₁_norm,
      integral_sign_of_normalizedLogDensity_bool pi₀ hpi₀_norm]
    intro heq
    set x : ℝ := Real.exp (1 / 2)
    have hx1 : 1 < x := Real.one_lt_exp_iff.mpr (by norm_num)
    have hx_pos : 0 < x := by positivity
    rw [Real.exp_neg (1 : ℝ), Real.exp_neg (1 / 2 : ℝ), show Real.exp (1 : ℝ) = x * x from by
      rw [← Real.exp_add]; norm_num] at heq
    have hpoly : (x * x - (x * x)⁻¹) * (x + x⁻¹) = (x - x⁻¹) * (x * x + (x * x)⁻¹) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp heq.symm
    have h2 : 2 * (x - x⁻¹) = 0 := by
      have hid : 2 * (x - x⁻¹) =
          (x * x - (x * x)⁻¹) * (x + x⁻¹) - (x - x⁻¹) * (x * x + (x * x)⁻¹) := by
        field_simp; ring
      linarith
    linarith [inv_lt_one_of_one_lt₀ hx1]
  have hpinsker := abs_integral_sub_integral_le_sqrt_two_mul_klDiv (f := f) .of_discrete
    (M := 1) (fun b ↦ by cases b <;> norm_num [f]) (pi₁.klDiv_toKernel_toKernel_ne_top pi₀ ())
  rw [one_mul] at hpinsker
  have hsq : 0 < Real.sqrt (2 * (klDiv (pi₁.toKernel ()) (pi₀.toKernel ())).toReal) ^ 2 :=
    pow_pos (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hdiff_ne)) hpinsker) 2
  rw [Real.sq_sqrt (mul_nonneg zero_le_two ENNReal.toReal_nonneg)] at hsq
  simpa [pi₁, singleLoopPolicy_zero] using show 0 < (klDiv (pi₁.toKernel ())
    (pi₀.toKernel ())).toReal by linarith

end SingleLoopConsecutiveKLCounterexample

section LogRecursionCounterexample

/-- Counterexample on `S = Unit`, `A = Bool` showing that `lemma:log_recursion` (`L332-338`,
`L860-863` of `arXiv:2602.10838`), which omits `|·|` around `1 - τ * lam`, fails when
`τ * lam > 1` under all standing assumptions and step-size hypotheses (see
`norm_normalizedLogDensityBB_mdNextPolicy_le_abs` for the unconditional `|1 - τ * lam|` bound). -/
theorem exists_not_lemma_log_recursion_without_step_cond :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (_ : 0 < τ) (_ : 0 < lam)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (_ : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1) (_ : 0 < h)
      (_ : h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2))
      (_ : h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
        (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
          (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ) (n : ℕ),
      (1 - τ * lam) *
          ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).normalizedLogDensityBB‖ +
        2 * lam * ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)‖ <
      ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)).normalizedLogDensityBB‖ := by
  let P := unitConstKernel Bool; let c : BoundedBorelMap (Unit × Bool) ℝ := 0
  let γ : ℝ := 1 / 100; let τ : ℝ := 1; let h : ℝ := 1 / 100; let lam : ℝ := 2
  have ⟨hγ₀, hγ₁, hγ_pos, hτ, hlam, hh_pos⟩ :
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < τ ∧ 0 < lam ∧ 0 < h := by norm_num [γ, τ, h, lam]
  have ⟨hsmall, hh_sixth, hh_min⟩ := unit_zeroCost_smallGamma_step_bounds
  let pi₀ := unitBoolPolicy 1
  let θ₀ : EuclideanSpace ℝ (Fin 1) :=
    -((klDiv (pi₀.toKernel ()) unifBool).toReal / 9901) • unitE0
  have hθ1 := unit_zeroCost_const_theta1_eq_zero lam
  refine ⟨P, inferInstance, c, unifBool, inferInstance, unifUnitBool, inferInstance, γ, τ, h, lam,
    hγ₀, hγ₁, hγ_pos, hτ, hlam, constFeatureMap, hasBoundedFeatures_constFeatureMap,
    hasPositiveFeatureCov_constFeatureMap, isQRealizable_unit_zeroCost hγ₀ hγ₁, hsmall, hh_pos,
    hh_sixth, hh_min, θ₀, pi₀, 0, ?_⟩
  rw [hθ1, norm_zero, mul_zero, add_zero, singleLoopPolicy_zero]
  have hpi1_t : (singleLoopPolicy P c unifBool unifUnitBool γ τ h lam
      hasBoundedFeatures_constFeatureMap θ₀ pi₀ 1).normalizedLogDensity () true = -1 := by
    rw [singleLoopPolicy_succ, hθ1, singleLoopPolicy_zero,
      mdNextPolicy_normalizedLogDensity_constFeatureMap, unitBoolPolicy_normalizedLogDensity]
    norm_num [τ, lam]
  have hpt := (singleLoopPolicy P c unifBool unifUnitBool γ τ h lam
    hasBoundedFeatures_constFeatureMap θ₀ pi₀ 1).normalizedLogDensityBB.norm_coe_le_norm ((), true)
  rw [AdmissiblePolicy.normalizedLogDensityBB_apply, hpi1_t, Real.norm_eq_abs,
    abs_neg (1 : ℝ), abs_of_pos zero_lt_one] at hpt
  rw [zero_add, show (1 - τ * lam : ℝ) = -1 by norm_num [τ, lam]]
  linarith [norm_nonneg pi₀.normalizedLogDensityBB]

end LogRecursionCounterexample

section LipschitzHolderCounterexample

private theorem geomNatMeasure_real_singleton (k : ℕ) :
    geomNatMeasure.real {k} = (2⁻¹ : ℝ) ^ (k + 1) := by
  have hmeas : geomNatMeasure {k} = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
    rw [geomNatMeasure, Measure.sum_apply _ (measurableSet_singleton k)]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_single k]; · simp
    · intro j hj; simp [hj]
  rw [Measure.real, hmeas, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private noncomputable def lipschitzPot (k : ℝ) (m : ℕ) : BoundedBorelMap (Unit × ℕ) ℝ :=
  BoundedBorelMap.ofFunction
    (fun p : Unit × ℕ ↦
      if p.2 = m + 1 then Real.log (k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) else 0)
    .of_discrete
    ⟨|Real.log (k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1))|, abs_nonneg _, fun p ↦ by
      split_ifs <;> simp⟩

private noncomputable def lipschitzPolicy (k : ℝ) (m : ℕ) :
    AdmissiblePolicy Unit ℕ geomNatMeasure :=
  ⟨lipschitzPot k m⟩

private theorem add_one_lt_two_pow_add_two (m : ℕ) : (m : ℝ) + 1 < (2 : ℝ) ^ (m + 2) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]; linarith

private theorem lipschitzZ_eq {k : ℝ} (hk : 0 < k) (m : ℕ) :
    policyPartition geomNatMeasure (lipschitzPot k m) () =
      1 - (2⁻¹ : ℝ) ^ (m + 2) + k / ((m : ℝ) + 1) := by
  have harg_pos : 0 < k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1) := by positivity
  let C : ℝ := k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1) - 1
  have hexp : (fun a : ℕ ↦ Real.exp (lipschitzPot k m ((), a))) =
      fun a : ℕ ↦ 1 + ({m + 1} : Set ℕ).indicator (fun _ ↦ C) a := by
    ext a
    simp only [lipschitzPot, BoundedBorelMap.ofFunction_apply, Set.indicator_apply,
      Set.mem_singleton_iff]
    by_cases ha : a = m + 1
    · simp only [ha, ↓reduceIte, Real.exp_log harg_pos, C]; ring
    · simp [ha]
  rw [policyPartition_def, hexp,
    integral_add (integrable_const 1)
      ((integrable_const C).indicator (measurableSet_singleton (m + 1))),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_indicator_const C (measurableSet_singleton (m + 1)), smul_eq_mul,
    geomNatMeasure_real_singleton (m + 1)]
  dsimp [C]
  have hmul : (2 : ℝ) ^ (m + 2) * (2⁻¹ : ℝ) ^ (m + 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  calc 1 + (2⁻¹ : ℝ) ^ (m + 1 + 1) * (k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1) - 1)
      = 1 - (2⁻¹ : ℝ) ^ (m + 2) +
          k * ((2 : ℝ) ^ (m + 2) * (2⁻¹ : ℝ) ^ (m + 2)) / ((m : ℝ) + 1) := by
        rw [show m + 1 + 1 = m + 2 by ring]; ring
    _ = 1 - (2⁻¹ : ℝ) ^ (m + 2) + k / ((m : ℝ) + 1) := by rw [hmul, mul_one]

private theorem lipschitzPolicy_real_singleton {k : ℝ} (hk : 0 < k) (m : ℕ) :
    ((lipschitzPolicy k m).toKernel ()).real {m + 1} =
      (k / ((m : ℝ) + 1)) / policyPartition geomNatMeasure (lipschitzPot k m) () := by
  have harg_pos : 0 < k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1) := by positivity
  have hZpos : 0 < policyPartition geomNatMeasure (lipschitzPot k m) () :=
    policyPartition_pos geomNatMeasure (lipschitzPot k m) ()
  rw [Measure.real, AdmissiblePolicy.toKernel_apply, tilted_apply, lintegral_singleton]
  have hf_eq : Real.exp ((lipschitzPolicy k m).potential ((), m + 1)) =
      k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1) := by
    simp [lipschitzPolicy, lipschitzPot, Real.exp_log harg_pos]
  rw [show (∫ x : ℕ, Real.exp ((lipschitzPolicy k m).potential ((), x)) ∂geomNatMeasure) =
      policyPartition geomNatMeasure (lipschitzPot k m) () from
        (policyPartition_def geomNatMeasure (lipschitzPot k m) ()).symm,
    hf_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← Measure.real_def, geomNatMeasure_real_singleton (m + 1)]
  have hmul : (2 : ℝ) ^ (m + 2) * (2⁻¹ : ℝ) ^ (m + 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  calc k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1) /
          policyPartition geomNatMeasure (lipschitzPot k m) () * (2⁻¹ : ℝ) ^ (m + 2)
      = (k * ((2 : ℝ) ^ (m + 2) * (2⁻¹ : ℝ) ^ (m + 2)) / ((m : ℝ) + 1)) /
          policyPartition geomNatMeasure (lipschitzPot k m) () := by ring
    _ = (k / ((m : ℝ) + 1)) / policyPartition geomNatMeasure (lipschitzPot k m) () := by
        rw [hmul, mul_one]

private theorem lipschitzZ_bounds (m : ℕ) :
    1 ≤ policyPartition geomNatMeasure (lipschitzPot 1 m) () ∧
      policyPartition geomNatMeasure (lipschitzPot 1 m) () ≤
        policyPartition geomNatMeasure (lipschitzPot 2 m) () ∧
      policyPartition geomNatMeasure (lipschitzPot 2 m) () ≤ 3 := by
  have hpow : (2⁻¹ : ℝ) ^ (m + 2) ≤ 1 / ((m : ℝ) + 1) := by
    simpa [inv_pow, one_div] using inv_anti₀ (by positivity) (add_one_lt_two_pow_add_two m).le
  have hq_le1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hp_nn : 0 ≤ (2⁻¹ : ℝ) ^ (m + 2) := by positivity
  have hq_nn : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  rw [lipschitzZ_eq zero_lt_one, lipschitzZ_eq zero_lt_two,
    show (2 : ℝ) / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) by ring]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem klDiv_lipschitzPolicy_eq {k : ℝ} (hk : 0 < k) (m : ℕ) :
    (klDiv ((lipschitzPolicy k m).toKernel ()) geomNatMeasure).toReal =
      Real.log (k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) *
          ((k / ((m : ℝ) + 1)) / policyPartition geomNatMeasure (lipschitzPot k m) ()) -
        Real.log (policyPartition geomNatMeasure (lipschitzPot k m) ()) := by
  let ck := Real.log (k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1))
  let Zk := policyPartition geomNatMeasure (lipschitzPot k m) ()
  rw [(lipschitzPolicy k m).toReal_klDiv_toKernel_eq ()]
  have heq : (fun a : ℕ ↦ (lipschitzPolicy k m).logDensity () a) =
      fun a : ℕ ↦ ({m + 1} : Set ℕ).indicator (fun _ ↦ ck) a - Real.log Zk := by
    ext a; rw [(lipschitzPolicy k m).logDensity_def () a]
    simp only [lipschitzPolicy, lipschitzPot, BoundedBorelMap.ofFunction_apply,
      Set.indicator_apply, Set.mem_singleton_iff, Zk, ck]
  rw [heq, integral_sub ((integrable_const ck).indicator (measurableSet_singleton (m + 1)))
      (integrable_const (Real.log Zk)),
    integral_indicator_const ck (measurableSet_singleton (m + 1)),
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul,
    lipschitzPolicy_real_singleton hk m]
  ring

private theorem klDiv_lipschitzPolicy_pow_le {k : ℝ} (hk : 0 < k) (a : ℕ) (hka : k ≤ (2 : ℝ) ^ a)
    (m : ℕ) (hZ : 1 ≤ policyPartition geomNatMeasure (lipschitzPot k m) ()) :
    (klDiv ((lipschitzPolicy k m).toKernel ()) geomNatMeasure).toReal ≤ k * ((a : ℝ) + 2) := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have h1 : k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 2 + a) := by
    have hnum : k * (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2 + a) := by
      calc k * (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ (m + 2) := by gcongr
        _ = (2 : ℝ) ^ (m + 2 + a) := by rw [← pow_add, add_comm a]
    exact (div_le_self (by positivity : 0 ≤ k * (2 : ℝ) ^ (m + 2))
      (by linarith : 1 ≤ (m : ℝ) + 1)).trans hnum
  have hlog : Real.log (k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) ≤
      ((a : ℝ) + 2) * ((m : ℝ) + 1) := by
    calc Real.log (k * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1))
        ≤ Real.log ((2 : ℝ) ^ (m + 2 + a)) := Real.log_le_log (by positivity) h1
      _ = ((m + 2 + a : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m + 2 + a)
      _ ≤ ((m : ℝ) + 2 + a) * 1 := by push_cast; gcongr
      _ ≤ ((a : ℝ) + 2) * ((m : ℝ) + 1) := by nlinarith
  rw [klDiv_lipschitzPolicy_eq hk m]
  have hlogZ_nn : 0 ≤ Real.log (policyPartition geomNatMeasure (lipschitzPot k m) ()) :=
    Real.log_nonneg hZ
  have hprob_le : (k / ((m : ℝ) + 1)) / policyPartition geomNatMeasure (lipschitzPot k m) () ≤
      k / ((m : ℝ) + 1) := div_le_self (by positivity) hZ
  have hmul := mul_le_mul hlog hprob_le (by positivity) (by positivity)
  have hfrac : ((a : ℝ) + 2) * ((m : ℝ) + 1) * (k / ((m : ℝ) + 1)) = k * ((a : ℝ) + 2) := by
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  linarith

private theorem klDiv_lipschitzPolicy_two_one_le (m : ℕ) :
    (klDiv ((lipschitzPolicy 2 m).toKernel ()) ((lipschitzPolicy 1 m).toKernel ())).toReal ≤
      2 / ((m : ℝ) + 1) := by
  have ⟨hZ0_ge1, hZ0_le_Z1, _⟩ := lipschitzZ_bounds m
  have hZ1_ge1 : 1 ≤ policyPartition geomNatMeasure (lipschitzPot 2 m) () :=
    hZ0_ge1.trans hZ0_le_Z1
  rw [(lipschitzPolicy 2 m).toReal_klDiv_toKernel_toKernel_eq (lipschitzPolicy 1 m) ()]
  have hc_diff : Real.log (2 * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) -
      Real.log (1 * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) = Real.log 2 := by
    rw [one_mul, mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]; ring
  have heq : (fun a : ℕ ↦
      (lipschitzPolicy 2 m).logDensity () a - (lipschitzPolicy 1 m).logDensity () a) =
      fun a : ℕ ↦ ({m + 1} : Set ℕ).indicator (fun _ ↦ Real.log 2) a -
        (Real.log (policyPartition geomNatMeasure (lipschitzPot 2 m) ()) -
          Real.log (policyPartition geomNatMeasure (lipschitzPot 1 m) ())) := by
    ext a
    rw [(lipschitzPolicy 2 m).logDensity_def () a, (lipschitzPolicy 1 m).logDensity_def () a]
    simp only [lipschitzPolicy, lipschitzPot, BoundedBorelMap.ofFunction_apply,
      Set.indicator_apply, Set.mem_singleton_iff]
    by_cases ha : a = m + 1
    · simp only [ha, ↓reduceIte]; linarith [hc_diff]
    · simp only [ha, ↓reduceIte]; ring
  rw [heq,
    integral_sub ((integrable_const (Real.log 2)).indicator (measurableSet_singleton (m + 1)))
      (integrable_const _),
    integral_indicator_const (Real.log 2) (measurableSet_singleton (m + 1)),
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul,
    lipschitzPolicy_real_singleton zero_lt_two m]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlogZ_diff : 0 ≤ Real.log (policyPartition geomNatMeasure (lipschitzPot 2 m) ()) -
      Real.log (policyPartition geomNatMeasure (lipschitzPot 1 m) ()) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) hZ0_le_Z1)
  have hprob_nn :
      0 ≤ (2 / ((m : ℝ) + 1)) / policyPartition geomNatMeasure (lipschitzPot 2 m) () := by
    positivity
  have hprob_le : (2 / ((m : ℝ) + 1)) / policyPartition geomNatMeasure (lipschitzPot 2 m) () ≤
      2 / ((m : ℝ) + 1) := div_le_self (by positivity) hZ1_ge1
  nlinarith

private theorem klDiv_lipschitzPolicy_two_sub_one_ge {m : ℕ} (hm : 100 ≤ m) :
    (1 / 20 : ℝ) ≤
      (klDiv ((lipschitzPolicy 2 m).toKernel ()) geomNatMeasure).toReal -
        (klDiv ((lipschitzPolicy 1 m).toKernel ()) geomNatMeasure).toReal := by
  let Z₀ := policyPartition geomNatMeasure (lipschitzPot 1 m) ()
  let Z₁ := policyPartition geomNatMeasure (lipschitzPot 2 m) ()
  let q := 1 / ((m : ℝ) + 1); let p := (2⁻¹ : ℝ) ^ (m + 2)
  have hm_real : (100 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_le : q ≤ 1 / 101 := by
    dsimp [q]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hp_nn : 0 ≤ p := by dsimp [p]; positivity
  have hp_le : p ≤ 1 / 4 := by
    dsimp [p]; exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (by omega : 2 ≤ m + 2)).trans_eq (by norm_num)
  have hZ0_def : Z₀ = 1 - p + q := lipschitzZ_eq zero_lt_one m
  have hZ1_def : Z₁ = 1 - p + 2 * q := (lipschitzZ_eq zero_lt_two m).trans (by ring)
  have ⟨hZ0_ge1, hZ0_le_Z1, _⟩ := lipschitzZ_bounds m
  have hZ1_ge1 : 1 ≤ Z₁ := hZ0_ge1.trans hZ0_le_Z1
  have hZ0_le : Z₀ ≤ 102 / 101 := by linarith
  have hZ1_le : Z₁ ≤ 103 / 101 := by linarith
  have hc0_ge : ((m : ℝ) + 1) / 3 ≤ Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    have hlog_m : Real.log ((m : ℝ) + 1) ≤ 3 + ((m : ℝ) + 1) / 16 := by
      rw [show (m : ℝ) + 1 = 2 ^ 4 * (((m : ℝ) + 1) / 16) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < ((m : ℝ) + 1) / 16)
      push_cast; linarith
    have hc0_eq : Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) =
        ((m : ℝ) + 2) * Real.log 2 - Real.log ((m : ℝ) + 1) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [hc0_eq]
    have hmul := mul_le_mul_of_nonneg_left hlog2_ge (by positivity : 0 ≤ (m : ℝ) + 2)
    linarith
  have hqc0_ge : (1 / 3 : ℝ) ≤ q * Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hc0_ge hq_pos.le
    have heq : q * (((m : ℝ) + 1) / 3) = 1 / 3 := by
      dsimp [q]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
    linarith
  have hc1_eq : Real.log (2 * (2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) =
      Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) + Real.log 2 := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity), add_comm]
  have hdiff_kl : (klDiv ((lipschitzPolicy 2 m).toKernel ()) geomNatMeasure).toReal -
      (klDiv ((lipschitzPolicy 1 m).toKernel ()) geomNatMeasure).toReal =
      (2 * q / Z₁ - q / Z₀) * Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) +
        (2 * q / Z₁) * Real.log 2 - (Real.log Z₁ - Real.log Z₀) := by
    rw [klDiv_lipschitzPolicy_eq zero_lt_two m, klDiv_lipschitzPolicy_eq zero_lt_one m,
      one_mul, hc1_eq]
    dsimp [Z₀, Z₁, q]; ring
  have hcoeff_eq : 2 * q / Z₁ - q / Z₀ = q * (1 - p) / (Z₀ * Z₁) := by
    field_simp [(by linarith : Z₀ ≠ 0), (by linarith : Z₁ ≠ 0)]; linarith [hZ0_def, hZ1_def]
  have hcoeff_ge : (2 / 3 : ℝ) * q ≤ 2 * q / Z₁ - q / Z₀ := by
    rw [hcoeff_eq]
    have hprod_le : Z₀ * Z₁ ≤ 9 / 8 := by nlinarith
    have h1p_ge : 3 / 4 ≤ 1 - p := by linarith
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc0_nn : 0 ≤ Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) := by linarith
  have hterm1 : (2 / 9 : ℝ) ≤
      (2 * q / Z₁ - q / Z₀) * Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) := by
    have h1 : (2 / 9 : ℝ) ≤ ((2 / 3 : ℝ) * q) * Real.log ((2 : ℝ) ^ (m + 2) / ((m : ℝ) + 1)) := by
      rw [mul_assoc]; linarith [mul_le_mul_of_nonneg_left hqc0_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff_ge hc0_nn)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm2 : 0 ≤ (2 * q / Z₁) * Real.log 2 := by positivity
  have hterm3 : Real.log Z₁ - Real.log Z₀ ≤ 1 / 101 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h1 : Z₁ / Z₀ - 1 = q / Z₀ := by
      field_simp [(by linarith : Z₀ ≠ 0)]; linarith [hZ0_def, hZ1_def]
    linarith [Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < Z₁) (by linarith : 0 < Z₀)),
      div_le_self hq_pos.le hZ0_ge1]
  linarith

/-- Counterexample witnessing that the unamended statement of `thm:lipschitz_holder` (`L364-368`,
`L954-995` of `arXiv:2602.10838`), which assumes only `KL(π^n(·|s) | μ) ≤ R` without a uniform
bound on `‖l_n‖_{B_b(S×A)}`, fails on `S = Unit`, `A = ℕ`. -/
theorem exists_not_thm_lipschitz_holder_unamended :
    ∃ (P : Kernel (Unit × ℕ) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × ℕ) ℝ) (μ : Measure ℕ) (_ : IsProbabilityMeasure μ)
      (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (_ : 0 < τ)
      (R : ℝ) (_ : 0 ≤ R) (piSeq : ℕ → AdmissiblePolicy Unit ℕ μ),
      (∀ (n : ℕ) (s : Unit), (klDiv ((piSeq n).toKernel s) μ).toReal ≤ R) ∧
      ∀ α₁ > 0, ∀ α₂ > 0, ∃ n : ℕ,
        α₁ * Real.sqrt (⨆ s : Unit,
            (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal) +
          α₂ * (⨆ s : Unit,
            (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal) <
          ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq (n + 1)) -
            policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq n)‖ := by
  let P := unitConstKernel ℕ
  let c : BoundedBorelMap (Unit × ℕ) ℝ := 0
  have ⟨hγ₀, hγ₁, hγ_pos, hτ⟩ : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (0 : ℝ) < 1 := by norm_num
  let piSeq : ℕ → AdmissiblePolicy Unit ℕ geomNatMeasure := fun n ↦
    if n % 2 = 0 then lipschitzPolicy 1 (n / 2) else lipschitzPolicy 2 (n / 2)
  refine ⟨P, inferInstance, c, geomNatMeasure, inferInstance, 1 / 2, 1, hγ₀, hγ₁, hγ_pos, hτ,
    6, by norm_num, piSeq, ?_, ?_⟩
  · intro n s; dsimp [piSeq]; split_ifs
    · exact (klDiv_lipschitzPolicy_pow_le zero_lt_one 0 (by norm_num) (n / 2)
        (lipschitzZ_bounds _).1).trans (by norm_num)
    · exact (klDiv_lipschitzPolicy_pow_le zero_lt_two 1 (by norm_num) (n / 2)
        ((lipschitzZ_bounds _).1.trans (lipschitzZ_bounds _).2.1)).trans (by norm_num)
  · intro α₁ hα₁ α₂ hα₂
    obtain ⟨m, hm_ge⟩ := exists_nat_ge (max 100 ((20 * (α₁ * Real.sqrt 2 + 2 * α₂)) ^ 2))
    have hm100 : 100 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm_ge
    have hm_sq : (20 * (α₁ * Real.sqrt 2 + 2 * α₂)) ^ 2 < (m : ℝ) + 1 := by
      have : (20 * (α₁ * Real.sqrt 2 + 2 * α₂)) ^ 2 ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
      linarith
    let n : ℕ := 2 * m
    have hpi_n : piSeq n = lipschitzPolicy 1 m := by
      simp [piSeq, show n % 2 = 0 by omega, show n / 2 = m by omega]
    have hpi_succ : piSeq (n + 1) = lipschitzPolicy 2 m := by
      simp [piSeq, show (n + 1) % 2 ≠ 0 by omega, show (n + 1) / 2 = m by omega]
    have hsup_eq :
        (⨆ s : Unit, (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal) =
          (klDiv ((lipschitzPolicy 2 m).toKernel ())
            ((lipschitzPolicy 1 m).toKernel ())).toReal := by
      rw [ciSup_unique, hpi_n, hpi_succ]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hkl_le := klDiv_lipschitzPolicy_two_one_le m
    have hinv_le : 1 / ((m : ℝ) + 1) ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      have hsq : Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := by
        nlinarith [Real.sqrt_nonneg ((m : ℝ) + 1), Real.mul_self_sqrt hm1_pos.le]
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hm1_pos) hsq
    have hsqrt_gt : 20 * (α₁ * Real.sqrt 2 + 2 * α₂) < Real.sqrt ((m : ℝ) + 1) :=
      Real.lt_sqrt_of_sq_lt hm_sq
    have hdiv_lt : (α₁ * Real.sqrt 2 + 2 * α₂) / Real.sqrt ((m : ℝ) + 1) < 1 / 20 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hm1_pos) (by norm_num)]; linarith
    have hlhs_lt : α₁ * Real.sqrt (⨆ s : Unit,
          (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal) +
        α₂ * (⨆ s : Unit,
          (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal) < 1 / 20 := by
      rw [hsup_eq]
      have h1 : α₁ * Real.sqrt (klDiv ((lipschitzPolicy 2 m).toKernel ())
            ((lipschitzPolicy 1 m).toKernel ())).toReal ≤
          α₁ * (Real.sqrt 2 / Real.sqrt ((m : ℝ) + 1)) := by
        rw [← Real.sqrt_div (by norm_num)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkl_le) hα₁.le
      have h2 : α₂ * (klDiv ((lipschitzPolicy 2 m).toKernel ())
            ((lipschitzPolicy 1 m).toKernel ())).toReal ≤
          α₂ * (2 / Real.sqrt ((m : ℝ) + 1)) := by
        have h2d : 2 / ((m : ℝ) + 1) ≤ 2 / Real.sqrt ((m : ℝ) + 1) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le zero_le_two
        exact mul_le_mul_of_nonneg_left (hkl_le.trans h2d) hα₂.le
      have halg : α₁ * (Real.sqrt 2 / Real.sqrt ((m : ℝ) + 1)) +
          α₂ * (2 / Real.sqrt ((m : ℝ) + 1)) =
          (α₁ * Real.sqrt 2 + 2 * α₂) / Real.sqrt ((m : ℝ) + 1) := by ring
      linarith
    have hrhs_ge : (1 / 20 : ℝ) ≤
        ‖policyQValueBB P c geomNatMeasure (1 / 2) 1 hγ₀ hγ₁ (piSeq (n + 1)) -
          policyQValueBB P c geomNatMeasure (1 / 2) 1 hγ₀ hγ₁ (piSeq n)‖ := by
      have hpt := (policyQValueBB P c geomNatMeasure (1 / 2) 1 hγ₀ hγ₁ (piSeq (n + 1)) -
        policyQValueBB P c geomNatMeasure (1 / 2) 1 hγ₀ hγ₁ (piSeq n)).norm_coe_le_norm ((), 0)
      rw [BoundedBorelMap.sub_apply, hpi_n, hpi_succ,
        unit_zeroCost_policyQ_eq geomNatMeasure hγ₀ hγ₁ (lipschitzPolicy 2 m) ((), 0),
        unit_zeroCost_policyQ_eq geomNatMeasure hγ₀ hγ₁ (lipschitzPolicy 1 m) ((), 0)] at hpt
      rw [show (1 : ℝ) * (1 / 2) / (1 - 1 / 2) = 1 by norm_num, one_mul, one_mul] at hpt
      rw [hpi_n, hpi_succ]
      exact (klDiv_lipschitzPolicy_two_sub_one_ge hm100).trans
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hpt))
    exact ⟨n, hlhs_lt.trans_le hrhs_ge⟩

end LipschitzHolderCounterexample

section DoubleLoopValueBoundCounterexample

/-- Counterexample showing that without `τ * lam ≤ 1`, `lemma:value_bound` (`L436-442`,
`L1184-1216` of `arXiv:2602.10838`) fails on a genuine MDP under all standing assumptions and
step-size bound `0 < h < min (Γ / (2 * (1 + γ))) (1 / Γ)`. -/
theorem exists_not_lemma_value_bound_without_step_cond :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (_ : 0 < τ) (_ : 0 < lam)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (_ : 0 < h) (_ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ),
      (∀ sa : Unit × Bool, policyQValueBB P c μ γ τ hγ₀ hγ₁ pi₀ sa = linearQApprox φ θ₀ sa) ∧
      ∀ (M : ℕ → ℕ) (θPi : EuclideanSpace ℝ (Fin 1)),
        (∀ sa : Unit × Bool,
          policyQValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ 0) sa = linearQApprox φ θPi sa) →
        policyVValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ 0) () +
          (2 * Real.exp (-((M 0 : ℝ) * h * gammaConst γ φ β) / 2) / (1 - γ)) *
            ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ 0 - θPi‖ <
          policyVValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ 1) () := by
  let P := unitConstKernel Bool
  let c : BoundedBorelMap (Unit × Bool) ℝ := 0
  let γ : ℝ := 1 / 2; let τ : ℝ := 1; let h : ℝ := 1 / 100; let lam : ℝ := 1001
  have ⟨hγ₀, hγ₁, hγ_pos, hτ, hlam, hh_pos⟩ :
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < τ ∧ 0 < lam ∧ 0 < h := by norm_num [γ, τ, h, lam]
  have hh_lt := constFeatureMap_step_lt hγ₀ hγ₁ hh_pos
    (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : γ < (72 / 100 : ℝ) ^ 2))
    (by norm_num [h, γ]) (by norm_num [h])
  let pi₀ := unitBoolPolicy (1 / 100)
  let θ₀ : EuclideanSpace ℝ (Fin 1) := (klDiv (pi₀.toKernel ()) unifBool).toReal • unitE0
  have hθ₀_eq : ∀ sa : Unit × Bool,
      policyQValueBB P c unifBool γ τ hγ₀ hγ₁ pi₀ sa = linearQApprox constFeatureMap θ₀ sa := by
    intro sa
    rw [unit_zeroCost_policyQ_eq unifBool hγ₀ hγ₁ pi₀ sa, linearQApprox_def, inner_smul_left,
      RCLike.conj_to_real]
    simp only [constFeatureMap, real_inner_self_eq_norm_sq, unitE0_norm_sq, mul_one]
    rw [show τ * γ / (1 - γ) = 1 by norm_num [γ, τ], one_mul]
  refine ⟨P, inferInstance, c, unifBool, inferInstance, unifUnitBool, inferInstance, γ, τ, h, lam,
    hγ₀, hγ₁, hγ_pos, hτ, hlam, constFeatureMap, hasBoundedFeatures_constFeatureMap,
    hasPositiveFeatureCov_constFeatureMap, isQRealizable_unit_zeroCost hγ₀ hγ₁, hh_pos, hh_lt,
    θ₀, pi₀, hθ₀_eq, fun M θPi hθPi ↦ ?_⟩
  have hθPi_eq : θPi = θ₀ := by
    let z : BoundedBorelMap (Unit × Bool) ℝ := 0
    have hz : ∀ sa : Unit × Bool, z sa = linearQApprox constFeatureMap (θ₀ - θPi) sa :=
      fun sa ↦ by
        rw [linearQApprox_sub, ← hθ₀_eq sa, ← hθPi sa, doubleLoopPolicy_zero, sub_self]; rfl
    have hnorm := norm_le_inv_lambdaBeta_mul_norm_of_linearQApprox
      hasBoundedFeatures_constFeatureMap hasPositiveFeatureCov_constFeatureMap (θ₀ - θPi) z hz
    simp only [z, norm_zero, mul_zero] at hnorm
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)).symm
  rw [doubleLoopTheta_zero, hθPi_eq, sub_self, norm_zero, mul_zero, add_zero,
    doubleLoopPolicy_zero]
  have hpi₀_norm := unitBoolPolicy_normalizedLogDensity (1 / 100)
  have hkl0 : (klDiv (pi₀.toKernel ()) unifBool).toReal ≤ 1 / 100 := by
    refine pi₀.toReal_klDiv_toKernel_le_of_abs_le () fun b ↦ ?_
    rw [hpi₀_norm b]; cases b <;> norm_num
  have hV0_le : policyVValueBB P c unifBool γ τ hγ₀ hγ₁ pi₀ () ≤ 1 / 50 := by
    rw [unit_zeroCost_policyV_eq unifBool hγ₀ hγ₁ pi₀,
      show τ / (1 - γ) = 2 by norm_num [γ, τ]]; linarith
  let pi₁ := doubleLoopPolicy P c unifBool unifUnitBool γ τ h lam
    hasBoundedFeatures_constFeatureMap M θ₀ pi₀ 1
  have hpi₁_norm : ∀ b : Bool, pi₁.normalizedLogDensity () b = if b then -10 else 10 := by
    intro b
    rw [doubleLoopPolicy_normalizedLogDensity_constFeatureMap, pow_one, hpi₀_norm b]
    cases b <;> norm_num [τ, lam]
  have hpot_gap : 20 ≤ pi₁.potential ((), false) - pi₁.potential ((), true) := by
    have hf := pi₁.normalizedLogDensity_eq_potential_sub_mean () false
    have ht := pi₁.normalizedLogDensity_eq_potential_sub_mean () true
    rw [hpi₁_norm false] at hf; rw [hpi₁_norm true] at ht
    simp only [Bool.false_eq_true, ↓reduceIte] at hf ht; linarith
  have hpT_le : 1 - Real.exp (pi₁.potential ((), false)) /
      (Real.exp (pi₁.potential ((), false)) + Real.exp (pi₁.potential ((), true))) ≤
      (2⁻¹ : ℝ) ^ 20 := by
    have hpos :
        0 < Real.exp (pi₁.potential ((), false)) + Real.exp (pi₁.potential ((), true)) := by
      positivity
    have heq : 1 - Real.exp (pi₁.potential ((), false)) /
        (Real.exp (pi₁.potential ((), false)) + Real.exp (pi₁.potential ((), true))) =
        Real.exp (pi₁.potential ((), true)) /
          (Real.exp (pi₁.potential ((), true)) + Real.exp (pi₁.potential ((), false))) := by
      field_simp [hpos.ne']; ring
    rw [heq]; exact exp_div_add_le_inv_two_pow (by push_cast; linarith)
  let f : Bool → ℝ := fun b ↦ if b then -1 else 1
  have hf_unif : ∫ b : Bool, f b ∂unifBool = 0 := by rw [integral_unifBool]; norm_num [f]
  have hf_pi1 : 1 / 2 ≤ ∫ b : Bool, f b ∂(pi₁.toKernel ()) := by
    rw [integral_bool_tilted]
    have h20 : (2⁻¹ : ℝ) ^ 20 ≤ 1 / 4 := by norm_num
    simp only [f, Bool.false_eq_true, ↓reduceIte]; linarith
  have hpinsker := abs_integral_sub_integral_le_sqrt_two_mul_klDiv (f := f) .of_discrete
    (M := 1) (fun b ↦ by cases b <;> norm_num [f]) (pi₁.klDiv_toKernel_ne_top ())
  rw [hf_unif, sub_zero, one_mul] at hpinsker
  have hsqrt_ge : 1 / 2 ≤ Real.sqrt (2 * (klDiv (pi₁.toKernel ()) unifBool).toReal) :=
    hf_pi1.trans ((le_abs_self _).trans hpinsker)
  have hkl1 : (1 / 8 : ℝ) ≤ (klDiv (pi₁.toKernel ()) unifBool).toReal := by
    have hsq := pow_le_pow_left₀ (by norm_num) hsqrt_ge 2
    rw [Real.sq_sqrt (by positivity)] at hsq; linarith
  have hV1_ge : (1 / 4 : ℝ) ≤ policyVValueBB P c unifBool γ τ hγ₀ hγ₁ pi₁ () := by
    rw [unit_zeroCost_policyV_eq unifBool hγ₀ hγ₁ pi₁,
      show τ / (1 - γ) = 2 by norm_num [γ, τ]]; linarith
  change policyVValueBB P c unifBool γ τ hγ₀ hγ₁ pi₀ () < _
  linarith

end DoubleLoopValueBoundCounterexample

section ExponentialConvCounterexamples

private theorem exists_nat_exp_rate_lt {a r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hrs : 1 + 1 / 10 ≤ s / r) (b : ℝ) : ∃ n : ℕ, b * r ^ n < a * s ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (10 * (b / a))
  have hbern : 1 + (n : ℝ) * (1 / 10) ≤ (s / r) ^ n :=
    (one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 10) n).trans
      (pow_le_pow_left₀ (by norm_num) hrs n)
  have hba : b / a < (s / r) ^ n := by linarith
  have hmul : b / a * (a * r ^ n) < (s / r) ^ n * (a * r ^ n) :=
    mul_lt_mul_of_pos_right hba (by positivity)
  have hl : b / a * (a * r ^ n) = b * r ^ n := by field_simp [ha.ne']
  have hru : (s / r) ^ n * (a * r ^ n) = a * s ^ n := by
    rw [div_pow]; field_simp [(pow_pos hr n).ne']
  exact ⟨n, by linarith⟩

private theorem stateOccupancyMeasure_unit_eq (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P]
    (pi : Kernel Unit Bool) [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure Unit) [IsProbabilityMeasure ρ] :
    stateOccupancyMeasure P pi γ ρ = ρ := by
  have hprob := isProbabilityMeasure_stateOccupancyMeasure P pi hγ₀ hγ₁ ρ
  ext E _
  by_cases hmem : () ∈ E
  · have hE : E = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by cases x; exact hmem
    rw [hE, measure_univ, measure_univ]
  · have hE : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by cases x; exact hmem hx
    rw [hE, measure_empty, measure_empty]

private theorem unit_dirac_dStar_bounds {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {ξ : ℝ} (hξ_ge : 1 ≤ ξ) :
    stateOccupancyMeasure (unitConstKernel Bool)
        (optPolicy (unitConstKernel Bool) 0 unifBool γ 1 hγ₀ hγ₁ zero_lt_one).toKernel γ
        (Measure.dirac ()) ≪ Measure.dirac () ∧
      ∀ᵐ s ∂(Measure.dirac ()), ((stateOccupancyMeasure (unitConstKernel Bool)
        (optPolicy (unitConstKernel Bool) 0 unifBool γ 1 hγ₀ hγ₁ zero_lt_one).toKernel γ
          (Measure.dirac ())).rnDeriv (Measure.dirac ()) s).toReal ≤ ξ := by
  have hdStar_eq : stateOccupancyMeasure (unitConstKernel Bool)
      (optPolicy (unitConstKernel Bool) 0 unifBool γ 1 hγ₀ hγ₁ zero_lt_one).toKernel γ
      (Measure.dirac ()) = Measure.dirac () :=
    stateOccupancyMeasure_unit_eq (unitConstKernel Bool) _ hγ₀ hγ₁ (Measure.dirac ())
  refine ⟨by rw [hdStar_eq], ?_⟩
  rw [hdStar_eq]
  filter_upwards [Measure.rnDeriv_self (Measure.dirac ())] with s hs
  rw [hs]; simpa using hξ_ge

private theorem unit_doubleLoop_sub_opt_ge {γ : ℝ} (h : ℝ) {lam : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (M : ℕ → ℕ) (n : ℕ) :
    (2 / 289 : ℝ) / (1 - γ) * ((1 - lam) ^ 2) ^ n ≤
      ∫ s : Unit, policyVValueBB (unitConstKernel Bool) 0 unifBool γ 1 hγ₀ hγ₁
          (doubleLoopPolicy (unitConstKernel Bool) 0 unifBool unifUnitBool γ 1 h lam
            hasBoundedFeatures_constFeatureMap M 0 (unitBoolPolicy 1) n) s ∂(Measure.dirac ()) -
        ∫ s : Unit, policyVValueBB (unitConstKernel Bool) 0 unifBool γ 1 hγ₀ hγ₁
          (optPolicy (unitConstKernel Bool) 0 unifBool γ 1 hγ₀ hγ₁ zero_lt_one)
          s ∂(Measure.dirac ()) := by
  rw [unit_zeroCost_optValue_eq_zero hγ₀ hγ₁ zero_lt_one]
  simp only [BoundedBorelMap.zero_apply, integral_zero, sub_zero]
  rw [integral_dirac' _ () (policyVValueBB _ _ _ _ _ _ _ _).measurable.stronglyMeasurable,
    unit_zeroCost_policyV_eq unifBool hγ₀ hγ₁ _]
  have hpi_n : ∀ a : Bool, (doubleLoopPolicy (unitConstKernel Bool) 0 unifBool unifUnitBool
        γ 1 h lam hasBoundedFeatures_constFeatureMap M 0 (unitBoolPolicy 1)
          n).normalizedLogDensity () a =
      if a then (1 - lam) ^ n else -((1 - lam) ^ n) := by
    intro a
    rw [doubleLoopPolicy_normalizedLogDensity_constFeatureMap,
      unitBoolPolicy_normalizedLogDensity 1 a, one_mul]
    cases a <;> simp [mul_neg]
  have hkl := klDiv_tilted_unifBool_ge_of_abs
    ((abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hlam₁) n)).trans_le
      (pow_le_one₀ (sub_nonneg.mpr hlam₁) (sub_le_self _ hlam₀))) _ hpi_n
  rw [← pow_mul, mul_comm n 2, pow_mul] at hkl
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hkl (one_div_nonneg.mpr (sub_pos.mpr hγ₁).le))

private theorem exp_neg_quarter_mul_le (n : ℕ) :
    Real.exp (-(1 / 4 : ℝ) * (n : ℝ)) ≤ (4 / 5 : ℝ) ^ n := by
  have hexp14 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  rw [show -(1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) * (-(1 / 4 : ℝ)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hexp14 n

/-- Counterexample showing that the unamended exponential convergence rate
`exp(-min (1 / ξ) cConst * n)` of `thm:exponential_conv` (`L482-493`, `L1358-1463` of
`arXiv:2602.10838`) fails in general even when both `(1 - γ) / ξ ≤ τ * lam < 1` and
`0 ≤ τ * lam ≤ (ξ - 1) / ξ` hold alongside all standing assumptions. -/
theorem exists_not_thm_exponential_conv_unamended :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam cConst ξ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (hτ : 0 < τ)
      (_ : 0 < lam) (_ : 0 < ξ) (_ : (1 - γ) / ξ ≤ τ * lam) (_ : τ * lam ≤ (ξ - 1) / ξ)
      (_ : τ * lam < 1) (_ : 0 < h)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β)
      (_ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
      (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ) (_ : 0 < cConst)
      (M : ℕ → ℕ) (_ : ∀ n : ℕ, 1 ≤ M n)
      (_ : ∀ n : ℕ, (4 * cConst / (h * gammaConst γ φ β)) * ((n : ℝ) + 1) ≤ (M n : ℝ))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ)
      (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ),
      stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ ≪ ρ ∧
      (∀ᵐ s ∂ρ, ((stateOccupancyMeasure P
        (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ).rnDeriv ρ s).toReal ≤ ξ) ∧
      ∀ b ≥ 0, ∃ n : ℕ, b * Real.exp (-min (1 / ξ) cConst * (n : ℝ)) <
        ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) s ∂ρ -
          ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
            (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ := by
  let γ : ℝ := 9 / 10; let ξ : ℝ := 4; let lam : ℝ := 1 / 40; let h : ℝ := 1 / 1000
  have ⟨hγ₀, hγ₁, hγ_pos, hlam, hξ, hconc, hlam_ub, hτlam, hh_pos⟩ :
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < lam ∧ 0 < ξ ∧ (1 - γ) / ξ ≤ 1 * lam ∧
        1 * lam ≤ (ξ - 1) / ξ ∧ 1 * lam < 1 ∧ 0 < h := by
    norm_num [γ, ξ, lam, h]
  have hh_lt := constFeatureMap_step_lt hγ₀ hγ₁ hh_pos
    (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num [γ] : γ < (95 / 100 : ℝ) ^ 2))
    (by norm_num [h, γ]) (by norm_num [h])
  have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hasPositiveFeatureCov_constFeatureMap
  let M : ℕ → ℕ := fun n ↦
    Nat.ceil ((4 * 1 / (h * gammaConst γ constFeatureMap unifUnitBool)) * ((n : ℝ) + 1))
  have ⟨hdStar_ac, hdStar_le⟩ := unit_dirac_dStar_bounds hγ₀ hγ₁ (by norm_num [ξ] : 1 ≤ ξ)
  refine ⟨unitConstKernel Bool, inferInstance, 0, unifBool, inferInstance, unifUnitBool,
    inferInstance, γ, 1, h, lam, 1, ξ, hγ₀, hγ₁, hγ_pos, zero_lt_one, hlam, hξ, hconc, hlam_ub,
    hτlam, hh_pos, constFeatureMap, hasBoundedFeatures_constFeatureMap,
    hasPositiveFeatureCov_constFeatureMap, hh_lt, isQRealizable_unit_zeroCost hγ₀ hγ₁,
    zero_lt_one, M, fun n ↦ Nat.ceil_pos.mpr (by positivity), fun n ↦ Nat.le_ceil _, 0,
    unitBoolPolicy 1, Measure.dirac (), inferInstance, hdStar_ac, hdStar_le, fun b hb ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_exp_rate_lt (a := 20 / 289) (r := 4 / 5) (s := 1521 / 1600)
    (by norm_num) (by norm_num) (by norm_num) b
  have hexp_ub : b * Real.exp (-min (1 / ξ) 1 * (n : ℝ)) ≤ b * (4 / 5 : ℝ) ^ n := by
    rw [show min (1 / ξ) (1 : ℝ) = 1 / 4 by norm_num [ξ]]
    exact mul_le_mul_of_nonneg_left (exp_neg_quarter_mul_le n) hb
  have hlb := unit_doubleLoop_sub_opt_ge h hγ₀ hγ₁ hlam.le (by norm_num [lam]) M n
  rw [show (2 / 289 : ℝ) / (1 - γ) = 20 / 289 by norm_num [γ],
    show (1 - lam) ^ 2 = 1521 / 1600 by norm_num [lam]] at hlb
  exact ⟨n, hexp_ub.trans_lt (hn.trans_le hlb)⟩

/-- Counterexample showing that the unamended step-size condition `0 ≤ τ * lam ≤ (ξ - 1) / ξ`
(`L485` of `arXiv:2602.10838`), without the lower bound `(1 - γ) / ξ ≤ τ * lam`, is insufficient
even for the repaired exponential decay rate `exp(-min ((1 - γ) / ξ) cConst * n)`. -/
theorem exists_not_thm_exponential_conv_rate_of_small_lam :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam cConst ξ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (hτ : 0 < τ)
      (_ : 0 < lam) (_ : 0 < ξ) (_ : 0 ≤ τ * lam) (_ : τ * lam ≤ (ξ - 1) / ξ)
      (_ : τ * lam < 1) (_ : 0 < h)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β)
      (_ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
      (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ) (_ : 0 < cConst)
      (M : ℕ → ℕ) (_ : ∀ n : ℕ, 1 ≤ M n)
      (_ : ∀ n : ℕ, (4 * cConst / (h * gammaConst γ φ β)) * ((n : ℝ) + 1) ≤ (M n : ℝ))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ)
      (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ),
      stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ ≪ ρ ∧
      (∀ᵐ s ∂ρ, ((stateOccupancyMeasure P
        (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ).rnDeriv ρ s).toReal ≤ ξ) ∧
      ∀ b ≥ 0, ∃ n : ℕ, b * Real.exp (-min ((1 - γ) / ξ) cConst * (n : ℝ)) <
        ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) s ∂ρ -
          ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
            (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ := by
  let γ : ℝ := 1 / 2; let ξ : ℝ := 2; let lam : ℝ := 1 / 100; let h : ℝ := 1 / 1000
  have ⟨hγ₀, hγ₁, hγ_pos, hlam, hξ, hlam_lb, hlam_ub, hτlam, hh_pos⟩ :
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < lam ∧ 0 < ξ ∧ 0 ≤ 1 * lam ∧
        1 * lam ≤ (ξ - 1) / ξ ∧ 1 * lam < 1 ∧ 0 < h := by
    norm_num [γ, ξ, lam, h]
  have hh_lt := constFeatureMap_step_lt hγ₀ hγ₁ hh_pos
    (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num [γ] : γ < (72 / 100 : ℝ) ^ 2))
    (by norm_num [h, γ]) (by norm_num [h])
  have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hasPositiveFeatureCov_constFeatureMap
  let M : ℕ → ℕ := fun n ↦
    Nat.ceil ((4 * 1 / (h * gammaConst γ constFeatureMap unifUnitBool)) * ((n : ℝ) + 1))
  have ⟨hdStar_ac, hdStar_le⟩ := unit_dirac_dStar_bounds hγ₀ hγ₁ (by norm_num [ξ] : 1 ≤ ξ)
  refine ⟨unitConstKernel Bool, inferInstance, 0, unifBool, inferInstance, unifUnitBool,
    inferInstance, γ, 1, h, lam, 1, ξ, hγ₀, hγ₁, hγ_pos, zero_lt_one, hlam, hξ, hlam_lb, hlam_ub,
    hτlam, hh_pos, constFeatureMap, hasBoundedFeatures_constFeatureMap,
    hasPositiveFeatureCov_constFeatureMap, hh_lt, isQRealizable_unit_zeroCost hγ₀ hγ₁,
    zero_lt_one, M, fun n ↦ Nat.ceil_pos.mpr (by positivity), fun n ↦ Nat.le_ceil _, 0,
    unitBoolPolicy 1, Measure.dirac (), inferInstance, hdStar_ac, hdStar_le, fun b hb ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_exp_rate_lt (a := 4 / 289) (r := 4 / 5) (s := 9801 / 10000)
    (by norm_num) (by norm_num) (by norm_num) b
  have hexp_ub : b * Real.exp (-min ((1 - γ) / ξ) 1 * (n : ℝ)) ≤ b * (4 / 5 : ℝ) ^ n := by
    rw [show min ((1 - γ) / ξ) (1 : ℝ) = 1 / 4 by norm_num [γ, ξ]]
    exact mul_le_mul_of_nonneg_left (exp_neg_quarter_mul_le n) hb
  have hlb := unit_doubleLoop_sub_opt_ge h hγ₀ hγ₁ hlam.le (by norm_num [lam]) M n
  rw [show (2 / 289 : ℝ) / (1 - γ) = 4 / 289 by norm_num [γ],
    show (1 - lam) ^ 2 = 9801 / 10000 by norm_num [lam]] at hlb
  exact ⟨n, hexp_ub.trans_lt (hn.trans_le hlb)⟩

end ExponentialConvCounterexamples

section LinearConvLogGrowthCounterexample

/-- Counterexample on `S = Unit`, `A = Bool` showing that `thm:linear_convergence_log_growth`
(`L473-479`, `L1325-1356` of `arXiv:2602.10838`), which omits `τ * lam < 1` from
`thm:bounded_under_log_growth`, fails when `τ * lam > 1` under all standing assumptions,
step-size conditions, and logarithmic inner-step growth (`M n ≥ 1`). -/
theorem exists_not_thm_linear_convergence_log_growth_without_tau_lam :
    ∃ (P : Kernel (Unit × Bool) Unit) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Unit × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Unit × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam cConst : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (hτ : 0 < τ)
      (_ : 0 < lam) (_ : 0 < h)
      (φ : Unit × Bool → EuclideanSpace ℝ (Fin 1)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (_ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
      (_ : 0 < cConst) (M : ℕ → ℕ) (_ : ∀ n : ℕ, 1 ≤ M n)
      (_ : ∀ n : ℕ, (4 / (h * gammaConst γ φ β)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ))
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (pi₀ : AdmissiblePolicy Unit Bool μ)
      (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ),
      ∀ a ≥ 0, ∃ n : ℕ, ∃ hn : 0 < n,
        a / n <
          Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ r) s ∂ρ -
              ∫ s : Unit, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) := by
  let P := unitConstKernel Bool; let c : BoundedBorelMap (Unit × Bool) ℝ := 0
  let γ : ℝ := 1 / 2; let τ : ℝ := 1; let h : ℝ := 1 / 100; let lam : ℝ := 2
  let cConst : ℝ := 2
  have ⟨hγ₀, hγ₁, hγ_pos, hτ, hlam, hh_pos, hcConst⟩ :
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < τ ∧ 0 < lam ∧ 0 < h ∧ 0 < cConst := by
    norm_num [γ, τ, h, lam, cConst]
  have hh_lt := constFeatureMap_step_lt hγ₀ hγ₁ hh_pos
    (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num : γ < (72 / 100 : ℝ) ^ 2))
    (by norm_num [h, γ]) (by norm_num [h])
  have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hasPositiveFeatureCov_constFeatureMap
  let M : ℕ → ℕ := fun n ↦ Nat.ceil ((4 / (h * gammaConst γ constFeatureMap unifUnitBool)) *
    Real.log (cConst * ((n : ℝ) + 1)))
  have hM_pos (n : ℕ) : 1 ≤ M n := Nat.ceil_pos.mpr (mul_pos (by positivity)
    (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  let pi₀ := unitBoolPolicy 1
  refine ⟨P, inferInstance, c, unifBool, inferInstance, unifUnitBool, inferInstance, γ, τ, h,
    lam, cConst, hγ₀, hγ₁, hγ_pos, hτ, hlam, hh_pos, constFeatureMap,
    hasBoundedFeatures_constFeatureMap, hasPositiveFeatureCov_constFeatureMap,
    isQRealizable_unit_zeroCost hγ₀ hγ₁, hh_lt, hcConst, M, hM_pos, fun n ↦ Nat.le_ceil _, 0, pi₀,
    Measure.dirac (), inferInstance, fun a ha ↦ ?_⟩
  let n : ℕ := Nat.ceil (a * 289 / 4) + 1
  have hn : 0 < n := Nat.succ_pos _
  have ha_lt : a / (n : ℝ) < 4 / 289 := by
    have hceil : a * 289 / 4 ≤ (Nat.ceil (a * 289 / 4) : ℝ) := Nat.le_ceil _
    have hn_gt : a * 289 / 4 < (n : ℝ) := by dsimp [n]; push_cast; linarith
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hn) (by norm_num)]; linarith
  refine ⟨n, hn, ha_lt.trans_le (Finset.le_inf' _ _ fun r _ ↦ ?_)⟩
  rw [unit_zeroCost_optValue_eq_zero hγ₀ hγ₁ hτ]
  simp only [BoundedBorelMap.zero_apply, integral_zero, sub_zero]
  rw [integral_dirac' _ () (policyVValueBB _ _ _ _ _ _ _ _).measurable.stronglyMeasurable,
    unit_zeroCost_policyV_eq unifBool hγ₀ hγ₁ _, show τ / (1 - γ) = 2 by norm_num [γ, τ]]
  have hpi_r : ∀ b : Bool, (doubleLoopPolicy P c unifBool unifUnitBool γ τ h lam
      hasBoundedFeatures_constFeatureMap M 0 pi₀ r).normalizedLogDensity () b =
      if b then (-1 : ℝ) ^ r else -((-1 : ℝ) ^ r) := fun b ↦ by
    rw [doubleLoopPolicy_normalizedLogDensity_constFeatureMap, unitBoolPolicy_normalizedLogDensity,
      show (1 - τ * lam : ℝ) = -1 by norm_num [τ, lam]]; cases b <;> simp [mul_neg]
  have hkl := klDiv_tilted_unifBool_ge_of_abs (t := (-1 : ℝ) ^ r) (by simp [abs_pow]) _ hpi_r
  rw [show ((-1 : ℝ) ^ r) ^ 2 = 1 by rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num, mul_one]
    at hkl
  linarith

end LinearConvLogGrowthCounterexample

section JointNonDegenerateWitness

private theorem rnDeriv_le_two_of_unifBool (ν : Measure Bool) [IsProbabilityMeasure ν] :
    ν ≪ unifBool ∧ ∀ᵐ s ∂unifBool, (ν.rnDeriv unifBool s).toReal ≤ 2 := by
  have hac : ν ≪ unifBool :=
    absolutelyContinuous_of_pos_singleton unifBool
      (fun b ↦ by rw [unifBool_real_singleton b]; norm_num) ν
  refine ⟨hac, ae_of_all unifBool fun b ↦ ?_⟩
  have hsing : ν {b} = ν.rnDeriv unifBool b * unifBool {b} := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν unifBool hac]
    rw [withDensity_apply' _ _, Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul, mul_comm]
  have hrn_real : ν.real {b} = (ν.rnDeriv unifBool b).toReal * unifBool.real {b} := by
    simp only [Measure.real, hsing, ENNReal.toReal_mul]
  rw [unifBool_real_singleton b] at hrn_real
  linarith [show ν.real {b} ≤ 1 from measureReal_le_one]

/-- Single non-degenerate 2-state, 2-action MDP (`S = Bool`, `A = Bool`) jointly satisfying all
assumptions and conclusions of `thm_KL_BDD_small_gamma`, uniform-in-`(h, lam)`
`thm_single_loop_conv_small_gamma`, `thm_bounded_under_log_growth`,
`thm_linear_convergence_log_growth`, and `thm_exponential_conv`. -/
theorem exists_joint_nondegenerate_witness :
    ∃ (P : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Bool × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Bool × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam cConst ξ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (hτ : 0 < τ)
      (_ : 0 < lam) (_ : τ * lam < 1) (_ : 0 < h) (_ : 0 < cConst) (_ : 0 < ξ)
      (φ : Bool × Bool → EuclideanSpace ℝ (Fin 4)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (M : ℕ → ℕ) (θ₀ : EuclideanSpace ℝ (Fin 4)) (pi₀ : AdmissiblePolicy Bool Bool μ)
      (ρ : Measure Bool) (_ : IsProbabilityMeasure ρ),
      P (false, false) ≠ P (false, true) ∧ P (false, false) ≠ P (true, false) ∧
      c (false, false) ≠ c (true, true) ∧ θ₀ ≠ 0 ∧ pi₀.toKernel false ≠ μ ∧
      32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1 ∧
      h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
        (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
          (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) ∧
      h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β) ∧
      (∀ n : ℕ, (4 / (h * gammaConst γ φ β)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ)) ∧
      (∀ n : ℕ, (4 * cConst / (h * gammaConst γ φ β)) * ((n : ℝ) + 1) ≤ (M n : ℝ)) ∧
      (1 - γ) / ξ ≤ τ * lam ∧
      stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ ≪ ρ ∧
      (∀ᵐ s ∂ρ, ((stateOccupancyMeasure P
        (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ).rnDeriv ρ s).toReal ≤ ξ) ∧
      (∃ R₂ ≥ 0, ∀ (n : ℕ) (s : Bool),
        (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).toKernel s) μ).toReal +
          ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ≤ R₂) ∧
      (∃ C ≥ 0, ∀ {h' lam' : ℝ}, 0 < h' →
        h' ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
          (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
            (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) →
        0 < lam' → τ * lam' < 1 →
        ∀ (ρ' : Measure Bool) [IsProbabilityMeasure ρ'] {n : ℕ} (hn : 0 < n),
          Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
              (fun r ↦ ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (singleLoopPolicy P c μ β γ τ h' lam' hφ θ₀ pi₀ r) s ∂ρ' -
                ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                  (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ') ≤
            C * (1 / (lam' * n) + 1 / Real.sqrt (n * h') + lam' / h')) ∧
      (∃ R ≥ 0, ∀ (n : ℕ) (s : Bool),
        ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ n‖ +
          (klDiv ((doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n).toKernel s) μ).toReal ≤ R) ∧
      (∃ a ≥ 0, ∀ (ρ' : Measure Bool) [IsProbabilityMeasure ρ'] {n : ℕ} (hn : 0 < n),
        Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ r) s ∂ρ' -
              ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ') ≤ a / n) ∧
      (∃ b ≥ 0, ∀ n : ℕ,
        ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ n) s ∂ρ -
          ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
            (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ ≤
          b * Real.exp (-min ((1 - γ) / ξ) cConst * (n : ℝ))) := by
  let nextBool : Bool × Bool → Bool := fun p ↦ if p.1 then !p.2 else p.2
  let P : Kernel (Bool × Bool) Bool := Kernel.deterministic nextBool .of_discrete
  let cFun : Bool × Bool → ℝ :=
    fun p ↦ if p.1 then (if p.2 then 2 else 1) else (if p.2 then 0 else 1)
  let c : BoundedBorelMap (Bool × Bool) ℝ := BoundedBorelMap.ofFunction cFun .of_discrete
    ⟨2, by norm_num, by rintro ⟨_ | _, _ | _⟩ <;> norm_num [cFun]⟩
  let β : Measure (Bool × Bool) := (4⁻¹ : ℝ≥0) • Measure.count
  have hβProb : IsProbabilityMeasure β := ⟨by
    dsimp [β]; rw [show (Set.univ : Set (Bool × Bool)) = ↑(Finset.univ : Finset (Bool × Bool))
      from Finset.coe_univ.symm, Measure.count_apply_finset]
    simp [ENNReal.coe_inv, Fintype.card_prod, ENNReal.inv_mul_cancel]⟩
  let e : Bool × Bool ≃ Fin 4 :=
    { toFun := fun p ↦ ⟨(if p.1 then 2 else 0) + (if p.2 then 1 else 0), by
        cases p.1 <;> cases p.2 <;> decide⟩
      invFun := fun i ↦ (decide (i.1 ≥ 2), decide (i.1 % 2 = 1))
      left_inv := by rintro ⟨_ | _, _ | _⟩ <;> decide
      right_inv := by intro i; fin_cases i <;> decide }
  let φ : Bool × Bool → EuclideanSpace ℝ (Fin 4) :=
    fun sa ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun j ↦ if j = e sa then 1 else 0
  have hφ : HasBoundedFeatures φ := hasBoundedFeatures_iff.mpr ⟨fun _ ↦ .of_discrete, fun sa ↦ by
    have hsq : ‖φ sa‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [φ]
    nlinarith [norm_nonneg (φ sa)]⟩
  have hlinQ (θ : EuclideanSpace ℝ (Fin 4)) (sa : Bool × Bool) :
      linearQApprox φ θ sa = θ (e sa) := by
    rw [linearQApprox_def, PiLp.inner_apply]; simp [φ, RCLike.inner_apply]
  have hlamβ_eq : lambdaBeta φ β = 1 / 4 := by
    rw [lambdaBeta_def]
    have heig : ∀ i : Fin 4, (isHermitian_featureCovMatrix φ β).eigenvalues i = 1 / 4 := by
      intro i; let hB := isHermitian_featureCovMatrix φ β; let w := hB.eigenvectorBasis i
      have hinn : inner ℝ w ((featureCovMatrix φ β).toEuclideanLin w) = hB.eigenvalues i := by
        rw [hB.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
          hB.eigenvectorBasis.inner_eq_one i, mul_one]; simp
      have hw_sq : ∑ j : Fin 4, w j ^ 2 = 1 := by
        have h1 : ‖w‖ ^ 2 = 1 := by
          simpa only [real_inner_self_eq_norm_sq] using hB.eigenvectorBasis.inner_eq_one i
        simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs] using h1
      rw [← hinn, inner_toEuclideanLin_featureCovMatrix hφ β w,
        integral_fintype (Integrable.of_finite (μ := β))]
      have hβ_real (sa : Bool × Bool) : β.real {sa} = (4 : ℝ)⁻¹ := by simp [β, Measure.real]
      simp_rw [hlinQ, hβ_real, smul_eq_mul, ← Finset.mul_sum]
      rw [Fintype.sum_equiv e (fun sa ↦ w (e sa) ^ 2) (fun j ↦ w j ^ 2) fun _ ↦ rfl, hw_sq]
      norm_num
    simp_rw [heig]; exact ciInf_const
  have hβ_pos : HasPositiveFeatureCov φ β := by rw [hasPositiveFeatureCov_iff, hlamβ_eq]; norm_num
  let γ : ℝ := 1 / 10000; let τ : ℝ := 1; let h : ℝ := 1 / 100
  let lam : ℝ := 1 / 2; let cConst : ℝ := 1; let ξ : ℝ := 2
  have ⟨hγ₀, hγ₁, hγ_pos, hτ, hlam, hτlam, hh_pos, hcConst, hξ, hconc⟩ :
      0 ≤ γ ∧ γ < 1 ∧ 0 < γ ∧ 0 < τ ∧ 0 < lam ∧ τ * lam < 1 ∧ 0 < h ∧ 0 < cConst ∧ 0 < ξ ∧
        (1 - γ) / ξ ≤ τ * lam := by norm_num [γ, τ, h, lam, cConst, ξ]
  have hreal : IsQRealizable P c unifBool γ τ hγ₀ hγ₁ φ :=
    (isQRealizable_iff P c unifBool γ τ hγ₀ hγ₁ φ).mpr fun pi ↦
      ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm fun i ↦
        policyQValueBB P c unifBool γ τ hγ₀ hγ₁ pi (e.symm i), fun sa ↦ by simp [hlinQ]⟩
  have hΓ : gammaConst γ φ β = 989901 / 4000000 := by
    rw [gammaConst_def, hlamβ_eq, show γ = (1 / 100 : ℝ) ^ 2 by norm_num [γ],
      Real.sqrt_sq (by norm_num)]; norm_num [γ]
  have h_small_gamma : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1 := by rw [hΓ]; norm_num [γ]
  have hh₁_single : h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
      (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
        (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) := by rw [hΓ]; norm_num [γ, h]
  have hh₁_double : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β) := by
    rw [hΓ]; norm_num [γ, h]
  let M : ℕ → ℕ := fun n ↦ 10 ^ 6 * (n + 1)
  have hM_lin : ∀ n : ℕ, (4 * cConst / (h * gammaConst γ φ β)) * ((n : ℝ) + 1) ≤ (M n : ℝ) := by
    intro n
    have hc_le : 4 * cConst / (h * gammaConst γ φ β) ≤ (10 ^ 6 : ℝ) := by
      rw [hΓ]; norm_num [cConst, h]
    exact (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_eq
      (by dsimp [M]; push_cast; ring)
  have hM_log : ∀ n : ℕ,
      (4 / (h * gammaConst γ φ β)) * Real.log (cConst * ((n : ℝ) + 1)) ≤ (M n : ℝ) := by
    intro n
    have hlog : Real.log (cConst * ((n : ℝ) + 1)) ≤ cConst * ((n : ℝ) + 1) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
    have hΓ_pos := gammaConst_pos hγ₀ hγ₁ hβ_pos
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4 / (h * gammaConst γ φ β))
    exact (h1.trans_eq (by ring)).trans (hM_lin n)
  let θ₀ : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm fun _ ↦ 1
  let pot0 : BoundedBorelMap (Bool × Bool) ℝ := BoundedBorelMap.ofFunction
    (fun p : Bool × Bool ↦ if p.2 then (1 : ℝ) else -1) .of_discrete
    ⟨1, zero_le_one, fun p ↦ by cases p.2 <;> norm_num⟩
  let pi₀ : AdmissiblePolicy Bool Bool unifBool := ⟨pot0⟩
  have hP_ne1 : P (false, false) ≠ P (false, true) := fun heq ↦ by
    simpa [P, nextBool, Kernel.deterministic_apply] using
      congrArg (fun m : Measure Bool ↦ m {false}) heq
  have hP_ne2 : P (false, false) ≠ P (true, false) := fun heq ↦ by
    simpa [P, nextBool, Kernel.deterministic_apply] using
      congrArg (fun m : Measure Bool ↦ m {false}) heq
  have hc_ne : c (false, false) ≠ c (true, true) := by norm_num [c, cFun]
  have hθ₀_ne : θ₀ ≠ 0 := fun heq ↦ by
    simpa [θ₀] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) heq
  have hpi₀_ne : pi₀.toKernel false ≠ unifBool := fun heq ↦ by
    have h0 := congrArg (fun m : Measure Bool ↦ ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂m) heq
    rw [integral_bool_tilted, integral_unifBool] at h0
    simp only [Bool.false_eq_true, ↓reduceIte, pi₀, pot0, BoundedBorelMap.ofFunction_apply] at h0
    have hpos : 0 < Real.exp (-1 : ℝ) + Real.exp 1 := by positivity
    have heq' : Real.exp (-1 : ℝ) = Real.exp 1 := by field_simp [hpos.ne'] at h0; linarith
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  let dStar := stateOccupancyMeasure P (optPolicy P c unifBool γ τ hγ₀ hγ₁ hτ).toKernel γ unifBool
  have ⟨hdStar_ac, hdStar_le⟩ := @rnDeriv_le_two_of_unifBool dStar
    (isProbabilityMeasure_stateOccupancyMeasure P _ hγ₀ hγ₁ unifBool)
  refine ⟨P, inferInstance, c, unifBool, inferInstance, β, hβProb, γ, τ, h, lam, cConst, ξ,
    hγ₀, hγ₁, hγ_pos, hτ, hlam, hτlam, hh_pos, hcConst, hξ, φ, hφ, hβ_pos, hreal, M, θ₀, pi₀,
    unifBool, inferInstance, hP_ne1, hP_ne2, hc_ne, hθ₀_ne, hpi₀_ne, h_small_gamma, hh₁_single,
    hh₁_double, hM_log, hM_lin, hconc, hdStar_ac, hdStar_le, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm_KL_BDD_small_gamma P c unifBool β hγ₀ hγ₁ hτ hlam hτlam hφ hβ_pos h_small_gamma
      hh_pos hh₁_single θ₀ pi₀
  · exact thm_single_loop_conv_small_gamma P c unifBool β hγ₀ hγ₁ hτ hφ hβ_pos hreal
      h_small_gamma θ₀ pi₀
  · exact thm_bounded_under_log_growth P c unifBool β hγ₀ hγ₁ hτ hlam hτlam hh_pos hφ hβ_pos
      hh₁_double hreal hcConst M hM_log θ₀ pi₀
  · exact thm_linear_convergence_log_growth P c unifBool β hγ₀ hγ₁ hτ hlam hτlam hh_pos hφ hβ_pos
      (lt_of_lt_of_le hh₁_double (min_le_left _ _)) hreal hcConst M hM_log θ₀ pi₀
  · exact thm_exponential_conv P c unifBool β hγ₀ hγ₁ hτ hlam hξ hconc hτlam hh_pos hφ hβ_pos
      (lt_of_lt_of_le hh₁_double (min_le_left _ _)) hreal hcConst M hM_lin θ₀ pi₀ unifBool
      hdStar_ac hdStar_le

end JointNonDegenerateWitness

end ErrataScope

end Papers.arxiv_2602_10838
