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

public import Papers.arxiv_2602_10838.DoubleLoop

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Algorithm 2 Counterexample to Unamended `thm:main_up_to_errors` (`arXiv:2602.10838`)

Constructs a concrete 2-state, 2-action deterministic MDP (`S = Bool`, `A = Bool`) with actual
Algorithm 2 (`doubleLoopPolicy`, `doubleLoopTheta`) iterates satisfying all standing assumptions
(`as:e_value`, `as:bounded_phi`, `as:linearmdp`), step-size bounds (`0 < τ * lam < 1`,
`0 < h < min (Γ / (2 * (1 + γ))) (1 / Γ)`), and positive inner-loop counts (`∀ k, 1 ≤ M k`),
refuting the literal unamended inequality of `thm:main_up_to_errors` (`L692-698`, `L742`) that
writes `V^0(ρ) - V^*(ρ)` in place of `V^0(d_ρ^{π^*}) - V^*(d_ρ^{π^*})` with
`c(γ) = max 1 (2 / (1 - γ))`.

## Main declarations

* `Papers.arxiv_2602_10838.exists_not_thm_main_up_to_errors_unamended_doubleLoop`: full
  Algorithm 2 counterexample to literal unamended `thm:main_up_to_errors`.

## Source correspondence

* `arxiv_11_02-3.tex`: Appendix B (`thm:main_up_to_errors`,
  `L692-698`, `L742`, `L747`).

## Formalization Notes

See `README.md#formalization-notes` item 3.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2602_10838

section MainUpToErrorsDoubleLoopCounterexample

private noncomputable def unifBoolMain : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.count

private local instance instIsProbabilityMeasureUnifBoolMain :
    IsProbabilityMeasure unifBoolMain :=
  ⟨by
    dsimp [unifBoolMain]
    rw [show (Set.univ : Set Bool) = ↑(Finset.univ : Finset Bool) from Finset.coe_univ.symm,
      Measure.count_apply_finset]
    simp [ENNReal.coe_inv, ENNReal.inv_mul_cancel]⟩

private theorem unifBoolMain_real_singleton (b : Bool) : unifBoolMain.real {b} = 2⁻¹ := by
  simp [unifBoolMain, Measure.real]

private theorem integral_bool_tilted_main (pi : AdmissiblePolicy Bool Bool unifBoolMain)
    (s : Bool) (g : Bool → ℝ) :
    ∫ a : Bool, g a ∂(pi.toKernel s) =
      (Real.exp (pi.potential (s, false)) /
          (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) * g false +
      (Real.exp (pi.potential (s, true)) /
          (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))) * g true := by
  have hunif (h : Bool → ℝ) : ∫ a : Bool, h a ∂unifBoolMain = (h false + h true) / 2 := by
    rw [integral_fintype (Integrable.of_finite (μ := unifBoolMain)), Fintype.sum_bool]
    simp [unifBoolMain_real_singleton, smul_eq_mul]; ring
  rw [AdmissiblePolicy.toKernel_apply, integral_tilted, hunif, hunif]; simp only [smul_eq_mul]
  have hpos : 0 < Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)) := by
    positivity
  field_simp [hpos.ne']

private theorem exp_div_add_le_inv_two_pow_main {a b : ℝ} {n : ℕ} (h : (n : ℝ) ≤ b - a) :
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

private def nextBoolMain (p : Bool × Bool) : Bool := if p.1 then true else !p.2

private noncomputable def kernelMain : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic nextBoolMain .of_discrete

private local instance instIsMarkovKernelMain : IsMarkovKernel kernelMain := by
  dsimp [kernelMain]; infer_instance

private theorem integral_kernelMain (f : Bool → ℝ) (sa : Bool × Bool) :
    ∫ s', f s' ∂(kernelMain sa) = f (nextBoolMain sa) := by
  simp [kernelMain, Kernel.deterministic_apply,
    integral_dirac' _ _ Measurable.of_discrete.stronglyMeasurable]

private def costFunMain (p : Bool × Bool) : ℝ :=
  if p.1 then (if p.2 then 10 ^ 10 else 0) else (if p.2 then 1 else 0)

private noncomputable def costMain : BoundedBorelMap (Bool × Bool) ℝ :=
  BoundedBorelMap.ofFunction costFunMain .of_discrete
    ⟨10 ^ 10, by positivity, by rintro ⟨_ | _, _ | _⟩ <;> norm_num [costFunMain]⟩

private noncomputable def betaMain : Measure (Bool × Bool) := (4⁻¹ : ℝ≥0) • Measure.count

private local instance instIsProbabilityMeasureBetaMain : IsProbabilityMeasure betaMain :=
  ⟨by
    dsimp [betaMain]
    rw [show (Set.univ : Set (Bool × Bool)) = ↑(Finset.univ : Finset (Bool × Bool)) from
      Finset.coe_univ.symm, Measure.count_apply_finset]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_inv,
      ENNReal.coe_ofNat, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.reduceMul,
      Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private def equivMain : Bool × Bool ≃ Fin 4 where
  toFun p := ⟨(if p.1 then 2 else 0) + (if p.2 then 1 else 0), by
    cases p.1 <;> cases p.2 <;> decide⟩
  invFun i := (decide (i.1 ≥ 2), decide (i.1 % 2 = 1))
  left_inv := by rintro ⟨_ | _, _ | _⟩ <;> decide
  right_inv := by intro i; fin_cases i <;> decide

private noncomputable def phiMain (sa : Bool × Bool) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun j ↦ if j = equivMain sa then 1 else 0

private theorem hasBoundedFeatures_phiMain : HasBoundedFeatures phiMain :=
  hasBoundedFeatures_iff.mpr ⟨fun _ ↦ .of_discrete, fun sa ↦ by
    have hsq : ‖phiMain sa‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [phiMain]
    nlinarith [norm_nonneg (phiMain sa)]⟩

private theorem linearQApprox_phiMain (θ : EuclideanSpace ℝ (Fin 4)) (sa : Bool × Bool) :
    linearQApprox phiMain θ sa = θ (equivMain sa) := by
  rw [linearQApprox_def, PiLp.inner_apply]; simp [phiMain, RCLike.inner_apply]

private theorem lambdaBeta_phiMain : lambdaBeta phiMain betaMain = 1 / 4 := by
  rw [lambdaBeta_def]
  have heig : ∀ i : Fin 4,
      (isHermitian_featureCovMatrix phiMain betaMain).eigenvalues i = 1 / 4 := by
    intro i
    let hB := isHermitian_featureCovMatrix phiMain betaMain
    let w := hB.eigenvectorBasis i
    have hinn : inner ℝ w ((featureCovMatrix phiMain betaMain).toEuclideanLin w) =
        hB.eigenvalues i := by
      rw [hB.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
        hB.eigenvectorBasis.inner_eq_one i, mul_one]; simp
    have hw_sq : ∑ j : Fin 4, w j ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by
        simpa only [real_inner_self_eq_norm_sq] using hB.eigenvectorBasis.inner_eq_one i
      simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs] using h1
    rw [← hinn, inner_toEuclideanLin_featureCovMatrix hasBoundedFeatures_phiMain betaMain w,
      integral_fintype (Integrable.of_finite (μ := betaMain))]
    have hβ_real (sa : Bool × Bool) : betaMain.real {sa} = (4 : ℝ)⁻¹ := by
      simp [betaMain, Measure.real]
    simp_rw [linearQApprox_phiMain, hβ_real, smul_eq_mul, ← Finset.mul_sum]
    rw [Fintype.sum_equiv equivMain (fun sa ↦ w (equivMain sa) ^ 2) (fun j ↦ w j ^ 2)
        fun _ ↦ rfl, hw_sq]
    norm_num
  simp_rw [heig]; exact ciInf_const

private theorem hasPositiveFeatureCov_phiMain : HasPositiveFeatureCov phiMain betaMain := by
  rw [hasPositiveFeatureCov_iff, lambdaBeta_phiMain]; norm_num

private noncomputable def gammaMain : ℝ := 1 / 2
private noncomputable def tauMain : ℝ := 1 / 10 ^ 10
private noncomputable def hStepMain : ℝ := 1 / 1000
private noncomputable def lamMain : ℝ := 1000
private def mStepsMain : ℕ → ℕ := fun _ ↦ 10 ^ 8

private theorem gammaMain_nonneg : 0 ≤ gammaMain := by norm_num [gammaMain]
private theorem gammaMain_lt_one : gammaMain < 1 := by norm_num [gammaMain]
private theorem gammaMain_pos : 0 < gammaMain := by norm_num [gammaMain]
private theorem tauMain_pos : 0 < tauMain := by norm_num [tauMain]
private theorem lamMain_pos : 0 < lamMain := by norm_num [lamMain]
private theorem tau_mul_lamMain_lt_one : tauMain * lamMain < 1 := by norm_num [tauMain, lamMain]
private theorem hStepMain_pos : 0 < hStepMain := by norm_num [hStepMain]

private theorem gammaConst_main_lb : (7 / 200 : ℝ) < gammaConst gammaMain phiMain betaMain := by
  rw [gammaConst_def, lambdaBeta_phiMain]
  have hsqrt : Real.sqrt gammaMain < 72 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [gammaMain])
  have h1 : (1 - gammaMain : ℝ) = 1 / 2 := by norm_num [gammaMain]
  rw [h1]; linarith

private theorem gammaConst_main_ub : gammaConst gammaMain phiMain betaMain ≤ 1 / 8 := by
  rw [gammaConst_def, lambdaBeta_phiMain]
  have hsqrt : 0 ≤ Real.sqrt gammaMain := Real.sqrt_nonneg gammaMain
  have h1 : (1 - gammaMain : ℝ) = 1 / 2 := by norm_num [gammaMain]
  rw [h1]; linarith

private theorem hStepMain_lt :
    hStepMain < min (gammaConst gammaMain phiMain betaMain / (2 * (1 + gammaMain)))
      (1 / gammaConst gammaMain phiMain betaMain) := by
  have hlb := gammaConst_main_lb; have hub := gammaConst_main_ub
  rw [lt_min_iff]; constructor
  · have h2 : (2 * (1 + gammaMain) : ℝ) = 3 := by norm_num [gammaMain]
    rw [h2, lt_div_iff₀ (by norm_num)]; norm_num [hStepMain]; linarith
  · rw [lt_div_iff₀ (by linarith)]; norm_num [hStepMain]; linarith

private theorem isQRealizable_main :
    IsQRealizable kernelMain costMain unifBoolMain gammaMain tauMain
      gammaMain_nonneg gammaMain_lt_one phiMain :=
  (isQRealizable_iff kernelMain costMain unifBoolMain gammaMain tauMain
      gammaMain_nonneg gammaMain_lt_one phiMain).mpr fun pi ↦
    ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm fun i ↦
      policyQValueBB kernelMain costMain unifBoolMain gammaMain tauMain
        gammaMain_nonneg gammaMain_lt_one pi (equivMain.symm i),
      fun sa ↦ by simp [linearQApprox_phiMain]⟩

private noncomputable def pot0Main : BoundedBorelMap (Bool × Bool) ℝ :=
  BoundedBorelMap.ofFunction
    (fun p ↦ if p.1 then 0 else if p.2 then 50 else -50) .of_discrete
    ⟨50, by norm_num, by rintro ⟨_ | _, _ | _⟩ <;> norm_num⟩

private noncomputable def pi0Main : AdmissiblePolicy Bool Bool unifBoolMain := ⟨pot0Main⟩

private noncomputable def piSeqMain : ℕ → AdmissiblePolicy Bool Bool unifBoolMain :=
  doubleLoopPolicy kernelMain costMain unifBoolMain betaMain gammaMain tauMain hStepMain lamMain
    hasBoundedFeatures_phiMain mStepsMain 0 pi0Main

private noncomputable def thetaSeqMain : ℕ → EuclideanSpace ℝ (Fin 4) :=
  doubleLoopTheta kernelMain costMain unifBoolMain betaMain gammaMain tauMain hStepMain lamMain
    hasBoundedFeatures_phiMain mStepsMain 0 pi0Main

private noncomputable def vFunMain (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    BoundedBorelMap Bool ℝ :=
  policyVValueBB kernelMain costMain unifBoolMain gammaMain tauMain
    gammaMain_nonneg gammaMain_lt_one pi

private noncomputable def qFunMain (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    BoundedBorelMap (Bool × Bool) ℝ :=
  policyQValueBB kernelMain costMain unifBoolMain gammaMain tauMain
    gammaMain_nonneg gammaMain_lt_one pi

private noncomputable def thetaPiFnMain (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm fun i ↦ qFunMain pi (equivMain.symm i)

private theorem qFunMain_eq_linear (pi : AdmissiblePolicy Bool Bool unifBoolMain)
    (sa : Bool × Bool) :
    qFunMain pi sa = linearQApprox phiMain (thetaPiFnMain pi) sa := by
  simp [thetaPiFnMain, linearQApprox_phiMain]

private noncomputable def pFalseMain (pi : AdmissiblePolicy Bool Bool unifBoolMain) (s : Bool) :
    ℝ :=
  Real.exp (pi.potential (s, false)) /
    (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)))

private theorem pFalseMain_bounds (pi : AdmissiblePolicy Bool Bool unifBoolMain) (s : Bool) :
    0 ≤ pFalseMain pi s ∧ pFalseMain pi s ≤ 1 :=
  ⟨div_nonneg (Real.exp_pos _).le (by positivity),
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)⟩

private theorem one_sub_pFalseMain (pi : AdmissiblePolicy Bool Bool unifBoolMain) (s : Bool) :
    1 - pFalseMain pi s = Real.exp (pi.potential (s, true)) /
      (Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true))) := by
  have hpos : 0 < Real.exp (pi.potential (s, false)) + Real.exp (pi.potential (s, true)) := by
    positivity
  dsimp [pFalseMain]; field_simp [hpos.ne']; ring

private theorem kl_tau_bounds_main (pi : AdmissiblePolicy Bool Bool unifBoolMain) (s : Bool) :
    0 ≤ tauMain * (klDiv (pi.toKernel s) unifBoolMain).toReal ∧
      tauMain * (klDiv (pi.toKernel s) unifBoolMain).toReal ≤ tauMain := by
  have h1 := toReal_klDiv_le_log_card_of_uniform
    (fun b ↦ by simpa using unifBoolMain_real_singleton b) (pi.toKernel s)
  rw [Fintype.card_bool, Nat.cast_two] at h1
  have hle1 : (klDiv (pi.toKernel s) unifBoolMain).toReal ≤ 1 :=
    h1.trans ((Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num))
  exact ⟨mul_nonneg tauMain_pos.le ENNReal.toReal_nonneg,
    (mul_le_mul_of_nonneg_left hle1 tauMain_pos.le).trans_eq (mul_one _)⟩

private theorem qFunMain_eq (pi : AdmissiblePolicy Bool Bool unifBoolMain) (s a : Bool) :
    qFunMain pi (s, a) = costMain (s, a) + (1 / 2) * vFunMain pi (nextBoolMain (s, a)) := by
  rw [qFunMain, policyQValueBB_eq_qFromVFun, qFromVFun_def, integral_kernelMain]; rfl

private theorem vFunMain_false_eq (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    vFunMain pi false = pFalseMain pi false * ((1 / 2) * vFunMain pi true) +
      (1 - pFalseMain pi false) * (1 + (1 / 2) * vFunMain pi false) +
      tauMain * (klDiv (pi.toKernel false) unifBoolMain).toReal := by
  have heq := policyVValueBB_apply kernelMain costMain unifBoolMain gammaMain tauMain
    gammaMain_nonneg gammaMain_lt_one pi false
  rw [policyBellmanVFun_def, integral_add .of_finite .of_finite, integral_const_mul] at heq
  simp_rw [integral_kernelMain, integral_bool_tilted_main] at heq
  have hc00 : costMain (false, false) = 0 := by norm_num [costMain, costFunMain]
  have hc01 : costMain (false, true) = 1 := by norm_num [costMain, costFunMain]
  have hnb00 : nextBoolMain (false, false) = true := rfl
  have hnb01 : nextBoolMain (false, true) = false := rfl
  rw [hc00, hc01, hnb00, hnb01] at heq
  have hpos : 0 < Real.exp (pi.potential (false, false)) +
      Real.exp (pi.potential (false, true)) := by positivity
  dsimp only [vFunMain, pFalseMain, gammaMain] at heq ⊢
  conv_lhs => rw [heq]
  field_simp [hpos.ne']; ring

private theorem vFunMain_true_eq (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    vFunMain pi true = (1 / 2) * vFunMain pi true + (1 - pFalseMain pi true) * 10 ^ 10 +
      tauMain * (klDiv (pi.toKernel true) unifBoolMain).toReal := by
  have heq := policyVValueBB_apply kernelMain costMain unifBoolMain gammaMain tauMain
    gammaMain_nonneg gammaMain_lt_one pi true
  rw [policyBellmanVFun_def, integral_add .of_finite .of_finite, integral_const_mul] at heq
  simp_rw [integral_kernelMain, integral_bool_tilted_main] at heq
  have hc10 : costMain (true, false) = 0 := by norm_num [costMain, costFunMain]
  have hc11 : costMain (true, true) = 10 ^ 10 := by norm_num [costMain, costFunMain]
  have hnb10 : nextBoolMain (true, false) = true := rfl
  have hnb11 : nextBoolMain (true, true) = true := rfl
  rw [hc10, hc11, hnb10, hnb11] at heq
  have hpos : 0 < Real.exp (pi.potential (true, false)) +
      Real.exp (pi.potential (true, true)) := by positivity
  dsimp only [vFunMain, pFalseMain, gammaMain] at heq ⊢
  conv_lhs => rw [heq]
  field_simp [hpos.ne']; ring

private theorem vFunMain_true_bounds (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    0 ≤ vFunMain pi true ∧ vFunMain pi true ≤ 2 * 10 ^ 10 + 1 := by
  have ⟨hkl0, hkl1⟩ := kl_tau_bounds_main pi true; have hp := pFalseMain_bounds pi true
  have heq := vFunMain_true_eq pi; dsimp only [tauMain] at heq hkl0 hkl1
  exact ⟨by nlinarith, by nlinarith⟩

private theorem vFunMain_false_bounds (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    0 ≤ vFunMain pi false ∧ vFunMain pi false ≤ 2 * 10 ^ 10 + 5 := by
  have hp := pFalseMain_bounds pi false; have ht := vFunMain_true_bounds pi
  have ⟨hkl0, hkl1⟩ := kl_tau_bounds_main pi false; have heq := vFunMain_false_eq pi
  dsimp only [tauMain] at heq hkl0 hkl1
  have hcoeff : (1 / 2 : ℝ) ≤ 1 - (1 - pFalseMain pi false) * (1 / 2) := by linarith
  have hmul : (1 - (1 - pFalseMain pi false) * (1 / 2)) * vFunMain pi false =
      pFalseMain pi false * ((1 / 2) * vFunMain pi true) + (1 - pFalseMain pi false) +
      (1 / 10 ^ 10 : ℝ) * (klDiv (pi.toKernel false) unifBoolMain).toReal := by linarith
  exact ⟨by nlinarith [mul_nonneg hp.1 ht.1], by nlinarith [mul_le_mul_of_nonneg_left ht.2 hp.1]⟩

private theorem thetaPiFnMain_norm_le (pi : AdmissiblePolicy Bool Bool unifBoolMain) :
    ‖thetaPiFnMain pi‖ ≤ 6 * 10 ^ 10 := by
  have hq (sa : Bool × Bool) : |qFunMain pi sa| ≤ 3 * 10 ^ 10 := by
    rcases sa with ⟨s, a⟩
    rw [qFunMain_eq]
    have hcb : 0 ≤ costMain (s, a) ∧ costMain (s, a) ≤ 10 ^ 10 := by
      cases s <;> cases a <;> norm_num [costMain, costFunMain]
    have hvb : 0 ≤ vFunMain pi (nextBoolMain (s, a)) ∧
        vFunMain pi (nextBoolMain (s, a)) ≤ 2 * 10 ^ 10 + 5 := by
      cases nextBoolMain (s, a)
      · exact vFunMain_false_bounds pi
      · exact ⟨(vFunMain_true_bounds pi).1, by linarith [(vFunMain_true_bounds pi).2]⟩
    rw [abs_le]; constructor <;> linarith
  have hsq : ‖thetaPiFnMain pi‖ ^ 2 ≤ (6 * 10 ^ 10 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : Fin 4, ‖(thetaPiFnMain pi) i‖ ^ 2 ≤ ∑ _ : Fin 4, (3 * 10 ^ 10 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hq (equivMain.symm i)) 2
    calc ∑ i : Fin 4, ‖(thetaPiFnMain pi) i‖ ^ 2 ≤ ∑ _ : Fin 4, (3 * 10 ^ 10 : ℝ) ^ 2 := hsum
      _ = (6 * 10 ^ 10 : ℝ) ^ 2 := by norm_num
  nlinarith [norm_nonneg (thetaPiFnMain pi)]

private theorem thetaSeqMain_err_and_norm (k : ℕ) :
    ‖thetaSeqMain k‖ ≤ 7 * 10 ^ 10 ∧ ‖thetaSeqMain (k + 1) - thetaPiFnMain (piSeqMain k)‖ ≤
      1 / 10 ^ 15 := by
  have hexp_small (m : ℕ) :
      Real.exp (-((mStepsMain m : ℝ) * hStepMain * gammaConst gammaMain phiMain betaMain) / 2) ≤
        1 / 10 ^ 30 := by
    have harg : (100 : ℝ) ≤
        ((mStepsMain m : ℝ) * hStepMain * gammaConst gammaMain phiMain betaMain) / 2 := by
      have hlb := gammaConst_main_lb
      dsimp only [mStepsMain, hStepMain]; push_cast; linarith
    have h2pow : (2 : ℝ) ^ (100 : ℕ) ≤
        Real.exp (((mStepsMain m : ℝ) * hStepMain * gammaConst gammaMain phiMain betaMain) / 2) :=
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 100 :
        (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ)).trans
        (by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr (by push_cast; exact harg))
    rw [neg_div, Real.exp_neg]
    exact (inv_anti₀ (by positivity) h2pow).trans (by norm_num)
  have hstep_err (m : ℕ) (hm : ‖thetaSeqMain m‖ ≤ 7 * 10 ^ 10) :
      ‖thetaSeqMain (m + 1) - thetaPiFnMain (piSeqMain m)‖ ≤ 1 / 10 ^ 15 := by
    have hconv := thm_inner_convergence_norm kernelMain costMain unifBoolMain betaMain
      gammaMain_nonneg gammaMain_lt_one hStepMain_pos hasBoundedFeatures_phiMain
      hasPositiveFeatureCov_phiMain hStepMain_lt mStepsMain 0 pi0Main m
      (thetaPiFnMain (piSeqMain m)) (qFunMain_eq_linear (piSeqMain m))
    have hdiff : ‖thetaSeqMain m - thetaPiFnMain (piSeqMain m)‖ ≤ 13 * 10 ^ 10 :=
      (norm_sub_le _ _).trans (by linarith [thetaPiFnMain_norm_le (piSeqMain m)])
    exact hconv.trans ((mul_le_mul (hexp_small m) hdiff (norm_nonneg _) (by positivity)).trans
      (by norm_num))
  have hnorm : ∀ m : ℕ, ‖thetaSeqMain m‖ ≤ 7 * 10 ^ 10 := by
    intro m; induction m with
    | zero => simp [thetaSeqMain, doubleLoopTheta_zero]
    | succ m ih =>
      have herr := hstep_err m ih
      have htri : ‖thetaSeqMain (m + 1)‖ ≤
          ‖thetaSeqMain (m + 1) - thetaPiFnMain (piSeqMain m)‖ +
            ‖thetaPiFnMain (piSeqMain m)‖ := by
        simpa using norm_add_le (thetaSeqMain (m + 1) - thetaPiFnMain (piSeqMain m))
          (thetaPiFnMain (piSeqMain m))
      linarith [thetaPiFnMain_norm_le (piSeqMain m)]
  exact ⟨hnorm k, hstep_err k (hnorm k)⟩

private theorem vFunMain_false_of_gap (pi : AdmissiblePolicy Bool Bool unifBoolMain)
    (hgap : 100 ≤ pi.potential (false, true) - pi.potential (false, false)) :
    99 / 100 ≤ vFunMain pi false ∧ vFunMain pi false ≤ 201 / 100 := by
  have hp : pFalseMain pi false ≤ (2⁻¹ : ℝ) ^ 100 := exp_div_add_le_inv_two_pow_main hgap
  have ⟨hp0, hp1⟩ := pFalseMain_bounds pi false; have ⟨hkl0, hkl1⟩ := kl_tau_bounds_main pi false
  have ⟨ht0, ht1⟩ := vFunMain_true_bounds pi; have hf0 := (vFunMain_false_bounds pi).1
  have heq := vFunMain_false_eq pi; dsimp only [tauMain] at heq hkl0 hkl1
  have h1 : pFalseMain pi false * ((1 / 2) * vFunMain pi true) ≤ 1 / 1000 :=
    (mul_le_mul hp (by linarith : (1 / 2) * vFunMain pi true ≤ (1 / 2) * (2 * 10 ^ 10 + 1))
      (by linarith) (by positivity)).trans (by norm_num)
  have h2 : (1 - pFalseMain pi false) * (1 + (1 / 2) * vFunMain pi false) ≤
      1 + (1 / 2) * vFunMain pi false := by nlinarith
  have h3 : 1 - (1 : ℝ) / 1000 ≤
      (1 - pFalseMain pi false) * (1 + (1 / 2) * vFunMain pi false) :=
    (by norm_num : 1 - (1 : ℝ) / 1000 ≤ (1 - (2⁻¹ : ℝ) ^ 100) * 1).trans
      (mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith))
  have h0 : 0 ≤ pFalseMain pi false * ((1 / 2) * vFunMain pi true) :=
    mul_nonneg hp0 (by linarith)
  exact ⟨by linarith only [heq, h0, h3, hkl0], by linarith only [heq, h1, h2, hkl1]⟩

private noncomputable def optPiMain : AdmissiblePolicy Bool Bool unifBoolMain :=
  optPolicy kernelMain costMain unifBoolMain gammaMain tauMain
    gammaMain_nonneg gammaMain_lt_one tauMain_pos

private theorem vFunMain_optPi_false_le : vFunMain optPiMain false ≤ 1 / 100 := by
  let potTest : BoundedBorelMap (Bool × Bool) ℝ := BoundedBorelMap.ofFunction
    (fun p ↦ if p.2 then 0 else 100) .of_discrete
    ⟨100, by norm_num, by rintro ⟨_, _ | _⟩ <;> norm_num⟩
  let piTest : AdmissiblePolicy Bool Bool unifBoolMain := ⟨potTest⟩
  have hp_test (s : Bool) : 1 - pFalseMain piTest s ≤ (2⁻¹ : ℝ) ^ 100 := by
    rw [one_sub_pFalseMain, add_comm (Real.exp (piTest.potential (s, false)))]
    exact exp_div_add_le_inv_two_pow_main (by cases s <;> norm_num [piTest, potTest])
  have hVt_le : vFunMain piTest true ≤ 1 / 10 ^ 8 := by
    have heq := vFunMain_true_eq piTest; have ⟨_, hkl1⟩ := kl_tau_bounds_main piTest true
    dsimp only [tauMain] at heq hkl1
    nlinarith [mul_le_mul_of_nonneg_right (hp_test true) (by norm_num : (0 : ℝ) ≤ 10 ^ 10)]
  have hVf_le : vFunMain piTest false ≤ 1 / 100 := by
    have heq := vFunMain_false_eq piTest; have ⟨_, hkl1⟩ := kl_tau_bounds_main piTest false
    have ⟨hp0, hp1⟩ := pFalseMain_bounds piTest false
    have ⟨ht0, ht1⟩ := vFunMain_true_bounds piTest
    have ⟨hf0, hf1⟩ := vFunMain_false_bounds piTest
    dsimp only [tauMain] at heq hkl1
    nlinarith [mul_le_mul (hp_test false)
      (by linarith : 1 + (1 / 2) * vFunMain piTest false ≤ 1 + (1 / 2) * (2 * 10 ^ 10 + 5))
      (by linarith) (by positivity)]
  exact (policyVValueBB_optPolicy_le kernelMain costMain unifBoolMain gammaMain tauMain
    gammaMain_nonneg gammaMain_lt_one tauMain_pos piTest false).trans hVf_le

private noncomputable def deltaMain (k : ℕ) : ℝ :=
  (piSeqMain k).potential (false, true) - (piSeqMain k).potential (false, false)

private theorem deltaMain_rec (k : ℕ) :
    (1 - tauMain * lamMain) * deltaMain k +
      lamMain * (qFunMain (piSeqMain k) (false, false) -
        qFunMain (piSeqMain k) (false, true)) - 1 ≤ deltaMain (k + 1) := by
  have heq : deltaMain (k + 1) = (1 - tauMain * lamMain) * deltaMain k +
      lamMain * (linearQApprox phiMain (thetaSeqMain (k + 1)) (false, false) -
        linearQApprox phiMain (thetaSeqMain (k + 1)) (false, true)) := by
    dsimp only [deltaMain, piSeqMain, thetaSeqMain]
    rw [doubleLoopPolicy_succ, mdNextPolicy_potential, mdPotential_apply, mdPotential_apply]
    ring
  have herr_sa (sa : Bool × Bool) :
      |linearQApprox phiMain (thetaSeqMain (k + 1)) sa - qFunMain (piSeqMain k) sa| ≤
        1 / 10 ^ 15 := by
    rw [qFunMain_eq_linear (piSeqMain k) sa, ← linearQApprox_sub]
    exact (abs_linearQApprox_le hasBoundedFeatures_phiMain _ sa).trans
      (thetaSeqMain_err_and_norm k).2
  have h1 := (abs_le.mp (herr_sa (false, false))).1
  have h2 := (abs_le.mp (herr_sa (false, true))).2
  dsimp only [lamMain] at heq ⊢; linarith

private theorem deltaMain_zero : deltaMain 0 = 100 := by
  dsimp only [deltaMain, piSeqMain]; rw [doubleLoopPolicy_zero]; norm_num [pi0Main, pot0Main]

private theorem deltaMain_ge (k : ℕ) (hk1 : k ≤ 100) (hk2 : 1 ≤ k) :
    4 * 10 ^ 12 - 2 * 10 ^ 6 * k ≤ deltaMain k := by
  have hc00 : costMain (false, false) = 0 := by norm_num [costMain, costFunMain]
  have hc01 : costMain (false, true) = 1 := by norm_num [costMain, costFunMain]
  have hnb00 : nextBoolMain (false, false) = true := rfl
  have hnb01 : nextBoolMain (false, true) = false := rfl
  have hV0_bounds := vFunMain_false_of_gap (piSeqMain 0) deltaMain_zero.ge
  have hV0_true : 10 ^ 10 ≤ vFunMain (piSeqMain 0) true := by
    have heq := vFunMain_true_eq (piSeqMain 0)
    have ⟨hkl0, _⟩ := kl_tau_bounds_main (piSeqMain 0) true
    have hp0t : pFalseMain (piSeqMain 0) true = 1 / 2 := by
      dsimp only [pFalseMain, piSeqMain]; rw [doubleLoopPolicy_zero]; simp [pi0Main, pot0Main]; ring
    rw [hp0t] at heq
    have hhalf : (1 / 2 : ℝ) * vFunMain (piSeqMain 0) true =
        (1 / 2 : ℝ) * 10 ^ 10 +
          tauMain * (klDiv ((piSeqMain 0).toKernel true) unifBoolMain).toReal := by
      linear_combination heq
    exact le_of_mul_le_mul_left (by rw [hhalf]; exact le_add_of_nonneg_right hkl0)
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hΔ1 : 4 * 10 ^ 12 ≤ deltaMain 1 := by
    have hrec := deltaMain_rec 0
    rw [deltaMain_zero, qFunMain_eq, hc00, hnb00, zero_add, qFunMain_eq, hc01, hnb01] at hrec
    dsimp only [tauMain, lamMain] at hrec
    linarith only [hrec, hV0_true, hV0_bounds.2]
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · push_cast; linarith only [hΔ1]
    · have hk_prev := ih (Nat.le_of_succ_le hk1) hk_pos
      have hgap_k : 100 ≤ deltaMain k := by
        have hk_le : (k : ℝ) ≤ 100 := Nat.cast_le.mpr (Nat.le_of_succ_le hk1)
        linarith only [hk_prev, hk_le]
      have hrec := deltaMain_rec k
      rw [qFunMain_eq, hc00, hnb00, zero_add, qFunMain_eq, hc01, hnb01] at hrec
      dsimp only [tauMain, lamMain] at hrec; push_cast
      have ht0 := (vFunMain_true_bounds (piSeqMain k)).1
      have hf2 := (vFunMain_false_of_gap (piSeqMain k) hgap_k).2
      rcases le_or_gt (deltaMain k) (10 ^ 13) with hle | hgt
      · linarith only [hrec, hk_prev, hgap_k, ht0, hf2, hle]
      · linarith only [hrec, hk_prev, hgap_k, ht0, hf2, hgt]

/-- Full Algorithm 2 (`doubleLoopPolicy`, `doubleLoopTheta`) counterexample witnessing that the
literal unamended inequality of `thm:main_up_to_errors` (`L692-698`, `L742` of `arXiv:2602.10838`),
which uses `V^0(ρ) - V^*(ρ)` instead of `V^0(d_ρ^{π^*}) - V^*(d_ρ^{π^*})` with
`c(γ) = max 1 (2 / (1 - γ))`, fails under all standing assumptions (`as:e_value`, `as:bounded_phi`,
`as:linearmdp`), step-size bounds (`0 < τ * lam < 1`, `0 < h < min (Γ / (2 * (1 + γ))) (1 / Γ)`),
and positive inner-loop counts (`∀ k, 1 ≤ M k`). -/
theorem exists_not_thm_main_up_to_errors_unamended_doubleLoop :
    ∃ (P : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel P)
      (c : BoundedBorelMap (Bool × Bool) ℝ) (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (β : Measure (Bool × Bool)) (_ : IsProbabilityMeasure β)
      (γ τ h lam : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (_ : 0 < γ) (hτ : 0 < τ)
      (_ : 0 < lam) (_ : τ * lam < 1) (_ : 0 < h)
      (φ : Bool × Bool → EuclideanSpace ℝ (Fin 4)) (hφ : HasBoundedFeatures φ)
      (_ : HasPositiveFeatureCov φ β) (_ : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
      (_ : h < min (gammaConst γ φ β / (2 * (1 + γ))) (1 / gammaConst γ φ β))
      (M : ℕ → ℕ) (_ : ∀ k : ℕ, 1 ≤ M k)
      (θ₀ : EuclideanSpace ℝ (Fin 4)) (pi₀ : AdmissiblePolicy Bool Bool μ)
      (ρ : Measure Bool) (_ : IsProbabilityMeasure ρ) (n : ℕ) (hn : 0 < n),
      ∀ (θPi : ℕ → EuclideanSpace ℝ (Fin 4)),
        (∀ (k : ℕ) (sa : Bool × Bool),
          policyQValueBB P c μ γ τ hγ₀ hγ₁
            (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ k) sa =
            linearQApprox φ (θPi k) sa) →
        (1 / (lam * (1 - γ) * n)) *
          (∫ s : Bool, (klDiv ((optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel s)
              ((doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ 0).toKernel s)).toReal
              ∂(stateOccupancyMeasure P (optPolicy P c μ γ τ hγ₀ hγ₁ hτ).toKernel γ ρ) +
            lam * (∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ 0) s ∂ρ -
              ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) +
            lam * max 1 (2 / (1 - γ)) *
              ∑ k ∈ Finset.range n,
                ‖doubleLoopTheta P c μ β γ τ h lam hφ M θ₀ pi₀ (k + 1) - θPi k‖) <
          Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (doubleLoopPolicy P c μ β γ τ h lam hφ M θ₀ pi₀ r) s ∂ρ -
              ∫ s : Bool, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) := by
  have hM_pos : ∀ k : ℕ, 1 ≤ mStepsMain k := fun _ ↦ by norm_num [mStepsMain]
  refine ⟨kernelMain, instIsMarkovKernelMain, costMain, unifBoolMain,
    instIsProbabilityMeasureUnifBoolMain, betaMain, instIsProbabilityMeasureBetaMain,
    gammaMain, tauMain, hStepMain, lamMain, gammaMain_nonneg, gammaMain_lt_one, gammaMain_pos,
    tauMain_pos, lamMain_pos, tau_mul_lamMain_lt_one, hStepMain_pos, phiMain,
    hasBoundedFeatures_phiMain, hasPositiveFeatureCov_phiMain, isQRealizable_main, hStepMain_lt,
    mStepsMain, hM_pos, 0, pi0Main, Measure.dirac false, inferInstance, 100, by norm_num,
    fun θPi hθPi ↦ ?_⟩
  have hθPi_unique (k : ℕ) : θPi k = thetaPiFnMain (piSeqMain k) := by
    let z : BoundedBorelMap (Bool × Bool) ℝ := 0
    have hz : ∀ sa : Bool × Bool,
        z sa = linearQApprox phiMain (θPi k - thetaPiFnMain (piSeqMain k)) sa :=
      fun sa ↦ by
        rw [linearQApprox_sub, ← hθPi k sa, ← qFunMain_eq_linear (piSeqMain k) sa]
        dsimp only [qFunMain, piSeqMain]; rw [sub_self]; rfl
    have hnorm := norm_le_inv_lambdaBeta_mul_norm_of_linearQApprox hasBoundedFeatures_phiMain
      hasPositiveFeatureCov_phiMain (θPi k - thetaPiFnMain (piSeqMain k)) z hz
    simp only [z, norm_zero, mul_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  have hkl_opt_pi0 (s : Bool) :
      (klDiv (optPiMain.toKernel s) ((piSeqMain 0).toKernel s)).toReal ≤ 1001 := by
    rw [optPiMain.toReal_klDiv_toKernel_toKernel_eq (piSeqMain 0) s]
    have h2 : Integrable (fun a ↦ (piSeqMain 0).logDensity s a) (optPiMain.toKernel s) := .of_finite
    rw [integral_sub .of_finite h2, ← optPiMain.toReal_klDiv_toKernel_eq s]
    have hnorm0 : ‖(piSeqMain 0).potential‖ ≤ 50 := (BoundedBorelMap.norm_le (by norm_num)).mpr
      (by rintro ⟨_ | _, _ | _⟩ <;> simp [piSeqMain, doubleLoopPolicy_zero, pi0Main, pot0Main])
    have hneg : -∫ a, (piSeqMain 0).logDensity s a ∂(optPiMain.toKernel s) ≤ 1000 :=
      ((neg_le_abs _).trans abs_integral_le_integral_abs).trans
        ((integral_mono h2.abs (integrable_const (1000 : ℝ)) fun a ↦
          ((piSeqMain 0).abs_logDensity_le s a).trans (by linarith only [hnorm0])).trans_eq
          (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
    have ⟨_, hkl1⟩ := kl_tau_bounds_main optPiMain s
    dsimp only [tauMain] at hkl1; linarith only [hneg, hkl1]
  let dStar := stateOccupancyMeasure kernelMain optPiMain.toKernel gammaMain (Measure.dirac false)
  have := isProbabilityMeasure_stateOccupancyMeasure kernelMain optPiMain.toKernel
    gammaMain_nonneg gammaMain_lt_one (Measure.dirac false)
  have hkl_int :
      ∫ s, (klDiv (optPiMain.toKernel s) ((piSeqMain 0).toKernel s)).toReal ∂dStar ≤ 1001 :=
    (integral_mono (integrable_toReal_klDiv_admissiblePolicy optPiMain (piSeqMain 0) dStar)
      (integrable_const (1001 : ℝ)) hkl_opt_pi0).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hV0_bounds := vFunMain_false_of_gap (piSeqMain 0) deltaMain_zero.ge
  have hrhs_v0 : ∫ s, vFunMain (piSeqMain 0) s ∂Measure.dirac false -
      ∫ s, vFunMain optPiMain s ∂Measure.dirac false ≤ 201 / 100 := by
    rw [integral_dirac' _ false (vFunMain (piSeqMain 0)).measurable.stronglyMeasurable,
      integral_dirac' _ false (vFunMain optPiMain).measurable.stronglyMeasurable]
    linarith only [hV0_bounds.2, (vFunMain_false_bounds optPiMain).1]
  have herr_sum : lamMain * max 1 (2 / (1 - gammaMain)) *
      ∑ k ∈ Finset.range 100, ‖thetaSeqMain (k + 1) - θPi k‖ ≤ 1 := by
    have hsum_le :
        ∑ k ∈ Finset.range 100, ‖thetaSeqMain (k + 1) - θPi k‖ ≤ 100 * (1 / 10 ^ 15) := by
      calc ∑ k ∈ Finset.range 100, ‖thetaSeqMain (k + 1) - θPi k‖
          ≤ ∑ _ ∈ Finset.range 100, (1 / 10 ^ 15 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [hθPi_unique k]; exact (thetaSeqMain_err_and_norm k).2
        _ = 100 * (1 / 10 ^ 15 : ℝ) := by simp
    have hcoeff : lamMain * max 1 (2 / (1 - gammaMain)) = 4000 := by
      norm_num [lamMain, gammaMain]
    rw [hcoeff]; linarith only [hsum_le]
  have hlhs : 98 / 100 ≤ Finset.inf' (Finset.range 100)
      (Finset.nonempty_range_iff.mpr (by norm_num))
      (fun r ↦ ∫ s, vFunMain (piSeqMain r) s ∂Measure.dirac false -
        ∫ s, vFunMain optPiMain s ∂Measure.dirac false) := by
    rw [Finset.le_inf'_iff]; intro r hr; rw [Finset.mem_range] at hr
    rw [integral_dirac' _ false (vFunMain (piSeqMain r)).measurable.stronglyMeasurable,
      integral_dirac' _ false (vFunMain optPiMain).measurable.stronglyMeasurable]
    have hgap_r : 100 ≤ deltaMain r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · linarith only [deltaMain_zero]
      · have hge := deltaMain_ge r (Nat.le_of_lt hr) hr_pos
        have hr_le : (r : ℝ) ≤ 100 := Nat.cast_le.mpr (Nat.le_of_lt hr)
        linarith only [hge, hr_le]
    linarith only [(vFunMain_false_of_gap (piSeqMain r) hgap_r).1, vFunMain_optPi_false_le]
  have hup : (1 / (lamMain * (1 - gammaMain) * (100 : ℕ))) *
      (∫ s, (klDiv (optPiMain.toKernel s) ((piSeqMain 0).toKernel s)).toReal ∂dStar +
        lamMain * (∫ s, vFunMain (piSeqMain 0) s ∂Measure.dirac false -
          ∫ s, vFunMain optPiMain s ∂Measure.dirac false) +
        lamMain * max 1 (2 / (1 - gammaMain)) *
          ∑ k ∈ Finset.range 100, ‖thetaSeqMain (k + 1) - θPi k‖) < 98 / 100 := by
    have hsum_ub :
        ∫ s, (klDiv (optPiMain.toKernel s) ((piSeqMain 0).toKernel s)).toReal ∂dStar +
        lamMain * (∫ s, vFunMain (piSeqMain 0) s ∂Measure.dirac false -
          ∫ s, vFunMain optPiMain s ∂Measure.dirac false) +
        lamMain * max 1 (2 / (1 - gammaMain)) *
          ∑ k ∈ Finset.range 100, ‖thetaSeqMain (k + 1) - θPi k‖ ≤
        1001 + 1000 * (201 / 100 : ℝ) + 1 := by
      have hlam_eq : lamMain = 1000 := rfl
      have hrhs_mul : lamMain * (∫ s, vFunMain (piSeqMain 0) s ∂Measure.dirac false -
          ∫ s, vFunMain optPiMain s ∂Measure.dirac false) ≤ 1000 * (201 / 100 : ℝ) := by
        rw [hlam_eq]; linarith only [hrhs_v0]
      linarith only [hkl_int, hrhs_mul, herr_sum]
    have hfac : (1 / (lamMain * (1 - gammaMain) * ((100 : ℕ) : ℝ))) = 1 / 50000 := by
      norm_num [lamMain, gammaMain]
    rw [hfac]; linarith only [hsum_ub]
  exact hup.trans_le hlhs

end MainUpToErrorsDoubleLoopCounterexample

end Papers.arxiv_2602_10838
