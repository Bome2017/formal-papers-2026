module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silouanos Brazitikos, Colin Tang, Tomasz
   Tkocz, "Moments of sums of exponentials, beyond CHS", arXiv:2602.03058,
   https://arxiv.org/abs/2602.03058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03058.Defs
public import Papers.arxiv_2602_03058.AuxLemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Probability.Moments.Fractional

/-!
# Moments of Sums of Exponentials Beyond CHS (`arXiv:2602.03058`)

This module formalizes Section 1.3 (Theorem 1 and Hunter's positivity theorem), Section 2.2
(Lemma 11), and Section 2.3 (Proof of Theorem 1 via Hunter's local critical-point argument and
the Fourier-analytic base case `2 ≤ p < 4`) of:

* Silouanos Brazitikos, Colin Tang, and Tomasz Tkocz,
  *"Moments of sums of exponentials, beyond CHS"*, `arXiv:2602.03058`.

## Main results

* `Papers.arxiv_2602_03058.expSubExp_eq_gaussianScaleMixture` and
  `Papers.arxiv_2602_03058.abs_expSubExp_eq_expMeasure`: the symmetric exponential distribution
  `ℰ - ℰ'` is a Gaussian scale mixture `√(2ℰ) G`, and `|ℰ - ℰ'| ∼ Exp(1)`.
* `Papers.arxiv_2602_03058.expLinearCombMoment_all_equal_ge`: **Lemma 11**, `𝔼|(ℰ_1 + … + ℰ_n) /
  √n|^p ≥ 2^(p/2) 𝔼|G|^p` for `n ≥ 1` and `p ≥ 2`.
* `Papers.arxiv_2602_03058.expLinearCombMoment_crux_identity`: the critical-point crux identity
  (`eq:crux`, `exps-moments.tex:484, 506`),
  `𝔼|S_x|^p = (p - 1) 𝔼|S_x + x_i ℰ_1' + x_j ℰ_2'|^(p - 2)` at a unit-sphere minimizer with
  `x_i ≠ x_j`.
* `Papers.arxiv_2602_03058.expLinearCombMoment_ge_stdGaussianAbsMoment` and
  `Papers.arxiv_2602_03058.expLinearCombLpNorm_ge_stdGaussianLpNorm_mul_sqrt_variance`:
  **Theorem 1** (, `eq:main-p>2`), `‖S_x‖_p ≥ ‖G‖_p √(Var(S_x))` for `p ≥ 2`.
* `Papers.arxiv_2602_03058.hunter_expLinearCombMoment_even` and
  `Papers.arxiv_2602_03058.hunter_chsPoly_lower_bound`: **Hunter's positivity theorem**
  (`eq:Hunter`, `exps-moments.tex:167, 173`).

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2602_03058

private theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-! ### 1. Symmetric exponential as a Gaussian scale mixture -/

/-- The difference `ℰ - ℰ'` of two independent `Exp(1)` random variables is a Gaussian scale
mixture with scale law `√(2 ℰ)` (`exps-moments.tex:424`). -/
theorem expSubExp_eq_gaussianScaleMixture :
    ((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      gaussianScaleMixture ((expMeasure 1).map (fun x : ℝ ↦ Real.sqrt (2 * x))) := by
  let ν : Measure ℝ := (expMeasure 1).map (fun x : ℝ ↦ Real.sqrt (2 * x))
  have hmeas_sub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := by fun_prop
  have hmeas_sqrt : Measurable (fun x : ℝ ↦ Real.sqrt (2 * x)) := by fun_prop
  have _ : IsProbabilityMeasure ν := isProb_map hmeas_sqrt
  have _ : IsProbabilityMeasure
      (((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) :=
    isProb_map hmeas_sub
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hprod_sub : ((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      ((expMeasure 1).prod ((expMeasure 1).map ((-1 : ℝ) * ·))).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
    have hmap := Measure.map_prod_map (expMeasure 1) (expMeasure 1)
      measurable_id (measurable_const_mul (-1 : ℝ))
    rw [Measure.map_id] at hmap
    rw [hmap, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext p; simp [sub_eq_add_neg]
  have _ : IsProbabilityMeasure ((expMeasure 1).map ((-1 : ℝ) * ·)) :=
    isProb_map (measurable_const_mul (-1 : ℝ))
  rw [hprod_sub, charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_mul,
    TauCeti.Probability.charFun_expMeasure zero_lt_one t,
    TauCeti.Probability.charFun_expMeasure zero_lt_one (-1 * t)]
  rw [charFun_gaussianScaleMixture ν t]
  dsimp only [ν]
  rw [integral_map hmeas_sqrt.aemeasurable (by fun_prop)]
  have hcongr : (∫ x, Complex.exp (-(((Real.sqrt (2 * x)) ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))
        ∂expMeasure 1) =
      ∫ x, Complex.exp (-((t ^ 2 * x : ℝ) : ℂ)) ∂expMeasure 1 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [Real.sq_sqrt (by linarith)]
    congr 3; ring
  rw [hcongr]
  have hofReal : (∫ x, Complex.exp (-((t ^ 2 * x : ℝ) : ℂ)) ∂expMeasure 1) =
      ((∫ x, Real.exp (-(t ^ 2) * x) ∂expMeasure 1 : ℝ) : ℂ) := by
    have h1 : (∫ x, Complex.exp (-((t ^ 2 * x : ℝ) : ℂ)) ∂expMeasure 1) =
        ∫ x, ((Real.exp (-(t ^ 2) * x) : ℝ) : ℂ) ∂expMeasure 1 := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1]
    exact integral_ofReal
  rw [hofReal]
  have hmgf : (∫ x, Real.exp (-(t ^ 2) * x) ∂expMeasure 1) = 1 / (1 + t ^ 2) := by
    have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) zero_lt_one
      (t := -(t ^ 2)) (by nlinarith [sq_nonneg t])
    simp only [mgf, id_eq, sub_neg_eq_add] at h
    exact h
  rw [hmgf]
  have h1 : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
  have h2 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
  have h3 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  push_cast
  have hmul_neg : (1 : ℂ) - Complex.I * (-1 * (t : ℂ)) = 1 + Complex.I * (t : ℂ) := by ring
  rw [hmul_neg]
  field_simp [h1, h2, h3]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (t : ℂ) ^ 2 * hI

/-- The absolute difference `|ℰ - ℰ'|` of two independent `Exp(1)` random variables has law
`Exp(1)` (`exps-moments.tex:428`). -/
theorem abs_expSubExp_eq_expMeasure :
    ((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ |p.1 - p.2|) = expMeasure 1 := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) := by fun_prop
  have _ : IsProbabilityMeasure
      (((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ |p.1 - p.2|)) :=
    isProb_map hmeas
  refine Measure.ext_of_Iic _ _ fun c ↦ ?_
  have hcompl : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Iic c) = 1 - μ (Ioi c) := by
    intro μ _
    have hIic : Iic c = (Ioi c)ᶜ := by ext x; simp
    rw [hIic, prob_compl_eq_one_sub measurableSet_Ioi]
  rw [hcompl, hcompl]
  congr 1
  rw [Measure.map_apply hmeas measurableSet_Ioi,
    TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one c]
  by_cases hc : 0 ≤ c
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), one_mul]
    let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + c < p.2}
    let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 + c < p.1}
    have hA_meas : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_snd
    have hB_meas : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_fst
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun p h1 h2 ↦ by
      have h1' : p.1 + c < p.2 := h1
      have h2' : p.2 + c < p.1 := h2
      linarith
    have hpre : (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Ioi c = A ∪ B := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_union, A, B, Set.mem_ofPred_eq, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    rw [hpre, measure_union hdisj hB_meas]
    have hswap : ((expMeasure 1).prod (expMeasure 1)) B =
        ((expMeasure 1).prod (expMeasure 1)) A := by
      have hmp := Measure.measurePreserving_swap (μ := expMeasure 1) (ν := expMeasure 1)
      have hpreB : Prod.swap ⁻¹' A = B := by ext p; rfl
      rw [← hpreB, hmp.measure_preimage hA_meas.nullMeasurableSet]
    rw [hswap]
    have hA_val : ((expMeasure 1).prod (expMeasure 1)) A =
        ENNReal.ofReal (Real.exp (-c) / 2) := by
      rw [Measure.prod_apply hA_meas]
      have hslice : ∀ᵐ u ∂expMeasure 1,
          expMeasure 1 (Prod.mk u ⁻¹' A) =
            ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp (-u)) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
        have heq : Prod.mk u ⁻¹' A = Ioi (u + c) := by ext v; rfl
        rw [heq, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one (u + c),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : 0 ≤ u + c) h), one_mul,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      rw [lintegral_congr_ae hslice,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (-u)) (expMeasure 1) := by
        simpa using (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one
          (t := -1)).mpr (by norm_num)
      have hmgf1 : (∫ u, Real.exp (-u) ∂expMeasure 1) = 1 / 2 := by
        have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) zero_lt_one (t := -1) (by norm_num)
        simp only [mgf, id_eq] at h
        norm_num at h
        exact h
      have hlin : (∫⁻ u, ENNReal.ofReal (Real.exp (-u)) ∂expMeasure 1) =
          ENNReal.ofReal (1 / 2) := by
        rw [← hmgf1, ofReal_integral_eq_lintegral_ofReal hint_exp
          (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)]
      rw [hlin, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; ring
    rw [hA_val, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), ENNReal.ofReal_one]
    have hpre : (fun p : ℝ × ℝ ↦ |p.1 - p.2|) ⁻¹' Ioi c = univ := by
      ext p
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      linarith [abs_nonneg (p.1 - p.2)]
    rw [hpre, measure_univ]

/-! ### 2. Lemma 11: All-equal coefficients bound -/

/-- **Lemma 11** (`exps-moments.tex:415`): for every `n ≥ 1` and `p ≥ 2`,
`𝔼|(ℰ_1 + … + ℰ_n) / √n|^p ≥ 2^(p/2) 𝔼|G|^p`. -/
theorem expLinearCombMoment_all_equal_ge {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p) :
    (2 : ℝ) ^ (p / 2) * stdGaussianAbsMoment p ≤
      expLinearCombMoment p (fun _ : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 ≤ p := by linarith
  have hsmul : (fun _ : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹) =
      (Real.sqrt (n : ℝ))⁻¹ • (fun _ : Fin n ↦ (1 : ℝ)) := by
    ext j; simp
  rw [hsmul, expLinearCombMoment_smul]
  have hsqrt_pow : |(Real.sqrt (n : ℝ))⁻¹| ^ p = ((n : ℝ) ^ (p / 2))⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)), inv_rpow (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← rpow_mul hn_pos.le]
    congr 2; ring
  rw [hsqrt_pow]
  suffices hmain : (2 : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2) * stdGaussianAbsMoment p ≤
      expLinearCombMoment p (fun _ : Fin n ↦ (1 : ℝ)) by
    have hnpos : 0 < (n : ℝ) ^ (p / 2) := rpow_pos_of_pos hn_pos (p / 2)
    have hmul := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hnpos.le)
    calc
      (2 : ℝ) ^ (p / 2) * stdGaussianAbsMoment p
          = ((n : ℝ) ^ (p / 2))⁻¹ * ((2 : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2) *
              stdGaussianAbsMoment p) := by
            field_simp [hnpos.ne']
      _ ≤ ((n : ℝ) ^ (p / 2))⁻¹ * expLinearCombMoment p (fun _ : Fin n ↦ (1 : ℝ)) := hmul
  let ν : Measure ℝ := (expMeasure 1).map (fun x : ℝ ↦ Real.sqrt (2 * x))
  have hmeas_sqrt : Measurable (fun x : ℝ ↦ Real.sqrt (2 * x)) := by fun_prop
  have _ : IsProbabilityMeasure ν := isProb_map hmeas_sqrt
  let μ : Measure ℝ := gaussianScaleMixture ν
  have hμ_abs : μ.map abs = expMeasure 1 := by
    dsimp only [μ, ν]
    rw [← expSubExp_eq_gaussianScaleMixture,
      Measure.map_map continuous_abs.measurable (by fun_prop)]
    exact abs_expSubExp_eq_expMeasure
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μ)
  have hP_map : P.map (fun z : Fin n → ℝ ↦ fun j : Fin n ↦ |z j|) = iidExpMeasure n := by
    rw [iidExpMeasure_def, Measure.pi_map_pi (fun _ ↦ continuous_abs.aemeasurable)]
    congr 1; funext _; exact hμ_abs
  have hmeas_abs : Measurable (fun z : Fin n → ℝ ↦ fun j : Fin n ↦ |z j|) :=
    Measurable.of_eval fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j)
  have hstep1 : expLinearCombMoment p (fun _ : Fin n ↦ (1 : ℝ)) =
      ∫ z, abs (∑ j : Fin n, |z j|) ^ p ∂P := by
    rw [expLinearCombMoment_def, ← hP_map,
      integral_map hmeas_abs.aemeasurable
        ((continuous_expLinearComb _).abs.rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [expLinearComb_apply]
  have hint_abs : Integrable (fun z : Fin n → ℝ ↦ abs (∑ j : Fin n, |z j|) ^ p) P := by
    have h1 := integrable_rpow_abs_expLinearComb (fun _ : Fin n ↦ (1 : ℝ)) hp0
    rw [← hP_map] at h1
    have h2 := (integrable_map_measure
      ((continuous_expLinearComb _).abs.rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable
      hmeas_abs.aemeasurable).mp h1
    refine h2.congr (Eventually.of_forall fun z ↦ ?_)
    simp [expLinearComb_apply]
  have hint_sum : Integrable (fun z : Fin n → ℝ ↦ |∑ j : Fin n, z j| ^ p) P := by
    have hcont_sum : Continuous (fun z : Fin n → ℝ ↦ |∑ j : Fin n, z j| ^ p) :=
      ((by fun_prop : Continuous fun z : Fin n → ℝ ↦ ∑ j : Fin n, z j).abs.rpow_const
        fun _ ↦ Or.inr hp0)
    refine hint_abs.mono' hcont_sum.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
    refine rpow_le_rpow (abs_nonneg _) ?_ hp0
    calc
      |∑ j : Fin n, z j| ≤ ∑ j : Fin n, |z j| := Finset.abs_sum_le_sum_abs _ _
      _ = abs (∑ j : Fin n, |z j|) :=
          (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
  have htri : (∫ z, |∑ j : Fin n, z j| ^ p ∂P) ≤ ∫ z, abs (∑ j : Fin n, |z j|) ^ p ∂P := by
    refine integral_mono hint_sum hint_abs fun z ↦ ?_
    refine rpow_le_rpow (abs_nonneg _) ?_ hp0
    calc
      |∑ j : Fin n, z j| ≤ ∑ j : Fin n, |z j| := Finset.abs_sum_le_sum_abs _ _
      _ = abs (∑ j : Fin n, |z j|) :=
          (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
  have hindep : iIndepFun (fun (j : Fin n) (z : Fin n → ℝ) ↦ z j) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hlaw : ∀ j : Fin n, HasLaw (fun z : Fin n → ℝ ↦ z j) (gaussianScaleMixture ν) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq⟩
  have hmix := integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw
    (fun _ : Fin n ↦ (1 : ℝ)) hp0
  simp only [one_mul, one_pow] at hmix
  have hPν : (iidExpMeasure n).map (fun ω : Fin n → ℝ ↦ fun j : Fin n ↦ Real.sqrt (2 * ω j)) =
      Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [iidExpMeasure_def, Measure.pi_map_pi (fun _ ↦ hmeas_sqrt.aemeasurable)]
  have hmeas_sq : Measurable (fun ω : Fin n → ℝ ↦ fun j : Fin n ↦ Real.sqrt (2 * ω j)) :=
    Measurable.of_eval fun j ↦ hmeas_sqrt.comp (measurable_pi_apply j)
  have hpush : (∫ y, (∑ j : Fin n, (y j) ^ 2) ^ (p / 2) ∂Measure.pi (fun _ : Fin n ↦ ν)) =
      (2 : ℝ) ^ (p / 2) * ∫ ω, (∑ j : Fin n, ω j) ^ (p / 2) ∂iidExpMeasure n := by
    have hcont_sq : Continuous (fun y : Fin n → ℝ ↦ (∑ j : Fin n, (y j) ^ 2) ^ (p / 2)) :=
      (by fun_prop : Continuous fun y : Fin n → ℝ ↦ ∑ j : Fin n, (y j) ^ 2).rpow_const
        fun _ ↦ Or.inr (by linarith)
    rw [← hPν, integral_map hmeas_sq.aemeasurable hcont_sq.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_forall_pos_iidExpMeasure n] with ω hω
    have hsq : ∑ j : Fin n, (Real.sqrt (2 * ω j)) ^ 2 = 2 * ∑ j : Fin n, ω j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (by linarith [hω j])
    rw [hsq, mul_rpow zero_le_two (Finset.sum_nonneg fun j _ ↦ (hω j).le)]
  have hjensen : (n : ℝ) ^ (p / 2) ≤ ∫ ω, (∑ j : Fin n, ω j) ^ (p / 2) ∂iidExpMeasure n := by
    have hmean : (∫ ω, (∑ j : Fin n, ω j) ∂iidExpMeasure n) = (n : ℝ) := by
      have h := integral_expLinearComb_eq_sum (fun _ : Fin n ↦ (1 : ℝ))
      simp only [expLinearComb_def, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      exact h
    have hint_s : Integrable (fun ω : Fin n → ℝ ↦ ∑ j : Fin n, ω j) (iidExpMeasure n) := by
      simpa [expLinearComb_def] using integrable_pow_expLinearComb (fun _ : Fin n ↦ (1 : ℝ)) 1
    have hint_sp : Integrable (fun ω : Fin n → ℝ ↦ (∑ j : Fin n, ω j) ^ (p / 2))
        (iidExpMeasure n) := by
      refine (integrable_rpow_abs_expLinearComb (fun _ : Fin n ↦ (1 : ℝ))
        (by linarith : 0 ≤ p / 2)).congr ?_
      filter_upwards [ae_forall_pos_iidExpMeasure n] with ω hω
      simp only [expLinearComb_apply, one_mul,
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ (hω j).le)]
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (p / 2)) :=
      convexOn_rpow (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p / 2)) (Ici 0) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have hmem : ∀ᵐ ω ∂iidExpMeasure n, (∑ j : Fin n, ω j) ∈ Ici (0 : ℝ) := by
      filter_upwards [ae_forall_pos_iidExpMeasure n] with ω hω
      exact Finset.sum_nonneg fun j _ ↦ (hω j).le
    rw [← hmean]
    exact hconv.map_integral_le hcont isClosed_Ici hmem hint_s hint_sp
  rw [hstep1]
  have h1 : stdGaussianAbsMoment p * ((2 : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2)) ≤
      stdGaussianAbsMoment p * ((2 : ℝ) ^ (p / 2) *
        ∫ ω, (∑ j : Fin n, ω j) ^ (p / 2) ∂iidExpMeasure n) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hjensen (by positivity)) (stdGaussianAbsMoment_pos hp0).le
  calc
    (2 : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2) * stdGaussianAbsMoment p
        = stdGaussianAbsMoment p * ((2 : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2)) := by ring
    _ ≤ stdGaussianAbsMoment p * ((2 : ℝ) ^ (p / 2) *
          ∫ ω, (∑ j : Fin n, ω j) ^ (p / 2) ∂iidExpMeasure n) := h1
    _ = ∫ z, |∑ j : Fin n, z j| ^ p ∂P := by rw [← hpush, ← hmix]
    _ ≤ ∫ z, abs (∑ j : Fin n, |z j|) ^ p ∂P := htri

/-- Corollary of Lemma 11 for any constant unit vector `x = fun _ ↦ c` with `∑ x_j^2 = 1`. -/
theorem expLinearCombMoment_all_equal_unit_ge {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p)
    {x : Fin n → ℝ} (hx_eq : ∀ i j : Fin n, x i = x j)
    (hx_norm : ∑ j : Fin n, (x j) ^ 2 = 1) :
    stdGaussianAbsMoment p ≤ expLinearCombMoment p x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let j₀ : Fin n := ⟨0, hn⟩
  have hconst : x = (x j₀ * Real.sqrt (n : ℝ)) • (fun _ : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹) := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', mul_one]
    exact hx_eq j j₀
  have hsq : (x j₀) ^ 2 = (n : ℝ)⁻¹ := by
    have hsum : ∑ j : Fin n, (x j) ^ 2 = (n : ℝ) * (x j₀) ^ 2 := by
      calc
        ∑ j : Fin n, (x j) ^ 2 = ∑ _ : Fin n, (x j₀) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hx_eq j j₀]
        _ = (n : ℝ) * (x j₀) ^ 2 := by simp
    rw [hsum] at hx_norm
    field_simp [hn_pos.ne']
    linarith
  have habs_scale : |x j₀ * Real.sqrt (n : ℝ)| = 1 := by
    have hsq1 : (x j₀ * Real.sqrt (n : ℝ)) ^ 2 = 1 := by
      rw [mul_pow, hsq, Real.sq_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
    rw [← Real.sqrt_sq_eq_abs, hsq1, Real.sqrt_one]
  rw [hconst, expLinearCombMoment_smul, habs_scale, one_rpow, one_mul]
  have hlem := expLinearCombMoment_all_equal_ge hn hp
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (p / 2) :=
    one_le_rpow one_le_two (by linarith)
  calc
    stdGaussianAbsMoment p = 1 * stdGaussianAbsMoment p := (one_mul _).symm
    _ ≤ (2 : ℝ) ^ (p / 2) * stdGaussianAbsMoment p :=
        mul_le_mul_of_nonneg_right h2ge (stdGaussianAbsMoment_pos (by linarith)).le
    _ ≤ expLinearCombMoment p (fun _ : Fin n ↦ (Real.sqrt (n : ℝ))⁻¹) := hlem

/-! ### 3. Smoothness of `|t|^p`, continuity, minimizers, and the crux identity (`eq:crux`) -/

private theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * |t| ^ (p - 1) * Real.sign t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ p := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      rw [abs_of_neg hs]
    have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t := by
      have hcomp := (hasDerivAt_rpow_const (x := -t) (p := p) (Or.inl (by linarith))).comp t
        (hasDerivAt_neg t)
      simpa [Function.comp_def] using hcomp
    rw [abs_of_neg ht, Real.sign_of_neg ht]
    exact h1.congr_of_eventuallyEq hev
  · rw [Real.sign_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 1)) 0 :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
      simpa [abs_zero, zero_rpow (by linarith : p - 1 ≠ 0)] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < |s| := abs_pos.mpr hs
    rw [zero_add, abs_zero, zero_rpow (by linarith : p ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (rpow_nonneg (abs_nonneg s) p),
      inv_mul_eq_div, ← rpow_sub_one hs0.ne']
  · have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ p := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t :=
      hasDerivAt_rpow_const (Or.inl ht.ne')
    rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]
    exact h1.congr_of_eventuallyEq hev

private theorem continuous_deriv_abs_rpow {p : ℝ} (hp : 1 < p) :
    Continuous (fun t : ℝ ↦ p * |t| ^ (p - 1) * Real.sign t) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ p * |s| ^ (p - 1) * Real.sign s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ -(p * (-s) ^ (p - 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      rw [abs_of_neg hs, Real.sign_of_neg hs]; ring
    exact (((continuousAt_id.neg.rpow_const (Or.inl (by simp; linarith))).const_mul p).neg).congr
      hev.symm
  · have hlim : Tendsto (fun s : ℝ ↦ p * |s| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ p * |s| ^ (p - 1)) 0 :=
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).const_mul p).continuousAt
      simpa [abs_zero, zero_rpow (by linarith : p - 1 ≠ 0)] using hc.tendsto
    rw [ContinuousAt, Real.sign_zero, mul_zero]
    refine squeeze_zero_norm' ?_ hlim
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
      abs_of_nonneg (rpow_nonneg (abs_nonneg s) _)]
    have hsign : |Real.sign s| ≤ 1 := by
      rcases lt_trichotomy s 0 with h | rfl | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    nlinarith [mul_nonneg (by linarith : 0 ≤ p) (rpow_nonneg (abs_nonneg s) (p - 1))]
  · have hev : (fun s : ℝ ↦ p * |s| ^ (p - 1) * Real.sign s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ p * s ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [abs_of_pos hs, Real.sign_of_pos hs, mul_one]
    exact ((continuousAt_id.rpow_const (Or.inl ht.ne')).const_mul p).congr hev.symm

private theorem hasDerivAt_deriv_abs_rpow {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p * |s| ^ (p - 1) * Real.sign s)
      (p * (p - 1) * |t| ^ (p - 2)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ p * |s| ^ (p - 1) * Real.sign s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ -(p * (-s) ^ (p - 1)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      rw [abs_of_neg hs, Real.sign_of_neg hs]; ring
    have h1 : HasDerivAt (fun s : ℝ ↦ -(p * (-s) ^ (p - 1)))
        (-(p * ((p - 1) * (-t) ^ (p - 1 - 1) * (-1)))) t := by
      have hcomp := (hasDerivAt_rpow_const (x := -t) (p := p - 1) (Or.inl (by linarith))).comp t
        (hasDerivAt_neg t)
      exact (hcomp.const_mul p).neg
    have hval : -(p * ((p - 1) * (-t) ^ (p - 1 - 1) * (-1))) =
        p * (p - 1) * |t| ^ (p - 2) := by
      rw [abs_of_neg ht, show p - 1 - 1 = p - 2 by ring]; ring
    rw [← hval]
    exact h1.congr_of_eventuallyEq hev
  · rw [abs_zero, zero_rpow (by linarith : p - 2 ≠ 0), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun s : ℝ ↦ p * |s| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ p * |s| ^ (p - 2)) 0 :=
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).const_mul p).continuousAt
      simpa [abs_zero, zero_rpow (by linarith : p - 2 ≠ 0)] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < |s| := abs_pos.mpr hs
    rw [zero_add, Real.sign_zero, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
      abs_of_nonneg (rpow_nonneg (abs_nonneg s) _)]
    have hsign : |Real.sign s| = 1 := by
      rcases lt_or_gt_of_ne hs with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    rw [hsign, mul_one, ← mul_assoc, mul_comm |s|⁻¹, mul_assoc, mul_comm |s|⁻¹,
      ← div_eq_mul_inv, ← rpow_sub_one hs0.ne', show p - 1 - 1 = p - 2 by ring]
  · have hev : (fun s : ℝ ↦ p * |s| ^ (p - 1) * Real.sign s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ p * s ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [abs_of_pos hs, Real.sign_of_pos hs, mul_one]
    have h1 : HasDerivAt (fun s : ℝ ↦ p * s ^ (p - 1)) (p * ((p - 1) * t ^ (p - 1 - 1))) t :=
      (hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul p
    have hval : p * ((p - 1) * t ^ (p - 1 - 1)) = p * (p - 1) * |t| ^ (p - 2) := by
      rw [abs_of_pos ht, show p - 1 - 1 = p - 2 by ring]; ring
    rw [← hval]
    exact h1.congr_of_eventuallyEq hev

private theorem contDiff_one_abs_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_abs_rpow hp t).differentiableAt, ?_⟩
  have hfun : deriv (fun t : ℝ ↦ |t| ^ p) = fun t : ℝ ↦ p * |t| ^ (p - 1) * Real.sign t := by
    ext t; exact (hasDerivAt_abs_rpow hp t).deriv
  rw [hfun]
  exact continuous_deriv_abs_rpow hp

private theorem contDiff_one_deriv_abs_rpow {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 1 (fun t : ℝ ↦ p * |t| ^ (p - 1) * Real.sign t) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_deriv_abs_rpow hp t).differentiableAt, ?_⟩
  have hfun : deriv (fun t : ℝ ↦ p * |t| ^ (p - 1) * Real.sign t) =
      fun t : ℝ ↦ p * (p - 1) * |t| ^ (p - 2) := by
    ext t; exact (hasDerivAt_deriv_abs_rpow hp t).deriv
  rw [hfun]
  exact (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).const_mul (p * (p - 1))

/-- For every `p ≥ 0`, the moment functional `x ↦ 𝔼|S_x|^p` is continuous on `Fin n → ℝ`. -/
theorem continuous_expLinearCombMoment {n : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (expLinearCombMoment (n := n) p) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let C : ℝ := ‖x₀‖ + 1
  have hC : 0 ≤ C := by positivity
  let B : (Fin n → ℝ) → ℝ := fun ω ↦ C ^ p * |expLinearComb (fun _ : Fin n ↦ (1 : ℝ)) ω| ^ p
  have hB_int : Integrable B (iidExpMeasure n) :=
    (integrable_rpow_abs_expLinearComb (fun _ : Fin n ↦ (1 : ℝ)) hp).const_mul (C ^ p)
  rw [ContinuousAt]
  have hfun : expLinearCombMoment p =
      fun x : Fin n → ℝ ↦ ∫ ω, |expLinearComb x ω| ^ p ∂iidExpMeasure n := by
    ext x; exact expLinearCombMoment_def p x
  rw [hfun]
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 x₀) B ?_ ?_ hB_int ?_
  · exact Eventually.of_forall fun x ↦
      ((continuous_expLinearComb x).abs.rpow_const fun _ ↦ Or.inr hp).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_forall_pos_iidExpMeasure n] with ω hω
    have hx_le : ∀ j : Fin n, |x j| ≤ C := fun j ↦ by
      have h1 : |x j| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      have h2 : ‖x‖ ≤ ‖x₀‖ + 1 := by
        have hdist : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
        linarith
      linarith
    have hsum_le : |expLinearComb x ω| ≤ C * |expLinearComb (fun _ : Fin n ↦ (1 : ℝ)) ω| := by
      rw [expLinearComb_apply, expLinearComb_apply]
      calc
        |∑ j : Fin n, x j * ω j| ≤ ∑ j : Fin n, |x j * ω j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |x j| * ω j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_pos (hω j)]
        _ ≤ ∑ j : Fin n, C * ω j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hx_le j) (hω j).le
        _ = C * ∑ j : Fin n, 1 * ω j := by simp [Finset.mul_sum]
        _ = C * |∑ j : Fin n, 1 * ω j| := by
            rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ by linarith [hω j])]
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
    calc
      |expLinearComb x ω| ^ p ≤ (C * |expLinearComb (fun _ : Fin n ↦ (1 : ℝ)) ω|) ^ p :=
        rpow_le_rpow (abs_nonneg _) hsum_le hp
      _ = B ω := mul_rpow hC (abs_nonneg _)
  · exact Eventually.of_forall fun ω ↦ by
      simp_rw [expLinearComb_apply]
      exact ((by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ j : Fin n, x j * ω j).abs.rpow_const
        fun _ ↦ Or.inr hp).tendsto x₀

private theorem exists_isMinOn_unitSphere_expLinearCombMoment {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : 0 ≤ p) :
    ∃ x : Fin n → ℝ, (∑ j : Fin n, (x j) ^ 2 = 1) ∧
      ∀ y : Fin n → ℝ, (∑ j : Fin n, (y j) ^ 2 = 1) →
        expLinearCombMoment p x ≤ expLinearCombMoment p y := by
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∑ j : Fin n, (x j) ^ 2 = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (by fun_prop) continuous_const
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs]
    have hsq : (x j) ^ 2 ≤ 1 ^ 2 := by
      calc
        (x j) ^ 2 ≤ ∑ k : Fin n, (x k) ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
        _ = 1 := hx
        _ = 1 ^ 2 := by norm_num
    exact abs_le_of_sq_le_sq hsq zero_le_one
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
    hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    refine ⟨fun j : Fin n ↦ if j = ⟨0, hn⟩ then 1 else 0, ?_⟩
    simp [S]
  rcases hS_compact.exists_isMinOn hS_nonempty (continuous_expLinearCombMoment hp).continuousOn with
    ⟨x, hxS, hxmin⟩
  exact ⟨x, hxS, fun y hyS ↦ hxmin hyS⟩

/-- Appending two scalar coordinates `a, b` to a vector `x : Fin n → ℝ`. -/
private def appendTwo {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (Fin.snoc x a) b

private theorem sum_sq_appendTwo {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    (∑ k : Fin (n + 2), (appendTwo x a b k) ^ 2) =
      (∑ k : Fin n, (x k) ^ 2) + a ^ 2 + b ^ 2 := by
  unfold appendTwo
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

private theorem expLinearCombMoment_appendTwo {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) (p : ℝ) :
    expLinearCombMoment p (appendTwo x a b) =
      ∫ q, |expLinearComb x q.1 + a * q.2.1 + b * q.2.2| ^ p
        ∂((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1))) := by
  have hmp1 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 2) ↦ expMeasure 1) (Fin.last (n + 1))
  have hmp2 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ expMeasure 1) (Fin.last n)
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  let e3 : (ℝ × (ℝ × (Fin n → ℝ))) ≃ᵐ ((Fin n → ℝ) × (ℝ × ℝ)) :=
    (MeasurableEquiv.prodAssoc).symm.trans
      ((MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm))
  let e : (Fin (n + 2) → ℝ) ≃ᵐ ((Fin n → ℝ) × (ℝ × ℝ)) :=
    (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2)).trans e3
  have hmp12 : MeasurePreserving (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2))
      (iidExpMeasure (n + 2))
      ((expMeasure 1).prod ((expMeasure 1).prod (iidExpMeasure n))) := by
    rw [iidExpMeasure_def, iidExpMeasure_def]
    exact ((MeasurePreserving.id (expMeasure 1)).prod hmp2).comp hmp1
  have hmp3 : MeasurePreserving e3
      ((expMeasure 1).prod ((expMeasure 1).prod (iidExpMeasure n)))
      ((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1))) := by
    refine ((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp ?_
    exact Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc _ _ _).symm
  have hmp : MeasurePreserving e
      (iidExpMeasure (n + 2))
      ((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1))) := hmp3.comp hmp12
  rw [expLinearCombMoment_def, ← hmp.integral_comp'
    (g := fun q : (Fin n → ℝ) × (ℝ × ℝ) ↦ |expLinearComb x q.1 + a * q.2.1 + b * q.2.2| ^ p)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  congr 2
  have he : e ω = (fun k : Fin n ↦ ω k.castSucc.castSucc,
      (ω (Fin.last n).castSucc, ω (Fin.last (n + 1)))) := by
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext ?_ ?_)
    · change ω ((Fin.last (n + 1)).succAbove ((Fin.last n).succAbove k)) = ω k.castSucc.castSucc
      simp [Fin.succAbove_last]
    · change ω ((Fin.last (n + 1)).succAbove (Fin.last n)) = ω (Fin.last n).castSucc
      simp [Fin.succAbove_last]
    · rfl
  rw [he, expLinearComb_apply, Fin.sum_univ_castSucc, expLinearComb_apply]
  unfold appendTwo
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- **Critical-point crux identity (`eq:crux`)** (`exps-moments.tex:484, 506`):
if `p > 2` and `x` minimizes `y ↦ 𝔼|S_y|^p` on the unit sphere `∑ y_k^2 = 1`, then for any
`i, j : Fin n` with `x i ≠ x j`,
`𝔼|S_x|^p = (p - 1) 𝔼|S_x + x_i ℰ_1' + x_j ℰ_2'|^(p - 2)`. -/
theorem expLinearCombMoment_crux_identity {n : ℕ} {p : ℝ} (hp : 2 < p)
    {x : Fin n → ℝ} (hx_norm : ∑ k : Fin n, (x k) ^ 2 = 1)
    (hmin : ∀ y : Fin n → ℝ, (∑ k : Fin n, (y k) ^ 2 = 1) →
      expLinearCombMoment p x ≤ expLinearCombMoment p y)
    {i j : Fin n} (hij : x i ≠ x j) :
    expLinearCombMoment p x =
      (p - 1) * ∫ q, |expLinearComb x q.1 + x i * q.2.1 + x j * q.2.2| ^ (p - 2)
        ∂((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1))) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hΦ : ContDiff ℝ 1 (fun t : ℝ ↦ |t| ^ p) := contDiff_one_abs_rpow hp1
  have hΦ_deriv : deriv (fun t : ℝ ↦ |t| ^ p) =
      fun t : ℝ ↦ p * |t| ^ (p - 1) * Real.sign t := by
    ext t; exact (hasDerivAt_abs_rpow hp1 t).deriv
  have hΦ_grow : HasPolyGrowth (fun t : ℝ ↦ |t| ^ p) := hasPolyGrowth_abs_rpow hp0.le
  have hΦ'_grow : HasPolyGrowth (deriv (fun t : ℝ ↦ |t| ^ p)) := by
    rw [hΦ_deriv]; exact hasPolyGrowth_deriv_abs_rpow hp1.le
  -- Lagrange first-order condition via the 0-homogeneous ratio on `Fin n → ℝ`
  have hcrit : ∀ k : Fin n,
      (∫ q, p * |expLinearComb x q.1 + x k * q.2| ^ (p - 1) *
          Real.sign (expLinearComb x q.1 + x k * q.2)
          ∂((iidExpMeasure n).prod (expMeasure 1))) =
        x k * p * expLinearCombMoment p x := by
    intro k
    let N : ℝ → ℝ := fun t ↦ expLinearCombMoment p (Function.update x k t)
    let D : ℝ → ℝ := fun t ↦ (∑ r : Fin n, (Function.update x k t r) ^ 2) ^ (p / 2)
    let F : ℝ → ℝ := fun t ↦ N t / D t
    have hsum_upd : ∀ t : ℝ,
        (∑ r : Fin n, (Function.update x k t r) ^ 2) = (1 - (x k) ^ 2) + t ^ 2 := by
      intro t
      have h1 := Finset.add_sum_erase Finset.univ (fun r : Fin n ↦ (Function.update x k t r) ^ 2)
        (Finset.mem_univ k)
      have h2 := Finset.add_sum_erase Finset.univ (fun r : Fin n ↦ (x r) ^ 2) (Finset.mem_univ k)
      have heq : ∑ r ∈ Finset.univ.erase k, (Function.update x k t r) ^ 2 =
          ∑ r ∈ Finset.univ.erase k, (x r) ^ 2 :=
        Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      simp only [Function.update_self] at h1
      linarith
    have hD_at : D (x k) = 1 := by
      dsimp only [D]; rw [Function.update_eq_self, hx_norm, one_rpow]
    have hN_at : N (x k) = expLinearCombMoment p x := by
      dsimp only [N]; rw [Function.update_eq_self]
    have hlocalMin : IsLocalMin F (x k) := by
      have hcont_sum : Continuous (fun t : ℝ ↦ ∑ r : Fin n, (Function.update x k t r) ^ 2) := by
        simp_rw [hsum_upd]; fun_prop
      have hopen : IsOpen {t : ℝ | 0 < ∑ r : Fin n, (Function.update x k t r) ^ 2} :=
        isOpen_lt continuous_const hcont_sum
      have hmem : x k ∈ {t : ℝ | 0 < ∑ r : Fin n, (Function.update x k t r) ^ 2} := by
        simp only [Set.mem_ofPred_eq, Function.update_eq_self, hx_norm]; exact zero_lt_one
      filter_upwards [hopen.mem_nhds hmem] with t ht
      dsimp only [F, N, D]
      rw [Function.update_eq_self, hx_norm, one_rpow, div_one]
      let r : ℝ := Real.sqrt (∑ m : Fin n, (Function.update x k t m) ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr ht
      have hunit : ∑ m : Fin n, ((r⁻¹ • Function.update x k t) m) ^ 2 = 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
          Real.sq_sqrt ht.le, r]
        exact inv_mul_cancel₀ ht.ne'
      have hle := hmin (r⁻¹ • Function.update x k t) hunit
      rw [expLinearCombMoment_smul, abs_of_pos (inv_pos.mpr hr), inv_rpow hr.le] at hle
      have hrp : r ^ p = (∑ m : Fin n, (Function.update x k t m) ^ 2) ^ (p / 2) := by
        dsimp only [r]; rw [Real.sqrt_eq_rpow, ← rpow_mul ht.le]; congr 1; ring
      rw [hrp, inv_mul_eq_div] at hle
      exact hle
    have hN_deriv : HasDerivAt N
        (∫ q, p * |expLinearComb x q.1 + x k * q.2| ^ (p - 1) *
            Real.sign (expLinearComb x q.1 + x k * q.2)
          ∂((iidExpMeasure n).prod (expMeasure 1))) (x k) := by
      have h := hasDerivAt_integral_expLinearComb_update x k hΦ hΦ_grow hΦ'_grow
      rw [hΦ_deriv] at h
      have hNeq : N = fun t : ℝ ↦
          ∫ ω, |expLinearComb (Function.update x k t) ω| ^ p ∂iidExpMeasure n := by
        ext t; exact expLinearCombMoment_def p (Function.update x k t)
      rw [hNeq]
      exact h
    have hD_deriv : HasDerivAt D (p * x k) (x k) := by
      have hbase : HasDerivAt (fun t : ℝ ↦ (1 - (x k) ^ 2) + t ^ 2) (2 * x k) (x k) := by
        simpa [pow_one] using (hasDerivAt_pow 2 (x k)).const_add (1 - (x k) ^ 2)
      have hbase_val : (1 - (x k) ^ 2) + (x k) ^ 2 = 1 := by ring
      have hrpow_at : HasDerivAt (fun s : ℝ ↦ s ^ (p / 2))
          (p / 2 * ((1 - (x k) ^ 2) + (x k) ^ 2) ^ (p / 2 - 1))
          ((1 - (x k) ^ 2) + (x k) ^ 2) := by
        rw [hbase_val]
        exact hasDerivAt_rpow_const (Or.inl one_ne_zero)
      have hrpow := hrpow_at.comp (x k) hbase
      have hDeq : D = (fun s : ℝ ↦ s ^ (p / 2)) ∘ (fun t : ℝ ↦ (1 - (x k) ^ 2) + t ^ 2) := by
        ext t; dsimp only [D, Function.comp_apply]; rw [hsum_upd]
      rw [hDeq]
      convert hrpow using 1
      rw [hbase_val, one_rpow, mul_one]; ring
    have hF_deriv := hN_deriv.div hD_deriv (by rw [hD_at]; exact one_ne_zero)
    have hzero := hlocalMin.hasDerivAt_eq_zero hF_deriv
    rw [hD_at, hN_at] at hzero
    simp only [one_pow, div_one, mul_one] at hzero
    linarith
  -- Apply Lemma 7 (`exp_diff_quotient`) to Φ'
  let Φ₁ : ℝ → ℝ := fun t ↦ p * |t| ^ (p - 1) * Real.sign t
  have hΦ₁ : ContDiff ℝ 1 Φ₁ := contDiff_one_deriv_abs_rpow hp
  have hΦ₁_deriv : deriv Φ₁ = fun t : ℝ ↦ p * (p - 1) * |t| ^ (p - 2) := by
    ext t; exact (hasDerivAt_deriv_abs_rpow hp t).deriv
  have hΦ₁_grow : HasPolyGrowth Φ₁ := hasPolyGrowth_deriv_abs_rpow hp1.le
  have hΦ₁'_grow : HasPolyGrowth (deriv Φ₁) := by
    rw [hΦ₁_deriv]; exact hasPolyGrowth_second_deriv_abs_rpow hp.le
  have hdiff := exp_diff_quotient x hΦ₁ hΦ₁_grow hΦ₁'_grow hij
  rw [hΦ₁_deriv] at hdiff
  have hi := hcrit i
  have hj := hcrit j
  have hsub :
      ((∫ q, Φ₁ (expLinearComb x q.1 + x j * q.2) ∂((iidExpMeasure n).prod (expMeasure 1))) -
        ∫ q, Φ₁ (expLinearComb x q.1 + x i * q.2) ∂((iidExpMeasure n).prod (expMeasure 1))) /
          (x j - x i) = p * expLinearCombMoment p x := by
    dsimp only [Φ₁]
    rw [hi, hj]
    have hne : x j - x i ≠ 0 := sub_ne_zero.mpr hij.symm
    field_simp [hne]
  rw [hsub] at hdiff
  have hfactor : (∫ q, p * (p - 1) * |expLinearComb x q.1 + x i * q.2.1 + x j * q.2.2| ^ (p - 2)
        ∂((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1)))) =
      p * ((p - 1) * ∫ q, |expLinearComb x q.1 + x i * q.2.1 + x j * q.2.2| ^ (p - 2)
        ∂((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1)))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext q; ring
  rw [hfactor] at hdiff
  exact mul_left_cancel₀ hp0.ne' hdiff

/-! ### 4. Step II: Base case `2 ≤ p < 4` via Fourier representation and Lemmas 9–10 -/

private theorem one_add_rpow_le_one_add_mul {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : 0 ≤ u) :
    (1 + u) ^ r ≤ 1 + r * u := by
  let g : ℝ → ℝ := fun t ↦ 1 + r * t - (1 + t) ^ r
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
        ((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : 0 ≤ t) ↦
          Or.inl (by change 1 + t ≠ 0; linarith))
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + r * s) r t := by
        simpa using ((hasDerivAt_id t).const_mul r).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ r) (r * (1 + t) ^ (r - 1)) t := by
        have h := (hasDerivAt_rpow_const (x := 1 + t) (p := r) (Or.inl (by linarith))).comp t
          ((hasDerivAt_id t).const_add (1 : ℝ))
        simpa [Function.comp_def] using h
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + r * s) r t := by
        simpa using ((hasDerivAt_id t).const_mul r).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ r) (r * (1 + t) ^ (r - 1)) t := by
        have h := (hasDerivAt_rpow_const (x := 1 + t) (p := r) (Or.inl (by linarith))).comp t
          ((hasDerivAt_id t).const_add (1 : ℝ))
        simpa [Function.comp_def] using h
      have hdg : HasDerivAt g (r - r * (1 + t) ^ (r - 1)) t := h1.sub h2
      rw [hdg.deriv]
      have hpow : (1 + t) ^ (r - 1) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      nlinarith
  have h0 : g 0 ≤ g u := hg_mono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
  dsimp only [g] at h0
  rw [mul_zero, add_zero, one_rpow, sub_self] at h0
  linarith

private theorem rpow_one_add_mul_le {a b c : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hc : 0 ≤ c) :
    (1 + a * c) ^ (b / a) ≤ 1 + b * c := by
  have h := one_add_rpow_le_one_add_mul (r := b / a) (u := a * c)
    (div_nonneg hb0 ha.le) ((div_le_one ha).mpr hba) (mul_nonneg ha.le hc)
  have hmul : b / a * (a * c) = b * c := by field_simp [ha.ne']
  rwa [hmul] at h

private theorem charFun_map_expLinearComb {m : ℕ} (y : Fin m → ℝ) (t : ℝ) :
    charFun ((iidExpMeasure m).map (expLinearComb y)) t =
      ∏ k : Fin m, ((1 : ℂ) / (1 - Complex.I * ((y k * t : ℝ) : ℂ))) := by
  rw [charFun_apply, integral_map (measurable_expLinearComb y).aemeasurable (by fun_prop)]
  have hprod : (fun ω : Fin m → ℝ ↦
      Complex.exp ((inner ℝ (expLinearComb y ω) t : ℂ) * Complex.I)) =
      fun ω : Fin m → ℝ ↦ ∏ k : Fin m, Complex.exp ((inner ℝ (ω k) (y k * t) : ℂ) * Complex.I) := by
    ext ω
    rw [← Complex.exp_sum]
    congr 1
    simp only [expLinearComb_apply, RCLike.inner_apply, conj_trivial,
      Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hprod, iidExpMeasure_def, integral_fintype_prod_eq_prod
    (μ := fun _ : Fin m ↦ expMeasure 1)
    (f := fun k u ↦ Complex.exp ((inner ℝ u (y k * t) : ℂ) * Complex.I))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have h := TauCeti.Probability.charFun_expMeasure zero_lt_one (y k * t)
  rw [charFun_apply] at h
  simpa using h

private theorem re_charFun_map_expLinearComb_le {m : ℕ} (y : Fin m → ℝ) {M : ℝ}
    (hM : 0 < M) (hy_le : ∀ k : Fin m, (y k) ^ 2 ≤ M) (t : ℝ) :
    (charFun ((iidExpMeasure m).map (expLinearComb y)) t).re ≤
      (1 + M * t ^ 2) ^ (-(∑ k : Fin m, (y k) ^ 2) / (2 * M)) := by
  have hre_le : (charFun ((iidExpMeasure m).map (expLinearComb y)) t).re ≤
      ‖charFun ((iidExpMeasure m).map (expLinearComb y)) t‖ := Complex.re_le_norm _
  have hterm : ∀ k : Fin m,
      ‖(1 : ℂ) / (1 - Complex.I * ((y k * t : ℝ) : ℂ))‖ =
        (1 + (y k) ^ 2 * t ^ 2) ^ (-(1 / 2 : ℝ)) := by
    intro k
    rw [norm_div, norm_one, one_div]
    have hnorm : ‖(1 : ℂ) - Complex.I * ((y k * t : ℝ) : ℂ)‖ =
        Real.sqrt (1 + (y k) ^ 2 * t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
        sub_zero, one_mul, Complex.sub_im, Complex.one_im, Complex.mul_im, one_mul, zero_add,
        zero_sub, mul_neg, neg_mul, neg_neg]
      congr 1; ring
    rw [hnorm, Real.sqrt_eq_rpow, ← rpow_neg (by positivity)]
  have hprod_le : (∏ k : Fin m, ‖(1 : ℂ) / (1 - Complex.I * ((y k * t : ℝ) : ℂ))‖) ≤
      ∏ k : Fin m, (1 + M * t ^ 2) ^ (-((y k) ^ 2 / (2 * M))) := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) (fun k _ ↦ ?_)
    rw [hterm k]
    have hmono := rpow_one_add_mul_le hM (sq_nonneg (y k)) (hy_le k) (sq_nonneg t)
    have hpos1 : 0 < (1 + M * t ^ 2) ^ ((y k) ^ 2 / M) := rpow_pos_of_pos (by positivity) _
    have hpow := rpow_le_rpow_of_nonpos hpos1 hmono (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [← rpow_mul (by positivity)] at hpow
    convert hpow using 2
    ring
  have hprod_eq : (∏ k : Fin m, (1 + M * t ^ 2) ^ (-((y k) ^ 2 / (2 * M)))) =
      (1 + M * t ^ 2) ^ (-(∑ k : Fin m, (y k) ^ 2) / (2 * M)) := by
    rw [← rpow_sum_of_pos (by positivity : 0 < 1 + M * t ^ 2)]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  calc
    (charFun ((iidExpMeasure m).map (expLinearComb y)) t).re
        ≤ ‖charFun ((iidExpMeasure m).map (expLinearComb y)) t‖ := hre_le
    _ = ∏ k : Fin m, ‖(1 : ℂ) / (1 - Complex.I * ((y k * t : ℝ) : ℂ))‖ := by
        rw [charFun_map_expLinearComb y t, norm_prod]
    _ ≤ ∏ k : Fin m, (1 + M * t ^ 2) ^ (-((y k) ^ 2 / (2 * M))) := hprod_le
    _ = (1 + M * t ^ 2) ^ (-(∑ k : Fin m, (y k) ^ 2) / (2 * M)) := hprod_eq

private theorem fourier_const_mul_gamma_eq_stdGaussianAbsMoment {q : ℝ} (hq0 : 0 < q)
    (hq2 : q < 2) :
    (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2) / π) *
        ((1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2))) =
      stdGaussianAbsMoment q := by
  rw [stdGaussianAbsMoment_eq_gamma hq0.le]
  have href := Real.Gamma_mul_Gamma_one_sub (q / 2)
  have hdup := Real.Gamma_mul_Gamma_add_half (q / 2)
  have hsin_pos : 0 < Real.sin (π * q / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hGq_pos : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq0
  have hGq2_pos : 0 < Real.Gamma (q / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG1q2_pos : 0 < Real.Gamma (1 - q / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGadd : Real.Gamma (q + 1) = q * Real.Gamma q := Real.Gamma_add_one hq0.ne'
  rw [hGadd]
  have hsin_eq : Real.sin (π * q / 2) * Real.Gamma (1 - q / 2) / π =
      (Real.Gamma (q / 2))⁻¹ := by
    have h1 : π * (q / 2) = π * q / 2 := by ring
    rw [h1] at href
    have href' : Real.Gamma (q / 2) * Real.Gamma (1 - q / 2) * Real.sin (π * q / 2) = π := by
      have := congr_arg (· * Real.sin (π * q / 2)) href
      rwa [div_mul_cancel₀ _ hsin_pos.ne'] at this
    rw [div_eq_iff Real.pi_pos.ne']
    have h2 := congr_arg ((Real.Gamma (q / 2))⁻¹ * ·) href'
    simp only [← mul_assoc, inv_mul_cancel₀ hGq2_pos.ne', one_mul] at h2
    linarith
  have hdup_eq : Real.Gamma q / Real.Gamma (q / 2) =
      Real.Gamma ((q + 1) / 2) / ((2 : ℝ) ^ (1 - q) * Real.sqrt π) := by
    have h1 : 2 * (q / 2) = q := by ring
    have h2 : q / 2 + 1 / 2 = (q + 1) / 2 := by ring
    rw [h1, h2] at hdup
    have hsqrt_pos : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have h2pow_pos : 0 < (2 : ℝ) ^ (1 - q) := rpow_pos_of_pos zero_lt_two _
    field_simp [hGq2_pos.ne', hsqrt_pos.ne', h2pow_pos.ne']
    linarith
  have hpow : (2 : ℝ) * (2 : ℝ) ^ (-(q / 2)) / (2 : ℝ) ^ (1 - q) = (2 : ℝ) ^ (q / 2) := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(q / 2)) = (2 : ℝ) ^ (1 - q / 2) := by
      rw [← rpow_one_add' zero_le_two (by linarith : (1 : ℝ) + -(q / 2) ≠ 0),
        show (1 : ℝ) + -(q / 2) = 1 - q / 2 by ring]
    rw [h1, ← rpow_sub zero_lt_two]
    congr 1; ring
  have hsqrt_pos : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have h2pow_pos : 0 < (2 : ℝ) ^ (1 - q) := rpow_pos_of_pos zero_lt_two _
  calc
    (2 * (q * Real.Gamma q) * Real.sin (π * q / 2) / π) *
        ((1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2)))
        = 2 * (2 : ℝ) ^ (-(q / 2)) * Real.Gamma q *
            (Real.sin (π * q / 2) * Real.Gamma (1 - q / 2) / π) := by
          field_simp [hq0.ne', Real.pi_pos.ne']
    _ = 2 * (2 : ℝ) ^ (-(q / 2)) * (Real.Gamma q / Real.Gamma (q / 2)) := by
          rw [hsin_eq, mul_assoc, ← div_eq_mul_inv]
    _ = 2 * (2 : ℝ) ^ (-(q / 2)) *
          (Real.Gamma ((q + 1) / 2) / ((2 : ℝ) ^ (1 - q) * Real.sqrt π)) := by
          rw [hdup_eq]
    _ = (2 * (2 : ℝ) ^ (-(q / 2)) / (2 : ℝ) ^ (1 - q)) *
          Real.Gamma ((q + 1) / 2) / Real.sqrt π := by
          field_simp [h2pow_pos.ne', hsqrt_pos.ne']
    _ = (2 : ℝ) ^ (q / 2) * Real.Gamma ((q + 1) / 2) / Real.sqrt π := by
          rw [hpow]

private theorem expLinearCombMoment_two_ge {n : ℕ} (x : Fin n → ℝ) :
    stdGaussianAbsMoment 2 * (∑ j : Fin n, (x j) ^ 2) ^ ((2 : ℝ) / 2) ≤
      expLinearCombMoment 2 x := by
  rw [stdGaussianAbsMoment_two, one_mul, div_self two_ne_zero, rpow_one,
    ← variance_expLinearComb x]
  have hmem : MemLp (expLinearComb x) 2 (iidExpMeasure n) := by
    rw [memLp_two_iff_integrable_sq (measurable_expLinearComb x).aestronglyMeasurable]
    exact integrable_pow_expLinearComb x 2
  rw [variance_eq_sub hmem, expLinearCombMoment_def]
  have hsq : (∫ ω, |expLinearComb x ω| ^ (2 : ℝ) ∂iidExpMeasure n) =
      ∫ ω, (expLinearComb x ω) ^ 2 ∂iidExpMeasure n := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_abs]
  rw [hsq]
  change (∫ ω, (expLinearComb x ω) ^ 2 ∂iidExpMeasure n) -
      (∫ ω, expLinearComb x ω ∂iidExpMeasure n) ^ 2 ≤
    ∫ ω, (expLinearComb x ω) ^ 2 ∂iidExpMeasure n
  linarith [sq_nonneg (∫ ω, expLinearComb x ω ∂iidExpMeasure n)]

private theorem expLinearCombMoment_unitSphere_ge_two_to_four {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp2 : 2 < p) (hp4 : p < 4) {x : Fin n → ℝ} (hx_norm : ∑ j : Fin n, (x j) ^ 2 = 1) :
    stdGaussianAbsMoment p ≤ expLinearCombMoment p x := by
  rcases exists_isMinOn_unitSphere_expLinearCombMoment hn (by linarith : 0 ≤ p) with
    ⟨x₀, hx₀_norm, hx₀_min⟩
  refine le_trans ?_ (hx₀_min x hx_norm)
  by_cases hall : ∀ i j : Fin n, x₀ i = x₀ j
  · exact expLinearCombMoment_all_equal_unit_ge hn hp2.le hall hx₀_norm
  · push Not at hall
    rcases Finset.exists_max_image Finset.univ (fun k : Fin n ↦ (x₀ k) ^ 2)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) with ⟨i, _, hi_max⟩
    have hi_pos : 0 < (x₀ i) ^ 2 := by
      by_contra hle
      push Not at hle
      have hzero : ∀ k : Fin n, (x₀ k) ^ 2 = 0 := fun k ↦
        le_antisymm ((hi_max k (Finset.mem_univ k)).trans hle) (sq_nonneg _)
      have hsum0 : ∑ k : Fin n, (x₀ k) ^ 2 = 0 := Finset.sum_eq_zero fun k _ ↦ hzero k
      linarith
    have hex_j : ∃ j : Fin n, x₀ i ≠ x₀ j := by
      by_contra hno
      push Not at hno
      rcases hall with ⟨a, b, hab⟩
      exact hab ((hno a).symm.trans (hno b))
    rcases hex_j with ⟨j, hij⟩
    let q : ℝ := p - 2
    have hq0 : 0 < q := by dsimp [q]; linarith
    have hq2 : q < 2 := by dsimp [q]; linarith
    let y : Fin (n + 2) → ℝ := appendTwo x₀ (x₀ i) (x₀ j)
    have hcrux : expLinearCombMoment p x₀ = (p - 1) * expLinearCombMoment q y := by
      rw [expLinearCombMoment_crux_identity hp2 hx₀_norm hx₀_min hij,
        expLinearCombMoment_appendTwo x₀ (x₀ i) (x₀ j) q]
    let μY : Measure ℝ := (iidExpMeasure (n + 2)).map (expLinearComb y)
    have _ : IsProbabilityMeasure μY := isProb_map (measurable_expLinearComb y)
    have hY_int : Integrable (fun u : ℝ ↦ |u| ^ q) μY :=
      (integrable_map_measure
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable)
        (measurable_expLinearComb y).aemeasurable).mpr
        (integrable_rpow_abs_expLinearComb y hq0.le)
    have hY_eq : expLinearCombMoment q y = ∫ u, |u| ^ q ∂μY := by
      rw [expLinearCombMoment_def,
        integral_map (measurable_expLinearComb y).aemeasurable
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable)]
    have hfour := TauCeti.integral_rpow_mul_sub_re_charFun (μ := μY) hq0 hq2 hY_int
    have hfour_int := (TauCeti.integrable_abs_rpow_iff_integrableOn_sub_re_charFun
      (μ := μY) hq0 hq2).mp hY_int
    have hμY_univ : μY.real univ = 1 := by simp [Measure.real]
    rw [hμY_univ] at hfour hfour_int
    let s : ℝ := ((x₀ i) ^ 2)⁻¹
    have hs : 0 < s := inv_pos.mpr hi_pos
    have hy_le : ∀ k : Fin (n + 2), (y k) ^ 2 ≤ (x₀ i) ^ 2 := by
      intro k
      refine Fin.lastCases ?_ (fun k' ↦ Fin.lastCases ?_ (fun k'' ↦ ?_) k') k
      · dsimp only [y, appendTwo]; rw [Fin.snoc_last]; exact hi_max j (Finset.mem_univ j)
      · dsimp only [y, appendTwo]; rw [Fin.snoc_castSucc, Fin.snoc_last]
      · dsimp only [y, appendTwo]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hi_max k'' (Finset.mem_univ k'')
    have hre_bound : ∀ t : ℝ, (charFun μY t).re ≤ (1 + t ^ 2 / s) ^ (-(1 + s) / 2) := by
      intro t
      have h1 := re_charFun_map_expLinearComb_le y hi_pos hy_le t
      have hsum_y : ∑ k : Fin (n + 2), (y k) ^ 2 = 1 + (x₀ i) ^ 2 + (x₀ j) ^ 2 := by
        dsimp only [y]; rw [sum_sq_appendTwo, hx₀_norm]
      have hbase_eq : 1 + (x₀ i) ^ 2 * t ^ 2 = 1 + t ^ 2 / s := by
        dsimp only [s]; rw [div_inv_eq_mul, mul_comm]
      have hexp_le : -(∑ k : Fin (n + 2), (y k) ^ 2) / (2 * (x₀ i) ^ 2) ≤ -(1 + s) / 2 := by
        rw [hsum_y]
        dsimp only [s]
        have h1 : -(1 + (x₀ i) ^ 2 + (x₀ j) ^ 2) / (2 * (x₀ i) ^ 2) ≤
            -(1 + (x₀ i) ^ 2) / (2 * (x₀ i) ^ 2) :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg (x₀ j)]) (by positivity)
        have h2 : -(1 + (x₀ i) ^ 2) / (2 * (x₀ i) ^ 2) = -(1 + ((x₀ i) ^ 2)⁻¹) / 2 := by
          have hxne : x₀ i ≠ 0 := by intro h; simp [h] at hi_pos
          field_simp [hxne]; ring
        linarith
      refine h1.trans ?_
      rw [hbase_eq]
      exact rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (div_nonneg (sq_nonneg t) hs.le))
        hexp_le
    have hint_mono : (∫ t in Ioi (0 : ℝ),
        (1 - (1 + t ^ 2 / s) ^ (-(1 + s) / 2)) / t ^ (q + 1)) ≤
        ∫ t in Ioi (0 : ℝ), t ^ (-(q + 1)) * (1 - (charFun μY t).re) := by
      refine setIntegral_mono_on (integrableOn_one_sub_one_add_sq_div_rpow hs hq0 hq2)
        hfour_int measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      rw [rpow_neg ht0.le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (hre_bound t) 1) (rpow_nonneg ht0.le _)
    rw [integral_one_sub_one_add_sq_div_rpow hs hq0 hq2, hfour] at hint_mono
    have hpsi_eq : (1 / q) * Real.Gamma (1 - q / 2) *
        (Real.Gamma ((1 + q + s) / 2) / (s ^ (q / 2) * Real.Gamma ((1 + s) / 2))) =
        ((1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2))) *
          psiSpecialFun (q / 2) (s / 2) := by
      rw [psiSpecialFun_def, div_rpow hs.le zero_le_two]
      have harg1 : s / 2 + q / 2 + 1 / 2 = (1 + q + s) / 2 := by ring
      have harg2 : s / 2 + 1 / 2 = (1 + s) / 2 := by ring
      rw [harg1, harg2]
      have h2ne : (2 : ℝ) ^ (q / 2) ≠ 0 := (rpow_pos_of_pos zero_lt_two _).ne'
      have hsne : s ^ (q / 2) ≠ 0 := (rpow_pos_of_pos hs _).ne'
      have hgne : Real.Gamma ((1 + s) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      rw [rpow_neg zero_le_two]
      field_simp [hq0.ne', h2ne, hsne, hgne]
    rw [hpsi_eq] at hint_mono
    have hpsi_gt : 1 < psiSpecialFun (q / 2) (s / 2) :=
      one_lt_psiSpecialFun (by linarith) (by linarith)
    have hfac_pos : 0 < (1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2)) :=
      mul_pos (mul_pos (one_div_pos.mpr hq0) (Real.Gamma_pos_of_pos (by linarith)))
        (rpow_pos_of_pos zero_lt_two _)
    have hstrict : (1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2)) <
        (π / (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2))) * ∫ u, |u| ^ q ∂μY := by
      calc
        (1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2))
            = ((1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2))) * 1 := (mul_one _).symm
        _ < ((1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2))) *
              psiSpecialFun (q / 2) (s / 2) :=
            mul_lt_mul_of_pos_left hpsi_gt hfac_pos
        _ ≤ (π / (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2))) * ∫ u, |u| ^ q ∂μY := hint_mono
    have hsin_pos : 0 < Real.sin (π * q / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hc_pos : 0 < 2 * Real.Gamma (q + 1) * Real.sin (π * q / 2) / π :=
      div_pos (mul_pos (mul_pos zero_lt_two (Real.Gamma_pos_of_pos (by linarith))) hsin_pos)
        Real.pi_pos
    have hY_gt : stdGaussianAbsMoment q < expLinearCombMoment q y := by
      rw [hY_eq, ← fourier_const_mul_gamma_eq_stdGaussianAbsMoment hq0 hq2]
      have hmul := mul_lt_mul_of_pos_left hstrict hc_pos
      have hden : 2 * Real.Gamma (q + 1) * Real.sin (π * q / 2) ≠ 0 :=
        (mul_pos (mul_pos zero_lt_two (Real.Gamma_pos_of_pos (by linarith))) hsin_pos).ne'
      have hcancel : (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2) / π) *
          (π / (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2))) = 1 :=
        (div_mul_div_cancel₀ Real.pi_pos.ne').trans (div_self hden)
      calc
        (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2) / π) *
            ((1 / q) * Real.Gamma (1 - q / 2) * (2 : ℝ) ^ (-(q / 2)))
            < (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2) / π) *
                ((π / (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2))) * ∫ u, |u| ^ q ∂μY) := hmul
        _ = ((2 * Real.Gamma (q + 1) * Real.sin (π * q / 2) / π) *
              (π / (2 * Real.Gamma (q + 1) * Real.sin (π * q / 2)))) * ∫ u, |u| ^ q ∂μY :=
            (mul_assoc _ _ _).symm
        _ = ∫ u, |u| ^ q ∂μY := by rw [hcancel, one_mul]
    rw [hcrux, ← stdGaussianAbsMoment_mul_sub_one hp2.le]
    exact (mul_lt_mul_of_pos_left hY_gt (by linarith : 0 < p - 1)).le

/-! ### 5. Step I: Induction to all `p ≥ 2`, Theorem 1, and Hunter's positivity theorem -/

private theorem scale_from_unitSphere {n : ℕ} {p : ℝ} (hp : 0 < p)
    (hunit : ∀ y : Fin n → ℝ, (∑ j : Fin n, (y j) ^ 2 = 1) →
      stdGaussianAbsMoment p ≤ expLinearCombMoment p y)
    (x : Fin n → ℝ) :
    stdGaussianAbsMoment p * (∑ j : Fin n, (x j) ^ 2) ^ (p / 2) ≤ expLinearCombMoment p x := by
  by_cases hsum : ∑ j : Fin n, (x j) ^ 2 = 0
  · rw [hsum, zero_rpow (by linarith), mul_zero]
    exact expLinearCombMoment_nonneg p x
  · have hpos : 0 < ∑ j : Fin n, (x j) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)) (Ne.symm hsum)
    let r : ℝ := Real.sqrt (∑ j : Fin n, (x j) ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hnorm : ∑ j : Fin n, ((r⁻¹ • x) j) ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
        Real.sq_sqrt hpos.le, r]
      exact inv_mul_cancel₀ hpos.ne'
    have hle := hunit (r⁻¹ • x) hnorm
    have hmul := mul_le_mul_of_nonneg_right hle (rpow_nonneg hr.le p)
    have hrp : r ^ p = (∑ j : Fin n, (x j) ^ 2) ^ (p / 2) := by
      dsimp only [r]; rw [Real.sqrt_eq_rpow, ← rpow_mul hpos.le]; congr 1; ring
    rw [expLinearCombMoment_smul, abs_of_pos (inv_pos.mpr hr), inv_rpow hr.le, mul_assoc,
      mul_comm (expLinearCombMoment p x), ← mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos hr p).ne',
      one_mul, hrp] at hmul
    exact hmul

private theorem expLinearCombMoment_ge_stdGaussianAbsMoment_of_lt_nat {k : ℕ} :
    ∀ {p : ℝ}, 2 ≤ p → p < 2 * ((k + 2 : ℕ) : ℝ) →
      ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → ℝ,
        stdGaussianAbsMoment p * (∑ j : Fin n, (x j) ^ 2) ^ (p / 2) ≤
          expLinearCombMoment p x := by
  induction k with
  | zero =>
    intro p hp2 hp4 n hn x
    norm_num at hp4
    rcases eq_or_lt_of_le hp2 with rfl | hlt
    · exact expLinearCombMoment_two_ge x
    · exact scale_from_unitSphere (by linarith)
        (fun y hy ↦ expLinearCombMoment_unitSphere_ge_two_to_four hn hlt hp4 hy) x
  | succ m ih =>
    intro p hp2 hplt n hn x
    by_cases hp4 : p < 4
    · rcases eq_or_lt_of_le hp2 with rfl | hlt
      · exact expLinearCombMoment_two_ge x
      · exact scale_from_unitSphere (by linarith)
          (fun y hy ↦ expLinearCombMoment_unitSphere_ge_two_to_four hn hlt hp4 hy) x
    · push Not at hp4
      have hp2_gt : 2 < p := by linarith
      refine scale_from_unitSphere (by linarith) (fun y hy ↦ ?_) x
      rcases exists_isMinOn_unitSphere_expLinearCombMoment hn (by linarith : 0 ≤ p) with
        ⟨x₀, hx₀_norm, hx₀_min⟩
      refine le_trans ?_ (hx₀_min y hy)
      by_cases hall : ∀ i j : Fin n, x₀ i = x₀ j
      · exact expLinearCombMoment_all_equal_unit_ge hn hp2 hall hx₀_norm
      · push Not at hall
        rcases hall with ⟨i, j, hij⟩
        have hcrux : expLinearCombMoment p x₀ =
            (p - 1) * expLinearCombMoment (p - 2) (appendTwo x₀ (x₀ i) (x₀ j)) := by
          rw [expLinearCombMoment_crux_identity hp2_gt hx₀_norm hx₀_min hij,
            expLinearCombMoment_appendTwo x₀ (x₀ i) (x₀ j) (p - 2)]
        have hp_sub_lt : p - 2 < 2 * ((m + 2 : ℕ) : ℝ) := by
          push_cast at hplt ⊢; linarith
        have hih := ih (p := p - 2) (by linarith) hp_sub_lt (n := n + 2) (by omega)
          (appendTwo x₀ (x₀ i) (x₀ j))
        have hsum_ge : 1 ≤ ∑ k : Fin (n + 2), (appendTwo x₀ (x₀ i) (x₀ j) k) ^ 2 := by
          rw [sum_sq_appendTwo, hx₀_norm]
          linarith [sq_nonneg (x₀ i), sq_nonneg (x₀ j)]
        have hpow_ge : 1 ≤ (∑ k : Fin (n + 2), (appendTwo x₀ (x₀ i) (x₀ j) k) ^ 2) ^
            ((p - 2) / 2) :=
          one_le_rpow hsum_ge (by linarith)
        have h1 : stdGaussianAbsMoment (p - 2) ≤
            expLinearCombMoment (p - 2) (appendTwo x₀ (x₀ i) (x₀ j)) := by
          calc
            stdGaussianAbsMoment (p - 2)
                = stdGaussianAbsMoment (p - 2) * 1 := (mul_one _).symm
            _ ≤ stdGaussianAbsMoment (p - 2) *
                  (∑ k : Fin (n + 2), (appendTwo x₀ (x₀ i) (x₀ j) k) ^ 2) ^ ((p - 2) / 2) :=
                mul_le_mul_of_nonneg_left hpow_ge (stdGaussianAbsMoment_pos (by linarith)).le
            _ ≤ expLinearCombMoment (p - 2) (appendTwo x₀ (x₀ i) (x₀ j)) := hih
        rw [hcrux, ← stdGaussianAbsMoment_mul_sub_one hp2]
        exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- **Theorem 1, moment form** (`exps-moments.tex:180`):
for every `n ≥ 1`, `p ≥ 2`, and `x : Fin n → ℝ`,
`𝔼|G|^p · (∑_{j=1}^n x_j^2)^(p/2) ≤ 𝔼|∑_{j=1}^n x_j ℰ_j|^p`. -/
theorem expLinearCombMoment_ge_stdGaussianAbsMoment {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p)
    (x : Fin n → ℝ) :
    stdGaussianAbsMoment p * (∑ j : Fin n, (x j) ^ 2) ^ (p / 2) ≤ expLinearCombMoment p x := by
  let k : ℕ := ⌊p / 2⌋₊
  have hlt : p < 2 * ((k + 2 : ℕ) : ℝ) := by
    have h1 : p / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (p / 2)
    push_cast
    linarith
  exact expLinearCombMoment_ge_stdGaussianAbsMoment_of_lt_nat hp hlt hn x

/-- **Theorem 1 (, `eq:main-p>2`)** (`exps-moments.tex:180–186`):
for every `n ≥ 1`, `p ≥ 2`, and `x : Fin n → ℝ`,
`‖S_x‖_p ≥ ‖G‖_p · √(Var(S_x))`. -/
theorem expLinearCombLpNorm_ge_stdGaussianLpNorm_mul_sqrt_variance {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 2 ≤ p) (x : Fin n → ℝ) :
    stdGaussianLpNorm p * Real.sqrt (variance (expLinearComb x) (iidExpMeasure n)) ≤
      expLinearCombLpNorm p x := by
  have hp0 : 0 < p := by linarith
  have hmom := expLinearCombMoment_ge_stdGaussianAbsMoment hn hp x
  have hpow := rpow_le_rpow
    (mul_nonneg (stdGaussianAbsMoment_pos hp0.le).le
      (rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
    hmom (one_div_nonneg.mpr hp0.le)
  rw [mul_rpow (stdGaussianAbsMoment_pos hp0.le).le
    (rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
    ← rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show p / 2 * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
    ← Real.sqrt_eq_rpow, ← variance_expLinearComb x] at hpow
  rw [stdGaussianLpNorm_def, expLinearCombLpNorm_def]
  exact hpow

/-- Even moments of a standard Gaussian random variable (`exps-moments.tex:175`):
`𝔼|G|^(2m) = (2m)! / (2^m · m!)`. -/
theorem stdGaussianAbsMoment_two_mul (m : ℕ) :
    stdGaussianAbsMoment ((2 * m : ℕ) : ℝ) =
      ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
  induction m with
  | zero =>
    simp [stdGaussianAbsMoment_zero]
  | succ k ih =>
    have hrec := stdGaussianAbsMoment_mul_sub_one (p := ((2 * (k + 1) : ℕ) : ℝ))
      (by push_cast; linarith)
    have hsub : ((2 * (k + 1) : ℕ) : ℝ) - 2 = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, ih] at hrec
    rw [← hrec]
    have hfac1 : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    rw [hfac1, hfac2, pow_succ]
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hkfac, hk1]
    ring

/-- **Hunter's positivity theorem (`eq:Hunter`)** (`exps-moments.tex:173`):
for every `n ≥ 1`, `m : ℕ`, and `x : Fin n → ℝ`,
`𝔼|G|^(2m) · (∑_{j=1}^n x_j^2)^m ≤ 𝔼|∑_{j=1}^n x_j ℰ_j|^(2m)`. -/
theorem hunter_expLinearCombMoment_even {n : ℕ} (hn : 0 < n) (m : ℕ) (x : Fin n → ℝ) :
    stdGaussianAbsMoment ((2 * m : ℕ) : ℝ) * (∑ j : Fin n, (x j) ^ 2) ^ m ≤
      expLinearCombMoment ((2 * m : ℕ) : ℝ) x := by
  cases m with
  | zero =>
    simp [stdGaussianAbsMoment_zero, expLinearCombMoment_zero_exponent]
  | succ k =>
    have hp : (2 : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) := by push_cast; linarith
    have h := expLinearCombMoment_ge_stdGaussianAbsMoment hn hp x
    have hexp : ((2 * (k + 1) : ℕ) : ℝ) / 2 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, rpow_natCast] at h
    exact h

/-- **Hunter's sharp lower bound on even-degree CHS polynomials** (`exps-moments.tex:167`):
for every `n ≥ 1`, `m : ℕ`, and unit vector `x : Fin n → ℝ` with `∑ x_j^2 = 1`,
`1 / (2^m · m!) ≤ h_{2m}(x)`. -/
theorem hunter_chsPoly_lower_bound {n : ℕ} (hn : 0 < n) (m : ℕ) {x : Fin n → ℝ}
    (hx : ∑ j : Fin n, (x j) ^ 2 = 1) :
    1 / ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≤
      MvPolynomial.eval x (MvPolynomial.hsymm (Fin n) ℝ (2 * m)) := by
  rw [chsPoly_even_eq_expLinearCombMoment]
  have h := hunter_expLinearCombMoment_even hn m x
  rw [hx, one_pow, mul_one, stdGaussianAbsMoment_two_mul] at h
  have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m * (m.factorial : ℝ) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hfac_pos.le)
  have hcancel : (1 / ((2 * m).factorial : ℝ)) *
      (((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ))) =
      1 / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
    field_simp [hfac_pos.ne', hm_pos.ne']
  rwa [hcancel] at hmul

end Papers.arxiv_2602_03058

end
