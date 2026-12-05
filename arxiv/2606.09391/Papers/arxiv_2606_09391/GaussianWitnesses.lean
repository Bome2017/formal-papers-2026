module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristos Tyralis, Georgia Papacharalampous,
   "Kling-Gupta linear regression", arXiv:2606.09391, https://arxiv.org/abs/2606.09391. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09391.AsymptoticPerformance

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Joint Intended-Domain Gaussian Product-Space Witnesses

Concrete infinite-product probability-space instantiations (`Measure.infinitePi`) verifying joint
habitability and exact closed-form asymptotic limits for both the nonzero cross-covariance Gaussian
linear model and the zero cross-covariance ellipsoid regime, formalized under standard Lean axioms.

## Main declarations

- `section313_iid_gaussian_asymptotic_witness`: joint intended-domain instantiation on the infinite
  i.i.d. product space for $X \sim \mathcal{N}(1, 1)$, $\varepsilon \sim \mathcal{N}(0, 4)$,
  $Y = 0.6 X + 1 + \varepsilon$, establishing exact population moments, estimator convergence,
  identical training/test limits, and negative asymptotic Kling--Gupta NSE.
- `iid_gaussian_zero_crossCov_asymptotic_witness`: joint intended-domain instantiation of the zero
  cross-covariance asymptotic regime on `Measure.infinitePi` with independent Gaussian predictor
  $X \sim \mathcal{N}(1, 1)$ and response $Y \sim \mathcal{N}(1, 4)$, verifying ellipsoid
  accumulation-point test limits (`MSE → 8`, `NSE → -1`, `L_KG → 1`, `KGE → 0`).

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- Section 3.1.3, Table 1 (`tab:numerical_results`),
  Section 3.2, Section 3.4.1 & Section 3.5.2 (Figure 2):
  `section313_iid_gaussian_asymptotic_witness` and `iid_gaussian_zero_crossCov_asymptotic_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open MeasureTheory ProbabilityTheory
open scoped Matrix Topology

section GaussianProductWitnesses

private lemma posDef_fin_one_of_pos {M : Matrix (Fin 1) (Fin 1) ℝ} (hpos : 0 < M 0 0) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    fin_cases i; fin_cases j; rfl
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
    have hquad : star v ⬝ᵥ (M *ᵥ v) = v 0 * (M 0 0 * v 0) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hquad]
    have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
    nlinarith

/-- Joint intended-domain instantiation of the nonzero cross-covariance asymptotic framework on the
infinite i.i.d. product space for the Gaussian linear model $X \sim \mathcal{N}(1, 1)$,
$\varepsilon \sim \mathcal{N}(0, 4)$, $Y = 0.6 X + 1 + \varepsilon$: all estimator and training/test
asymptotic limits hold simultaneously with exact closed-form Gaussian population limits. -/
theorem section313_iid_gaussian_asymptotic_witness :
    let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 1 1).prod (gaussianReal 0 4)
    let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let Xtest : ℕ → (ℕ → ℝ × ℝ) → Fin 1 → ℝ := fun k ω _ ↦ (ω (2 * k + 1)).1
    let Ytest : ℕ → (ℕ → ℝ × ℝ) → ℝ :=
      fun k ω ↦ (3 / 5 : ℝ) * (ω (2 * k + 1)).1 + 1 + (ω (2 * k + 1)).2
    let Xtr : ℕ → (ℕ → ℝ × ℝ) → Fin 1 → ℝ := fun n ω _ ↦ (ω (2 * n)).1
    let Ytr : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ (3 / 5 : ℝ) * (ω (2 * n)).1 + 1 + (ω (2 * n)).2
    IsProbabilityMeasure P ∧
      (popCovMatrix (Xtr 0) P).PosDef ∧
      0 < Var[Ytr 0; P] ∧
      ∫ ω, Ytr 0 ω ∂P = 8 / 5 ∧
      Var[Ytr 0; P] = 109 / 25 ∧
      popCrossCovVec (Xtr 0) (Ytr 0) P ≠ 0 ∧
      popOlsCorrZero (Xtr 0) (Ytr 0) P = 3 / √109 ∧
      (∀ᵐ ω ∂P,
        Filter.Tendsto (fun n ↦ olsSlopeVec (sampleDesign Xtr n ω) (sampleVec Ytr n ω) 0)
          Filter.atTop (nhds (3 / 5)) ∧
        Filter.Tendsto (fun n ↦ kgSlopeVec (sampleDesign Xtr n ω) (sampleVec Ytr n ω) 0)
          Filter.atTop (nhds (√109 / 5)) ∧
        Filter.Tendsto
          (fun n ↦ nashSutcliffeEfficiency
            (olsTrainPred (sampleDesign Xtr n ω) (sampleVec Ytr n ω)) (sampleVec Ytr n ω))
          Filter.atTop (nhds (9 / 109)) ∧
        Filter.Tendsto
          (fun k ↦ nashSutcliffeEfficiency
            (linearPred (sampleDesign Xtest k ω) (popOlsSlopeVec (Xtr 0) (Ytr 0) P)
              (popOlsInterceptVal (Xtr 0) (Ytr 0) P)) (sampleVec Ytest k ω))
          Filter.atTop (nhds (9 / 109)) ∧
        Filter.Tendsto
          (fun n ↦ klingGuptaEfficiency
            (kgTrainPred (sampleDesign Xtr n ω) (sampleVec Ytr n ω)) (sampleVec Ytr n ω))
          Filter.atTop (nhds (3 / √109)) ∧
        Filter.Tendsto
          (fun k ↦ klingGuptaEfficiency
            (linearPred (sampleDesign Xtest k ω) (popKgSlopeVec (Xtr 0) (Ytr 0) P)
              (popKgInterceptVal (Xtr 0) (Ytr 0) P)) (sampleVec Ytest k ω))
          Filter.atTop (nhds (3 / √109))) ∧
      (2 * popOlsCorrZero (Xtr 0) (Ytr 0) P - 1 < 0) := by
  intro μ₀ P Xtest Ytest Xtr Ytr
  have : IsProbabilityMeasure μ₀ := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  let φ : ℝ × ℝ → (Fin 1 → ℝ) × ℝ :=
    fun p ↦ (fun _ ↦ p.1, (3 / 5 : ℝ) * p.1 + 1 + p.2)
  have hφ_meas : Measurable φ :=
    (Measurable.of_eval fun _ ↦ measurable_fst).prodMk
      (((measurable_const.mul measurable_fst).add measurable_const).add measurable_snd)
  have h_eval_mp : ∀ n : ℕ, MeasurePreserving (Function.eval n) P μ₀ := fun n ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) n
  have h_iindep : iIndepFun (fun n : ℕ ↦ fun ω : ℕ → ℝ × ℝ ↦ ω n) P :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hindTr : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtr i ω, Ytr i ω)) (fun ω ↦ (Xtr j ω, Ytr j ω)) P := by
    intro i j hij
    have h2 : 2 * i ≠ 2 * j := by omega
    exact (h_iindep.indepFun h2).comp hφ_meas hφ_meas
  have hindTe : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (Xtest i ω, Ytest i ω)) (fun ω ↦ (Xtest j ω, Ytest j ω)) P := by
    intro i j hij
    have h2 : 2 * i + 1 ≠ 2 * j + 1 := by omega
    exact (h_iindep.indepFun h2).comp hφ_meas hφ_meas
  have hid_eval : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → ℝ × ℝ ↦ ω k) (fun ω ↦ ω 0) P P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(h_eval_mp k).map_eq, (h_eval_mp 0).map_eq]⟩
  have hid_eval1 : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → ℝ × ℝ ↦ ω k) (fun ω ↦ ω 1) P P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 1).aemeasurable, by
      rw [(h_eval_mp k).map_eq, (h_eval_mp 1).map_eq]⟩
  have hidTr : ∀ i, IdentDistrib (fun ω ↦ (Xtr i ω, Ytr i ω))
      (fun ω ↦ (Xtr 0 ω, Ytr 0 ω)) P P := fun i ↦
    (hid_eval (2 * i)).comp hφ_meas
  have hidTe : ∀ i, IdentDistrib (fun ω ↦ (Xtest i ω, Ytest i ω))
      (fun ω ↦ (Xtest 0 ω, Ytest 0 ω)) P P := fun i ↦
    (hid_eval1 (2 * i + 1)).comp hφ_meas
  have hsame : IdentDistrib (fun ω ↦ (Xtest 0 ω, Ytest 0 ω))
      (fun ω ↦ (Xtr 0 ω, Ytr 0 ω)) P P :=
    (hid_eval 1).comp hφ_meas
  have hX0_mp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) P (gaussianReal 1 1) :=
    measurePreserving_fst.comp (h_eval_mp 0)
  have hε0_mp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).2) P (gaussianReal 0 4) :=
    measurePreserving_snd.comp (h_eval_mp 0)
  have hX0_L2 : MemLp (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) 2 P :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hX0_mp
  have hε0_L2 : MemLp (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).2) 2 P :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hε0_mp
  have hXtr2 : ∀ j : Fin 1, MemLp (fun ω ↦ Xtr 0 ω j) 2 P := fun _ ↦ hX0_L2
  have hYtr2 : MemLp (Ytr 0) 2 P :=
    ((hX0_L2.const_mul (3 / 5 : ℝ)).add (memLp_const 1)).add hε0_L2
  have hX0_int : ∫ ω, (ω 0).1 ∂P = 1 := by
    simpa [hX0_mp.map_eq, integral_id_gaussianReal] using
      (integral_map (μ := P) hX0_mp.measurable.aemeasurable aestronglyMeasurable_id).symm
  have hε0_int : ∫ ω, (ω 0).2 ∂P = 0 := by
    simpa [hε0_mp.map_eq, integral_id_gaussianReal] using
      (integral_map (μ := P) hε0_mp.measurable.aemeasurable aestronglyMeasurable_id).symm
  have hX0_var : Var[fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1; P] = 1 := by
    simpa [variance_fun_id_gaussianReal] using
      hX0_mp.variance_fun_comp (f := fun x : ℝ ↦ x) aemeasurable_id
  have hε0_var : Var[fun ω : ℕ → ℝ × ℝ ↦ (ω 0).2; P] = 4 := by
    simpa [variance_fun_id_gaussianReal] using
      hε0_mp.variance_fun_comp (f := fun x : ℝ ↦ x) aemeasurable_id
  have hXε_cov : cov[fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1, fun ω ↦ (ω 0).2; P] = 0 := by
    have hmap : P.map (Function.eval 0) = μ₀ := (h_eval_mp 0).map_eq
    have hcov_map : cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.2; P.map (Function.eval 0)] =
        cov[fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1, fun ω ↦ (ω 0).2; P] :=
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable
    rw [← hcov_map, hmap]
    exact covariance_fst_snd_prod (memLp_id_gaussianReal' 2 (by norm_num))
      (memLp_id_gaussianReal' 2 (by norm_num))
  have hYtr_mean : ∫ ω, Ytr 0 ω ∂P = 8 / 5 := by
    have hiX := hX0_L2.integrable one_le_two
    have hiε := hε0_L2.integrable one_le_two
    have h1 : Integrable (fun ω : ℕ → ℝ × ℝ ↦ (3 / 5 : ℝ) * (ω 0).1 + 1) P :=
      (hiX.const_mul (3 / 5 : ℝ)).add (integrable_const (1 : ℝ))
    change ∫ ω, ((3 / 5 : ℝ) * (ω 0).1 + 1) + (ω 0).2 ∂P = 8 / 5
    rw [integral_add h1 hiε, integral_add (hiX.const_mul (3 / 5 : ℝ)) (integrable_const (1 : ℝ)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hX0_int, hε0_int]
    norm_num
  have hYtr_var : Var[Ytr 0; P] = 109 / 25 := by
    have hfun : Ytr 0 = fun ω ↦ ((3 / 5 : ℝ) * (ω 0).1 + 1) + (ω 0).2 := rfl
    have h1L2 : MemLp (fun ω : ℕ → ℝ × ℝ ↦ (3 / 5 : ℝ) * (ω 0).1 + 1) 2 P :=
      (hX0_L2.const_mul _).add (memLp_const 1)
    have hcov1 : cov[fun ω : ℕ → ℝ × ℝ ↦ (3 / 5 : ℝ) * (ω 0).1 + 1,
        fun ω ↦ (ω 0).2; P] = 0 := by
      rw [covariance_add_const_left (hX0_L2.integrable one_le_two |>.const_mul _),
        covariance_const_mul_left, hXε_cov, mul_zero]
    rw [hfun, variance_fun_add h1L2 hε0_L2, hcov1,
      variance_add_const (hX0_L2.aestronglyMeasurable.const_mul _),
      variance_const_mul, hX0_var, hε0_var]
    norm_num
  have hYtr_var_pos : 0 < Var[Ytr 0; P] := by rw [hYtr_var]; norm_num
  have hYtr_mean_ne : ∫ ω, Ytr 0 ω ∂P ≠ 0 := by rw [hYtr_mean]; norm_num
  have hCov00 : popCovMatrix (Xtr 0) P 0 0 = 1 := by
    rw [popCovMatrix_diag hX0_L2.aestronglyMeasurable.aemeasurable]
    exact hX0_var
  have hCovPos : (popCovMatrix (Xtr 0) P).PosDef :=
    posDef_fin_one_of_pos (by rw [hCov00]; norm_num)
  have hCross0 : popCrossCovVec (Xtr 0) (Ytr 0) P 0 = 3 / 5 := by
    rw [popCrossCovVec_apply]
    have hfun : Ytr 0 = (fun ω ↦ (3 / 5 : ℝ) * (ω 0).1 + 1) + (fun ω ↦ (ω 0).2) := rfl
    have h1L2 : MemLp (fun ω : ℕ → ℝ × ℝ ↦ (3 / 5 : ℝ) * (ω 0).1 + 1) 2 P :=
      (hX0_L2.const_mul _).add (memLp_const 1)
    change cov[fun ω ↦ (ω 0).1, Ytr 0; P] = 3 / 5
    rw [hfun, covariance_add_right hX0_L2 h1L2 hε0_L2, hXε_cov, add_zero,
      covariance_add_const_right ((hX0_L2.integrable one_le_two).const_mul _) 1,
      covariance_const_mul_right, covariance_self hX0_L2.aestronglyMeasurable.aemeasurable,
      hX0_var]
    norm_num
  have hCrossNe : popCrossCovVec (Xtr 0) (Ytr 0) P ≠ 0 := by
    intro h0
    have := congrFun h0 0
    rw [hCross0, Pi.zero_apply] at this
    norm_num at this
  have hInv00 : (popCovMatrix (Xtr 0) P)⁻¹ 0 0 = 1 := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.det_fin_one, hCov00,
      Ring.inverse_one, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hOlsSlope0 : popOlsSlopeVec (Xtr 0) (Ytr 0) P 0 = 3 / 5 := by
    rw [popOlsSlopeVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hInv00, hCross0, one_mul]
  have hOlsStd : popOlsStdDev (Xtr 0) (Ytr 0) P = 3 / 5 := by
    rw [popOlsStdDev_def, dotProduct, Fin.sum_univ_one, hCross0, hOlsSlope0]
    rw [show (3 / 5 : ℝ) * (3 / 5) = (3 / 5) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hSqrtVarY : √Var[Ytr 0; P] = √109 / 5 := by
    rw [hYtr_var, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 109),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  have hKgSlope0 : popKgSlopeVec (Xtr 0) (Ytr 0) P 0 = √109 / 5 := by
    rw [popKgSlopeVec_apply, hSqrtVarY, hOlsStd, hOlsSlope0]
    ring
  have hRho : popOlsCorrZero (Xtr 0) (Ytr 0) P = 3 / √109 := by
    rw [popOlsCorrZero_eq_div hCovPos, hOlsStd, hSqrtVarY]
    have h109 : √(109 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h109]
  have hRhoSq : popOlsCorrZero (Xtr 0) (Ytr 0) P ^ 2 = 9 / 109 := by
    rw [hRho, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 109)]
    norm_num
  have hNseNeg : 2 * popOlsCorrZero (Xtr 0) (Ytr 0) P - 1 < 0 := by
    rw [hRho]
    have h6lt : (6 : ℝ) < √109 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h109pos : (0 : ℝ) < √109 := Real.sqrt_pos.mpr (by norm_num)
    rw [sub_lt_zero, mul_div_assoc', div_lt_one h109pos]
    linarith
  have hae :
      ∀ᵐ ω ∂P,
        Filter.Tendsto (fun n ↦ olsSlopeVec (sampleDesign Xtr n ω) (sampleVec Ytr n ω) 0)
          Filter.atTop (nhds (3 / 5)) ∧
        Filter.Tendsto (fun n ↦ kgSlopeVec (sampleDesign Xtr n ω) (sampleVec Ytr n ω) 0)
          Filter.atTop (nhds (√109 / 5)) ∧
        Filter.Tendsto
          (fun n ↦ nashSutcliffeEfficiency
            (olsTrainPred (sampleDesign Xtr n ω) (sampleVec Ytr n ω)) (sampleVec Ytr n ω))
          Filter.atTop (nhds (9 / 109)) ∧
        Filter.Tendsto
          (fun k ↦ nashSutcliffeEfficiency
            (linearPred (sampleDesign Xtest k ω) (popOlsSlopeVec (Xtr 0) (Ytr 0) P)
              (popOlsInterceptVal (Xtr 0) (Ytr 0) P)) (sampleVec Ytest k ω))
          Filter.atTop (nhds (9 / 109)) ∧
        Filter.Tendsto
          (fun n ↦ klingGuptaEfficiency
            (kgTrainPred (sampleDesign Xtr n ω) (sampleVec Ytr n ω)) (sampleVec Ytr n ω))
          Filter.atTop (nhds (3 / √109)) ∧
        Filter.Tendsto
          (fun k ↦ klingGuptaEfficiency
            (linearPred (sampleDesign Xtest k ω) (popKgSlopeVec (Xtr 0) (Ytr 0) P)
              (popKgInterceptVal (Xtr 0) (Ytr 0) P)) (sampleVec Ytest k ω))
          Filter.atTop (nhds (3 / √109)) := by
    filter_upwards
      [ae_tendsto_olsSlopeVec hindTr hidTr hXtr2 hYtr2 hCovPos,
       ae_tendsto_kgSlopeVec hindTr hidTr hXtr2 hYtr2 hCovPos hCrossNe,
       ae_tendsto_train_and_test_ols_same_limits hindTr hidTr hindTe hidTe hsame hXtr2 hYtr2
        hCovPos hYtr_var_pos hYtr_mean_ne hCrossNe,
       ae_tendsto_train_and_test_kg_same_limits hindTr hidTr hindTe hidTe hsame hXtr2 hYtr2
        hCovPos hYtr_var_pos hYtr_mean_ne hCrossNe] with ω hols hkg holsTT hkgTT
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hOlsSlope0] using (tendsto_pi_nhds.mp hols) 0
    · simpa only [hKgSlope0] using (tendsto_pi_nhds.mp hkg) 0
    · simpa only [hRhoSq] using holsTT.2.2.1
    · simpa only [hRhoSq] using holsTT.2.2.2.1
    · simpa only [hRho] using hkgTT.2.2.2.2.2.2.1
    · simpa only [hRho] using hkgTT.2.2.2.2.2.2.2
  exact ⟨inferInstance, hCovPos, hYtr_var_pos, hYtr_mean, hYtr_var, hCrossNe, hRho, hae, hNseNeg⟩

/-- Joint intended-domain instantiation of the zero cross-covariance asymptotic regime on the
infinite i.i.d. product space with independent Gaussian predictor $X \sim \mathcal{N}(1, 1)$ and
response $Y \sim \mathcal{N}(1, 4)$: every asymptotic ellipsoid point `(aStar, bStar)` achieves
test-set limits `MSE → 8`, `NSE → -1`, `L_KG → 1`, and `KGE → 0`. -/
theorem iid_gaussian_zero_crossCov_asymptotic_witness :
    let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 1 1).prod (gaussianReal 1 4)
    let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let X : ℕ → (ℕ → ℝ × ℝ) → Fin 1 → ℝ := fun i ω _ ↦ (ω i).1
    let Y : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
    let aStar : Fin 1 → ℝ := fun _ ↦ 2
    let bStar : ℝ := -1
    IsProbabilityMeasure P ∧
      (popCovMatrix (X 0) P).PosDef ∧
      0 < Var[Y 0; P] ∧
      ∫ ω, Y 0 ω ∂P = 1 ∧
      popCrossCovVec (X 0) (Y 0) P = 0 ∧
      aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P] ∧
      bStar = (∫ ω, Y 0 ω ∂P) - popMeanVec (X 0) P ⬝ᵥ aStar ∧
      ∀ᵐ ω ∂P,
        Filter.Tendsto
          (fun k ↦ sampleMSEVec (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds 8) ∧
        Filter.Tendsto
          (fun k ↦ nashSutcliffeEfficiency
            (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds (-1)) ∧
        Filter.Tendsto
          (fun k ↦ klingGuptaLoss
            (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto
          (fun k ↦ klingGuptaEfficiency
            (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds 0) := by
  intro μ₀ P X Y aStar bStar
  have : IsProbabilityMeasure μ₀ := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  let φ : ℝ × ℝ → (Fin 1 → ℝ) × ℝ := fun p ↦ (fun _ ↦ p.1, p.2)
  have hφ_meas : Measurable φ :=
    (Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd
  have h_eval_mp : ∀ n : ℕ, MeasurePreserving (Function.eval n) P μ₀ := fun n ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) n
  have h_iindep : iIndepFun (fun n : ℕ ↦ fun ω : ℕ → ℝ × ℝ ↦ ω n) P :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hind : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P :=
    fun _ _ hij ↦ (h_iindep.indepFun hij).comp hφ_meas hφ_meas
  have hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P := fun i ↦
    (⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(h_eval_mp i).map_eq, (h_eval_mp 0).map_eq]⟩ :
      IdentDistrib (fun ω : ℕ → ℝ × ℝ ↦ ω i) (fun ω ↦ ω 0) P P).comp hφ_meas
  have hX0_mp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) P (gaussianReal 1 1) :=
    measurePreserving_fst.comp (h_eval_mp 0)
  have hY0_mp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).2) P (gaussianReal 1 4) :=
    measurePreserving_snd.comp (h_eval_mp 0)
  have hX0_L2 : MemLp (fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1) 2 P :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hX0_mp
  have hY0_L2 : MemLp (Y 0) 2 P :=
    (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hY0_mp
  have hX2 : ∀ j : Fin 1, MemLp (fun ω ↦ X 0 ω j) 2 P := fun _ ↦ hX0_L2
  have hX0_int : ∫ ω, (ω 0).1 ∂P = 1 := by
    simpa [hX0_mp.map_eq, integral_id_gaussianReal] using
      (integral_map (μ := P) hX0_mp.measurable.aemeasurable aestronglyMeasurable_id).symm
  have hY0_int : ∫ ω, Y 0 ω ∂P = 1 := by
    simpa [Y, hY0_mp.map_eq, integral_id_gaussianReal] using
      (integral_map (μ := P) hY0_mp.measurable.aemeasurable aestronglyMeasurable_id).symm
  have hX0_var : Var[fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1; P] = 1 := by
    simpa [variance_fun_id_gaussianReal] using
      hX0_mp.variance_fun_comp (f := fun x : ℝ ↦ x) aemeasurable_id
  have hY0_var : Var[Y 0; P] = 4 := by
    simpa [variance_fun_id_gaussianReal] using
      hY0_mp.variance_fun_comp (f := fun x : ℝ ↦ x) aemeasurable_id
  have hY0_var_pos : 0 < Var[Y 0; P] := by rw [hY0_var]; norm_num
  have hY0_mean_ne : ∫ ω, Y 0 ω ∂P ≠ 0 := by rw [hY0_int]; norm_num
  have hCov00 : popCovMatrix (X 0) P 0 0 = 1 := by
    rw [popCovMatrix_diag hX0_L2.aestronglyMeasurable.aemeasurable]
    exact hX0_var
  have hCovPos : (popCovMatrix (X 0) P).PosDef :=
    posDef_fin_one_of_pos (by rw [hCov00]; norm_num)
  have hCross0 : popCrossCovVec (X 0) (Y 0) P = 0 := by
    ext j
    fin_cases j
    rw [popCrossCovVec_apply, Pi.zero_apply]
    have hmap : P.map (Function.eval 0) = μ₀ := (h_eval_mp 0).map_eq
    have hcov_map : cov[fun p : ℝ × ℝ ↦ p.1, fun p : ℝ × ℝ ↦ p.2; P.map (Function.eval 0)] =
        cov[fun ω : ℕ → ℝ × ℝ ↦ (ω 0).1, Y 0; P] :=
      covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable
    change cov[fun ω ↦ (ω 0).1, Y 0; P] = 0
    rw [← hcov_map, hmap]
    exact covariance_fst_snd_prod (memLp_id_gaussianReal' 2 (by norm_num))
      (memLp_id_gaussianReal' 2 (by norm_num))
  have hell : aStar ⬝ᵥ (popCovMatrix (X 0) P *ᵥ aStar) = Var[Y 0; P] := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, aStar, hCov00, hY0_var]
    norm_num
  have hbEq : bStar = (∫ ω, Y 0 ω ∂P) - popMeanVec (X 0) P ⬝ᵥ aStar := by
    simp only [bStar, dotProduct, Fin.sum_univ_one, popMeanVec_apply, aStar, hY0_int]
    change (-1 : ℝ) = 1 - (∫ ω, (ω 0).1 ∂P) * 2
    rw [hX0_int]
    norm_num
  have hae :
      ∀ᵐ ω ∂P,
        Filter.Tendsto
          (fun k ↦ sampleMSEVec (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds 8) ∧
        Filter.Tendsto
          (fun k ↦ nashSutcliffeEfficiency
            (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds (-1)) ∧
        Filter.Tendsto
          (fun k ↦ klingGuptaLoss
            (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto
          (fun k ↦ klingGuptaEfficiency
            (linearPred (sampleDesign X k ω) aStar bStar) (sampleVec Y k ω))
          Filter.atTop (nhds 0) := by
    filter_upwards
      [ae_tendsto_test_sampleMSEVec_kg_zero hind hid hX2 hY0_L2 hCross0 hell hbEq,
       ae_tendsto_test_nse_kg_zero hind hid hX2 hY0_L2 hY0_var_pos hCross0 hell hbEq,
       ae_tendsto_test_klingGuptaLoss_kg_zero hind hid hX2 hY0_L2 hY0_var_pos hY0_mean_ne hCross0
        hell hbEq,
       ae_tendsto_test_kge_kg_zero hind hid hX2 hY0_L2 hY0_var_pos hY0_mean_ne hCross0
        hell hbEq] with ω h1 h2 h3 h4
    refine ⟨?_, h2, h3, h4⟩
    have h8 : 2 * Var[Y 0; P] = 8 := by rw [hY0_var]; norm_num
    simpa only [h8] using h1
  exact ⟨inferInstance, hCovPos, hY0_var_pos, hY0_int, hCross0, hell, hbEq, hae⟩

end GaussianProductWitnesses

end Papers.arxiv_2606_09391
