module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.AsymptoticNormality

import PaperLib.Statistics.Survival.GiniMeanDiff
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Variance Discrepancy Counterexamples for Theorem 1

Discrete three-point and atomless continuous (`NullSingletonClass`) counterexamples demonstrating
the variance discrepancy between the oracle asymptotic variance formula
$\mathbf{a}^\top \Sigma \mathbf{a}$ stated in Theorem 1 of Suresh, Kattumannil, and Ghosh
(`arXiv:2610.34932v1`, lines 374–386) and the true plug-in delta-method asymptotic variance
$\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$, proved under standard Lean axioms.

## Main declarations

- `exists_cmDeltaGrad_variance_ne_oracle_variance`: three-point witness where the plug-in
  variance vanishes while the oracle variance equals $1 / 4$.
- `exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance`: atomless uniform-mixture witness
  ($Y \sim \mathrm{Bernoulli}(1/2)$, $X \mid (Y = 0) \sim \mathrm{Uniform}(0, 1)$,
  $X \mid (Y = 1) \sim \mathrm{Uniform}(2, 5)$) where
  $\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g} = \mathbf{a}^\top \Sigma \mathbf{a} - 1 / 9
  < \mathbf{a}^\top \Sigma \mathbf{a}$.
- `not_tendstoInDistribution_cmHat_gaussianReal_of_var_ne` and
  `not_tendstoInDistribution_cmHat_oracleVar_of_var_ne`: general distributional refutations of
  literal Theorem 1 whenever the plug-in and oracle variances differ.
- `exists_not_tendstoInDistribution_cmHat_oracleVar` and
  `exists_nullSingleton_not_tendstoInDistribution_cmHat_oracleVar`: discrete and atomless
  continuous (`NullSingletonClass`) distributional counterexamples to literal Theorem 1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_34932

/-! ### Variance Discrepancy Counterexamples (Theorem 1) -/

section VarianceDiscrepancy

private lemma dotProduct_mulVec_covMatrix_eq_integral_sq {m : ℕ} {α : Type*}
    [MeasurableSpace α] (ν : Measure α)
    {f : Fin m → α → ℝ} (hf : ∀ i, MemLp (f i) 2 ν) (hm : ∀ i, ∫ a, f i a ∂ν = 0)
    (v : Fin m → ℝ) :
    v ⬝ᵥ (Matrix.of fun i j ↦ cov[f i, f j; ν]).mulVec v =
      ∫ a, (∑ i : Fin m, v i * f i a) ^ 2 ∂ν := by
  have hcov (i j : Fin m) : cov[f i, f j; ν] = ∫ a, f i a * f j a ∂ν := by
    simp [covariance, hm i, hm j]
  have hint (i j : Fin m) : Integrable (fun a ↦ (v i * f i a) * (v j * f j a)) ν :=
    ((hf i).const_mul (v i)).integrable_mul ((hf j).const_mul (v j))
  have hterm (i j : Fin m) :
      v i * ((∫ a, f i a * f j a ∂ν) * v j) = ∫ a, v i * f i a * (v j * f j a) ∂ν := by
    calc v i * ((∫ a, f i a * f j a ∂ν) * v j)
        = ∫ a, v i * ((f i a * f j a) * v j) ∂ν := by
          rw [← integral_mul_const, ← integral_const_mul]
      _ = ∫ a, v i * f i a * (v j * f j a) ∂ν :=
          integral_congr_ae (ae_of_all _ fun a ↦ by ring)
  have hlin : (v ⬝ᵥ (Matrix.of fun i j ↦ cov[f i, f j; ν]).mulVec v) =
      ∑ i : Fin m, ∑ j : Fin m, ∫ a, v i * f i a * (v j * f j a) ∂ν := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, hcov]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
  have hinner (i : Fin m) :
      (∑ j : Fin m, ∫ a, v i * f i a * (v j * f j a) ∂ν) =
        ∫ a, ∑ j : Fin m, v i * f i a * (v j * f j a) ∂ν :=
    (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  rw [hlin]
  simp_rw [hinner]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

private lemma integrable_threeDirac (f : ℝ × Fin 2 → ℝ) :
    Integrable f
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), (0 : Fin 2)) +
        ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (1, 1) + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (-1, 1))) :=
  ((integrable_dirac (a := ((0 : ℝ), (0 : Fin 2))) eNorm_lt_top).smul_measure
      (ENNReal.inv_ne_top.mpr (by norm_num))).add_measure
    (((integrable_dirac (a := ((1 : ℝ), (1 : Fin 2))) eNorm_lt_top).smul_measure
        (ENNReal.inv_ne_top.mpr (by norm_num))).add_measure
      ((integrable_dirac (a := ((-1 : ℝ), (1 : Fin 2))) eNorm_lt_top).smul_measure
        (ENNReal.inv_ne_top.mpr (by norm_num))))

private lemma integral_threeDirac (f : ℝ × Fin 2 → ℝ) :
    ∫ w, f w ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), (0 : Fin 2)) +
        ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (1, 1) + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (-1, 1))) =
      2⁻¹ * f (0, 0) + (4⁻¹ * f (1, 1) + 4⁻¹ * f (-1, 1)) := by
  have h1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), (0 : Fin 2))) :=
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have h2 : Integrable f ((4 : ℝ≥0∞)⁻¹ • Measure.dirac ((1 : ℝ), (1 : Fin 2))) :=
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have h3 : Integrable f ((4 : ℝ≥0∞)⁻¹ • Measure.dirac ((-1 : ℝ), (1 : Fin 2))) :=
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [integral_add_measure h1 (h2.add_measure h3), integral_add_measure h2 h3,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac f _, integral_dirac f _, integral_dirac f _]
  simp [smul_eq_mul]

/-- **Theorem 1 variance discrepancy counterexample**: on
$\mu = \frac{1}{2}\delta_{(0,0)} + \frac{1}{4}\delta_{(1,1)} + \frac{1}{4}\delta_{(-1,1)}$, all
category probabilities are strictly positive ($p_0 = p_1 = 1/2$) and $X \in L^2(\mu)$, yet the
plug-in delta-method asymptotic variance $\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g} = 0$
differs from the oracle asymptotic variance $\mathbf{a}^\top \Sigma \mathbf{a} = 1/4$ claimed in
`main.tex` Theorem 1 (lines 374–386). -/
theorem exists_cmDeltaGrad_variance_ne_oracle_variance :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) = 0 ∧
      cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) = 1 / 4 ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) ≠
        cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) := by
  let μ : Measure (ℝ × Fin 2) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), (0 : Fin 2)) +
      ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (1, 1) + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (-1, 1))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    have h4 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
    rw [h4, ENNReal.inv_two_add_inv_two]
  have hp0 : catProb μ 0 = 1 / 2 := by
    rw [catProb_def, Measure.real]
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    norm_num
  have hp1 : catProb μ 1 = 1 / 2 := by
    rw [catProb_def, Measure.real]
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    norm_num [ENNReal.toReal_add]
  have hp : ∀ k : Fin 2, 0 < catProb μ k := fun k ↦ by
    fin_cases k
    · change 0 < catProb μ 0; rw [hp0]; norm_num
    · change 0 < catProb μ 1; rw [hp1]; norm_num
  have hX : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ :=
    (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).mpr
      (integrable_threeDirac _)
  have hupdate (h : (Fin 2 → ℝ × Fin 2) → ℝ) (w : ℝ × Fin 2) :
      ∫ y : Fin 2 → ℝ × Fin 2, h (Function.update y 0 w) ∂(Measure.pi fun _ : Fin 2 ↦ μ) =
        ∫ w₂ : ℝ × Fin 2, h ![w, w₂] ∂μ := by
    have hfn : (fun y : Fin 2 → ℝ × Fin 2 ↦ h (Function.update y 0 w)) =
        fun y ↦ h ![w, (MeasurableEquiv.finTwoArrow y).2] :=
      funext fun y ↦ congrArg h <| funext fun i ↦ by fin_cases i <;> rfl
    rw [hfn, (measurePreserving_finTwoArrow μ).integral_comp'
        (g := fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ h ![w, p.2]),
      integral_fun_snd (f := fun w₂ : ℝ × Fin 2 ↦ h ![w, w₂]), probReal_univ, one_smul]
  have hproj_u (w : ℝ × Fin 2) :
      uStatProj1 μ uKernel w =
        (2⁻¹ * |w.1| + (4⁻¹ * |w.1 - 1| + 4⁻¹ * |w.1 + 1|)) - 3 / 4 := by
    rw [uStatProj1_def, hupdate]
    have hm1 (x : ℝ) : ∫ w₂ : ℝ × Fin 2, |x - w₂.1| ∂μ =
        2⁻¹ * |x| + (4⁻¹ * |x - 1| + 4⁻¹ * |x + 1|) := by
      simpa [sub_zero, sub_neg_eq_add] using
        integral_threeDirac (fun w₂ ↦ |x - w₂.1|)
    have hmean_u : uStatMean μ uKernel = 3 / 4 := by
      rw [uStatMean_uKernel]
      have hf_int : Integrable (fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ |z.1.1 - z.2.1|)
          (μ.prod μ) :=
        ((measurePreserving_fst.integrable_comp_of_integrable (hX.integrable one_le_two)).sub
          (measurePreserving_snd.integrable_comp_of_integrable (hX.integrable one_le_two))).abs
      rw [integral_prod _ hf_int]
      simp_rw [hm1]
      rw [integral_threeDirac]
      norm_num
    have hcons : (∫ w₂ : ℝ × Fin 2, uKernel ![w, w₂] ∂μ) =
        ∫ w₂ : ℝ × Fin 2, |w.1 - w₂.1| ∂μ :=
      integral_congr_ae (ae_of_all _ fun w₂ ↦ by simp [uKernel_def])
    rw [hcons, hm1, hmean_u]
  have hmean0 : uStatMean μ (uSubKernel 0) = 0 := by
    rw [uStatMean_uSubKernel]
    have hf_int : Integrable (fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
        |z.1.1 - z.2.1| * if z.1.2 = 0 ∧ z.2.2 = 0 then 1 else 0) (μ.prod μ) :=
      ((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        ((memLp_two_uSubKernel μ hX 0).integrable one_le_two)).congr
        (ae_of_all _ fun z ↦ by dsimp; rw [uSubKernel_def]; rfl)
    rw [integral_prod _ hf_int]
    have hin (w₁ : ℝ × Fin 2) :
        ∫ w₂ : ℝ × Fin 2, |w₁.1 - w₂.1| * if w₁.2 = 0 ∧ w₂.2 = 0 then (1 : ℝ) else 0 ∂μ =
          if w₁.2 = 0 then 2⁻¹ * |w₁.1| else 0 := by
      rw [integral_threeDirac]
      by_cases h0 : w₁.2 = 0 <;> simp [h0, sub_zero]
    simp_rw [hin]
    rw [integral_threeDirac]
    norm_num
  have hproj_u0 (w : ℝ × Fin 2) :
      uStatProj1 μ (uSubKernel 0) w = if w.2 = 0 then 2⁻¹ * |w.1| else 0 := by
    rw [uStatProj1_def, hupdate, hmean0, sub_zero, integral_threeDirac]
    by_cases h0 : w.2 = 0 <;> simp [uSubKernel_def, h0, sub_zero]
  have hmean1 : uStatMean μ (uSubKernel 1) = 1 / 4 := by
    rw [uStatMean_uSubKernel]
    have hf_int : Integrable (fun z : (ℝ × Fin 2) × (ℝ × Fin 2) ↦
        |z.1.1 - z.2.1| * if z.1.2 = 1 ∧ z.2.2 = 1 then 1 else 0) (μ.prod μ) :=
      ((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        ((memLp_two_uSubKernel μ hX 1).integrable one_le_two)).congr
        (ae_of_all _ fun z ↦ by dsimp; rw [uSubKernel_def]; rfl)
    rw [integral_prod _ hf_int]
    have hin (w₁ : ℝ × Fin 2) :
        ∫ w₂ : ℝ × Fin 2, |w₁.1 - w₂.1| * if w₁.2 = 1 ∧ w₂.2 = 1 then (1 : ℝ) else 0 ∂μ =
          if w₁.2 = 1 then 4⁻¹ * |w₁.1 - 1| + 4⁻¹ * |w₁.1 + 1| else 0 := by
      rw [integral_threeDirac]
      by_cases h1 : w₁.2 = 1 <;> simp [h1, sub_neg_eq_add]
    simp_rw [hin]
    rw [integral_threeDirac]
    norm_num
  have hproj_u1 (w : ℝ × Fin 2) :
      uStatProj1 μ (uSubKernel 1) w =
        (if w.2 = 1 then 4⁻¹ * |w.1 - 1| + 4⁻¹ * |w.1 + 1| else 0) - 1 / 4 := by
    rw [uStatProj1_def, hupdate, hmean1, integral_threeDirac]
    by_cases h1 : w.2 = 1 <;> simp [uSubKernel_def, h1, sub_neg_eq_add]
  have hdelta_var : cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) = 0 := by
    have hcov_eq : cmFullCovMatrix μ = Matrix.of fun i j ↦
        cov[fun w ↦ cmFullInfluence μ w i, fun w ↦ cmFullInfluence μ w j; μ] := rfl
    rw [hcov_eq, dotProduct_mulVec_covMatrix_eq_integral_sq μ
      (fun j ↦ memLp_two_cmFullInfluence_coord μ hX j)
      (fun j ↦ integral_cmFullInfluence_coord μ hX j)]
    have hlin (w : ℝ × Fin 2) :
        (∑ j : Fin 5, cmDeltaGrad μ j * cmFullInfluence μ w j) ^ 2 =
          ((2 * uStatProj1 μ uKernel w - 2 * (2 * uStatProj1 μ (uSubKernel 0) w) -
            2 * (2 * uStatProj1 μ (uSubKernel 1) w)) +
            ((if w.2 = 1 then (1 : ℝ) else 0) - 1 / 2)) ^ 2 := by
      rw [sum_fin_two_mul_add_one (R := 2), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [cmDeltaGrad_uIdx, cmDeltaGrad_uSubIdx, cmDeltaGrad_pIdx,
        cmFullInfluence_uIdx, cmFullInfluence_uSubIdx, cmFullInfluence_pIdx,
        hp0, hp1, hmean0, hmean1]
      ring
    simp_rw [hlin, hproj_u, hproj_u0, hproj_u1]
    rw [integral_threeDirac]
    norm_num
  have horacle_var : cmOracleWeight (catProb μ) ⬝ᵥ
      (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) = 1 / 4 := by
    have hcov_eq : uStatVecCovMatrix μ = Matrix.of fun i j ↦
        cov[fun w ↦ 2 * uStatProj1 μ (uStatVecKernel i) w,
          fun w ↦ 2 * uStatProj1 μ (uStatVecKernel j) w; μ] := by
      ext i j
      rw [uStatVecCovMatrix_apply, Matrix.of_apply, covariance_const_mul_left,
        covariance_const_mul_right]
      ring
    rw [hcov_eq, dotProduct_mulVec_covMatrix_eq_integral_sq μ
      (fun i ↦ (memLp_two_uStatProj1 μ (memLp_two_uStatVecKernel μ hX i)).const_mul 2)
      (fun i ↦ by
        rw [integral_const_mul,
          integral_uStatProj1 μ ((memLp_two_uStatVecKernel μ hX i).integrable one_le_two),
          mul_zero])]
    have hlin (w : ℝ × Fin 2) :
        (∑ i : Fin 3, cmOracleWeight (catProb μ) i * (2 * uStatProj1 μ (uStatVecKernel i) w)) ^ 2 =
          (2 * uStatProj1 μ uKernel w - 2 * (2 * uStatProj1 μ (uSubKernel 0) w) -
            2 * (2 * uStatProj1 μ (uSubKernel 1) w)) ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_two]
      simp only [cmOracleWeight_zero, cmOracleWeight_succ, uStatVecKernel_zero,
        uStatVecKernel_succ, hp0, hp1]
      ring
    simp_rw [hlin, hproj_u, hproj_u0, hproj_u1]
    rw [integral_threeDirac]
    norm_num
  exact ⟨μ, hμ_prob, hp, hX, hdelta_var, horacle_var, by rw [hdelta_var, horacle_var]; norm_num⟩

/-- **Atomless continuous Theorem 1 variance discrepancy counterexample**: under
$Y \sim \mathrm{Bernoulli}(1/2)$ with $X \mid (Y = 0) \sim \mathrm{Uniform}(0, 1)$ and
$X \mid (Y = 1) \sim \mathrm{Uniform}(2, 5)$, the marginal distribution of $X$ is atomless
(`NullSingletonClass`), $p_0 = p_1 = 1/2$, and $X \in L^2(\mu)$, yet the true plug-in
delta-method variance satisfies
$\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g} =
\mathbf{a}^\top \Sigma \mathbf{a} - 1/9 < \mathbf{a}^\top \Sigma \mathbf{a}$. -/
theorem exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) =
        cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) - 1 / 9 ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) <
        cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) ≠
        cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) := by
  let u0 : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let u1 : Measure ℝ := TauCeti.Probability.uniformMeasure (2 : ℝ) 5
  have : IsProbabilityMeasure u0 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure u1 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let μ0 : Measure (ℝ × Fin 2) := u0.prod (Measure.dirac 0)
  let μ1 : Measure (ℝ × Fin 2) := u1.prod (Measure.dirac 1)
  let μ : Measure (ℝ × Fin 2) := (2 : ℝ≥0∞)⁻¹ • μ0 + (2 : ℝ≥0∞)⁻¹ • μ1
  have hμ_apply (S : Set (ℝ × Fin 2)) :
      μ S = (2 : ℝ≥0∞)⁻¹ * μ0 S + (2 : ℝ≥0∞)⁻¹ * μ1 S := by
    simp [μ, smul_apply, add_apply, smul_eq_mul]
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simp [hμ_apply, measure_univ, ENNReal.inv_two_add_inv_two]⟩
  have hnull : NullSingletonClass (μ.map Prod.fst) := ⟨fun x ↦ by
    have hsing (a b : ℝ) : TauCeti.Probability.uniformMeasure a b {x} = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x),
      show Prod.fst ⁻¹' ({x} : Set ℝ) = {x} ×ˢ univ by ext w; simp,
      hμ_apply, Measure.prod_prod, Measure.prod_prod, hsing 0 1, hsing 2 5]
    simp⟩
  have hp0 : catProb μ 0 = 1 / 2 := by
    rw [catProb_def, Measure.real,
      show {w : ℝ × Fin 2 | w.2 = 0} = univ ×ˢ {(0 : Fin 2)} by ext w; simp,
      hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
    simp
  have hp1 : catProb μ 1 = 1 / 2 := by
    rw [catProb_def, Measure.real,
      show {w : ℝ × Fin 2 | w.2 = 1} = univ ×ˢ {(1 : Fin 2)} by ext w; simp,
      hμ_apply, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
    simp
  have hp : ∀ k : Fin 2, 0 < catProb μ k := fun k ↦ by
    fin_cases k
    · change 0 < catProb μ 0; rw [hp0]; norm_num
    · change 0 < catProb μ 1; rw [hp1]; norm_num
  have hX : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ := by
    refine MemLp.of_bound measurable_fst.aestronglyMeasurable 5 ?_
    rw [ae_iff]
    refine measure_mono_null (t := ({x : ℝ | ¬ |x| ≤ 5} ×ˢ univ)) (fun w hw ↦ ?_) ?_
    · exact show w ∈ ({x : ℝ | ¬ |x| ≤ 5} ×ˢ univ) from by simpa [Real.norm_eq_abs] using hw
    · have hd0 : {x : ℝ | ¬ |x| ≤ 5} ∩ Ioc 0 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, not_le, mem_empty_iff_false,
          iff_false, not_and]; intro hx h0; linarith [abs_of_pos h0]
      have hd1 : {x : ℝ | ¬ |x| ≤ 5} ∩ Ioc 2 5 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, not_le, mem_empty_iff_false,
          iff_false, not_and]; intro hx h2; linarith [abs_of_pos (by linarith : 0 < x)]
      rw [hμ_apply, Measure.prod_prod, Measure.prod_prod,
        TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
        hd0, hd1]
      simp
  have hu0_mem2 : MemLp id 2 u0 := MemLp.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)]
      with x hx
    dsimp only [id]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩)
  have hu1_mem2 : MemLp id 2 u1 := MemLp.of_bound aestronglyMeasurable_id 5 (by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (2 : ℝ)) (b := 5)]
      with x hx
    dsimp only [id]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩)
  have hm00 : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(u0.prod u0) = 1 / 3 := by
    rw [ProbabilityTheory.integral_abs_sub_prod_self u0,
      ProbabilityTheory.giniMeanDiff_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one]
    norm_num
  have hm11 : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(u1.prod u1) = 1 := by
    rw [ProbabilityTheory.integral_abs_sub_prod_self u1,
      ProbabilityTheory.giniMeanDiff_uniformMeasure (a := (2 : ℝ)) (b := 5) (by norm_num)]
    norm_num
  have hm01 : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(u0.prod u1) = 3 := by
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(u0.prod u1), p.1 ∈ Ioc (0 : ℝ) 1 :=
      measurePreserving_fst.quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1))
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(u0.prod u1), p.2 ∈ Ioc (2 : ℝ) 5 :=
      measurePreserving_snd.quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (2 : ℝ)) (b := 5))
    have hcongr : (fun p : ℝ × ℝ ↦ |p.1 - p.2|) =ᵐ[u0.prod u1] fun p ↦ p.2 - p.1 := by
      filter_upwards [hae1, hae2] with p hp1 hp2
      rw [abs_of_nonpos (by linarith [hp1.2, hp2.1]), neg_sub]
    have hp1_int : Integrable (fun p : ℝ × ℝ ↦ p.1) (u0.prod u1) :=
      measurePreserving_fst.integrable_comp_of_integrable (hu0_mem2.integrable one_le_two)
    have hp2_int : Integrable (fun p : ℝ × ℝ ↦ p.2) (u0.prod u1) :=
      measurePreserving_snd.integrable_comp_of_integrable (hu1_mem2.integrable one_le_two)
    rw [integral_congr_ae hcongr, integral_sub hp2_int hp1_int,
      integral_fun_snd (f := fun y : ℝ ↦ y), integral_fun_fst (f := fun x : ℝ ↦ x),
      probReal_univ, probReal_univ, one_smul, one_smul,
      TauCeti.Probability.integral_id_uniformMeasure (a := (2 : ℝ)) (b := 5) (by norm_num),
      TauCeti.Probability.integral_id_uniformMeasure (a := (0 : ℝ)) (b := 1) zero_lt_one]
    norm_num
  have hm10 : ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(u1.prod u0) = 3 := by
    have hc := (Measure.measurePreserving_swap (μ := u0) (ν := u1)).integral_comp
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
    have heq : (fun p : ℝ × ℝ ↦ |p.swap.1 - p.swap.2|) = fun p ↦ |p.1 - p.2| := by
      ext p; simp [abs_sub_comm]
    rw [heq] at hc
    exact hc.symm.trans hm01
  have hprod_eq : μ.prod μ = (4 : ℝ≥0∞)⁻¹ • ((μ0.prod μ0 + μ0.prod μ1) +
      (μ1.prod μ0 + μ1.prod μ1)) := by
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    simp only [smul_apply, add_apply, Measure.prod_prod, smul_eq_mul, hμ_apply]
    rw [show ((2 : ℝ≥0∞)⁻¹ * μ0 A + (2 : ℝ≥0∞)⁻¹ * μ1 A) *
          ((2 : ℝ≥0∞)⁻¹ * μ0 B + (2 : ℝ≥0∞)⁻¹ * μ1 B) =
        ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) *
          ((μ0 A * μ0 B + μ0 A * μ1 B) + (μ1 A * μ0 B + μ1 A * μ1 B)) by ring, h4]
  have hcomp_block (a b : Measure ℝ) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
      (c₁ c₂ : Fin 2) :
      (a.prod (Measure.dirac c₁)).prod (b.prod (Measure.dirac c₂)) =
        (a.prod b).map (fun p : ℝ × ℝ ↦ ((p.1, c₁), (p.2, c₂))) := by
    let φ : ℝ × ℝ → (ℝ × Fin 2) × (ℝ × Fin 2) := fun p ↦ ((p.1, c₁), (p.2, c₂))
    have hφ : Measurable φ :=
      (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)
    have hdir (u : Measure ℝ) [IsProbabilityMeasure u] (c : Fin 2) (S : Set (ℝ × Fin 2))
        (hS : MeasurableSet S) :
        (u.prod (Measure.dirac c)) S = u {x : ℝ | (x, c) ∈ S} := by
      rw [Measure.prod_apply_symm hS, lintegral_dirac' _ (measurable_measure_prodMk_right hS)]
      rfl
    refine Measure.prod_eq fun S T hS hT ↦ ?_
    rw [Measure.map_apply hφ (hS.prod hT),
      show φ ⁻¹' (S ×ˢ T) = {x : ℝ | (x, c₁) ∈ S} ×ˢ {y : ℝ | (y, c₂) ∈ T} by
        ext p; simp [φ],
      Measure.prod_prod, hdir a c₁ S hS, hdir b c₂ T hT]
  have hmap_int (a b : Measure ℝ) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
      (c₁ c₂ : Fin 2) (G : (ℝ × Fin 2) × (ℝ × Fin 2) → ℝ)
      (hG : Integrable G ((a.prod (Measure.dirac c₁)).prod (b.prod (Measure.dirac c₂)))) :
      ∫ q, G q ∂((a.prod (Measure.dirac c₁)).prod (b.prod (Measure.dirac c₂))) =
        ∫ p : ℝ × ℝ, G ((p.1, c₁), (p.2, c₂)) ∂(a.prod b) := by
    let φ : ℝ × ℝ → (ℝ × Fin 2) × (ℝ × Fin 2) := fun p ↦ ((p.1, c₁), (p.2, c₂))
    have hφ : Measurable φ :=
      (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)
    have hmap : ((a.prod (Measure.dirac c₁)).prod (b.prod (Measure.dirac c₂))) = (a.prod b).map φ :=
      hcomp_block a b c₁ c₂
    have hGaes : AEStronglyMeasurable G ((a.prod b).map φ) := hmap ▸ hG.aestronglyMeasurable
    rw [hmap, integral_map hφ.aemeasurable hGaes]
  have hint_prod (G : (ℝ × Fin 2) × (ℝ × Fin 2) → ℝ) (hG : Integrable G (μ.prod μ)) :
      ∫ q, G q ∂(μ.prod μ) =
        4⁻¹ * ((∫ p : ℝ × ℝ, G ((p.1, 0), (p.2, 0)) ∂(u0.prod u0) +
                ∫ p : ℝ × ℝ, G ((p.1, 0), (p.2, 1)) ∂(u0.prod u1)) +
               (∫ p : ℝ × ℝ, G ((p.1, 1), (p.2, 0)) ∂(u1.prod u0) +
                ∫ p : ℝ × ℝ, G ((p.1, 1), (p.2, 1)) ∂(u1.prod u1))) := by
    rw [hprod_eq] at hG
    have hGsum := (integrable_smul_measure (by simp) (by simp)).mp hG
    have hG0 := hGsum.left_of_add_measure
    have hG1 := hGsum.right_of_add_measure
    have hG00 := hG0.left_of_add_measure
    have hG01 := hG0.right_of_add_measure
    have hG10 := hG1.left_of_add_measure
    have hG11 := hG1.right_of_add_measure
    rw [hprod_eq, integral_smul_measure,
      integral_add_measure hG0 hG1, integral_add_measure hG00 hG01,
      integral_add_measure hG10 hG11, hmap_int u0 u0 0 0 G hG00,
      hmap_int u0 u1 0 1 G hG01, hmap_int u1 u0 1 0 G hG10, hmap_int u1 u1 1 1 G hG11]
    simp [smul_eq_mul]
  have hu_mean : uStatMean μ uKernel = 11 / 6 := by
    rw [uStatMean_uKernel, hint_prod]
    · simp only [hm00, hm01, hm10, hm11]; norm_num
    · exact ((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        ((memLp_two_uKernel μ hX).integrable one_le_two)).congr
        (ae_of_all _ fun q ↦ by simp [uKernel_def])
  have hu0_mean : uStatMean μ (uSubKernel 0) = 1 / 12 := by
    rw [uStatMean_uSubKernel, hint_prod]
    · have hc00 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (1 : ℝ) else 0 ∂(u0.prod u0)) = 1 / 3 := by
        simpa using hm00
      have hc01 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then (1 : ℝ) else 0 ∂(u0.prod u1)) = 0 := by simp
      have hc10 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (1 : ℝ) else 0 ∂(u1.prod u0)) = 0 := by simp
      have hc11 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then (1 : ℝ) else 0 ∂(u1.prod u1)) = 0 := by simp
      dsimp only
      rw [hc00, hc01, hc10, hc11]; norm_num
    · exact ((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        ((memLp_two_uSubKernel μ hX 0).integrable one_le_two)).congr
        (ae_of_all _ fun q ↦ by simp [uSubKernel_def])
  have hu1_mean : uStatMean μ (uSubKernel 1) = 1 / 4 := by
    rw [uStatMean_uSubKernel, hint_prod]
    · have hc00 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then (1 : ℝ) else 0 ∂(u0.prod u0)) = 0 := by simp
      have hc01 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (0 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 then (1 : ℝ) else 0 ∂(u0.prod u1)) = 0 := by simp
      have hc10 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (1 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then (1 : ℝ) else 0 ∂(u1.prod u0)) = 0 := by simp
      have hc11 : (∫ p : ℝ × ℝ, |p.1 - p.2| *
          if (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 then (1 : ℝ) else 0 ∂(u1.prod u1)) = 1 := by
        simpa using hm11
      dsimp only
      rw [hc00, hc01, hc10, hc11]; norm_num
    · exact ((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        ((memLp_two_uSubKernel μ hX 1).integrable one_le_two)).congr
        (ae_of_all _ fun q ↦ by simp [uSubKernel_def])
  have hupdate (h : (Fin 2 → ℝ × Fin 2) → ℝ) (w : ℝ × Fin 2) :
      ∫ y : Fin 2 → ℝ × Fin 2, h (Function.update y 0 w) ∂(Measure.pi fun _ : Fin 2 ↦ μ) =
        ∫ w₂ : ℝ × Fin 2, h ![w, w₂] ∂μ := by
    have hfn : (fun y : Fin 2 → ℝ × Fin 2 ↦ h (Function.update y 0 w)) =
        fun y ↦ h ![w, (MeasurableEquiv.finTwoArrow y).2] :=
      funext fun y ↦ congrArg h <| funext fun i ↦ by fin_cases i <;> rfl
    rw [hfn, (measurePreserving_finTwoArrow μ).integral_comp'
        (g := fun p : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ h ![w, p.2]),
      integral_fun_snd (f := fun w₂ : ℝ × Fin 2 ↦ h ![w, w₂]), probReal_univ, one_smul]
  let ind0 : ℝ × Fin 2 → ℝ := fun w ↦ if w.2 = 0 then 1 else 0
  have hind0_mem : MemLp ind0 2 μ :=
    memLp_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun w ↦ by
      rw [mem_Icc]; split_ifs <;> norm_num)
      (measurable_catInd 0).aestronglyMeasurable 2
  have hind0_int : Integrable ind0 μ := integrable_catInd μ 0
  have hproj_ind (h : (Fin 2 → ℝ × Fin 2) → ℝ)
      (hh : MemLp h 2 (Measure.pi fun _ : Fin 2 ↦ μ)) :
      ∫ w₁ : ℝ × Fin 2, uStatProj1 μ h w₁ * ind0 w₁ ∂μ =
        (∫ q : (ℝ × Fin 2) × (ℝ × Fin 2), h ![q.1, q.2] * ind0 q.1 ∂(μ.prod μ)) -
          uStatMean μ h * (1 / 2) := by
    have h_pair_mem : MemLp (fun q : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ h ![q.1, q.2]) 2 (μ.prod μ) :=
      (hh.comp_measurePreserving (measurePreserving_finTwoArrow μ).symm).ae_eq
        (ae_of_all _ fun q ↦ congrArg h (funext fun i ↦ by fin_cases i <;> rfl))
    have hG_int : Integrable (fun q : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ h ![q.1, q.2] * ind0 q.1)
        (μ.prod μ) :=
      h_pair_mem.integrable_mul (hind0_mem.comp_measurePreserving measurePreserving_fst)
    have h1_int : Integrable (fun w₁ : ℝ × Fin 2 ↦
        (∫ w₂ : ℝ × Fin 2, h ![w₁, w₂] ∂μ) * ind0 w₁) μ := by
      have hi := hG_int.integral_prod_left
      refine hi.congr (ae_of_all _ fun w₁ ↦ ?_)
      dsimp only
      exact integral_mul_const (ind0 w₁) (fun w₂ ↦ h ![w₁, w₂])
    have h1_eq : (∫ w₁ : ℝ × Fin 2, (∫ w₂ : ℝ × Fin 2, h ![w₁, w₂] ∂μ) * ind0 w₁ ∂μ) =
        ∫ q : (ℝ × Fin 2) × (ℝ × Fin 2), h ![q.1, q.2] * ind0 q.1 ∂(μ.prod μ) := by
      rw [integral_prod _ hG_int]
      refine integral_congr_ae (ae_of_all _ fun w₁ ↦ ?_)
      exact (integral_mul_const (ind0 w₁) (fun w₂ ↦ h ![w₁, w₂])).symm
    have h2_int : Integrable (fun w₁ : ℝ × Fin 2 ↦ uStatMean μ h * ind0 w₁) μ :=
      hind0_int.const_mul _
    have h2_eq : ∫ w₁ : ℝ × Fin 2, uStatMean μ h * ind0 w₁ ∂μ = uStatMean μ h * (1 / 2) := by
      rw [integral_const_mul, integral_catInd μ 0, hp0]
    have hpt (w₁ : ℝ × Fin 2) :
        uStatProj1 μ h w₁ * ind0 w₁ =
          (∫ w₂ : ℝ × Fin 2, h ![w₁, w₂] ∂μ) * ind0 w₁ - uStatMean μ h * ind0 w₁ := by
      rw [uStatProj1_def, hupdate, sub_mul]
    simp_rw [hpt]
    rw [integral_sub h1_int h2_int, h1_eq, h2_eq]
  have hI_u : ∫ w₁ : ℝ × Fin 2, uStatProj1 μ uKernel w₁ * ind0 w₁ ∂μ = -1 / 12 := by
    rw [hproj_ind uKernel (memLp_two_uKernel μ hX), hu_mean, hint_prod]
    · simp only [uKernel_def, ind0, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        mul_one, (by decide : (1 : Fin 2) ≠ 0), mul_zero, integral_zero]
      rw [hm00, hm01]
      norm_num
    · exact (((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        (memLp_two_uKernel μ hX |>.integrable one_le_two)).bdd_mul (c := 1)
        (measurable_catInd 0 |>.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]; dsimp [ind0]; split_ifs <;> norm_num)).congr
        (ae_of_all _ fun q ↦ by
          dsimp only [Function.comp_apply]
          rw [mul_comm, show MeasurableEquiv.finTwoArrow.symm q = ![q.1, q.2] from
            funext fun i ↦ by fin_cases i <;> rfl])
  have hI_u0 : ∫ w₁ : ℝ × Fin 2, uStatProj1 μ (uSubKernel 0) w₁ * ind0 w₁ ∂μ = 1 / 24 := by
    rw [hproj_ind (uSubKernel 0) (memLp_two_uSubKernel μ hX 0), hu0_mean, hint_prod]
    · simp only [uSubKernel_def, ind0, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        and_self, mul_one, (by decide : (1 : Fin 2) ≠ 0), and_false, false_and, mul_zero,
        integral_zero]
      rw [hm00]
      norm_num
    · exact (((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        (memLp_two_uSubKernel μ hX 0 |>.integrable one_le_two)).bdd_mul (c := 1)
        (measurable_catInd 0 |>.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]; dsimp [ind0]; split_ifs <;> norm_num)).congr
        (ae_of_all _ fun q ↦ by
          dsimp only [Function.comp_apply]
          rw [mul_comm, show MeasurableEquiv.finTwoArrow.symm q = ![q.1, q.2] from
            funext fun i ↦ by fin_cases i <;> rfl])
  have hI_u1 : ∫ w₁ : ℝ × Fin 2, uStatProj1 μ (uSubKernel 1) w₁ * ind0 w₁ ∂μ = -1 / 8 := by
    rw [hproj_ind (uSubKernel 1) (memLp_two_uSubKernel μ hX 1), hu1_mean, hint_prod]
    · simp only [uSubKernel_def, ind0, Matrix.cons_val_zero, Matrix.cons_val_one,
        (by decide : (0 : Fin 2) ≠ 1), false_and, and_false]
      norm_num
    · exact (((measurePreserving_finTwoArrow μ).symm.integrable_comp_of_integrable
        (memLp_two_uSubKernel μ hX 1 |>.integrable one_le_two)).bdd_mul (c := 1)
        (measurable_catInd 0 |>.comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]; dsimp [ind0]; split_ifs <;> norm_num)).congr
        (ae_of_all _ fun q ↦ by
          dsimp only [Function.comp_apply]
          rw [mul_comm, show MeasurableEquiv.finTwoArrow.symm q = ![q.1, q.2] from
            funext fun i ↦ by fin_cases i <;> rfl])
  let A : ℝ × Fin 2 → ℝ := fun w ↦
    ∑ i : Fin 3, cmOracleWeight (catProb μ) i * (2 * uStatProj1 μ (uStatVecKernel i) w)
  let B : ℝ × Fin 2 → ℝ := fun w ↦ -(2 / 3) * (ind0 w - 1 / 2)
  have hA_mem : MemLp A 2 μ := memLp_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_uStatProj1 μ (memLp_two_uStatVecKernel μ hX i)).const_mul 2).const_mul _
  have hB_mem : MemLp B 2 μ :=
    ((hind0_mem.sub (memLp_const (1 / 2))).const_mul (-(2 / 3)))
  have hA_mean : ∫ w, A w ∂μ = 0 := by
    dsimp [A]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (((memLp_two_uStatProj1 μ (memLp_two_uStatVecKernel μ hX i)).const_mul 2).const_mul
        _).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      integral_uStatProj1 μ ((memLp_two_uStatVecKernel μ hX i).integrable one_le_two),
      mul_zero, mul_zero]
  have hA_eq (w : ℝ × Fin 2) :
      A w = 2 * uStatProj1 μ uKernel w - 4 * uStatProj1 μ (uSubKernel 0) w -
        4 * uStatProj1 μ (uSubKernel 1) w := by
    dsimp [A]
    rw [Fin.sum_univ_succ, Fin.sum_univ_two]
    simp only [cmOracleWeight_zero, cmOracleWeight_succ, uStatVecKernel_zero,
      uStatVecKernel_succ, hp0, hp1]
    ring
  have hAB_int : ∫ w, A w * B w ∂μ = -1 / 9 := by
    have hpt (w : ℝ × Fin 2) :
        A w * B w = -(2 / 3) * (A w * ind0 w - (1 / 2) * A w) := by
      dsimp [B]; ring
    have hAi_int : Integrable (fun w ↦ A w * ind0 w) μ := hA_mem.integrable_mul hind0_mem
    have hA_int : Integrable (fun w ↦ (1 / 2 : ℝ) * A w) μ :=
      (hA_mem.integrable one_le_two).const_mul _
    have hAi_eq : ∫ w, A w * ind0 w ∂μ = 1 / 6 := by
      have hsub_int (i : Fin 2) :
          Integrable (fun w ↦ uStatProj1 μ (uSubKernel i) w * ind0 w) μ :=
        (memLp_two_uStatProj1 μ (memLp_two_uSubKernel μ hX i)).integrable_mul hind0_mem
      have hu_int : Integrable (fun w ↦ uStatProj1 μ uKernel w * ind0 w) μ :=
        (memLp_two_uStatProj1 μ (memLp_two_uKernel μ hX)).integrable_mul hind0_mem
      let t0 : ℝ × Fin 2 → ℝ := fun w ↦ 2 * (uStatProj1 μ uKernel w * ind0 w)
      let t1 : ℝ × Fin 2 → ℝ := fun w ↦ 4 * (uStatProj1 μ (uSubKernel 0) w * ind0 w)
      let t2 : ℝ × Fin 2 → ℝ := fun w ↦ 4 * (uStatProj1 μ (uSubKernel 1) w * ind0 w)
      have ht0 : Integrable t0 μ := hu_int.const_mul 2
      have ht1 : Integrable t1 μ := (hsub_int 0).const_mul 4
      have ht2 : Integrable t2 μ := (hsub_int 1).const_mul 4
      have ht01 : Integrable (fun w ↦ t0 w - t1 w) μ := ht0.sub ht1
      have hsplit (w : ℝ × Fin 2) : A w * ind0 w = t0 w - t1 w - t2 w := by
        dsimp only [t0, t1, t2]; rw [hA_eq]; ring
      simp_rw [hsplit]
      rw [integral_sub ht01 ht2, integral_sub ht0 ht1]
      dsimp only [t0, t1, t2]
      rw [integral_const_mul, integral_const_mul, integral_const_mul, hI_u, hI_u0, hI_u1]
      norm_num
    simp_rw [hpt]
    rw [integral_const_mul, integral_sub hAi_int hA_int, hAi_eq, integral_const_mul, hA_mean,
      mul_zero, sub_zero]
    norm_num
  have hB2_int : ∫ w, B w ^ 2 ∂μ = 1 / 9 := by
    have hpt (w : ℝ × Fin 2) : B w ^ 2 = 1 / 9 := by
      dsimp [B, ind0]
      rcases Fin.exists_fin_two.mp ⟨w.2, rfl⟩ with hw2 | hw2 <;> simp [hw2] <;> norm_num
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have horacle_eq :
      cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) =
        ∫ w, A w ^ 2 ∂μ := by
    have hcov_eq : uStatVecCovMatrix μ = Matrix.of fun i j ↦
        cov[fun w ↦ 2 * uStatProj1 μ (uStatVecKernel i) w,
          fun w ↦ 2 * uStatProj1 μ (uStatVecKernel j) w; μ] := by
      ext i j
      rw [uStatVecCovMatrix_apply, Matrix.of_apply, covariance_const_mul_left,
        covariance_const_mul_right]
      ring
    rw [hcov_eq, dotProduct_mulVec_covMatrix_eq_integral_sq μ
      (fun i ↦ (memLp_two_uStatProj1 μ (memLp_two_uStatVecKernel μ hX i)).const_mul 2)
      (fun i ↦ by
        rw [integral_const_mul,
          integral_uStatProj1 μ ((memLp_two_uStatVecKernel μ hX i).integrable one_le_two),
          mul_zero])]
  have hdelta_eq :
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) =
        ∫ w, (A w + B w) ^ 2 ∂μ := by
    have hcov_eq : cmFullCovMatrix μ = Matrix.of fun i j ↦
        cov[fun w ↦ cmFullInfluence μ w i, fun w ↦ cmFullInfluence μ w j; μ] := rfl
    rw [hcov_eq, dotProduct_mulVec_covMatrix_eq_integral_sq μ
      (fun j ↦ memLp_two_cmFullInfluence_coord μ hX j)
      (fun j ↦ integral_cmFullInfluence_coord μ hX j)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ congrArg (· ^ 2) ?_)
    rw [sum_fin_two_mul_add_one (R := 2), Fin.sum_univ_two, Fin.sum_univ_two, hA_eq]
    simp only [cmDeltaGrad_uIdx, cmDeltaGrad_uSubIdx, cmDeltaGrad_pIdx,
      cmFullInfluence_uIdx, cmFullInfluence_uSubIdx, cmFullInfluence_pIdx,
      hp0, hp1, hu0_mean, hu1_mean]
    dsimp [B, ind0]
    rcases Fin.exists_fin_two.mp ⟨w.2, rfl⟩ with hw2 | hw2 <;> simp [hw2] <;> ring
  have hdiff_eq :
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) =
        cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) - 1 / 9 := by
    rw [hdelta_eq, horacle_eq]
    have hpt (w : ℝ × Fin 2) : (A w + B w) ^ 2 = A w ^ 2 + (2 * (A w * B w) + B w ^ 2) := by ring
    have h2AB_int : Integrable (fun w ↦ 2 * (A w * B w)) μ :=
      (hA_mem.integrable_mul hB_mem).const_mul 2
    have hsum_int : Integrable (fun w ↦ 2 * (A w * B w) + B w ^ 2) μ :=
      h2AB_int.add hB_mem.integrable_sq
    simp_rw [hpt]
    rw [integral_add hA_mem.integrable_sq hsum_int,
      integral_add h2AB_int hB_mem.integrable_sq,
      integral_const_mul, hAB_int, hB2_int]
    ring
  exact ⟨μ, hprob, hnull, hp, hX, hdiff_eq, by linarith, by linarith⟩

/-- Whenever $X \in L^2(\mu)$, $p_k > 0$ for all $k$, and $v \in \mathbb{R}_{\ge 0}$ differs
from the true plug-in asymptotic variance $\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$,
$\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$ cannot converge in distribution to
$\mathcal{N}(0, v)$. -/
theorem not_tendstoInDistribution_cmHat_gaussianReal_of_var_ne {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) (v : ℝ≥0)
    (hne : cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) ≠ (v : ℝ)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ √(n : ℝ) * (cmHat z - cmUnivariate μ))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (gaussianReal (0 : ℝ) v) := by
  intro hbad
  have hdelta := tendstoInDistribution_cmHat_deltaMethod μ hX hp
  let vPlug : ℝ≥0 := NNReal.mk (cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ))
    ((posSemidef_cmFullCovMatrix μ hX).dotProduct_mulVec_nonneg (cmDeltaGrad μ))
  have : IsProbabilityMeasure ((gaussianReal 0 vPlug).map (id : ℝ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((gaussianReal (0 : ℝ) v).map (id : ℝ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr inferInstance
  let pm1 : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 vPlug).map (id : ℝ → ℝ), inferInstance⟩
  let pm2 : ProbabilityMeasure ℝ := ⟨(gaussianReal (0 : ℝ) v).map (id : ℝ → ℝ), inferInstance⟩
  have hpm : pm1 = pm2 := tendsto_nhds_unique hdelta.tendsto hbad.tendsto
  have hmeas : gaussianReal 0 vPlug = gaussianReal (0 : ℝ) v := by
    have hm := congrArg ProbabilityMeasure.toMeasure hpm
    simpa only [pm1, pm2, ProbabilityMeasure.coe_mk, Measure.map_id] using hm
  exact hne (congrArg NNReal.toReal (gaussianReal_ext_iff.mp hmeas).2)

/-- **General distributional refutation of literal Theorem 1 (`main.tex`, lines 374–386)**:
whenever $X \in L^2(\mu)$, $p_k > 0$ for all $k$, and the true plug-in delta-method asymptotic
variance $\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$ differs from the oracle asymptotic
variance $\mathbf{a}^\top \Sigma \mathbf{a}$, $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$
does **not** converge in distribution to $\mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a})$. -/
theorem not_tendstoInDistribution_cmHat_oracleVar_of_var_ne {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hne : cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) ≠
      cmOracleWeight (catProb μ) ⬝ᵥ
        (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ))) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ √(n : ℝ) * (cmHat z - cmUnivariate μ))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (gaussianReal (0 : ℝ)
          (NNReal.mk
            (cmOracleWeight (catProb μ) ⬝ᵥ
              (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)))
            ((posSemidef_uStatVecCovMatrix μ hX).dotProduct_mulVec_nonneg
              (cmOracleWeight (catProb μ))))) :=
  not_tendstoInDistribution_cmHat_gaussianReal_of_var_ne μ hX hp
    (NNReal.mk
      (cmOracleWeight (catProb μ) ⬝ᵥ
        (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)))
      ((posSemidef_uStatVecCovMatrix μ hX).dotProduct_mulVec_nonneg (cmOracleWeight (catProb μ))))
    hne

/-- **Discrete distributional refutation of literal Theorem 1 (`main.tex`, lines 374–386)**: on
the three-point law $\mu = \frac{1}{2}\delta_{(0,0)} + \frac{1}{4}\delta_{(1,1)} +
\frac{1}{4}\delta_{(-1,1)}$, all standing hypotheses hold ($p_0 = p_1 = 1/2 > 0$,
$X \in L^2(\mu)$), the plug-in variance is $0$ while the oracle variance is $1/4$, and
$\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$ does not converge in distribution to
$\mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a}) = \mathcal{N}(0, 1/4)$. -/
theorem exists_not_tendstoInDistribution_cmHat_oracleVar :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) = 0 ∧
      cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) = 1 / 4 ∧
      ∀ [IsProbabilityMeasure μ]
        (horac_nn : 0 ≤ cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ))),
        ¬ TendstoInDistribution
            (fun (n : ℕ) (z : Fin n → ℝ × Fin 2) ↦ √(n : ℝ) * (cmHat z - cmUnivariate μ))
            atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
            (gaussianReal (0 : ℝ)
              (NNReal.mk
                (cmOracleWeight (catProb μ) ⬝ᵥ
                  (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)))
                horac_nn)) := by
  obtain ⟨μ, hμ, hp, hX, hplug, horac, hne⟩ := exists_cmDeltaGrad_variance_ne_oracle_variance
  refine ⟨μ, hμ, hp, hX, hplug, horac, fun {hμ'} _ ↦ ?_⟩
  exact @not_tendstoInDistribution_cmHat_oracleVar_of_var_ne _ μ hμ' hX hp hne

/-- **Atomless continuous distributional refutation of literal Theorem 1 (`main.tex`, lines
374–386)**: on the uniform-mixture law (`NullSingletonClass`, $Y \sim \mathrm{Bernoulli}(1/2)$,
$X \mid (Y = 0) \sim \mathrm{Uniform}(0, 1)$, $X \mid (Y = 1) \sim \mathrm{Uniform}(2, 5)$), all
standing hypotheses hold and $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$ does not converge in
distribution to $\mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a})$. -/
theorem exists_nullSingleton_not_tendstoInDistribution_cmHat_oracleVar :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) =
        cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) - 1 / 9 ∧
      cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) <
        cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) ∧
      0 < cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) ∧
      ∀ [IsProbabilityMeasure μ]
        (horac_nn : 0 ≤ cmOracleWeight (catProb μ) ⬝ᵥ
          (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ))),
        ¬ TendstoInDistribution
            (fun (n : ℕ) (z : Fin n → ℝ × Fin 2) ↦ √(n : ℝ) * (cmHat z - cmUnivariate μ))
            atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
            (gaussianReal (0 : ℝ)
              (NNReal.mk
                (cmOracleWeight (catProb μ) ⬝ᵥ
                  (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)))
                horac_nn)) := by
  obtain ⟨μ, hμ, hnull, hp, hX, hdiff, hlt, hne⟩ :=
    exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance
  have hplug_nn : 0 ≤ cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ) :=
    (posSemidef_cmFullCovMatrix μ hX).dotProduct_mulVec_nonneg (cmDeltaGrad μ)
  have horac_pos : 0 < cmOracleWeight (catProb μ) ⬝ᵥ
      (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) := by linarith
  refine ⟨μ, hμ, hnull, hp, hX, hdiff, hlt, horac_pos, fun {hμ'} _ ↦ ?_⟩
  exact @not_tendstoInDistribution_cmHat_oracleVar_of_var_ne _ μ hμ' hX hp hne

end VarianceDiscrepancy

end Papers.arxiv_2610_34932
