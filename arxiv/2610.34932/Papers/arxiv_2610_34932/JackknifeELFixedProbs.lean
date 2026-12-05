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

public import Papers.arxiv_2610_34932.JackknifeELPlugIn
public import Papers.arxiv_2610_34932.AsymptoticNormalityDiscrepancy

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Fixed-$\widehat{p}$ Jackknife Empirical Likelihood Limit and Theorem 2 Proof Erratum

Formalizes the asymptotic distribution of the fixed-$\widehat{p}$ jackknife empirical likelihood
statistic $-2 \log R^{\mathrm{fix}}(\mathrm{CM})$ (`jelWilksStatFixedProbs`, Eq. `(13)` and lines
468–502 of `main.tex` in Suresh, Kattumannil, and Ghosh, `arXiv:2610.34932v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the counterexamples
showing that fixed-$\widehat{p}$ JEL fails to converge to $\chi^2_1$ when $\sigma_{\mathrm{plug}}^2
\ne \sigma_{\mathrm{orac}}^2$.

## Main declarations

- `cmOracleVar_eq_oracleWeight_quadForm`: equivalence between $\sigma_{\mathrm{orac}}^2 =
  4\,\mathrm{Var}_\mu(g_1^*)$ and $\mathbf{a}^\top \Sigma \mathbf{a}$.
- `jelPseudoValueFixedProbs_sub_jelPseudoValueOracle_eq`,
  `tendsto_measureReal_abs_avg_jelPseudoValueFixedProbs_sub_oracle_sq_ge`: exact difference between
  fixed-$\widehat{p}$ and oracle pseudo-values and its $L^2$ mean-square convergence to $0$.
- `tendstoInDistribution_jelWilksStatFixedProbs_scaled`: general scaled limit
  $-2 \log R^{\mathrm{fix}}(\mathrm{CM}) \xrightarrow{d}
  (\sigma_{\mathrm{plug}}^2 / \sigma_{\mathrm{orac}}^2) \chi^2_1$ whenever
  $0 < \sigma_{\mathrm{orac}}^2$ (recovering $\chi^2_1$ under constant within-category dispersion
  or independence $X \perp Y$).
- `not_tendstoInDistribution_jelWilksStatFixedProbs_of_var_ne`,
  `exists_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared`,
  `exists_nullSingleton_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared`: general
  refutation and discrete / atomless continuous (`NullSingletonClass`) counterexamples to the
  fixed-$\widehat{p}$ proof step in `main.tex` lines 468–502.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_34932

section FixedProbsWilks

/-- Equivalence between `cmOracleVar μ = 4 * Var(g₁*)` and the quadratic form
$\mathbf{a}^\top \Sigma \mathbf{a}$ from Theorem 1. -/
theorem cmOracleVar_eq_oracleWeight_quadForm {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    cmOracleVar μ =
      cmOracleWeight (catProb μ) ⬝ᵥ (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) := by
  have hf (i : Fin (R + 1)) : MemLp (fun w ↦ 2 * uStatProj1 μ (uStatVecKernel i) w) 2 μ :=
    (memLp_two_uStatProj1 μ (memLp_two_uStatVecKernel μ hX2 i)).const_mul 2
  have hm (i : Fin (R + 1)) : ∫ w, 2 * uStatProj1 μ (uStatVecKernel i) w ∂μ = 0 := by
    rw [integral_const_mul,
      integral_uStatProj1 μ ((memLp_two_uStatVecKernel μ hX2 i).integrable one_le_two), mul_zero]
  have hint (i j : Fin (R + 1)) : Integrable (fun w ↦
      (cmOracleWeight (catProb μ) i * (2 * uStatProj1 μ (uStatVecKernel i) w)) *
        (cmOracleWeight (catProb μ) j * (2 * uStatProj1 μ (uStatVecKernel j) w))) μ :=
    ((hf i).const_mul _).integrable_mul ((hf j).const_mul _)
  have hcov (i j : Fin (R + 1)) :
      cmOracleWeight (catProb μ) i *
          (uStatVecCovMatrix μ i j * cmOracleWeight (catProb μ) j) =
        ∫ w, (cmOracleWeight (catProb μ) i * (2 * uStatProj1 μ (uStatVecKernel i) w)) *
          (cmOracleWeight (catProb μ) j * (2 * uStatProj1 μ (uStatVecKernel j) w)) ∂μ := by
    rw [uStatVecCovMatrix_apply, covariance,
      integral_uStatProj1 μ ((memLp_two_uStatVecKernel μ hX2 i).integrable one_le_two),
      integral_uStatProj1 μ ((memLp_two_uStatVecKernel μ hX2 j).integrable one_le_two)]
    simp only [sub_zero]
    have hpull : cmOracleWeight (catProb μ) i *
          (4 * (∫ a, uStatProj1 μ (uStatVecKernel i) a * uStatProj1 μ (uStatVecKernel j) a ∂μ) *
            cmOracleWeight (catProb μ) j) =
        ∫ a, (cmOracleWeight (catProb μ) i * (2 * uStatProj1 μ (uStatVecKernel i) a)) *
          (cmOracleWeight (catProb μ) j * (2 * uStatProj1 μ (uStatVecKernel j) a)) ∂μ := by
      rw [← integral_const_mul 4, ← integral_mul_const, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    exact hpull
  have hquad :
      cmOracleWeight (catProb μ) ⬝ᵥ (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)) =
        ∫ w, (∑ i : Fin (R + 1),
          cmOracleWeight (catProb μ) i * (2 * uStatProj1 μ (uStatVecKernel i) w)) ^ 2 ∂μ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hcov,
      fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq])
  have hpt (w : ℝ × Fin R) :
      4 * (uStatProj1 μ (cmKernelOracle (catProb μ)) w) ^ 2 =
        (∑ i : Fin (R + 1),
          cmOracleWeight (catProb μ) i * (2 * uStatProj1 μ (uStatVecKernel i) w)) ^ 2 := by
    rw [Fin.sum_univ_succ, cmOracleWeight_zero, uStatVecKernel_zero,
      uStatProj1_cmKernelOracle_eq μ hX2]
    simp_rw [cmOracleWeight_succ, uStatVecKernel_succ, neg_mul, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin R, (catProb μ k)⁻¹ * (2 * uStatProj1 μ (uSubKernel k) w) =
        2 * ∑ k : Fin R, (catProb μ k)⁻¹ * uStatProj1 μ (uSubKernel k) w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring
  rw [hquad, cmOracleVar_def,
    variance_uStatProj1_eq_integral_sq μ (memLp_two_cmKernelOracle μ hX2 (catProb μ)),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hpt)

private lemma jackknifePseudoValue_cmKernelOracle_eq {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelPseudoValueOracle p θ z i =
      (jackknifePseudoValue uHat uHat z i - θ) -
        ∑ k : Fin R, (p k)⁻¹ * jackknifePseudoValue (uSubHat k) (uSubHat k) z i := by
  have hid (w : Fin n → ℝ × Fin R) :
      orderedUStatistic (cmKernelOracle p) w = uHat w - ∑ k : Fin R, (p k)⁻¹ * uSubHat k w := by
    rw [← cmHatOracle_eq_orderedUStatistic, cmHatOracle_def]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ div_eq_inv_mul _ _
  have hid1 (w : Fin (n + 1) → ℝ × Fin R) :
      orderedUStatistic (cmKernelOracle p) w = uHat w - ∑ k : Fin R, (p k)⁻¹ * uSubHat k w := by
    rw [← cmHatOracle_eq_orderedUStatistic, cmHatOracle_def]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ div_eq_inv_mul _ _
  rw [jelPseudoValueOracle_eq_sub, jackknifePseudoValue_def, jackknifeReplicate_apply,
    hid1, hid]
  simp only [jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul]
  push_cast
  have hpt (k : Fin R) :
      (p k)⁻¹ * (((n : ℝ) + 1) * uSubHat k z - (n : ℝ) * uSubHat k (i.removeNth z)) =
        ((n : ℝ) + 1) * ((p k)⁻¹ * uSubHat k z) -
          (n : ℝ) * ((p k)⁻¹ * uSubHat k (i.removeNth z)) := by ring
  simp_rw [hpt, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  ring

/-- Exact identity relating fixed-$\widehat{p}$ jackknife pseudo-values to oracle
pseudo-values. -/
theorem jelPseudoValueFixedProbs_sub_jelPseudoValueOracle_eq {n R : ℕ} (p : Fin R → ℝ) (θ : ℝ)
    (z : Fin (n + 1) → ℝ × Fin R) (i : Fin (n + 1)) :
    jelPseudoValueFixedProbs θ z i - jelPseudoValueOracle p θ z i =
      ∑ k : Fin R, ((p k)⁻¹ - (pHat k z)⁻¹) * jackknifePseudoValue (uSubHat k) (uSubHat k) z i := by
  rw [jelPseudoValueFixedProbs_eq_jelPseudoValueOracle, jackknifePseudoValue_cmKernelOracle_eq,
    jackknifePseudoValue_cmKernelOracle_eq, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Mean-square difference between fixed-$\widehat{p}$ and oracle jackknife pseudo-values
converges to $0$ in probability when $X \in L^2(\mu)$ and $p_k > 0$ for all $k$. -/
theorem tendsto_measureReal_abs_avg_jelPseudoValueFixedProbs_sub_oracle_sq_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (hp : ∀ k : Fin R, 0 < catProb μ k)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelPseudoValueFixedProbs θ z i - jelPseudoValueOracle (catProb μ) θ z i) ^ 2})
      atTop (𝓝 0) := by
  let P_pi (n : ℕ) : Measure (Fin (n + 1) → ℝ × Fin R) := Measure.pi fun _ : Fin (n + 1) ↦ μ
  let A (k : Fin R) (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
    (R : ℝ) * ((catProb μ k)⁻¹ - (pHat k z)⁻¹) ^ 2
  let J (k : Fin R) (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
      (jackknifePseudoValue (uSubHat k) (uSubHat k) z i) ^ 2
  let D (k : Fin R) (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
      (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) ^ 2
  let B (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) : ℝ :=
    ∑ k : Fin R, A k n z * (2 * D k n z + 2 * (uStatMean μ (uSubKernel k)) ^ 2)
  have hB_le (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) :
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelPseudoValueFixedProbs θ z i - jelPseudoValueOracle (catProb μ) θ z i) ^ 2 ≤
        B n z := by
    have hpt (i : Fin (n + 1)) :
        (jelPseudoValueFixedProbs θ z i - jelPseudoValueOracle (catProb μ) θ z i) ^ 2 ≤
          ∑ k : Fin R, A k n z * (jackknifePseudoValue (uSubHat k) (uSubHat k) z i) ^ 2 := by
      rw [jelPseudoValueFixedProbs_sub_jelPseudoValueOracle_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R))
        (fun _ ↦ (1 : ℝ))
        (fun k ↦ ((catProb μ k)⁻¹ - (pHat k z)⁻¹) *
          jackknifePseudoValue (uSubHat k) (uSubHat k) z i)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hcs
      refine hcs.trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [A]; rw [mul_pow]; ring
    have havg_le : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelPseudoValueFixedProbs θ z i - jelPseudoValueOracle (catProb μ) θ z i) ^ 2 ≤
        ∑ k : Fin R, A k n z * J k n z := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp [J]; simp_rw [← Finset.mul_sum]; rw [mul_left_comm]
    refine havg_le.trans (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg R) (sq_nonneg _)))
    have hsq_pt (i : Fin (n + 1)) :
        (jackknifePseudoValue (uSubHat k) (uSubHat k) z i) ^ 2 ≤
          2 * (jackknifePseudoValue (uSubHat k) (uSubHat k) z i - uStatMean μ (uSubKernel k)) ^ 2 +
            2 * (uStatMean μ (uSubKernel k)) ^ 2 := by
      nlinarith [sq_nonneg (jackknifePseudoValue (uSubHat k) (uSubHat k) z i -
        2 * uStatMean μ (uSubKernel k))]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsq_pt i)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_add, ← Finset.mul_sum]
    have hnn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    dsimp [D]; field_simp [hnn]
  have hB_nn (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) : 0 ≤ B n z :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (add_nonneg (mul_nonneg zero_le_two (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (mul_nonneg zero_le_two (sq_nonneg _)))
  have hmono (n : ℕ) : (P_pi n).real
        {z : Fin (n + 1) → ℝ × Fin R | ε ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          (jelPseudoValueFixedProbs θ z i - jelPseudoValueOracle (catProb μ) θ z i) ^ 2} ≤
      (P_pi n).real {z : Fin (n + 1) → ℝ × Fin R | ε ≤ |B n z|} :=
    measureReal_mono fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢
      exact hz.trans ((hB_le n z).trans (le_abs_self _))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) hmono ?_
  refine tendsto_measureReal_abs_finsetSum_ge (P := P_pi) Finset.univ (fun k _ δ hδ ↦ ?_) hε
  have hA_lim (γ : ℝ) (hγ : 0 < γ) :
      Tendsto (fun n ↦ (P_pi n).real {z | γ ≤ |A k n z|}) atTop (𝓝 0) :=
    tendsto_measureReal_abs_const_mul_ge (P := P_pi) (R : ℝ) (fun _ hτ ↦
      tendsto_measureReal_abs_sq_zero (P := P_pi) (fun _ hη ↦ by
        simpa only [abs_sub_comm] using (tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_measureReal_abs_inv_sub_ge (hp k)
            (fun _ hσ ↦ tendsto_measureReal_abs_pHat_sub_ge μ k hσ) hη)) hτ) hγ
  have hD_lim (γ : ℝ) (hγ : 0 < γ) :
      Tendsto (fun n ↦ (P_pi n).real {z | γ ≤ |D k n z - 4 * Var[uStatProj1 μ (uSubKernel k); μ]|})
        atTop (𝓝 0) := by
    refine (tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge μ (measurable_uSubKernel k)
      (isSymmetricKernel_uSubKernel k) (memLp_two_uSubKernel μ hX2 k) hγ).congr fun n ↦
        congrArg (P_pi n).real <| Set.ext fun z ↦ by
          simp only [Set.mem_ofPred_eq, D, jackknifePseudoValue_def, jackknifeReplicate_apply,
            uSubHat_def]
          norm_num
  have hrhs_lim (γ : ℝ) (hγ : 0 < γ) :
      Tendsto (fun n ↦ (P_pi n).real {z | γ ≤ |(2 * D k n z +
          2 * (uStatMean μ (uSubKernel k)) ^ 2) -
        (2 * (4 * Var[uStatProj1 μ (uSubKernel k); μ]) +
          2 * (uStatMean μ (uSubKernel k)) ^ 2)|})
        atTop (𝓝 0) := by
    simp_rw [show ∀ n z, (2 * D k n z + 2 * (uStatMean μ (uSubKernel k)) ^ 2) -
        (2 * (4 * Var[uStatProj1 μ (uSubKernel k); μ]) + 2 * (uStatMean μ (uSubKernel k)) ^ 2) =
        2 * (D k n z - 4 * Var[uStatProj1 μ (uSubKernel k); μ]) from fun _ _ ↦ by ring]
    exact tendsto_measureReal_abs_const_mul_ge (P := P_pi) 2 hD_lim hγ
  simpa only [zero_mul, sub_zero] using tendsto_measureReal_abs_mul_tendsto_zero (P := P_pi)
    (a := 0) (b := 2 * (4 * Var[uStatProj1 μ (uSubKernel k); μ]) +
      2 * (uStatMean μ (uSubKernel k)) ^ 2)
    (fun _ hγ ↦ by simpa only [sub_zero] using hA_lim _ hγ) hrhs_lim hδ

private lemma tendsto_measureReal_abs_empLikSecondMoment_fixedProbs_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (hp : ∀ k : Fin R, 0 < catProb μ k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R |
          ε ≤ |empLikSecondMoment (jelPseudoValueFixedProbs (cmUnivariate μ) z) -
            cmOracleVar μ|})
      atTop (𝓝 0) := by
  have hσ_nn : 0 ≤ cmOracleVar μ := mul_nonneg (by norm_num) (variance_nonneg _ _)
  have hU_lim (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
          {z : Fin (n + 1) → ℝ × Fin R |
            δ ≤ |empLikSecondMoment (jelPseudoValueOracle (catProb μ) (cmUnivariate μ) z) -
              cmOracleVar μ|})
        atTop (𝓝 0) := by
    simpa only [empLikSecondMoment_def, Fintype.card_fin, jelPseudoValueOracle_eq_sub,
      ← uStatMean_cmKernelOracle μ, cmOracleVar_def, show ((1 + 1 : ℕ) : ℝ) ^ 2 = 4 by norm_num]
      using tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge μ
        (measurable_cmKernelOracle (catProb μ)) (isSymmetricKernel_cmKernelOracle (catProb μ))
        (memLp_two_cmKernelOracle μ hX2 (catProb μ)) hδ
  exact tendsto_measureReal_abs_empLikSecondMoment_sub_ge_of_avg_sq
    (P := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) hσ_nn hU_lim
    (fun _ hδ ↦ tendsto_measureReal_abs_avg_jelPseudoValueFixedProbs_sub_oracle_sq_ge μ hX2 hp
      (cmUnivariate μ) hδ) hε

private lemma tendsto_measureReal_exists_abs_jelPseudoValueFixedProbs_ge_sqrt {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (hp : ∀ k : Fin R, 0 < catProb μ k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {z : Fin (n + 1) → ℝ × Fin R | ∃ i : Fin (n + 1),
          ε * √((n + 1 : ℕ) : ℝ) ≤ |jelPseudoValueFixedProbs (cmUnivariate μ) z i|})
      atTop (𝓝 0) := by
  have hU_max (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
          {z : Fin (n + 1) → ℝ × Fin R | ∃ i : Fin (n + 1),
            δ * √((n + 1 : ℕ) : ℝ) ≤ |jelPseudoValueOracle (catProb μ) (cmUnivariate μ) z i|})
        atTop (𝓝 0) := by
    simpa only [jelPseudoValueOracle_eq_sub, ← uStatMean_cmKernelOracle μ] using
      tendsto_measureReal_exists_abs_jackknifePseudoValue_sub_ge_sqrt μ
        (measurable_cmKernelOracle (catProb μ)) (isSymmetricKernel_cmKernelOracle (catProb μ))
        (memLp_two_cmKernelOracle μ hX2 (catProb μ)) hδ
  exact tendsto_measureReal_exists_abs_eval_ge_sqrt_of_avg_sq
    (P := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) hU_max
    (fun _ hδ ↦ tendsto_measureReal_abs_avg_jelPseudoValueFixedProbs_sub_oracle_sq_ge μ hX2 hp
      (cmUnivariate μ) hδ) hε

/-- **Scaled limit law for fixed-$\widehat{p}$ JEL (`main.tex`, Eq. `(13)`)**: when
$X \in L^2(\mu)$, every $p_k > 0$, and $0 < \sigma_{\mathrm{orac}}^2$, the fixed-$\widehat{p}$
statistic $-2 \log R^{\mathrm{fix}}(\mathrm{CM})$ converges in distribution under
$\mu^{\otimes(n + 1)}$ to $(\sigma_{\mathrm{plug}}^2 / \sigma_{\mathrm{orac}}^2) W$ where
$W \sim \chi^2_1$. -/
theorem tendstoInDistribution_jelWilksStatFixedProbs_scaled {Ω'' : Type*} [MeasurableSpace Ω'']
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → ℝ}
    (hW : HasLaw W (chiSquaredMeasure 1) P'') {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) (hσ : 0 < cmOracleVar μ) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        jelWilksStatFixedProbs (cmUnivariate μ) z)
      atTop (fun ω ↦ (cmPlugInVar μ / cmOracleVar μ) * W ω)
      (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  let θ := cmUnivariate μ; let σPlug := cmPlugInVar μ; let σOrac := cmOracleVar μ
  let V : (n : ℕ) → (Fin (n + 1) → ℝ × Fin R) → Fin (n + 1) → ℝ :=
    fun _ z i ↦ jelPseudoValueFixedProbs θ z i
  have hplug_nn : 0 ≤ σPlug := cmPlugInVar_nonneg μ hX2
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) ⟨σPlug, hplug_nn⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hbase := tendstoInDistribution_cmHat_deltaMethod μ hX2 hp
  have hclt_base : TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦ √((n + 1 : ℕ) : ℝ) * jelEstEq θ z)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (gaussianReal 0 ⟨σPlug, hplug_nn⟩) :=
    ⟨fun n ↦ hbase.forall_aemeasurable (n + 1), hbase.aemeasurable_limit,
      hbase.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hV_aem (n : ℕ) : AEMeasurable (fun z ↦ empLikMean (V n z))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    (measurable_empLikMean.comp (measurable_pi_iff.mpr
      (measurable_jelPseudoValueFixedProbs θ))).aemeasurable
  have hclt : TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n z))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (gaussianReal 0 ⟨σPlug, hplug_nn⟩) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_base
      (fun n ↦ aemeasurable_const.mul (hV_aem n))
      fun ε hε ↦ tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    have hemp : {z : Fin (n + 1) → ℝ × Fin R | ε ≤ dist (√((n + 1 : ℕ) : ℝ) * empLikMean (V n z))
        (√((n + 1 : ℕ) : ℝ) * jelEstEq θ z)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ↦ by
        have heq : empLikMean (V n z) = jelEstEq θ z :=
          empLikMean_jelPseudoValueFixedProbs_eq hn θ z
        simpa [heq, dist_self] using not_le_of_gt hε
    rw [hemp, measureReal_empty]
  have hnum_gauss := hclt.continuous_comp (continuous_pow 2)
  have hgauss_map : (gaussianReal (0 : ℝ) ⟨σPlug, hplug_nn⟩).map (fun x : ℝ ↦ x ^ 2) =
      P''.map (fun ω ↦ σPlug * W ω) := by
    have hscale : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ √σPlug * x) =
        gaussianReal 0 ⟨σPlug, hplug_nn⟩ := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.coe_injective
      change √σPlug ^ 2 * 1 = σPlug
      rw [Real.sq_sqrt hplug_nn, mul_one]
    rw [← hscale, Measure.map_map (by fun_prop) (by fun_prop)]
    have hpow : ((fun x : ℝ ↦ x ^ 2) ∘ fun x ↦ √σPlug * x) =
        (fun y : ℝ ↦ σPlug * y) ∘ (fun x ↦ x ^ 2) := by
      ext x; dsimp only [Function.comp_apply]; rw [mul_pow, Real.sq_sqrt hplug_nn]
    rw [hpow, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sq, ← hW.map_eq,
      AEMeasurable.map_map_of_aemeasurable (measurable_const_mul σPlug).aemeasurable
        hW.aemeasurable]
    rfl
  have hnum_W : TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        ((n + 1 : ℕ) : ℝ) * (empLikMean (V n z)) ^ 2)
      atTop (fun ω ↦ σPlug * W ω) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
    have hmeas_lhs (n : ℕ) :
        AEMeasurable (fun z : Fin (n + 1) → ℝ × Fin R ↦
          ((n + 1 : ℕ) : ℝ) * (empLikMean (V n z)) ^ 2) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
      aemeasurable_const.mul ((hV_aem n).pow_const 2)
    have hmeas_lim : AEMeasurable (fun ω ↦ σPlug * W ω) P'' :=
      aemeasurable_const.mul hW.aemeasurable
    have : ∀ n : ℕ, IsProbabilityMeasure
        ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map
          (fun z ↦ ((n + 1 : ℕ) : ℝ) * (empLikMean (V n z)) ^ 2)) := fun n ↦
      (Measure.isProbabilityMeasure_map_iff (hmeas_lhs n)).mpr inferInstance
    have : IsProbabilityMeasure (P''.map (fun ω ↦ σPlug * W ω)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_lim).mpr inferInstance
    refine ⟨hmeas_lhs, hmeas_lim, ?_⟩
    have hev (n : ℕ) : (fun z ↦ ((n + 1 : ℕ) : ℝ) * (empLikMean (V n z)) ^ 2) =
        (fun x : ℝ ↦ x ^ 2) ∘ (fun z ↦ √((n + 1 : ℕ) : ℝ) * empLikMean (V n z)) := by
      ext z; dsimp only [Function.comp_apply]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : IsProbabilityMeasure
        ((gaussianReal (0 : ℝ) ⟨σPlug, hplug_nn⟩).map ((fun x : ℝ ↦ x ^ 2) ∘ id)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hpm_eq :
        (⟨(gaussianReal (0 : ℝ) ⟨σPlug, hplug_nn⟩).map ((fun x : ℝ ↦ x ^ 2) ∘ id),
            inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨P''.map (fun ω ↦ σPlug * W ω), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hgauss_map
    simpa only [hev, hpm_eq] using hnum_gauss.tendsto
  have hs_aem (n : ℕ) : AEMeasurable (fun z : Fin (n + 1) → ℝ × Fin R ↦ empLikSecondMoment (V n z))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
    (measurable_empLikSecondMoment.comp
      (measurable_pi_iff.mpr (measurable_jelPseudoValueFixedProbs θ))).aemeasurable
  have hdiv := hnum_W.div_of_tendsto_measure_abs_sub_ge hσ.ne' hs_aem
    (fun _ hδ ↦ tendsto_measureReal_abs_empLikSecondMoment_fixedProbs_ge μ hX2 hp hδ)
  have hself : TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦ empLikSelfNormSq (V n z))
      atTop (fun ω ↦ (σPlug / σOrac) * W ω)
      (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
    have heq_l' :
        (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦ empLikSelfNormSq (V n z)) =
          fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
            ((n + 1 : ℕ) : ℝ) * (empLikMean (V n z)) ^ 2 / empLikSecondMoment (V n z) := by
      ext n z; rw [empLikSelfNormSq_def, Fintype.card_fin]
    have heq_r : (fun ω ↦ (σPlug / σOrac) * W ω) = fun ω ↦ (σPlug * W ω) / σOrac := by
      ext ω; ring
    rw [heq_l', heq_r]
    exact hdiv
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hself (fun n ↦ ?_) fun ε hε ↦ ?_
  · exact (measurable_empLikWilksStat.comp
      (measurable_pi_iff.mpr (measurable_jelPseudoValueFixedProbs θ))).aemeasurable
  · have hrem := tendsto_measureReal_abs_empLikWilksStat_sub_empLikSelfNormSq_ge_of_tight
      (P := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) hσ hclt
      (fun _ hδ ↦ tendsto_measureReal_abs_empLikSecondMoment_fixedProbs_ge μ hX2 hp hδ)
      (fun _ hδ ↦ tendsto_measureReal_exists_abs_jelPseudoValueFixedProbs_ge_sqrt μ hX2 hp hδ)
      hε
    simpa only [Real.dist_eq, jelWilksStatFixedProbs_def] using hrem

/-- When the plug-in and oracle variances coincide under constant within-category dispersion,
$-2 \log R^{\mathrm{fix}}(\mathrm{CM}) \xrightarrow{d} \chi^2_1$. -/
theorem tendstoInDistribution_jelWilksStatFixedProbs_of_const_within_disp
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P'')
    {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hdisp : ∃ c : ℝ, ∀ k : Fin R, uStatMean μ (uSubKernel k) = c * (catProb μ k) ^ 2)
    (hσ : 0 < cmOracleVar μ) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        jelWilksStatFixedProbs (cmUnivariate μ) z)
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  have hlim := tendstoInDistribution_jelWilksStatFixedProbs_scaled hW μ hX2 hp hσ
  have heq : cmPlugInVar μ / cmOracleVar μ = 1 := by
    rw [cmPlugInVar_eq_cmOracleVar_of_const_within_disp μ hX2 hp hdisp, div_self hσ.ne']
  simpa only [heq, one_mul] using hlim

/-- Under independence $X \perp Y$, $-2 \log R^{\mathrm{fix}}(\mathrm{CM}) \xrightarrow{d}
\chi^2_1$ whenever $0 < \sigma_{\mathrm{orac}}^2$. -/
theorem tendstoInDistribution_jelWilksStatFixedProbs_of_indepFun
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P'')
    {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hind : IndepFun Prod.fst Prod.snd μ) (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hσ : 0 < cmOracleVar μ) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        jelWilksStatFixedProbs (cmUnivariate μ) z)
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' :=
  tendstoInDistribution_jelWilksStatFixedProbs_of_const_within_disp hW μ hX2 hp
    ⟨uStatMean μ uKernel, fun k ↦ uStatMean_uSubKernel_eq_mul_sq_of_indepFun μ hX2 hind k⟩ hσ

/-- **General refutation of $\chi^2_1$ convergence for fixed-$\widehat{p}$ JEL**: whenever
$0 < \sigma_{\mathrm{orac}}^2$ and $\sigma_{\mathrm{plug}}^2 \ne \sigma_{\mathrm{orac}}^2$,
$-2 \log R^{\mathrm{fix}}(\mathrm{CM})$ cannot converge in distribution to $\chi^2_1$. -/
theorem not_tendstoInDistribution_jelWilksStatFixedProbs_of_var_ne
    {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hσ : 0 < cmOracleVar μ) (hne : cmPlugInVar μ ≠ cmOracleVar μ)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (chiSquaredMeasure 1) P'') :
    ¬ TendstoInDistribution
      (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin R) ↦
        jelWilksStatFixedProbs (cmUnivariate μ) z)
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  intro hchi
  have hscaled := tendstoInDistribution_jelWilksStatFixedProbs_scaled hW μ hX2 hp hσ
  have : IsProbabilityMeasure (P''.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P''.map fun ω ↦ (cmPlugInVar μ / cmOracleVar μ) * W ω) :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul hW.aemeasurable)).mpr
      inferInstance
  let pm1 : ProbabilityMeasure ℝ := ⟨P''.map W, inferInstance⟩
  let pm2 : ProbabilityMeasure ℝ :=
    ⟨P''.map fun ω ↦ (cmPlugInVar μ / cmOracleVar μ) * W ω, inferInstance⟩
  have hpm : pm1 = pm2 := tendsto_nhds_unique hchi.tendsto hscaled.tendsto
  have hlaw_eq : chiSquaredMeasure 1 =
      (chiSquaredMeasure 1).map (fun x : ℝ ↦ (cmPlugInVar μ / cmOracleVar μ) * x) := by
    have hm := congrArg ProbabilityMeasure.toMeasure hpm
    simp only [pm1, pm2, ProbabilityMeasure.coe_mk] at hm
    have hcomp : P''.map (fun ω ↦ (cmPlugInVar μ / cmOracleVar μ) * W ω) =
        (P''.map W).map (fun x : ℝ ↦ (cmPlugInVar μ / cmOracleVar μ) * x) :=
      (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
        hW.aemeasurable).symm
    rw [hW.map_eq] at hm hcomp
    exact hm.trans hcomp
  have hmean1 : ∫ x : ℝ, x ∂(chiSquaredMeasure 1) = 1 :=
    TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one
  have hmean2 : ∫ x : ℝ, x ∂((chiSquaredMeasure 1).map
      (fun y : ℝ ↦ (cmPlugInVar μ / cmOracleVar μ) * y)) = cmPlugInVar μ / cmOracleVar μ := by
    have hid_aem : AEStronglyMeasurable (fun x : ℝ ↦ x)
        ((chiSquaredMeasure 1).map (fun y : ℝ ↦ (cmPlugInVar μ / cmOracleVar μ) * y)) :=
      aestronglyMeasurable_id
    rw [integral_map (measurable_const_mul _).aemeasurable hid_aem, integral_const_mul, hmean1,
      mul_one]
  have hc : 1 = cmPlugInVar μ / cmOracleVar μ := by rw [← hmean1, hlaw_eq, hmean2]
  have heq : cmPlugInVar μ = cmOracleVar μ := by
    rw [← one_mul (cmOracleVar μ), hc, div_mul_cancel₀ _ hσ.ne']
  exact hne heq

/-- **Discrete counterexample to fixed-$\widehat{p}$ $\chi^2_1$ convergence (`main.tex`,
lines 468–502)**: on the three-point witness of `exists_cmDeltaGrad_variance_ne_oracle_variance`,
$X \in L^2(\mu)$, $p_0 = p_1 = 1/2 > 0$, $\sigma_{\mathrm{orac}}^2 = 1/4 > 0$, and
$-2 \log R^{\mathrm{fix}}(\mathrm{CM})$ converges to $0$ rather than $\chi^2_1$. -/
theorem exists_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared.{u} :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      0 < cmOracleVar μ ∧
      cmPlugInVar μ ≠ cmOracleVar μ ∧
      ∀ [IsProbabilityMeasure μ],
        ∀ {Ω'' : Type u} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
          {W : Ω'' → ℝ}, HasLaw W (chiSquaredMeasure 1) P'' →
          ¬ TendstoInDistribution
            (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin 2) ↦
              jelWilksStatFixedProbs (cmUnivariate μ) z)
            atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  obtain ⟨μ, hμ, hp, hX, hplug, horac, hne⟩ := exists_cmDeltaGrad_variance_ne_oracle_variance
  have : IsProbabilityMeasure μ := hμ
  have horac' : cmOracleVar μ = 1 / 4 := (cmOracleVar_eq_oracleWeight_quadForm μ hX).trans horac
  have hσ_pos : 0 < cmOracleVar μ := by rw [horac']; norm_num
  have hne' : cmPlugInVar μ ≠ cmOracleVar μ := by
    rw [cmPlugInVar_def, horac']; rw [hplug]; norm_num
  exact ⟨μ, hμ, hp, hX, hσ_pos, hne', fun hW ↦
    not_tendstoInDistribution_jelWilksStatFixedProbs_of_var_ne μ hX hp hσ_pos hne' hW⟩

/-- **Atomless continuous counterexample to fixed-$\widehat{p}$ $\chi^2_1$ convergence
(`main.tex`, lines 468–502)**: on the atomless uniform-mixture witness (`NullSingletonClass`) of
`exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance`,
$-2 \log R^{\mathrm{fix}}(\mathrm{CM})$ converges to
$(\sigma_{\mathrm{plug}}^2 / \sigma_{\mathrm{orac}}^2)\chi^2_1$ with ratio $< 1$ rather than
$\chi^2_1$. -/
theorem exists_nullSingleton_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared.{u} :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      0 < cmOracleVar μ ∧
      cmPlugInVar μ < cmOracleVar μ ∧
      ∀ [IsProbabilityMeasure μ],
        ∀ {Ω'' : Type u} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
          {W : Ω'' → ℝ}, HasLaw W (chiSquaredMeasure 1) P'' →
          ¬ TendstoInDistribution
            (fun (n : ℕ) (z : Fin (n + 1) → ℝ × Fin 2) ↦
              jelWilksStatFixedProbs (cmUnivariate μ) z)
            atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  obtain ⟨μ, hμ, hnull, hp, hX, hdiff, hlt, _⟩ :=
    exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance
  have : IsProbabilityMeasure μ := hμ
  have horac_eq := cmOracleVar_eq_oracleWeight_quadForm μ hX
  have hplug_nn : 0 ≤ cmPlugInVar μ := cmPlugInVar_nonneg μ hX
  have hdiff' : cmPlugInVar μ = cmOracleVar μ - 1 / 9 := by
    rw [cmPlugInVar_def, horac_eq]; exact hdiff
  have hσ_pos : 0 < cmOracleVar μ := by linarith
  have hlt' : cmPlugInVar μ < cmOracleVar μ := by linarith
  exact ⟨μ, hμ, hnull, hp, hX, hσ_pos, hlt', fun hW ↦
    not_tendstoInDistribution_jelWilksStatFixedProbs_of_var_ne μ hX hp hσ_pos hlt'.ne hW⟩

end FixedProbsWilks

end Papers.arxiv_2610_34932
