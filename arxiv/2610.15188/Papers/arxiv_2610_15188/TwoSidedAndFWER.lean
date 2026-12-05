module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashun Jin, Zheng Tracy Ke, Jingming Wang,
   "Applications of Royen's Gaussian Correlation Inequality in high-dimensional testing",
   arXiv:2610.15188, https://arxiv.org/abs/2610.15188. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianComparison.Slepian
public import Papers.arxiv_2610_15188.ModelAndTests

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Two-Sided Max-Type Test and Hard-Thresholding FWER Control

This module formalizes the two-sided max-type global testing bounds and the hard-thresholding
multiple-testing family-wise error rate (FWER) bounds from Sections 2 and 3 of Jin, Ke, and Wang,
*Applications of Royen's Gaussian Correlation Inequality in high-dimensional testing*
(`arXiv:2610.15188`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_15188.twoSidedTypeIError`,
  `Papers.arxiv_2610_15188.twoSidedTypeIError_eq_one_sub_cdf`,
  `Papers.arxiv_2610_15188.twoSidedTypeIError_eq_real_le`:
  Type I error of the two-sided max-type test and boundary equivalence between strict and
  non-strict rejection regions.
- `Papers.arxiv_2610_15188.twoSidedMaxCdf_one_le`,
  `Papers.arxiv_2610_15188.twoSidedMaxCdf_one_le_of_gci`,
  `Papers.arxiv_2610_15188.twoSidedTest_typeIError_le`,
  `Papers.arxiv_2610_15188.twoSidedTest_typeIError_one`:
  sharp lower bound on `twoSidedMaxCdf` (proved both via the Šidák–Khatri inequality and directly
  via Royen's Gaussian correlation inequality) and exact level-`α` Type I error control under
  arbitrary correlation matrices.
- `Papers.arxiv_2610_15188.HasGaussianLaw.twoSidedTest_typeIError_le`:
  random-vector formulation on an arbitrary probability space.
- `Papers.arxiv_2610_15188.trueNullIndices`,
  `Papers.arxiv_2610_15188.hardThresholdFWER`,
  `Papers.arxiv_2610_15188.hardThresholdFWER_le_of_isCorrelationMatrix`,
  `Papers.arxiv_2610_15188.hardThresholdFWER_le_alpha_of_isCorrelationMatrix`,
  `Papers.arxiv_2610_15188.hardThresholdFWER_one`,
  `Papers.arxiv_2610_15188.hardThresholdFWER_one_tendsto_of_ratio_tendsto`,
  `Papers.arxiv_2610_15188.HasGaussianLaw.hardThresholdFWER_le`:
  hard-thresholding FWER under arbitrary correlation matrices, exact formula at `S = 1`,
  asymptotic limit as `n₀ / n → 1`, and random-vector formulation.
- `Papers.arxiv_2610_15188.twoSided_fin2_rankOne_witness`,
  `Papers.arxiv_2610_15188.twoSided_fin2_posDef_witness`,
  `Papers.arxiv_2610_15188.fwer_fin3_mixed_witness`:
  non-vacuity witnesses on `Fin 2` and `Fin 3` with correlated matrices and mixed null/non-null
  means.

## Source correspondence

- `GCI_arXiv.tex` (`arXiv:2610.15188`), Sections 2–3:
  - Theorem and Remarks 1–2:
    `twoSidedMaxCdf_one_le`, `twoSidedMaxCdf_one_le_of_gci`, `twoSidedTest_typeIError_le`,
    `twoSidedTest_typeIError_one`, `HasGaussianLaw.twoSidedTest_typeIError_le`.
  - Section 3 and Theorem:
    `trueNullIndices`, `hardThresholdFWER`, `hardThresholdFWER_eq_one_sub`,
    `hardThresholdFWER_le_of_isCorrelationMatrix`,
    `hardThresholdFWER_le_alpha_of_isCorrelationMatrix`,
    `hardThresholdFWER_one`, `hardThresholdFWER_one_tendsto_of_ratio_tendsto`,
    `HasGaussianLaw.hardThresholdFWER_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_15188

/-! ### 1. Two-Sided Max-Type Error and Correlation CDF Comparison -/

section TwoSidedTest

/-- Type I error probability `P(t < max_i |Z_i|)` of the two-sided max-type test under the
centered multivariate Gaussian law `N(0, S)`. -/
def twoSidedTypeIError (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | t < twoSidedMaxStat z.ofLp}

/-- Definitional unfolding of `twoSidedTypeIError`. -/
theorem twoSidedTypeIError_def (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    twoSidedTypeIError n t S = (multivariateGaussian 0 S).real {z | t < twoSidedMaxStat z.ofLp} :=
  rfl

/-- Type I error equals `1 - twoSidedMaxCdf n t S`. -/
theorem twoSidedTypeIError_eq_one_sub_cdf (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    twoSidedTypeIError n t S = 1 - twoSidedMaxCdf n t S := by
  rw [twoSidedTypeIError_def, multivariateGaussian_real_lt_twoSidedMaxStat]

/-- `twoSidedTypeIError` is always nonnegative. -/
theorem twoSidedTypeIError_nonneg (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ twoSidedTypeIError n t S :=
  measureReal_nonneg

/-- `twoSidedTypeIError` is at most `1`. -/
theorem twoSidedTypeIError_le_one (n : ℕ) (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    twoSidedTypeIError n t S ≤ 1 :=
  measureReal_le_one

/-- `twoSidedTypeIError` is antitone in the threshold `t`. -/
theorem twoSidedTypeIError_antitone (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Antitone fun t ↦ twoSidedTypeIError n t S := fun _ _ hxy ↦
  measureReal_mono fun _ hz ↦ hxy.trans_lt hz

/-- For `1 ≤ n` and any correlation matrix `S`, the non-strict rejection probability
`P(t ≤ max_i |Z_i|)` equals `twoSidedTypeIError n t S`. -/
theorem twoSidedTypeIError_eq_real_le {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (t : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | t ≤ twoSidedMaxStat z.ofLp} =
      twoSidedTypeIError n t S := by
  rw [measureReal_def, multivariateGaussian_twoSidedMaxStat_ge_eq_gt hn hS t,
    ← measureReal_def, twoSidedTypeIError_def]

private lemma multivariateGaussian_abs_le_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) (i : Fin n) (t : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | |z i| ≤ t} =
      gaussianReal 0 1 (Set.Icc (-t) t) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
    hS.posSemidef (i := i)
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹' Set.Icc (-t) t =
      {z : EuclideanSpace ℝ (Fin n) | |z i| ≤ t} := by
    ext z; simp [abs_le]
  rw [← hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) i = 0 := rfl
  have h1 : (S i i).toNNReal = 1 := by simp [hS.diag_eq_one i]
  rw [h0, h1]

private lemma twoSidedMaxCdf_one_le_of_prod_abs_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S)
    (hprod : ∏ i : Fin n, multivariateGaussian 0 S {z | |z i| ≤ x} ≤
      multivariateGaussian 0 S {z | ∀ i, |z i| ≤ x}) :
    twoSidedMaxCdf n x 1 ≤ twoSidedMaxCdf n x S := by
  rw [twoSidedMaxCdf_one_eq_pow hn x, ite_eq_right (not_le.mpr hx), twoSidedMaxCdf_def]
  have hLHS : ∏ i : Fin n, multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | |z i| ≤ x} =
      (gaussianReal 0 1 (Set.Icc (-x) x)) ^ n := by
    simp_rw [multivariateGaussian_abs_le_eq hS _ x]
    rw [Finset.prod_const, Finset.card_fin]
  have hRHS : {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ x} =
      {z : EuclideanSpace ℝ (Fin n) | twoSidedMaxStat z.ofLp ≤ x} := by
    ext z
    simp only [mem_ofPred_eq, twoSidedMaxStat_le_iff hn z.ofLp x]
  rw [hLHS, hRHS] at hprod
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hprod
  rw [ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def] at hreal
  exact hreal

/-- Under any correlation matrix `S` and threshold `x`, the null CDF of the two-sided max-type
statistic dominates the independent case `S = 1`. Proved via the Šidák–Khatri inequality. -/
theorem twoSidedMaxCdf_one_le (n : ℕ) (x : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) :
    twoSidedMaxCdf n x 1 ≤ twoSidedMaxCdf n x S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS1 : S = 1 := Subsingleton.elim _ _
    subst hS1
    exact le_rfl
  · rcases le_or_gt x 0 with hx | hx
    · rw [twoSidedMaxCdf_one_eq_pow hn x, ite_eq_left hx]
      exact twoSidedMaxCdf_nonneg n x S
    · exact twoSidedMaxCdf_one_le_of_prod_abs_le hn hx hS
        (multivariateGaussian_prod_abs_le_inter S (fun _ ↦ x))

/-- Direct derivation of the two-sided max CDF comparison from Royen's Gaussian correlation
inequality applied to the coordinate slabs `{z | |z i| ≤ x}`. -/
theorem twoSidedMaxCdf_one_le_of_gci (n : ℕ) (x : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) :
    twoSidedMaxCdf n x 1 ≤ twoSidedMaxCdf n x S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hS1 : S = 1 := Subsingleton.elim _ _
    subst hS1
    exact le_rfl
  · rcases le_or_gt x 0 with hx | hx
    · rw [twoSidedMaxCdf_one_eq_pow hn x, ite_eq_left hx]
      exact twoSidedMaxCdf_nonneg n x S
    · have hmean : ∫ z : EuclideanSpace ℝ (Fin n), z ∂(multivariateGaussian 0 S) = 0 := by
        simp [integral_id_multivariateGaussian]
      have hroyen := IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric
        (multivariateGaussian 0 S) hmean (Finset.univ : Finset (Fin n))
        (K := fun i ↦ {z : EuclideanSpace ℝ (Fin n) | |z i| ≤ x})
        (fun i _ ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet)
        (fun i _ z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
          simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
          calc |a * z₁ i + b * z₂ i| ≤ |a * z₁ i| + |b * z₂ i| := abs_add_le _ _
            _ = a * |z₁ i| + b * |z₂ i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * x + b * x := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
                (mul_le_mul_of_nonneg_left hz₂ hb)
            _ = x := by rw [← add_mul, hab, one_mul])
        (fun i _ z hz ↦ by simpa using hz)
      have hinter : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
          {z : EuclideanSpace ℝ (Fin n) | |z i| ≤ x}) =
          {z : EuclideanSpace ℝ (Fin n) | ∀ i, |z i| ≤ x} := by
        ext z; simp
      rw [hinter] at hroyen
      exact twoSidedMaxCdf_one_le_of_prod_abs_le hn hx hS hroyen

/-- For `1 ≤ n`, `0 < α < 1`, and every correlation matrix `S`, the two-sided max-type test at
threshold `twoSidedThreshold n α` has Type I error at most `α`. -/
theorem twoSidedTest_typeIError_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    twoSidedTypeIError n (twoSidedThreshold n α) S ≤ α := by
  rw [twoSidedTypeIError_eq_one_sub_cdf]
  have hle := twoSidedMaxCdf_one_le n (twoSidedThreshold n α) hS
  rw [twoSidedMaxCdf_twoSidedThreshold_one hn hα0 hα1] at hle
  linarith

/-- Non-strict rejection version of `twoSidedTest_typeIError_le`. -/
theorem twoSidedTest_typeIError_le_nonStrict {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).real
        {z | twoSidedThreshold n α ≤ twoSidedMaxStat z.ofLp} ≤ α := by
  rw [twoSidedTypeIError_eq_real_le hn hS]
  exact twoSidedTest_typeIError_le hn hα0 hα1 hS

/-- At `S = 1`, the two-sided max-type test at threshold `twoSidedThreshold n α` has Type I error
exactly equal to `α`. -/
theorem twoSidedTest_typeIError_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    twoSidedTypeIError n (twoSidedThreshold n α) 1 = α := by
  rw [twoSidedTypeIError_eq_one_sub_cdf, twoSidedMaxCdf_twoSidedThreshold_one hn hα0 hα1]
  ring

/-- Non-strict rejection version of `twoSidedTest_typeIError_one`. -/
theorem twoSidedTest_typeIError_one_nonStrict {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).real
        {z | twoSidedThreshold n α ≤ twoSidedMaxStat z.ofLp} = α := by
  rw [twoSidedTypeIError_eq_real_le hn isCorrelationMatrix_one,
    twoSidedTest_typeIError_one hn hα0 hα1]

end TwoSidedTest

/-! ### 2. Random-Vector Formulation on Arbitrary Probability Spaces -/

section RandomVector

private lemma hasGaussianLaw_map_toLp_eq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {Z : Ω → Fin n → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0) (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, IsCorrelationMatrix S ∧
      P.map (fun ω ↦ WithLp.toLp 2 (Z ω)) = multivariateGaussian 0 S := by
  have hP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  have : IsGaussian (P.map Φ) := hΦ.isGaussian_map
  let S : Matrix (Fin n) (Fin n) ℝ := TauCeti.covMatrix (P.map Φ)
  have hS_psd : S.PosSemidef := TauCeti.posSemidef_covMatrix (P.map Φ) IsGaussian.memLp_two_id
  have hdiag (i : Fin n) : S i i = 1 := by
    dsimp only [S]
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hΦ.aemeasurable]
    have hcomp : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ∘ Φ = fun ω ↦ Z ω i := rfl
    rw [hcomp, covariance_self (hZ.eval i).aemeasurable]
    exact hvar i
  have hS : IsCorrelationMatrix S := ⟨hS_psd, hdiag⟩
  refine ⟨S, hS, IsGaussian.ext ?_ ?_⟩
  · rw [integral_id_multivariateGaussian']
    ext i
    have hi : (∫ x : EuclideanSpace ℝ (Fin n), x ∂(P.map Φ)) i =
        ∫ x : EuclideanSpace ℝ (Fin n), x i ∂(P.map Φ) := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
        (IsGaussian.integrable_id (μ := P.map Φ))).symm
    change (∫ x : EuclideanSpace ℝ (Fin n), x ∂(P.map Φ)) i = 0
    rw [hi, integral_map hΦ.aemeasurable (by fun_prop)]
    exact hmean i
  · ext u v
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map Φ) IsGaussian.memLp_two_id u v,
      covarianceBilin_multivariateGaussian hS_psd]
    simp only [S, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply]
    exact dotProduct_comm (TauCeti.covMatrix (P.map Φ) *ᵥ v.ofLp) u.ofLp

/-- Random-vector form of the two-sided max-type Type I error bound on an arbitrary probability
space `Ω`: if `Z : Ω → Fin n → ℝ` is centered jointly Gaussian with unit coordinate variances, then
`P(t_n < max_i |Z_i|) ≤ α`. -/
theorem HasGaussianLaw.twoSidedTest_typeIError_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {Z : Ω → Fin n → ℝ}
    (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | twoSidedThreshold n α < twoSidedMaxStat (Z ω)} ≤ α := by
  obtain ⟨S, hS, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | twoSidedThreshold n α < twoSidedMaxStat z.ofLp}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const
      (continuous_twoSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hpre : {ω | twoSidedThreshold n α < twoSidedMaxStat (Z ω)} = Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def]
  exact arxiv_2610_15188.twoSidedTest_typeIError_le hn hα0 hα1 hS

/-- Non-strict rejection random-vector form of the two-sided max-type Type I error bound. -/
theorem HasGaussianLaw.twoSidedTest_typeIError_le_nonStrict {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {Z : Ω → Fin n → ℝ}
    (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | twoSidedThreshold n α ≤ twoSidedMaxStat (Z ω)} ≤ α := by
  obtain ⟨S, hS, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | twoSidedThreshold n α ≤ twoSidedMaxStat z.ofLp}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const
      (continuous_twoSidedMaxStat.comp (PiLp.continuous_ofLp 2 _))).measurableSet
  have hpre : {ω | twoSidedThreshold n α ≤ twoSidedMaxStat (Z ω)} = Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def]
  exact arxiv_2610_15188.twoSidedTest_typeIError_le_nonStrict hn hα0 hα1 hS

/-- Signal-plus-noise random-vector form under the global null `H₀ : μ = 0` for `X = μ + Z`. -/
theorem HasGaussianLaw.twoSidedTest_typeIError_le_of_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {μ : Fin n → ℝ} (hμ : μ = 0)
    {Z : Ω → Fin n → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | twoSidedThreshold n α < twoSidedMaxStat (μ + Z ω)} ≤ α := by
  subst hμ
  simpa only [zero_add] using
    HasGaussianLaw.twoSidedTest_typeIError_le hn hZ hmean hvar hα0 hα1

end RandomVector

/-! ### 3. Multiple Testing and Hard-Thresholding FWER Control -/

section MultipleTestingFWER

/-- Indices of the true individual null hypotheses `{i : Fin n | μ i = 0}`. -/
def trueNullIndices {n : ℕ} (μ : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ μ i = 0

/-- Definitional unfolding of `trueNullIndices`. -/
theorem trueNullIndices_def {n : ℕ} (μ : Fin n → ℝ) :
    trueNullIndices μ = Finset.univ.filter fun i ↦ μ i = 0 :=
  rfl

/-- Membership characterization for `trueNullIndices`. -/
@[simp, grind =]
theorem mem_trueNullIndices_iff {n : ℕ} (μ : Fin n → ℝ) (i : Fin n) :
    i ∈ trueNullIndices μ ↔ μ i = 0 := by
  simp [trueNullIndices_def]

/-- When `μ = 0`, every coordinate index belongs to `trueNullIndices`. -/
@[simp]
theorem trueNullIndices_zero (n : ℕ) :
    trueNullIndices (0 : Fin n → ℝ) = Finset.univ := by
  ext i; simp

/-- The number of true null indices is at most the ambient dimension `n`. -/
theorem card_trueNullIndices_le {n : ℕ} (μ : Fin n → ℝ) :
    (trueNullIndices μ).card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Family-wise error rate (FWER) of the hard-thresholding test rejecting `H₀ᵢ : μᵢ = 0` when
`|Xᵢ| > t` under `X = μ + Z` with `Z ~ N(0, S)`. -/
def hardThresholdFWER {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (multivariateGaussian 0 S).real {z | ∃ i ∈ trueNullIndices μ.ofLp, t < |μ i + z i|}

/-- Definitional unfolding of `hardThresholdFWER`. -/
theorem hardThresholdFWER_def {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    hardThresholdFWER t μ S =
      (multivariateGaussian 0 S).real {z | ∃ i ∈ trueNullIndices μ.ofLp, t < |μ i + z i|} :=
  rfl

/-- `hardThresholdFWER` is always nonnegative. -/
theorem hardThresholdFWER_nonneg {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ hardThresholdFWER t μ S :=
  measureReal_nonneg

/-- `hardThresholdFWER` is at most `1`. -/
theorem hardThresholdFWER_le_one {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : hardThresholdFWER t μ S ≤ 1 :=
  measureReal_le_one

private lemma hardThresholdFWER_event_eq {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    {z : EuclideanSpace ℝ (Fin n) | ∃ i ∈ trueNullIndices μ.ofLp, t < |μ i + z i|} =
      {z : EuclideanSpace ℝ (Fin n) | ∃ i : Fin n, μ i = 0 ∧ t < |μ i + z i|} := by
  ext z
  simp [mem_trueNullIndices_iff]

/-- Reduction of `hardThresholdFWER` to the noise vector `z` on true null indices: since
`μ i = 0` for `i ∈ trueNullIndices μ.ofLp`, `|μ i + z i| = |z i|`. -/
theorem hardThresholdFWER_eq_noise {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    hardThresholdFWER t μ S =
      (multivariateGaussian 0 S).real {z | ∃ i ∈ trueNullIndices μ.ofLp, t < |z i|} := by
  rw [hardThresholdFWER_def]
  congr 2
  ext z
  simp only [mem_trueNullIndices_iff]
  constructor <;> rintro ⟨i, hi, hlt⟩ <;> exact ⟨i, hi, by simpa [hi] using hlt⟩

private lemma measurableSet_hardThresholdFWER_accept {n : ℕ} (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    MeasurableSet
      {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ trueNullIndices μ.ofLp, |μ i + z i| ≤ t} := by
  have heq : {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ trueNullIndices μ.ofLp, |μ i + z i| ≤ t} =
      ⋂ i ∈ trueNullIndices μ.ofLp, {z : EuclideanSpace ℝ (Fin n) | |μ i + z i| ≤ t} := by
    ext z; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun i _ ↦
    (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- Characterization of `hardThresholdFWER` using the existential false-positive condition
`∃ i, μ i = 0 ∧ t < |μ i + z i|`. -/
theorem hardThresholdFWER_eq_exists_zero {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    hardThresholdFWER t μ S =
      (multivariateGaussian 0 S).real {z | ∃ i : Fin n, μ i = 0 ∧ t < |μ i + z i|} := by
  rw [hardThresholdFWER_def, hardThresholdFWER_event_eq]

/-- Equivalent form of `hardThresholdFWER` under the shifted signal law `N(μ, S)` when `S` is
positive semidefinite. -/
theorem hardThresholdFWER_eq_multivariateGaussian_mean {n : ℕ} (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    hardThresholdFWER t μ S =
      (multivariateGaussian μ S).real {x | ∃ i ∈ trueNullIndices μ.ofLp, t < |x i|} := by
  have hshift :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S).map (fun z ↦ μ + (1 : ℝ) • z) =
        multivariateGaussian μ S := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hS μ 1
  have hmeas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin n) | ∃ i ∈ trueNullIndices μ.ofLp, t < |x i|} := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∃ i ∈ trueNullIndices μ.ofLp, t < |x i|} =
        ⋃ i ∈ trueNullIndices μ.ofLp, {x : EuclideanSpace ℝ (Fin n) | t < |x i|} := by
      ext x; simp
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun i _ ↦
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ μ + (1 : ℝ) • z) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | ∃ i ∈ trueNullIndices μ.ofLp, t < |x i|} =
      {z : EuclideanSpace ℝ (Fin n) | ∃ i ∈ trueNullIndices μ.ofLp, t < |μ i + z i|} := by
    ext z; simp
  rw [← hshift, measureReal_def, Measure.map_apply (by fun_prop) hmeas, hpre, ← measureReal_def,
    hardThresholdFWER_def]

/-- Complementary acceptance probability form `FWER = 1 - P(∀ i ∈ trueNullIndices μ, |Xᵢ| ≤ t)`. -/
theorem hardThresholdFWER_eq_one_sub {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    hardThresholdFWER t μ S =
      1 - (multivariateGaussian 0 S).real
        {z | ∀ i ∈ trueNullIndices μ.ofLp, |μ i + z i| ≤ t} := by
  have hcompl : {z : EuclideanSpace ℝ (Fin n) | ∃ i ∈ trueNullIndices μ.ofLp, t < |μ i + z i|} =
      {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ trueNullIndices μ.ofLp, |μ i + z i| ≤ t}ᶜ := by
    ext z; simp [not_le]
  rw [hardThresholdFWER_def, hcompl,
    probReal_compl_eq_one_sub (measurableSet_hardThresholdFWER_accept t μ)]

/-- Maximum-over-true-nulls form `FWER = 1 - P(max_{i : μᵢ = 0} |Xᵢ| ≤ t)` when at least one
true null exists. -/
theorem hardThresholdFWER_eq_one_sub_sup' {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (hne : (trueNullIndices μ.ofLp).Nonempty) :
    hardThresholdFWER t μ S =
      1 - (multivariateGaussian 0 S).real
        {z | (trueNullIndices μ.ofLp).sup' hne (fun i ↦ |μ i + z i|) ≤ t} := by
  rw [hardThresholdFWER_eq_one_sub]
  congr 2
  ext z
  simp [Finset.sup'_le_iff]

/-- Under the global null `μ = 0` and `1 ≤ n`, `hardThresholdFWER t 0 S` reduces to
`twoSidedTypeIError n t S`. -/
theorem hardThresholdFWER_zero_eq_twoSidedTypeIError {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    hardThresholdFWER t (0 : EuclideanSpace ℝ (Fin n)) S = twoSidedTypeIError n t S := by
  rw [hardThresholdFWER_def, twoSidedTypeIError_def]
  congr 2
  ext z
  simp only [WithLp.ofLp_zero, trueNullIndices_zero, Finset.mem_univ,
    PiLp.zero_apply, zero_add, true_and, lt_twoSidedMaxStat_iff hn]

/-- For an arbitrary threshold `t` and correlation matrix `S`, `hardThresholdFWER t μ S` is at most
`1 - P(|z| ≤ t) ^ n₀` where `n₀ = (trueNullIndices μ.ofLp).card` and `z ~ N(0, 1)`. -/
theorem hardThresholdFWER_le_one_sub_pow {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    hardThresholdFWER t μ S ≤
      1 - ((gaussianReal 0 1).real (Set.Icc (-t) t)) ^ (trueNullIndices μ.ofLp).card := by
  rcases lt_or_ge t 0 with ht | ht
  · have hIcc : Set.Icc (-t) t = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hIcc, measureReal_empty]
    by_cases hne : (trueNullIndices μ.ofLp).Nonempty
    · rw [zero_pow hne.card_pos.ne', sub_zero]
      exact hardThresholdFWER_le_one t μ S
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : {z : EuclideanSpace ℝ (Fin n) |
          ∃ i ∈ trueNullIndices μ.ofLp, t < |μ i + z i|} = ∅ := by
        ext z; simp [hne]
      rw [hardThresholdFWER_def, hempty, measureReal_empty, hne, Finset.card_empty, pow_zero,
        sub_self]
  · have hmean : ∫ z : EuclideanSpace ℝ (Fin n), z ∂(multivariateGaussian 0 S) = 0 := by
      simp [integral_id_multivariateGaussian]
    have hroyen := IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric
      (multivariateGaussian 0 S) hmean (trueNullIndices μ.ofLp)
      (K := fun i ↦ {z : EuclideanSpace ℝ (Fin n) | |z i| ≤ t})
      (fun i _ ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet)
      (fun i _ z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
        calc |a * z₁ i + b * z₂ i| ≤ |a * z₁ i| + |b * z₂ i| := abs_add_le _ _
          _ = a * |z₁ i| + b * |z₂ i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * t + b * t := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
              (mul_le_mul_of_nonneg_left hz₂ hb)
          _ = t := by rw [← add_mul, hab, one_mul])
      (fun i _ z hz ↦ by simpa using hz)
    have hLHS : ∏ i ∈ trueNullIndices μ.ofLp,
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S {z | |z i| ≤ t} =
        (gaussianReal 0 1 (Set.Icc (-t) t)) ^ (trueNullIndices μ.ofLp).card := by
      simp_rw [multivariateGaussian_abs_le_eq hS _ t]
      rw [Finset.prod_const]
    have hRHS : (⋂ i ∈ trueNullIndices μ.ofLp,
        {z : EuclideanSpace ℝ (Fin n) | |z i| ≤ t}) =
        {z : EuclideanSpace ℝ (Fin n) | ∀ i ∈ trueNullIndices μ.ofLp, |μ i + z i| ≤ t} := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq, mem_trueNullIndices_iff]
      constructor <;> intro h i hi
      · simpa [hi] using h i hi
      · simpa [hi] using h i hi
    rw [hLHS, hRHS] at hroyen
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hroyen
    rw [ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def] at hreal
    rw [hardThresholdFWER_eq_one_sub]
    linarith

/-- For `1 ≤ n`, `0 < α < 1`, and any correlation matrix `S`, the hard-thresholding test with
threshold `twoSidedThreshold n α` satisfies `FWER ≤ 1 - (1 - α) ^ (n₀ / n)` where
`n₀ = (trueNullIndices μ.ofLp).card`. -/
theorem hardThresholdFWER_le_of_isCorrelationMatrix {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    hardThresholdFWER (twoSidedThreshold n α) μ S ≤
      1 - (1 - α) ^ (((trueNullIndices μ.ofLp).card : ℝ) / n) := by
  have hle := hardThresholdFWER_le_one_sub_pow (twoSidedThreshold n α) μ hS
  have hslab : (gaussianReal 0 1).real
      (Set.Icc (-twoSidedThreshold n α) (twoSidedThreshold n α)) = (1 - α) ^ (1 / (n : ℝ)) := by
    convert gaussianReal_abs_le_twoSidedThreshold hn hα0 hα1 using 2
    ext z; simp [abs_le]
  rw [hslab, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hα1.le),
    one_div_mul_eq_div] at hle
  exact hle

/-- For `1 ≤ n`, `0 < α < 1`, and any correlation matrix `S`, the hard-thresholding test with
threshold `twoSidedThreshold n α` controls the FWER at level `α` uniformly over `μ`
(covering `card = 0`, `0 < card < n`, and `card = n`). -/
theorem hardThresholdFWER_le_alpha_of_isCorrelationMatrix {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsCorrelationMatrix S) :
    hardThresholdFWER (twoSidedThreshold n α) μ S ≤ α := by
  have hbound := hardThresholdFWER_le_of_isCorrelationMatrix hn hα0 hα1 μ hS
  have hratio_le : ((trueNullIndices μ.ofLp).card : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast card_trueNullIndices_le μ.ofLp) (Nat.cast_nonneg n)
  have hpow_ge : 1 - α ≤ (1 - α) ^ (((trueNullIndices μ.ofLp).card : ℝ) / n) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hα1)
      (by linarith) hratio_le
  linarith

/-- Exact closed form of `hardThresholdFWER` at an arbitrary threshold `t` under `S = 1`. -/
theorem hardThresholdFWER_eq_one_sub_pow_one {n : ℕ} (t : ℝ) (μ : EuclideanSpace ℝ (Fin n)) :
    hardThresholdFWER t μ 1 =
      1 - ((gaussianReal 0 1).real (Set.Icc (-t) t)) ^ (trueNullIndices μ.ofLp).card := by
  rw [hardThresholdFWER_eq_one_sub]
  congr 1
  have hpi : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin n))
  let s : Finset (Fin n) := trueNullIndices μ.ofLp
  let A : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i ∈ s, |μ i + z i| ≤ t}
  have hA_meas : MeasurableSet A := measurableSet_hardThresholdFWER_accept t μ
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' A =
      Set.univ.pi fun i : Fin n ↦ if i ∈ s then Set.Icc (-t) t else Set.univ := by
    ext g
    simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi, A]
    constructor <;> intro hg i
    · split_ifs with hi
      · have hμ : μ i = 0 := (mem_trueNullIndices_iff μ.ofLp i).mp hi
        simpa [hμ, abs_le] using hg i hi
      · exact Set.mem_univ _
    · intro hi
      have hμ : μ i = 0 := (mem_trueNullIndices_iff μ.ofLp i).mp hi
      have hgi := hg i
      rw [ite_eq_left hi] at hgi
      simpa [hμ, abs_le] using hgi
  have hprod : (∏ i : Fin n,
      gaussianReal 0 1 (if i ∈ s then Set.Icc (-t) t else Set.univ)) =
      (gaussianReal 0 1 (Set.Icc (-t) t)) ^ s.card := by
    have hsplit : (fun i : Fin n ↦ gaussianReal 0 1 (if i ∈ s then Set.Icc (-t) t else Set.univ)) =
        fun i ↦ if i ∈ s then gaussianReal 0 1 (Set.Icc (-t) t) else 1 := by
      ext i; split_ifs <;> simp
    rw [hsplit, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  change (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).real A = _
  rw [measureReal_def, hpi, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable hA_meas,
    hpre, Measure.pi_pi, hprod, ENNReal.toReal_pow, ← measureReal_def]

/-- Exact FWER formula `1 - (1 - α) ^ (n₀ / n)` under independence `S = 1` at threshold
`twoSidedThreshold n α`. -/
theorem hardThresholdFWER_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : EuclideanSpace ℝ (Fin n)) :
    hardThresholdFWER (twoSidedThreshold n α) μ 1 =
      1 - (1 - α) ^ (((trueNullIndices μ.ofLp).card : ℝ) / n) := by
  rw [hardThresholdFWER_eq_one_sub_pow_one]
  have hslab : (gaussianReal 0 1).real
      (Set.Icc (-twoSidedThreshold n α) (twoSidedThreshold n α)) = (1 - α) ^ (1 / (n : ℝ)) := by
    convert gaussianReal_abs_le_twoSidedThreshold hn hα0 hα1 using 2
    ext z; simp [abs_le]
  rw [hslab, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hα1.le),
    one_div_mul_eq_div]

/-- When the null fraction `n₀ k / n k → 1`, the independent FWER `1 - (1 - α) ^ (n₀ k / n k)`
converges to `α` (for any `α < 1`, in particular `0 < α < 1`). -/
theorem hardThresholdFWER_one_tendsto_of_ratio_tendsto {α : ℝ} (hα1 : α < 1)
    {n₀ n : ℕ → ℕ} (hratio : Tendsto (fun k ↦ (n₀ k : ℝ) / n k) atTop (𝓝 1)) :
    Tendsto (fun k ↦ 1 - (1 - α) ^ ((n₀ k : ℝ) / n k)) atTop (𝓝 α) := by
  have h1α_pos : (0 : ℝ) < 1 - α := sub_pos.mpr hα1
  have hpow : Tendsto (fun k ↦ (1 - α) ^ ((n₀ k : ℝ) / n k)) atTop (𝓝 ((1 - α) ^ (1 : ℝ))) :=
    Tendsto.rpow tendsto_const_nhds hratio (Or.inl h1α_pos.ne')
  simpa only [Real.rpow_one, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow

/-- Asymptotic convergence of `hardThresholdFWER` under `S = 1` to `α` along any sequence of
mean vectors whose true-null fraction tends to `1`. -/
theorem hardThresholdFWER_one_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) (μ : ∀ k, EuclideanSpace ℝ (Fin (n k)))
    (hratio : Tendsto (fun k ↦ ((trueNullIndices (μ k).ofLp).card : ℝ) / n k) atTop (𝓝 1)) :
    Tendsto (fun k ↦ hardThresholdFWER (twoSidedThreshold (n k) α) (μ k) 1) atTop (𝓝 α) := by
  simp_rw [fun k ↦ hardThresholdFWER_one (hn k) hα0 hα1 (μ k)]
  exact hardThresholdFWER_one_tendsto_of_ratio_tendsto hα1 hratio

/-- Random-vector FWER bound for `X = μ + Z` on an arbitrary probability space `Ω`: if
`Z : Ω → Fin n → ℝ` is centered jointly Gaussian with unit coordinate variances, then the FWER of
hard thresholding at `twoSidedThreshold n α` is at most `1 - (1 - α) ^ (n₀ / n)`. -/
theorem HasGaussianLaw.hardThresholdFWER_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → ℝ) {Z : Ω → Fin n → ℝ}
    (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | ∃ i ∈ trueNullIndices μ, twoSidedThreshold n α < |μ i + Z ω i|} ≤
      1 - (1 - α) ^ (((trueNullIndices μ).card : ℝ) / n) := by
  obtain ⟨S, hS, hmap⟩ := hasGaussianLaw_map_toLp_eq_multivariateGaussian hZ hmean hvar
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (Z ω)
  have hΦ : HasGaussianLaw Φ P := hZ.toLp_pi 2
  let μ' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 μ
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∃ i ∈ trueNullIndices μ'.ofLp, twoSidedThreshold n α < |μ' i + z i|}
  have hA_meas : MeasurableSet A := by
    have heq : A = ⋃ i ∈ trueNullIndices μ'.ofLp,
        {z : EuclideanSpace ℝ (Fin n) | twoSidedThreshold n α < |μ' i + z i|} := by
      ext z; simp [A]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun i _ ↦
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hpre : {ω | ∃ i ∈ trueNullIndices μ, twoSidedThreshold n α < |μ i + Z ω i|} =
      Φ ⁻¹' A := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hΦ.aemeasurable hA_meas,
    hmap, ← measureReal_def]
  exact hardThresholdFWER_le_of_isCorrelationMatrix hn hα0 hα1 μ' hS

/-- Level-`α` random-vector FWER control for `X = μ + Z` on an arbitrary probability space `Ω`. -/
theorem HasGaussianLaw.hardThresholdFWER_le_alpha {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → ℝ) {Z : Ω → Fin n → ℝ}
    (hZ : HasGaussianLaw Z P) (hmean : ∀ i, ∫ ω, Z ω i ∂P = 0)
    (hvar : ∀ i, Var[fun ω ↦ Z ω i; P] = 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | ∃ i ∈ trueNullIndices μ, twoSidedThreshold n α < |μ i + Z ω i|} ≤ α := by
  have hbound := HasGaussianLaw.hardThresholdFWER_le hn μ hZ hmean hvar hα0 hα1
  have hratio_le : ((trueNullIndices μ).card : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast card_trueNullIndices_le μ) (Nat.cast_nonneg n)
  have hpow_ge : 1 - α ≤ (1 - α) ^ (((trueNullIndices μ).card : ℝ) / n) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hα1)
      (by linarith) hratio_le
  linarith

end MultipleTestingFWER

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private lemma ae_coord_eq_of_cov_one {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsCorrelationMatrix S) {i j : Fin n} (hij : S i j = 1) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂(multivariateGaussian 0 S), z i = z j := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  have hmem (k : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) 2 μ :=
    IsGaussian.memLp_dual μ (EuclideanSpace.proj k) 2 (by simp)
  have hmean_sub : ∫ z : EuclideanSpace ℝ (Fin n), (z i - z j) ∂μ = 0 := by
    rw [integral_sub ((hmem i).integrable one_le_two) ((hmem j).integrable one_le_two)]
    simp [μ]
  have hsub_fn : (fun z : EuclideanSpace ℝ (Fin n) ↦ z i - z j) =
      (fun z ↦ z i) - (fun z ↦ z j) := rfl
  have hae_sub : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i - z j) μ :=
    (hmem i).aemeasurable.sub (hmem j).aemeasurable
  have hji : S j i = 1 := (hS.isSymm.apply j i).symm.trans hij
  have hvar_sub : Var[fun z : EuclideanSpace ℝ (Fin n) ↦ z i - z j; μ] = 0 := by
    rw [← covariance_self hae_sub]
    change cov[fun z ↦ z i - z j, (fun z ↦ z i) - fun z ↦ z j; μ] = 0
    rw [covariance_fun_sub_left (hmem i) (hmem j) ((hmem i).sub (hmem j))]
    change cov[fun z ↦ z i, fun z ↦ z i - z j; μ] -
      cov[fun z ↦ z j, fun z ↦ z i - z j; μ] = 0
    rw [covariance_fun_sub_right (hmem i) (hmem i) (hmem j),
      covariance_fun_sub_right (hmem j) (hmem i) (hmem j),
      covariance_eval_multivariateGaussian (μ := 0) hS.posSemidef i i,
      covariance_eval_multivariateGaussian (μ := 0) hS.posSemidef i j,
      covariance_eval_multivariateGaussian (μ := 0) hS.posSemidef j i,
      covariance_eval_multivariateGaussian (μ := 0) hS.posSemidef j j,
      hS.diag_eq_one i, hS.diag_eq_one j, hij, hji]
    ring
  have hint_diff : ∫ z : EuclideanSpace ℝ (Fin n), (z i - z j) ^ 2 ∂μ = 0 := by
    have hv := hvar_sub
    rw [hsub_fn, variance_eq_sub ((hmem i).sub (hmem j))] at hv
    change (∫ z, (z i - z j) ^ 2 ∂μ) - (∫ z, (z i - z j) ∂μ) ^ 2 = 0 at hv
    rw [hmean_sub, zero_pow two_ne_zero, sub_zero] at hv
    exact hv
  have hae_sq : (fun z : EuclideanSpace ℝ (Fin n) ↦ (z i - z j) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z ↦ sq_nonneg _)
      ((hmem i).sub (hmem j)).integrable_sq).mp hint_diff
  filter_upwards [hae_sq] with z hz
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Non-vacuity witness on `Fin 2` for the two-sided max-type test: the rank-one correlation
matrix `S = Matrix.of (fun _ _ ↦ 1)` satisfies `IsCorrelationMatrix S`, `S ≠ 1`, strict CDF
separation `twoSidedMaxCdf 2 (twoSidedThreshold 2 α) 1 < twoSidedMaxCdf 2 (twoSidedThreshold 2 α) S`
for every `0 < α < 1`, and at `α = 3 / 4` evaluates explicitly to
`twoSidedMaxCdf 2 t 1 = 1 / 4 < 1 / 2 = twoSidedMaxCdf 2 t S` and
`twoSidedTypeIError 2 t S = 1 / 2 < 3 / 4`. -/
theorem twoSided_fin2_rankOne_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    IsCorrelationMatrix S ∧ S ≠ 1 ∧
      (∀ {α : ℝ}, 0 < α → α < 1 →
        twoSidedMaxCdf 2 (twoSidedThreshold 2 α) 1 <
          twoSidedMaxCdf 2 (twoSidedThreshold 2 α) S ∧
        twoSidedTypeIError 2 (twoSidedThreshold 2 α) S < α) ∧
      twoSidedMaxCdf 2 (twoSidedThreshold 2 (3 / 4)) 1 = 1 / 4 ∧
      twoSidedMaxCdf 2 (twoSidedThreshold 2 (3 / 4)) S = 1 / 2 ∧
      twoSidedTypeIError 2 (twoSidedThreshold 2 (3 / 4)) S = 1 / 2 := by
  intro S
  have hS_psd : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [S]) fun x ↦ ?_
    have hquad : star x ⬝ᵥ (S *ᵥ x) = (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, Fin.isValue, S,
        Matrix.of_apply]
      ring
    rw [hquad]
    exact sq_nonneg _
  have hS : IsCorrelationMatrix S := ⟨hS_psd, fun _ ↦ rfl⟩
  have hne : S ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [S] at h01
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) ∂(multivariateGaussian 0 S), z 0 = z 1 :=
    ae_coord_eq_of_cov_one hS rfl
  have hcdf_eq (t : ℝ) :
      twoSidedMaxCdf 2 t S = (gaussianReal 0 1).real (Set.Icc (-t) t) := by
    have hset : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
        {z | twoSidedMaxStat z.ofLp ≤ t} =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S {z | |z 0| ≤ t} := by
      refine le_antisymm (measure_mono fun z hz ↦ ?_) (measure_mono_ae ?_)
      · exact (twoSidedMaxStat_le_iff (by norm_num) z.ofLp t).mp hz 0
      · filter_upwards [hae] with z hz h0
        rw [twoSidedMaxStat_le_iff (by norm_num)]
        intro i
        fin_cases i
        · exact h0
        · simpa [← hz] using h0
    rw [twoSidedMaxCdf_def, measureReal_def, hset, multivariateGaussian_abs_le_eq hS 0 t,
      ← measureReal_def]
  have hgen : ∀ {α : ℝ}, 0 < α → α < 1 →
      twoSidedMaxCdf 2 (twoSidedThreshold 2 α) 1 <
        twoSidedMaxCdf 2 (twoSidedThreshold 2 α) S ∧
      twoSidedTypeIError 2 (twoSidedThreshold 2 α) S < α := by
    intro α hα0 hα1
    have hcdf1 : twoSidedMaxCdf 2 (twoSidedThreshold 2 α) 1 = 1 - α :=
      twoSidedMaxCdf_twoSidedThreshold_one (by norm_num) hα0 hα1
    have hslab : (gaussianReal 0 1).real
        (Set.Icc (-twoSidedThreshold 2 α) (twoSidedThreshold 2 α)) =
        (1 - α) ^ (1 / (2 : ℝ)) := by
      convert gaussianReal_abs_le_twoSidedThreshold (n := 2) (by norm_num) hα0 hα1 using 2
      ext z; simp [abs_le]
    have hcdfS : twoSidedMaxCdf 2 (twoSidedThreshold 2 α) S = (1 - α) ^ (1 / (2 : ℝ)) := by
      rw [hcdf_eq, hslab]
    have hlt : 1 - α < (1 - α) ^ (1 / (2 : ℝ)) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hα1)
        (by linarith) (by norm_num : (1 / (2 : ℝ)) < 1)
    refine ⟨?_, ?_⟩
    · rw [hcdf1, hcdfS]; exact hlt
    · rw [twoSidedTypeIError_eq_one_sub_cdf, hcdfS]; linarith
  have h14 : twoSidedMaxCdf 2 (twoSidedThreshold 2 (3 / 4)) 1 = 1 / 4 := by
    rw [twoSidedMaxCdf_twoSidedThreshold_one (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h12 : twoSidedMaxCdf 2 (twoSidedThreshold 2 (3 / 4)) S = 1 / 2 := by
    rw [hcdf_eq]
    have hslab : (gaussianReal 0 1).real
        (Set.Icc (-twoSidedThreshold 2 (3 / 4)) (twoSidedThreshold 2 (3 / 4))) =
        (1 - 3 / 4 : ℝ) ^ (1 / (2 : ℝ)) := by
      convert gaussianReal_abs_le_twoSidedThreshold (n := 2) (by norm_num)
        (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) using 2
      ext z; simp [abs_le]
    rw [hslab, show (1 - 3 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have herr : twoSidedTypeIError 2 (twoSidedThreshold 2 (3 / 4)) S = 1 / 2 := by
    rw [twoSidedTypeIError_eq_one_sub_cdf, h12]; norm_num
  exact ⟨hS, hne, hgen, h14, h12, herr⟩

/-- Non-vacuity positive-definite witness on `Fin 2`: the equicorrelated matrix
`S = !![1, 1 / 2; 1 / 2, 1]` satisfies `IsCorrelationMatrix S`, `S.PosDef`, `S ≠ 1`, and
`twoSidedTypeIError 2 (twoSidedThreshold 2 α) S ≤ α` for all `0 < α < 1`. -/
theorem twoSided_fin2_posDef_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    IsCorrelationMatrix S ∧ S.PosDef ∧ S ≠ 1 ∧
      ∀ {α : ℝ}, 0 < α → α < 1 → twoSidedTypeIError 2 (twoSidedThreshold 2 α) S ≤ α := by
  intro S
  have hherm : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (S *ᵥ x) = (x 0 + x 1 / 2) ^ 2 + 3 / 4 * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, Fin.isValue, S,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    by_cases hx1 : x 1 = 0
    · simp only [hx1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hpos
      simpa [hx1] using hpos
    · have hx1_sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      linarith [sq_nonneg (x 0 + x 1 / 2)]
  have hS : IsCorrelationMatrix S := ⟨hS_pd.posSemidef, fun i ↦ by fin_cases i <;> simp [S]⟩
  have hne : S ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [S] at h01
  exact ⟨hS, hS_pd, hne, fun hα0 hα1 ↦ twoSidedTest_typeIError_le (by norm_num) hα0 hα1 hS⟩

/-- Non-vacuity witness on `Fin 3` for hard-thresholding FWER control with mixed null/non-null
mean `μ = WithLp.toLp 2 ![0, 0, 1]` (`trueNullIndices ≠ ∅`, `trueNullIndices ≠ univ`, `card = 2`)
and both a correlated matrix `S_blk = !![1, 1, 0; 1, 1, 0; 0, 0, 1]` (giving exact strict
separation `1 / 2 < 3 / 4 < 7 / 8` at `α = 7 / 8`) and a positive-definite correlation matrix
`S_pd = !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1]`. -/
theorem fwer_fin3_mixed_witness :
    let μ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let S_blk : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]
    let S_pd : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1 / 2, 0; 1 / 2, 1, 0; 0, 0, 1]
    trueNullIndices μ.ofLp = {0, 1} ∧
      trueNullIndices μ.ofLp ≠ ∅ ∧
      trueNullIndices μ.ofLp ≠ Finset.univ ∧
      IsCorrelationMatrix S_blk ∧ S_blk ≠ 1 ∧
      IsCorrelationMatrix S_pd ∧ S_pd.PosDef ∧ S_pd ≠ 1 ∧
      hardThresholdFWER (twoSidedThreshold 3 (7 / 8)) μ S_blk = 1 / 2 ∧
      hardThresholdFWER (twoSidedThreshold 3 (7 / 8)) μ S_blk <
        1 - (1 - 7 / 8 : ℝ) ^ (((trueNullIndices μ.ofLp).card : ℝ) / 3) ∧
      1 - (1 - 7 / 8 : ℝ) ^ (((trueNullIndices μ.ofLp).card : ℝ) / 3) = 3 / 4 ∧
      (∀ {α : ℝ}, 0 < α → α < 1 →
        hardThresholdFWER (twoSidedThreshold 3 α) μ S_pd ≤
          1 - (1 - α) ^ (((trueNullIndices μ.ofLp).card : ℝ) / 3) ∧
        hardThresholdFWER (twoSidedThreshold 3 α) μ S_pd ≤ α) := by
  intro μ S_blk S_pd
  have hnull : trueNullIndices μ.ofLp = {0, 1} := by
    ext i
    fin_cases i <;> simp [μ]
  have hne_empty : trueNullIndices μ.ofLp ≠ ∅ := by
    rw [hnull]; simp
  have hne_univ : trueNullIndices μ.ofLp ≠ Finset.univ := by
    intro h
    have h2 : (2 : Fin 3) ∈ trueNullIndices μ.ofLp := h ▸ Finset.mem_univ 2
    rw [hnull] at h2
    simp at h2
  have hblk_psd : S_blk.PosSemidef := by
    have hherm : S_blk.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_blk]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
    have hquad : star x ⬝ᵥ (S_blk *ᵥ x) = (x 0 + x 1) ^ 2 + x 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, Fin.isValue, S_blk,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hquad]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hblk : IsCorrelationMatrix S_blk := ⟨hblk_psd, fun i ↦ by fin_cases i <;> simp [S_blk]⟩
  have hblk_ne : S_blk ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [S_blk] at h01
  have hpd_pd : S_pd.PosDef := by
    have hherm : S_pd.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S_pd]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (S_pd *ᵥ x) =
        (x 0 + x 1 / 2) ^ 2 + 3 / 4 * x 1 ^ 2 + x 2 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three, Fin.isValue, S_pd,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hquad]
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2])
    by_cases hx1 : x 1 = 0
    · have h02 : 0 < x 0 ^ 2 + x 2 ^ 2 := by simpa [hx1] using hpos
      simpa [hx1] using h02
    · have hx1_sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
      linarith [sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 2)]
  have hpd : IsCorrelationMatrix S_pd := ⟨hpd_pd.posSemidef, fun i ↦ by fin_cases i <;> simp [S_pd]⟩
  have hpd_ne : S_pd ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [S_pd] at h01
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 3) ∂(multivariateGaussian 0 S_blk), z 0 = z 1 :=
    ae_coord_eq_of_cov_one hblk (by simp [S_blk])
  have hfwer_blk : hardThresholdFWER (twoSidedThreshold 3 (7 / 8)) μ S_blk = 1 / 2 := by
    let t := twoSidedThreshold 3 (7 / 8)
    have hset : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) S_blk
        {z | ∀ i ∈ trueNullIndices μ.ofLp, |μ i + z i| ≤ t} =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) S_blk {z | |z 0| ≤ t} := by
      refine le_antisymm (measure_mono fun z hz ↦ ?_) (measure_mono_ae ?_)
      · have hz0 := hz 0 (by rw [hnull]; simp)
        simpa [μ] using hz0
      · filter_upwards [hae] with z hz h0 i hi
        rw [hnull] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · simpa [μ] using h0
        · simpa [μ, ← hz] using h0
    have hslab : (gaussianReal 0 1).real (Set.Icc (-t) t) = (1 - 7 / 8 : ℝ) ^ (1 / (3 : ℝ)) := by
      dsimp only [t]
      convert gaussianReal_abs_le_twoSidedThreshold (n := 3) (by norm_num)
        (by norm_num : (0 : ℝ) < 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1) using 2
      ext z; simp [abs_le]
    have hpow13 : (1 - 7 / 8 : ℝ) ^ (1 / (3 : ℝ)) = 1 / 2 := by
      rw [show (1 - 7 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hardThresholdFWER_eq_one_sub, measureReal_def, hset,
      multivariateGaussian_abs_le_eq hblk 0 t, ← measureReal_def, hslab, hpow13]
    norm_num
  have hcard : (trueNullIndices μ.ofLp).card = 2 := by
    rw [hnull]; decide
  have hpow23 : 1 - (1 - 7 / 8 : ℝ) ^ (((trueNullIndices μ.ofLp).card : ℝ) / 3) = 3 / 4 := by
    rw [hcard, show (1 - 7 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨hnull, hne_empty, hne_univ, hblk, hblk_ne, hpd, hpd_pd, hpd_ne, hfwer_blk, ?_, hpow23,
    fun hα0 hα1 ↦ ⟨hardThresholdFWER_le_of_isCorrelationMatrix (by norm_num) hα0 hα1 μ hpd,
      hardThresholdFWER_le_alpha_of_isCorrelationMatrix (by norm_num) hα0 hα1 μ hpd⟩⟩
  rw [hfwer_blk, hpow23]
  norm_num

end Witnesses

end Papers.arxiv_2610_15188
