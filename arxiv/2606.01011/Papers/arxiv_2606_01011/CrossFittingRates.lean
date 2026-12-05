module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Tang, Yanyuan Ma, Bing Li,
   "Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise
   Models", arXiv:2606.01011, https://arxiv.org/abs/2606.01011. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01011.AsymptoticExpansion
public import Papers.arxiv_2606_01011.SemiparametricEfficiency

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw

/-!
# Concentration Bounds, Nuisance Rates, and Cross-Fitted Influence Expansion

This module formalizes Section 3.3, Section 3.4, and Appendix A.3 of Tang, Ma, and Li
(`arXiv:2606.01011`):

- Conditional Markov, Chebyshev, and Cauchy–Schwarz nuisance rate bounds (`nuisance_sq_rate_op`,
  `nuisance_cross_rate_op`, `nuisance_prod_rate_op`).
- Foldwise and cross-fitted asymptotic linear expansions (`thm_rho2_if_fold`, `thm_rho1_if_fold`,
  `thm_rho2_if`), the parametric-rate remainder corollary (`thm_rho2_if_parametric_rate`), and
  misspecification bias (`remark_reg_bias`).

## Main declarations

- `Papers.arxiv_2606_01011.nuisance_sq_rate_op`,
  `Papers.arxiv_2606_01011.nuisance_cross_rate_op`,
  `Papers.arxiv_2606_01011.nuisance_prod_rate_op`
- `Papers.arxiv_2606_01011.thm_rho2_if_fold`,
  `Papers.arxiv_2606_01011.thm_rho1_if_fold`, `Papers.arxiv_2606_01011.thm_rho2_if`,
  `Papers.arxiv_2606_01011.thm_rho2_if_parametric_rate`,
  `Papers.arxiv_2606_01011.remark_reg_bias`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_01011

section ConcentrationAndNuisanceRates

variable {Ω 𝒵 : Type*}

private noncomputable def sigmaSqOn (s : Finset ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ := (s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mxHat ω (Z i ω)) ^ 2
private noncomputable def sigmaXYOn (s : Finset ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat myHat : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mxHat ω (Z i ω)) * (Y i ω - myHat ω (Z i ω))
private noncomputable def rhoOn (s : Finset ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat myHat : Ω → 𝒵 → ℝ) (ω : Ω) : ℝ :=
  sigmaXYOn s X Y Z mxHat myHat ω /
    (Real.sqrt (sigmaSqOn s X Z mxHat ω) * Real.sqrt (sigmaSqOn s Y Z myHat ω))
private lemma rhoHat2_eq_rhoOn (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx1 my1 : Ω → 𝒵 → ℝ) (ω : Ω) :
    rhoHat2 n1 n2 X Y Z mx1 my1 ω = rhoOn (Finset.Ico n1 (n1 + n2)) X Y Z mx1 my1 ω := by
  simp only [rhoHat2_apply, sigmaHatXY2_apply, sigmaHatX2Sq_apply, sigmaHatY2Sq_apply,
    residX1_apply, residY1_apply, rhoOn, sigmaSqOn, sigmaXYOn, Nat.card_Ico,
    Nat.add_sub_cancel_left]
private lemma rhoHat1_eq_rhoOn (n1 n2 : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx2 my2 : Ω → 𝒵 → ℝ) (ω : Ω) :
    rhoHat1 n1 n2 X Y Z mx2 my2 ω = rhoOn (Finset.range n1) X Y Z mx2 my2 ω := by
  simp only [rhoHat1_apply, sigmaHatXY1_apply, sigmaHatX1Sq_apply, sigmaHatY1Sq_apply,
    residX2_apply, residY2_apply, rhoOn, sigmaSqOn, sigmaXYOn, Finset.card_range]
private lemma sigmaSqOn_sub_eq (s : Finset ℕ) (X : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx : 𝒵 → ℝ) (mxHat : Ω → 𝒵 → ℝ) (σx : ℝ) (ω : Ω) : sigmaSqOn s X Z mxHat ω - σx ^ 2 =
      ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mx (Z i ω)) ^ 2 - σx ^ 2) +
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) ^ 2 +
      2 * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) * (X i ω - mx (Z i ω))) := by
  simp only [sigmaSqOn, show ∀ i, (X i ω - mxHat ω (Z i ω)) ^ 2 = (X i ω - mx (Z i ω)) ^ 2 +
    (mx (Z i ω) - mxHat ω (Z i ω)) ^ 2 + 2 * ((mx (Z i ω) - mxHat ω (Z i ω)) *
      (X i ω - mx (Z i ω))) from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
private lemma sigmaXYOn_sub_eq (s : Finset ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (mxHat myHat : Ω → 𝒵 → ℝ) (σxy : ℝ) (ω : Ω) : sigmaXYOn s X Y Z mxHat
      myHat ω - σxy = ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω)) -
        σxy) + (s.card : ℝ)⁻¹ * ∑ i ∈ s, (mx (Z i ω) - mxHat ω (Z i ω)) *
        (my (Z i ω) - myHat ω (Z i ω)) + (s.card : ℝ)⁻¹ * ∑ i ∈ s,
        (mx (Z i ω) - mxHat ω (Z i ω)) * (Y i ω - my (Z i ω)) + (s.card : ℝ)⁻¹ * ∑ i ∈ s,
        (my (Z i ω) - myHat ω (Z i ω)) * (X i ω - mx (Z i ω)) := by
  simp only [sigmaXYOn, show ∀ i, (X i ω - mxHat ω (Z i ω)) * (Y i ω - myHat ω (Z i ω)) =
    (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω)) + (mx (Z i ω) - mxHat ω (Z i ω)) *
      (my (Z i ω) - myHat ω (Z i ω)) + (mx (Z i ω) - mxHat ω (Z i ω)) * (Y i ω - my (Z i ω)) +
      (my (Z i ω) - myHat ω (Z i ω)) * (X i ω - mx (Z i ω)) from fun _ ↦ by ring,
    Finset.sum_add_distrib]; ring
private lemma set_mul_le_eq (a b : ℝ) (ha : 0 < a) (g : Ω → ℝ) :
    {ω | b ≤ a * g ω} = {ω | b / a ≤ g ω} :=
  Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, div_le_iff₀ ha, mul_comm a]
private lemma set_div_lt_subset {a b : ℝ} (ha : 0 < a) (g : Ω → ℝ) :
    {ω | b / a < g ω} ⊆ {ω | b ≤ a * g ω} := fun _ hω ↦ by
  simp only [Set.mem_ofPred_eq, div_lt_iff₀ ha] at hω ⊢; linarith
private lemma rpow_quarter_sq (m : ℕ) : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | _; · simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]; norm_num
private lemma rpow_three_quarters_sq {m : ℕ} (hm : 0 < m) :
    ((m : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = Real.sqrt (m : ℝ) * (m : ℝ) := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm_r.le, Real.sqrt_eq_rpow, Nat.cast_ofNat,
    show (3 : ℝ) / 4 * 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hm_r, Real.rpow_one]

section MeasOnly
variable [MeasurableSpace Ω]
private lemma isProbMap {α : Type*} [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → α} (hf : Measurable f) : IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
private lemma mr_mono {P : Measure Ω} [IsProbabilityMeasure P] {s t : Set Ω} (h : s ⊆ t) :
    P.real s ≤ P.real t := measureReal_mono (h₂ := measure_ne_top P _) h
private lemma mr_union {P : Measure Ω} [IsProbabilityMeasure P] {s t u : Set Ω} (h : s ⊆ t ∪ u) :
    P.real s ≤ P.real t + P.real u := (mr_mono h).trans (measureReal_union_le _ _)
private lemma measureReal_add_le (P : Measure Ω) [IsProbabilityMeasure P] (a b : Ω → ℝ)
    (c₁ c₂ : ℝ) :
    P.real {ω | c₁ + c₂ ≤ a ω + b ω} ≤ P.real {ω | c₁ ≤ a ω} + P.real {ω | c₂ ≤ b ω} :=
  mr_union fun _ hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢; by_contra h; push Not at h; linarith
private lemma tendsto_mr_le_of_add3 {P : Measure Ω} [IsProbabilityMeasure P]
    {s t₁ t₂ t₃ : ℕ → Set Ω} (h1 : Tendsto (fun m ↦ P.real (t₁ m)) atTop (𝓝 0))
    (h2 : Tendsto (fun m ↦ P.real (t₂ m)) atTop (𝓝 0))
    (h3 : Tendsto (fun m ↦ P.real (t₃ m)) atTop (𝓝 0))
    (h : ∀ m, s m ⊆ t₁ m ∪ t₂ m ∪ t₃ m) : Tendsto (fun m ↦ P.real (s m)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ (mr_mono (h m)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)))
    (by simpa using (h1.add h2).add h3)

private lemma cauchySchwarz_avg_prob_le (P : Measure Ω) [IsProbabilityMeasure P]
    (u v : ℕ → Ω → ℝ) (s : Finset ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    P.real {ω | c₁ * c₂ ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, u i ω * v i ω|} ≤
      P.real {ω | c₁ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, u i ω ^ 2} +
      P.real {ω | c₂ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, v i ω ^ 2} :=
  mr_union fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢; by_contra h; push Not at h
    have habs : |(s.card : ℝ)⁻¹ * ∑ i ∈ s, u i ω * v i ω| ≤
        (s.card : ℝ)⁻¹ * ∑ i ∈ s, |u i ω| * |v i ω| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ |u i ω|) (fun i ↦ |v i ω|)
    simp only [sq_abs] at hcs
    nlinarith [sq_nonneg ((s.card : ℝ)⁻¹), pow_le_pow_left₀ (mul_nonneg hc₁.le hc₂.le)
      (hω.trans habs) 2, mul_lt_mul' h.1.le h.2 (by positivity) (sq_pos_of_pos hc₁)]

section MeasProb
variable {P : Measure Ω} [IsProbabilityMeasure P]

private lemma avg_chebyshev_of_cov_zero {f : ℕ → Ω → ℝ} {s : Finset ℕ} (hs : s.Nonempty)
    (hLp : ∀ i ∈ s, MemLp (f i) 2 P) {μ₀ V : ℝ} (hmean : ∀ i ∈ s, ∫ ω, f i ω ∂P = μ₀)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → cov[f i, f j; P] = 0)
    (hvar : ∀ i ∈ s, Var[f i; P] ≤ V) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ω - μ₀|} ≤ V / ((s.card : ℝ) * c ^ 2) := by
  have hc_ne : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
  let A : Ω → ℝ := fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ω
  have hA_mean : P[A] = μ₀ := by
    dsimp only [A]; rw [integral_const_mul, integral_finsetSum s fun i hi ↦ (hLp i hi).integrable
      one_le_two, Finset.sum_congr rfl hmean, Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hc_ne]
  have hA_var : Var[A; P] ≤ V / (s.card : ℝ) := by
    dsimp only [A]; rw [variance_const_mul, variance_fun_sum' hLp, show (∑ i ∈ s, ∑ j ∈ s,
      cov[f i, f j; P]) = ∑ i ∈ s, Var[f i; P] from Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.sum_eq_single i (fun j hj hji ↦ hcov i hi j hj hji.symm) (absurd hi),
          covariance_self (hLp i hi).aemeasurable]]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hvar).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul])) (sq_nonneg _)).trans_eq (by field_simp [hc_ne])
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq ((memLp_finsetSum s hLp).const_mul (s.card : ℝ)⁻¹) hc)
  rw [hA_mean, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg A P) (sq_nonneg c))] at h1
  exact (h1.trans (div_le_div_of_nonneg_right hA_var (sq_nonneg c))).trans_eq (div_div _ _ _)

private lemma indepFun_prod_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {A : Ω → α} (hA : Measurable A) {B : Ω → β} (hB : Measurable B)
    {C : Ω → γ} (hC : Measurable C) (hAB_C : IndepFun A (fun ω ↦ (B ω, C ω)) P)
    (hBC : IndepFun B C P) : IndepFun (fun ω ↦ (A ω, B ω)) C P := by
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable (hB.prodMk hC).aemeasurable).mp
    hAB_C
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable).mp hBC
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp
    (hAB_C.comp measurable_id measurable_fst)
  have := isProbMap P hC; rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable
    hC.aemeasurable, h3, show (fun ω ↦ ((A ω, B ω), C ω)) = MeasurableEquiv.prodAssoc.symm ∘
    fun ω ↦ (A ω, (B ω, C ω)) from rfl, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (hA.prodMk (hB.prodMk hC)), h1, h2, ← Measure.prodAssoc_prod, Measure.map_map
    MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable]; simp

section MeasZ
variable [MeasurableSpace 𝒵]
private noncomputable def stdErrMap (M : GANMModel Ω 𝒵 P) (t : ℝ × ℝ × 𝒵) : ℝ × ℝ :=
  ((t.1 - M.mx t.2.2) / M.σx, (t.2.1 - M.my t.2.2) / M.σy)
private lemma stdErrMap_meas (M : GANMModel Ω 𝒵 P) : Measurable (stdErrMap M) :=
  ((measurable_fst.sub (M.measurable_mx.comp (measurable_snd.comp measurable_snd))).div_const
    M.σx).prodMk (((measurable_fst.comp measurable_snd).sub
    (M.measurable_my.comp (measurable_snd.comp measurable_snd))).div_const M.σy)
private lemma hasLaw_stdErr_of_identDistrib (M : GANMModel Ω 𝒵 P) {Xi Yi : Ω → ℝ} {Zi : Ω → 𝒵}
    (hid : IdentDistrib (fun ω ↦ (Xi ω, Yi ω, Zi ω)) (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P) :
    HasLaw (fun ω ↦ ((Xi ω - M.mx (Zi ω)) / M.σx, (Yi ω - M.my (Zi ω)) / M.σy))
      (bivariateStdGaussian M.ρ) P := (hid.symm.comp (stdErrMap_meas M)).hasLaw M.hasLaw_stdErr
private lemma hasLaw_Z_of_identDistrib (M : GANMModel Ω 𝒵 P) {Xi Yi : Ω → ℝ} {Zi : Ω → 𝒵}
    (hid : IdentDistrib (fun ω ↦ (Xi ω, Yi ω, Zi ω)) (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P) :
    HasLaw Zi (P.map M.Z) P :=
  (hid.symm.comp (measurable_snd.comp measurable_snd)).hasLaw ⟨M.measurable_Z.aemeasurable, rfl⟩
private lemma indepFun_stdErr_Z_of_identDistrib (M : GANMModel Ω 𝒵 P) {Xi Yi : Ω → ℝ} {Zi : Ω → 𝒵}
    (hid : IdentDistrib (fun ω ↦ (Xi ω, Yi ω, Zi ω)) (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P) :
    IndepFun (fun ω ↦ ((Xi ω - M.mx (Zi ω)) / M.σx, (Yi ω - M.my (Zi ω)) / M.σy)) Zi P := by
  let ψ : ℝ × ℝ × 𝒵 → (ℝ × ℝ) × 𝒵 := fun t ↦ (stdErrMap M t, t.2.2)
  have hψ : Measurable ψ := (stdErrMap_meas M).prodMk (measurable_snd.comp measurable_snd)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (M.measurable_stdEpsX.prodMk
    M.measurable_stdEpsY).aemeasurable M.measurable_Z.aemeasurable).mp M.indepFun_stdErr_Z
  simp only [GANMModel.stdEpsX_def, GANMModel.stdEpsY_def, GANMModel.epsX_def,
    GANMModel.epsY_def, M.hasLaw_stdErr.map_eq] at hprod
  have hlaw := (hid.symm.comp hψ).hasLaw ⟨(hψ.comp (M.measurable_X.prodMk (M.measurable_Y.prodMk
    M.measurable_Z))).aemeasurable, hprod⟩
  have hs := hasLaw_stdErr_of_identDistrib M hid; have hz := hasLaw_Z_of_identDistrib M hid
  rw [indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hz.aemeasurable,
    show Measure.map (fun ω ↦ (((Xi ω - M.mx (Zi ω)) / M.σx, (Yi ω - M.my (Zi ω)) / M.σy),
      Zi ω)) P = Measure.map (ψ ∘ fun ω ↦ (Xi ω, Yi ω, Zi ω)) P from rfl,
    hlaw.map_eq, hs.map_eq, hz.map_eq]

private lemma integral_nonneg_comp_feature_le {𝒯 : Type*} [MeasurableSpace 𝒯] {T : Ω → 𝒯}
    (hT : Measurable T) {W : Ω → 𝒵} (hW : Measurable W) (hindep : IndepFun T W P)
    {G : 𝒯 × 𝒵 → ℝ} (hG : Measurable G) (hG_nn : ∀ q, 0 ≤ G q) {B : ℝ} (hB_nn : 0 ≤ B)
    (hG_int : ∀ t, Integrable (fun z ↦ G (t, z)) (P.map W))
    (hG_bd : ∀ t, ∫ z, G (t, z) ∂(P.map W) ≤ B) :
    Integrable (fun ω ↦ G (T ω, W ω)) P ∧ ∫ ω, G (T ω, W ω) ∂P ≤ B := by
  have := isProbMap P hT; have := isProbMap P hW; have hΦ := hT.prodMk hW
  have hlint : ∫⁻ ω, ENNReal.ofReal (G (T ω, W ω)) ∂P ≤ ENNReal.ofReal B := by
    rw [← lintegral_map hG.ennreal_ofReal hΦ, (indepFun_iff_map_prod_eq_prod_map_map
      hT.aemeasurable hW.aemeasurable).mp hindep, lintegral_prod _ hG.ennreal_ofReal.aemeasurable]
    refine (lintegral_mono fun t ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
    rw [← ofReal_integral_eq_lintegral_ofReal (hG_int t) (ae_of_all _ fun z ↦ hG_nn (t, z))]
    exact ENNReal.ofReal_le_ofReal (hG_bd t)
  refine ⟨⟨(hG.comp hΦ).aestronglyMeasurable, (lintegral_mono fun _ ↦ le_of_eq (by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG_nn _)])).trans_lt
    (hlint.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ hG_nn _)
    (hG.comp hΦ).aestronglyMeasurable]
  simpa [ENNReal.toReal_ofReal hB_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint

private lemma nuisance_trunc_L2_le {𝒯 : Type*} [MeasurableSpace 𝒯] {ν : Measure 𝒵}
    [IsProbabilityMeasure ν] {T : Ω → 𝒯} (hT : Measurable T) {f : 𝒵 → ℝ} (hf : Measurable f)
    {g₀ : 𝒯 → 𝒵 → ℝ} (hg₀ : Measurable (Function.uncurry g₀)) (hg₀_int : ∀ t, Integrable
      (fun z ↦ (g₀ t z - f z) ^ 2) ν) {Z : Ω → 𝒵} (hZ : Measurable Z) (hZ_law : HasLaw Z ν P)
    (hind : IndepFun T Z P) (η : ℝ) :
    let E₀ : Set 𝒯 := {t | Real.sqrt (∫ z, (g₀ t z - f z) ^ 2 ∂ν) ≤ η}
    let indE₀ : 𝒯 → ℝ := E₀.indicator (fun _ ↦ (1 : ℝ))
    MeasurableSet E₀ ∧ Integrable (fun ω ↦ indE₀ (T ω) * (f (Z ω) - g₀ (T ω) (Z ω)) ^ 2) P ∧
    ∫ ω, indE₀ (T ω) * (f (Z ω) - g₀ (T ω) (Z ω)) ^ 2 ∂P ≤ η ^ 2 :=
  let E₀ : Set 𝒯 := {t | Real.sqrt (∫ z, (g₀ t z - f z) ^ 2 ∂ν) ≤ η}
  let indE₀ : 𝒯 → ℝ := E₀.indicator (fun _ ↦ (1 : ℝ))
  have hE₀ : MeasurableSet E₀ := (StronglyMeasurable.integral_prod_right' ((hg₀.sub
    (hf.comp measurable_snd)).pow_const 2).stronglyMeasurable).measurable.sqrt measurableSet_Iic
  let G : 𝒯 × 𝒵 → ℝ := fun q ↦ indE₀ q.1 * (f q.2 - Function.uncurry g₀ q) ^ 2
  have hG : Measurable G := ((measurable_const (a := (1 : ℝ)).indicator hE₀).comp
    measurable_fst).mul (((hf.comp measurable_snd).sub hg₀).pow_const 2)
  have hG_eq t : (fun z ↦ G (t, z)) = fun z ↦ indE₀ t * (g₀ t z - f z) ^ 2 :=
    funext fun z ↦ by dsimp [G, Function.uncurry]; ring
  ⟨hE₀, integral_nonneg_comp_feature_le hT hZ hind hG
    (fun _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _))
    (sq_nonneg η) (fun t ↦ by rw [hZ_law.map_eq, hG_eq t]; exact (hg₀_int t).const_mul _)
    fun t ↦ by
      rw [hZ_law.map_eq, hG_eq t, integral_const_mul]; by_cases hm : t ∈ E₀
      · simp only [indE₀, hm, Set.indicator_of_mem, one_mul]
        exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by simpa [E₀] using hm) 2)
      · simp [indE₀, hm, sq_nonneg η]⟩
private lemma nuisance_sq_avg_prob_le {𝒯 : Type*} [MeasurableSpace 𝒯] {ν : Measure 𝒵}
    [IsProbabilityMeasure ν] {T : Ω → 𝒯} (hT : Measurable T) {f : 𝒵 → ℝ} (hf : Measurable f)
    {g₀ : 𝒯 → 𝒵 → ℝ} (hg₀ : Measurable (Function.uncurry g₀)) (hg₀_int : ∀ t, Integrable
      (fun z ↦ (g₀ t z - f z) ^ 2) ν) {Z : ℕ → Ω → 𝒵} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) ν P) {s : Finset ℕ} (hs : s.Nonempty)
    (hindep : ∀ i ∈ s, IndepFun T (Z i) P) {η c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, (f (Z i ω) - g₀ (T ω) (Z i ω)) ^ 2} ≤
      P.real {ω | η < Real.sqrt (∫ z, (g₀ (T ω) z - f z) ^ 2 ∂ν)} + η ^ 2 / c :=
  let E₀ : Set 𝒯 := {t | Real.sqrt (∫ z, (g₀ t z - f z) ^ 2 ∂ν) ≤ η}
  let indE₀ := E₀.indicator (fun _ ↦ (1 : ℝ))
  let S ω := (s.card : ℝ)⁻¹ * ∑ i ∈ s, (f (Z i ω) - g₀ (T ω) (Z i ω)) ^ 2
  have hterm i hi := nuisance_trunc_L2_le hT hf hg₀ hg₀_int (hZ_meas i) (hZ_law i) (hindep i hi) η
  have heq : (fun ω ↦ indE₀ (T ω) * S ω) = fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, indE₀ (T ω) *
      (f (Z i ω) - g₀ (T ω) (Z i ω)) ^ 2 := funext fun ω ↦ by
    simp only [S]; rw [← mul_assoc, mul_comm (indE₀ _), mul_assoc, Finset.mul_sum]
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ mul_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (by positivity))
    (heq ▸ (integrable_finsetSum s fun i hi ↦ (hterm i hi).2.1).const_mul _) c
  have hint_le : ∫ ω, indE₀ (T ω) * S ω ∂P ≤ η ^ 2 := by
    rw [heq, integral_const_mul, integral_finsetSum s fun i hi ↦ (hterm i hi).2.1]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i hi ↦ (hterm i hi).2.2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity)).trans_eq
      (by field_simp [(Nat.cast_pos.mpr hs.card_pos).ne'])
  (mr_union (t := {ω | η < Real.sqrt (∫ z, (g₀ (T ω) z - f z) ^ 2 ∂ν)}) (u := {ω | c ≤
    indE₀ (T ω) * S ω}) fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
      exact (lt_or_ge η _).elim Or.inl fun hm ↦ Or.inr (by simpa [indE₀, E₀, hm, S] using hω)).trans
    (add_le_add_right (by rw [le_div_iff₀ hc, mul_comm]; exact hmk.trans hint_le) _)
private lemma nuisance_cross_avg_prob_le {𝒯 : Type*} [MeasurableSpace 𝒯] {ν : Measure 𝒵}
    [IsProbabilityMeasure ν] {T : Ω → 𝒯} (hT : Measurable T) {f : 𝒵 → ℝ} (hf : Measurable f)
    {g₀ : 𝒯 → 𝒵 → ℝ} (hg₀ : Measurable (Function.uncurry g₀)) (hg₀_int : ∀ t, Integrable
      (fun z ↦ (g₀ t z - f z) ^ 2) ν) {Z : ℕ → Ω → 𝒵} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) ν P) {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable (ε i)) {σ2 : ℝ}
    (hσ2_nn : 0 ≤ σ2) (hε_Lp : ∀ i, MemLp (ε i) 2 P) (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hε_sq : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σ2) {s : Finset ℕ} (hs : s.Nonempty)
    (hind_Zε : ∀ i ∈ s, IndepFun (Z i) (ε i) P) (hind_T_pair : ∀ i ∈ s, IndepFun T (fun ω ↦
      (Z i ω, ε i ω)) P) (hind_eps_j : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IndepFun (fun ω ↦
      (T ω, Z i ω, ε i ω, Z j ω)) (ε j) P) {η c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, (f (Z i ω) - g₀ (T ω) (Z i ω)) * ε i ω|} ≤
      P.real {ω | η < Real.sqrt (∫ z, (g₀ (T ω) z - f z) ^ 2 ∂ν)} +
        η ^ 2 * σ2 / ((s.card : ℝ) * c ^ 2) :=
  let E₀ : Set 𝒯 := {t | Real.sqrt (∫ z, (g₀ t z - f z) ^ 2 ∂ν) ≤ η}
  let indE₀ := E₀.indicator (fun _ ↦ (1 : ℝ))
  have htr i hi := nuisance_trunc_L2_le hT hf hg₀ hg₀_int (hZ_meas i) (hZ_law i)
    ((hind_T_pair i hi).comp measurable_id measurable_fst) η
  let H : 𝒯 × 𝒵 → ℝ := fun q ↦ indE₀ q.1 * (f q.2 - Function.uncurry g₀ q)
  have hH_m : Measurable H := ((measurable_const (a := (1 : ℝ)).indicator
    (htr hs.choose hs.choose_spec).1).comp measurable_fst).mul ((hf.comp measurable_snd).sub hg₀)
  let W i ω := H (T ω, Z i ω) * ε i ω; have hHZ_m i := hH_m.comp (hT.prodMk (hZ_meas i))
  have hind_HZ i (hi : i ∈ s) : IndepFun (fun ω ↦ H (T ω, Z i ω)) (ε i) P :=
    (indepFun_prod_assoc hT (hZ_meas i) (hε_meas i) (hind_T_pair i hi) (hind_Zε i hi)).comp
      hH_m measurable_id
  have hHind2 i (hi : i ∈ s) : IndepFun (fun ω ↦ H (T ω, Z i ω) ^ 2) (fun ω ↦ ε i ω ^ 2) P :=
    (hind_HZ i hi).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hH2_eq i : (fun ω ↦ H (T ω, Z i ω) ^ 2) = fun ω ↦ indE₀ (T ω) *
      (f (Z i ω) - g₀ (T ω) (Z i ω)) ^ 2 := funext fun ω ↦ by
    dsimp [H, Function.uncurry]; by_cases h : T ω ∈ E₀ <;> simp [indE₀, h]
  have hW_Lp i (hi : i ∈ s) : MemLp (W i) 2 P := (memLp_two_iff_integrable_sq
    ((hHZ_m i).mul (hε_meas i)).aestronglyMeasurable).mpr <| (funext fun _ ↦ by dsimp [W]; ring :
      (fun ω ↦ W i ω ^ 2) = (fun ω ↦ H (T ω, Z i ω) ^ 2) * fun ω ↦ ε i ω ^ 2) ▸
    IndepFun.integrable_mul (hHind2 i hi) ((hH2_eq i).symm ▸ (htr i hi).2.1)
      ((memLp_two_iff_integrable_sq (hε_meas i).aestronglyMeasurable).mp (hε_Lp i))
  have hW_mean i (hi : i ∈ s) : ∫ ω, W i ω ∂P = 0 := by
    dsimp only [W]; rw [IndepFun.integral_fun_mul_eq_mul_integral (hind_HZ i hi)
      (hHZ_m i).aestronglyMeasurable (hε_meas i).aestronglyMeasurable, hε_mean i, mul_zero]
  have hW_cov i (hi : i ∈ s) j (hj : j ∈ s) (hij : i ≠ j) : cov[W i, W j; P] = 0 := by
    rw [covariance_eq_sub (hW_Lp i hi) (hW_Lp j hj), hW_mean i hi, zero_mul, sub_zero]
    let φ : 𝒯 × 𝒵 × ℝ × 𝒵 → ℝ := fun p ↦ H (p.1, p.2.1) * p.2.2.1 * H (p.1, p.2.2.2)
    have hφ : Measurable φ := by fun_prop
    have hind' : IndepFun (fun ω ↦ φ (T ω, Z i ω, ε i ω, Z j ω)) (ε j) P :=
      (hind_eps_j i hi j hj hij).comp hφ measurable_id
    change ∫ ω, W i ω * W j ω ∂P = 0
    rw [show (fun ω ↦ W i ω * W j ω) = fun ω ↦ φ (T ω, Z i ω, ε i ω, Z j ω) * ε j ω from
      funext fun _ ↦ by dsimp [W, φ]; ring, IndepFun.integral_fun_mul_eq_mul_integral hind'
      (hφ.comp (hT.prodMk ((hZ_meas i).prodMk ((hε_meas i).prodMk
        (hZ_meas j))))).aestronglyMeasurable (hε_meas j).aestronglyMeasurable, hε_mean j, mul_zero]
  have hW_var i (hi : i ∈ s) : Var[W i; P] ≤ η ^ 2 * σ2 := by
    rw [variance_of_integral_eq_zero (X := W i) ((hHZ_m i).mul (hε_meas i)).aemeasurable
      (hW_mean i hi), show (fun ω ↦ W i ω ^ 2) = fun ω ↦ H (T ω, Z i ω) ^ 2 * ε i ω ^ 2 from
      funext fun _ ↦ by dsimp [W]; ring, IndepFun.integral_fun_mul_eq_mul_integral (hHind2 i hi)
      ((hHZ_m i).pow_const 2).aestronglyMeasurable ((hε_meas i).pow_const 2).aestronglyMeasurable,
      hε_sq i]
    exact mul_le_mul_of_nonneg_right ((hH2_eq i).symm ▸ (htr i hi).2.2) hσ2_nn
  (mr_union (t := {ω | η < Real.sqrt (∫ z, (g₀ (T ω) z - f z) ^ 2 ∂ν)}) (u := {ω | c ≤
    |(s.card : ℝ)⁻¹ * ∑ i ∈ s, W i ω|}) fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
      exact (lt_or_ge η _).elim Or.inl fun hm ↦ Or.inr (by
        simpa [W, H, indE₀, E₀, hm] using hω)).trans (add_le_add_right (by
    simpa only [sub_zero] using avg_chebyshev_of_cov_zero hs hW_Lp hW_mean hW_cov hW_var hc) _)
private lemma oracle_moments_of_identDistrib (M : GANMModel Ω 𝒵 P) {Xi Yi : Ω → ℝ} {Zi : Ω → 𝒵}
    (hXi : Measurable Xi) (hYi : Measurable Yi) (hZi : Measurable Zi) (hid : IdentDistrib
      (fun ω ↦ (Xi ω, Yi ω, Zi ω)) (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P) :
    (MemLp (fun ω ↦ Xi ω - M.mx (Zi ω)) 2 P ∧ ∫ ω, (Xi ω - M.mx (Zi ω)) ∂P = 0 ∧
      ∫ ω, (Xi ω - M.mx (Zi ω)) ^ 2 ∂P = M.σx ^ 2) ∧ (MemLp (fun ω ↦ Yi ω - M.my (Zi ω)) 2 P ∧
      ∫ ω, (Yi ω - M.my (Zi ω)) ∂P = 0 ∧ ∫ ω, (Yi ω - M.my (Zi ω)) ^ 2 ∂P = M.σy ^ 2) ∧
    (MemLp (fun ω ↦ (Xi ω - M.mx (Zi ω)) ^ 2) 2 P ∧
      Var[fun ω ↦ (Xi ω - M.mx (Zi ω)) ^ 2; P] ≤ 3 * M.σx ^ 4) ∧
    (MemLp (fun ω ↦ (Yi ω - M.my (Zi ω)) ^ 2) 2 P ∧
      Var[fun ω ↦ (Yi ω - M.my (Zi ω)) ^ 2; P] ≤ 3 * M.σy ^ 4) ∧
    (MemLp (fun ω ↦ (Xi ω - M.mx (Zi ω)) * (Yi ω - M.my (Zi ω))) 2 P ∧
      ∫ ω, (Xi ω - M.mx (Zi ω)) * (Yi ω - M.my (Zi ω)) ∂P = M.ρ * M.σx * M.σy ∧
      Var[fun ω ↦ (Xi ω - M.mx (Zi ω)) * (Yi ω - M.my (Zi ω)); P] ≤
        (1 + 2 * M.ρ ^ 2) * M.σx ^ 2 * M.σy ^ 2) :=
  let hxm := hXi.sub (M.measurable_mx.comp hZi); let hym := hYi.sub (M.measurable_my.comp hZi)
  let U ω := ((Xi ω - M.mx (Zi ω)) / M.σx, (Yi ω - M.my (Zi ω)) / M.σy)
  have hlaw := hasLaw_stdErr_of_identDistrib M hid
  have hU_m : Measurable U := (hxm.div_const M.σx).prodMk (hym.div_const M.σy)
  have hex ω : Xi ω - M.mx (Zi ω) = M.σx * (U ω).1 := (mul_div_cancel₀ _ M.σx_ne_zero).symm
  have hey ω : Yi ω - M.my (Zi ω) = M.σy * (U ω).2 := (mul_div_cancel₀ _ M.σy_ne_zero).symm
  have hMem {q : ℝ × ℝ → ℝ} (hq : Measurable q) (h : ∫ x, q x ^ 2 ∂bivariateStdGaussian M.ρ ≠ 0) :
      MemLp (fun ω ↦ q (U ω)) 2 P := (memLp_two_iff_integrable_sq
    (hq.comp hU_m).aestronglyMeasurable).mpr (hlaw.integrable_comp
      (Integrable.of_integral_ne_zero h))
  have hInt {W : Ω → ℝ} {a : ℝ} {q : ℝ × ℝ → ℝ} (hq : Measurable q)
      (hWeq : ∀ ω, W ω = a * q (U ω)) : ∫ ω, W ω ∂P = a * ∫ p, q p ∂bivariateStdGaussian M.ρ := by
    rw [show W = fun ω ↦ a * (q ∘ U) ω from funext hWeq, integral_const_mul,
      hlaw.integral_comp hq.aestronglyMeasurable]
  have hCoord W (hW : Measurable W) (a : ℝ) (p : ℝ × ℝ → ℝ) (hp : Measurable p) (hWeq : ∀ ω, W ω =
      a * p (U ω)) (hm1 : ∫ q, p q ∂bivariateStdGaussian M.ρ = 0) (hm2 : ∫ q, p q ^ 2
      ∂bivariateStdGaussian M.ρ = 1) (hm4 : ∫ q, p q ^ 4 ∂bivariateStdGaussian M.ρ = 3) :
      (MemLp W 2 P ∧ ∫ ω, W ω ∂P = 0 ∧ ∫ ω, W ω ^ 2 ∂P = a ^ 2) ∧ (MemLp (fun ω ↦ W ω ^ 2) 2 P ∧
      Var[fun ω ↦ W ω ^ 2; P] ≤ 3 * a ^ 4) :=
    ⟨⟨(funext hWeq : W = fun ω ↦ a * p (U ω)) ▸ (hMem hp (by rw [hm2]; norm_num)).const_mul a,
      by rw [hInt hp hWeq, hm1, mul_zero], by rw [hInt (a := a ^ 2) (hp.pow_const 2) (fun ω ↦ by
        rw [hWeq ω]; ring), hm2, mul_one]⟩,
    ⟨(funext fun ω ↦ by rw [hWeq ω]; ring : (fun ω ↦ W ω ^ 2) = fun ω ↦ a ^ 2 * p (U ω) ^ 2) ▸
      (hMem (hp.pow_const 2) (by simp_rw [← pow_mul]; rw [hm4]; norm_num)).const_mul (a ^ 2),
      (variance_le_expectation_sq (hW.pow_const 2).aestronglyMeasurable).trans_eq <| by
        rw [show P[(fun ω ↦ W ω ^ 2) ^ 2] = ∫ ω, (W ω ^ 2) ^ 2 ∂P from rfl, hInt (a := a ^ 4)
          (hp.pow_const 4) (fun ω ↦ by simp [hWeq ω]; ring), hm4]; ring⟩⟩
  have hx := hCoord _ hxm M.σx Prod.fst measurable_fst hex (integral_fst_bivariateStdGaussian M.ρ)
    (integral_fst_sq_bivariateStdGaussian M.ρ) (integral_fst_pow_four_bivariateStdGaussian M.ρ)
  have hy := hCoord _ hym M.σy Prod.snd measurable_snd hey
    (integral_snd_bivariateStdGaussian M.ρ_mem_Icc) (integral_snd_sq_bivariateStdGaussian
    M.ρ_mem_Icc) (integral_snd_pow_four_bivariateStdGaussian M.ρ_mem_Icc)
  have hxy_eq : (fun ω ↦ (Xi ω - M.mx (Zi ω)) * (Yi ω - M.my (Zi ω))) =
      fun ω ↦ (M.σx * M.σy) * ((U ω).1 * (U ω).2) := funext fun ω ↦ by rw [hex ω, hey ω]; ring
  ⟨hx.1, hy.1, hx.2, hy.2, ⟨hxy_eq ▸ (hMem (q := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop)
    (by simp_rw [mul_pow]; rw [integral_fst_sq_mul_snd_sq_bivariateStdGaussian M.ρ_mem_Icc]
        positivity)).const_mul (M.σx * M.σy), by rw [hInt (q := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (by fun_prop) (congrFun hxy_eq), integral_fst_mul_snd_bivariateStdGaussian M.ρ]; ring,
    (variance_le_expectation_sq (X := fun ω ↦ (Xi ω - M.mx (Zi ω)) * (Yi ω - M.my (Zi ω)))
      (hxm.mul hym).aestronglyMeasurable).trans_eq <| by
      rw [show P[(fun ω ↦ (Xi ω - M.mx (Zi ω)) * (Yi ω - M.my (Zi ω))) ^ 2] =
          ∫ ω, ((Xi ω - M.mx (Zi ω)) * (Yi ω - M.my (Zi ω))) ^ 2 ∂P from rfl,
        hInt (a := M.σx ^ 2 * M.σy ^ 2) (q := fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) (by fun_prop)
          (fun ω ↦ by simp [hex ω, hey ω]; ring),
        integral_fst_sq_mul_snd_sq_bivariateStdGaussian M.ρ_mem_Icc]; ring⟩⟩
private lemma nuisance_sq_rate_gen {𝒯 : Type*} [MeasurableSpace 𝒯] (M : GANMModel Ω 𝒵 P)
    {Z : ℕ → Ω → 𝒵} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_law : ∀ i, HasLaw (Z i) (P.map M.Z) P)
    {f : 𝒵 → ℝ} (hf : Measurable f) {T : ℕ → Ω → 𝒯} (hT : ∀ m, Measurable (T m))
    {g₀ : ℕ → 𝒯 → 𝒵 → ℝ} (hg₀ : ∀ m, Measurable (Function.uncurry (g₀ m))) (hg₀_int : ∀ m t,
      Integrable (fun z ↦ (g₀ m t z - f z) ^ 2) (P.map M.Z)) {s : ℕ → Finset ℕ}
    (hs_card : ∀ m, (s m).card = m) (hindep : ∀ m, ∀ i ∈ s m, IndepFun (T m) (Z i) P)
    {a : ℕ → ℝ} (ha : ∀ m, 0 < m → 0 < a m) (hrate : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real
      {ω | δ ≤ a m * Real.sqrt (∫ z, (g₀ m (T m ω) z - f z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ (a m) ^ 2 *
      ((m : ℝ)⁻¹ * ∑ i ∈ s m, (f (Z i ω) - g₀ m (T m ω) (Z i ω)) ^ 2)}) atTop (𝓝 0) :=
  have := isProbMap P M.measurable_Z
  fun ε hε ↦ Metric.tendsto_nhds.mpr fun γ hγ ↦ by
    let δ := Real.sqrt (ε * (γ / 2)); have hδ : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [(Metric.tendsto_nhds.mp (hrate δ hδ)) (γ / 2) (half_pos hγ),
      eventually_gt_atTop 0] with m hm hm_pos
    have ha_pos := ha m hm_pos
    have hbd := nuisance_sq_avg_prob_le (hT m) hf (hg₀ m) (hg₀_int m) hZ_meas hZ_law
      (Finset.card_pos.mp (by rw [hs_card m]; exact hm_pos)) (hindep m)
      (η := δ / a m) (div_pos hε (sq_pos_of_pos ha_pos))
    rw [hs_card m, div_pow, Real.sq_sqrt (by positivity),
      show ε * (γ / 2) / a m ^ 2 / (ε / a m ^ 2) = γ / 2 by field_simp [ha_pos.ne', hε.ne']] at hbd
    rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg] at hm ⊢
    rw [set_mul_le_eq _ _ (sq_pos_of_pos ha_pos)]
    linarith [hbd, (mr_mono (set_div_lt_subset ha_pos _)).trans_lt
      (by simpa [set_mul_le_eq _ _ ha_pos] using hm)]
end MeasZ
end MeasProb
end MeasOnly

/-- Conditional Markov rate bound: if $\|\hat m - f\|_{L^2(P_{\mathbf{Z}})} = o_p(m^{-1/4})$ and
the nuisance estimator factors through a statistic $T_m$ independent of the evaluation covariates,
then the empirical squared nuisance error on the evaluation fold is $o_p(m^{-1/2})$. -/
theorem nuisance_sq_rate_op {𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    {Z : ℕ → Ω → 𝒵} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) (P.map M.Z) P)
    {f : 𝒵 → ℝ} (hf : Measurable f) {T : ℕ → Ω → 𝒯} (hT : ∀ m, Measurable (T m))
    {g₀ : ℕ → 𝒯 → 𝒵 → ℝ} (hg₀ : ∀ m, Measurable (Function.uncurry (g₀ m)))
    (hg₀_int : ∀ m t, Integrable (fun z ↦ (g₀ m t z - f z) ^ 2) (P.map M.Z))
    {s : ℕ → Finset ℕ} (hs_card : ∀ m, (s m).card = m)
    (hindep : ∀ m, ∀ i ∈ s m, IndepFun (T m) (Z i) P)
    (hrate : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ z, (g₀ m (T m ω) z - f z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      ε ≤ Real.sqrt (m : ℝ) *
        ((m : ℝ)⁻¹ * ∑ i ∈ s m, (f (Z i ω) - g₀ m (T m ω) (Z i ω)) ^ 2)}) atTop (𝓝 0) := by
  simpa only [rpow_quarter_sq] using nuisance_sq_rate_gen M hZ_meas hZ_law hf hT hg₀ hg₀_int
    hs_card hindep (fun _ hm ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _) hrate

/-- Conditional Chebyshev rate bound: if $\|\hat m - f\|_{L^2(P_{\mathbf{Z}})} = o_p(m^{-1/4})$,
then the cross-product empirical average with centered independent errors is $o_p(m^{-3/4})$. -/
theorem nuisance_cross_rate_op {𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    {Z : ℕ → Ω → 𝒵} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) (P.map M.Z) P)
    {ε_err : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable (ε_err i)) {σ2 : ℝ} (hσ2_pos : 0 < σ2)
    (hε_Lp : ∀ i, MemLp (ε_err i) 2 P) (hε_mean : ∀ i, ∫ ω, ε_err i ω ∂P = 0)
    (hε_sq : ∀ i, ∫ ω, (ε_err i ω) ^ 2 ∂P = σ2)
    {f : 𝒵 → ℝ} (hf : Measurable f) {T : ℕ → Ω → 𝒯} (hT : ∀ m, Measurable (T m))
    {g₀ : ℕ → 𝒯 → 𝒵 → ℝ} (hg₀ : ∀ m, Measurable (Function.uncurry (g₀ m)))
    (hg₀_int : ∀ m t, Integrable (fun z ↦ (g₀ m t z - f z) ^ 2) (P.map M.Z))
    {s : ℕ → Finset ℕ} (hs_card : ∀ m, (s m).card = m)
    (hind_Zε : ∀ m, ∀ i ∈ s m, IndepFun (Z i) (ε_err i) P)
    (hind_T_pair : ∀ m, ∀ i ∈ s m, IndepFun (T m) (fun ω ↦ (Z i ω, ε_err i ω)) P)
    (hind_eps_j : ∀ m, ∀ i ∈ s m, ∀ j ∈ s m, i ≠ j →
      IndepFun (fun ω ↦ (T m ω, Z i ω, ε_err i ω, Z j ω)) (ε_err j) P)
    (hrate : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ z, (g₀ m (T m ω) z - f z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      ε ≤ (m : ℝ) ^ ((3 : ℝ) / 4) *
        |(m : ℝ)⁻¹ * ∑ i ∈ s m, (f (Z i ω) - g₀ m (T m ω) (Z i ω)) * ε_err i ω|})
      atTop (𝓝 0) := by
  have := isProbMap P M.measurable_Z; intro ε hε; rw [Metric.tendsto_nhds]; intro γ hγ
  let δ := Real.sqrt (ε ^ 2 * (γ / 2) / σ2); have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [(Metric.tendsto_nhds.mp (hrate δ hδ)) (γ / 2) (half_pos hγ),
    eventually_gt_atTop 0] with m hm hm_pos
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos; have hs_pos := Real.sqrt_pos.mpr hm_r
  have hp14 := Real.rpow_pos_of_pos hm_r ((1 : ℝ) / 4)
  have hp34 := Real.rpow_pos_of_pos hm_r ((3 : ℝ) / 4)
  have hbd := nuisance_cross_avg_prob_le (hT m) hf (hg₀ m) (hg₀_int m) hZ_meas hZ_law hε_meas
    hσ2_pos.le hε_Lp hε_mean hε_sq (Finset.card_pos.mp (by rw [hs_card m]; exact hm_pos))
    (hind_Zε m) (hind_T_pair m) (hind_eps_j m) (η := δ / (m : ℝ) ^ ((1 : ℝ) / 4))
    (div_pos hε hp34)
  rw [hs_card m, div_pow, div_pow, rpow_quarter_sq, rpow_three_quarters_sq hm_pos,
    Real.sq_sqrt (by positivity), show (ε ^ 2 * (γ / 2) / σ2 / Real.sqrt (m : ℝ)) * σ2 /
      ((m : ℝ) * (ε ^ 2 / (Real.sqrt (m : ℝ) * (m : ℝ)))) = γ / 2 by
      field_simp [hσ2_pos.ne', hε.ne', hm_r.ne', hs_pos.ne']] at hbd
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg] at hm ⊢; rw [set_mul_le_eq _ _ hp34]
  linarith [hbd, (mr_mono (set_div_lt_subset hp14 _)).trans_lt hm]

/-- Cauchy–Schwarz nuisance product rate bound: if both nuisance estimators converge at rate
$o_p(m^{-1/4})$ in $L^2(P_{\mathbf{Z}})$, then their empirical product average is
$o_p(m^{-1/2})$. -/
theorem nuisance_prod_rate_op {𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    {Z : ℕ → Ω → 𝒵} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) (P.map M.Z) P)
    {T : ℕ → Ω → 𝒯} (hT : ∀ m, Measurable (T m))
    {gx₀ gy₀ : ℕ → 𝒯 → 𝒵 → ℝ} (hgx₀ : ∀ m, Measurable (Function.uncurry (gx₀ m)))
    (hgy₀ : ∀ m, Measurable (Function.uncurry (gy₀ m)))
    (hgx₀_int : ∀ m t, Integrable (fun z ↦ (gx₀ m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy₀_int : ∀ m t, Integrable (fun z ↦ (gy₀ m t z - M.my z) ^ 2) (P.map M.Z))
    {s : ℕ → Finset ℕ} (hs_card : ∀ m, (s m).card = m)
    (hindep : ∀ m, ∀ i ∈ s m, IndepFun (T m) (Z i) P)
    (hrate_x : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ z, (gx₀ m (T m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ z, (gy₀ m (T m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      ε ≤ Real.sqrt (m : ℝ) * |(m : ℝ)⁻¹ * ∑ i ∈ s m,
        (M.mx (Z i ω) - gx₀ m (T m ω) (Z i ω)) * (M.my (Z i ω) - gy₀ m (T m ω) (Z i ω))|})
      atTop (𝓝 0) := by
  intro ε hε
  have hadd := (nuisance_sq_rate_op M hZ_meas hZ_law M.measurable_mx hT hgx₀ hgx₀_int hs_card
    hindep hrate_x ε hε).add (nuisance_sq_rate_op M hZ_meas hZ_law M.measurable_my hT hgy₀
    hgy₀_int hs_card hindep hrate_y ε hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
    (by simpa only [add_zero] using hadd)
  rcases eq_or_ne m 0 with rfl | hm_ne; · simp
  have hs_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne))
  have hc : 0 < Real.sqrt (ε / Real.sqrt (m : ℝ)) := Real.sqrt_pos.mpr (div_pos hε hs_pos)
  simpa only [hs_card m, ← sq, Real.sq_sqrt (div_pos hε hs_pos).le, set_mul_le_eq _ _ hs_pos]
    using cauchySchwarz_avg_prob_le P (fun i ω ↦ M.mx (Z i ω) - gx₀ m (T m ω) (Z i ω))
      (fun i ω ↦ M.my (Z i ω) - gy₀ m (T m ω) (Z i ω)) (s m) hc hc

end ConcentrationAndNuisanceRates

section AsymptoticInfluenceExpansion
variable {Ω 𝒵 : Type*}
private lemma efficientInfluenceFormula_eq (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ) (x y : ℝ) (z : 𝒵) :
    efficientInfluenceFormula ρ σx σy mx my x y z = -(2 : ℝ)⁻¹ *
      (ρ * ((x - mx z) / σx) ^ 2 - 2 * ((x - mx z) / σx) * ((y - my z) / σy) +
        ρ * ((y - my z) / σy) ^ 2) := rfl
private def OpZero [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |f m ω|}) atTop (𝓝 0)
private def BigOp [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > 0, ∃ C > 0, ∀ᶠ m in atTop, P.real {ω | C < |f m ω|} ≤ ε
private structure RateApi [MeasurableSpace Ω] (P : Measure Ω)
    (pred : (ℕ → Ω → ℝ) → Prop) : Prop where
  mono : ∀ {f g}, (∀ᶠ m in atTop, ∀ ω, |g m ω| ≤ |f m ω|) → pred f → pred g
  add : ∀ {f g}, pred f → pred g → pred (fun m ω ↦ f m ω + g m ω)
  const_mul : ∀ (c : ℝ) {f}, pred f → pred (fun m ω ↦ c * f m ω)
  sq : ∀ {f}, pred f → pred (fun m ω ↦ (f m ω) ^ 2)
  good : ∀ {G : ℕ → Ω → Prop} {f B}, (∀ᶠ m in atTop, ∀ ω, G m ω → |f m ω| ≤ |B m ω|) →
    Tendsto (fun m : ℕ ↦ P.real {ω | ¬ G m ω}) atTop (𝓝 0) → pred B → pred f
private lemma RateApi.sub [MeasurableSpace Ω] {P : Measure Ω} {pred : (ℕ → Ω → ℝ) → Prop}
    (R : RateApi P pred) {f g : ℕ → Ω → ℝ} (hf : pred f) (hg : pred g) :
    pred (fun m ω ↦ f m ω - g m ω) :=
  (show (fun m ω ↦ f m ω - g m ω) = fun m ω ↦ f m ω + (-1) * g m ω from by ext; ring) ▸
    R.add hf (R.const_mul (-1) hg)
private lemma set_sqrt_mul_lt_subset {a K : ℝ} (ha : 0 < a) (g : Ω → ℝ) :
    {ω | K / a < g ω} ⊆ {ω | K < |a * g ω|} := fun ω hω ↦ by
  simp only [Set.mem_ofPred_eq, div_lt_iff₀ ha, mul_comm (g ω) a] at hω ⊢
  rw [abs_mul, abs_of_pos ha]; exact hω.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le)
private lemma bigOp_sq_sqrt [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ}
    (h : BigOp P (fun m ω ↦ (m : ℝ) * f m ω)) :
    BigOp P (fun m ω ↦ (Real.sqrt (m : ℝ)) ^ 2 * f m ω) := fun ε hε ↦ let ⟨C, hC, hk⟩ := h ε hε
  ⟨C, hC, hk.mono fun _ hm ↦ by simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using hm⟩

section RateSection
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
private lemma div_sqrt_add_one_sq_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    a / (Real.sqrt (a / ε) + 1) ^ 2 ≤ ε := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (div_nonneg ha hε.le), Real.sqrt_nonneg (a / ε),
    show ε * (a / ε) = a from mul_div_cancel₀ _ hε.ne']
private lemma opZero_rpow_le {f : ℕ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : OpZero P (fun m ω ↦ (m : ℝ) ^ b * f m ω)) :
    OpZero P (fun m ω ↦ (m : ℝ) ^ a * f m ω) := fun ε hε ↦
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop (1 : ℕ)).mono fun _ hm ↦ mr_mono fun _ hω ↦ by
      simp only [Set.mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _)
        _)] at hω ⊢
      exact hω.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr hm) hab) (abs_nonneg _))) (hf ε hε)
private lemma opZeroApi : RateApi P (OpZero P) where
  mono hle hf ε hε := squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hle.mono fun _ hm ↦ mr_mono fun _ hω ↦ hω.trans (hm _)) (hf ε hε)
  add {f g} hf hg ε hε := squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ (mr_mono (t :=
    {ω | ε / 2 + ε / 2 ≤ |f m ω| + |g m ω|}) fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [abs_add_le (f m ω) (g m ω)]).trans
    (measureReal_add_le P (fun ω ↦ |f m ω|) (fun ω ↦ |g m ω|) (ε / 2) (ε / 2)))
    (by simpa using (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)))
  const_mul c {f} hf ε hε := by
    rcases eq_or_ne c 0 with rfl | hc; · simp [not_le_of_gt hε]
    have hp := abs_pos.mpr hc; exact (hf (ε / |c|) (div_pos hε hp)).congr fun _ ↦ congrArg P.real
      (Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, abs_mul, div_le_iff₀ hp, mul_comm |c|])
  sq {f} hf ε hε := squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ mr_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, abs_pow] at hω ⊢
    exact (Real.sqrt_le_sqrt hω).trans_eq (Real.sqrt_sq (abs_nonneg _)))
    (hf (Real.sqrt ε) (Real.sqrt_pos.mpr hε))
  good {G f B} hgood hbad hB ε hε := squeeze_zero' (Eventually.of_forall fun _ ↦
    measureReal_nonneg) (hgood.mono fun m hm ↦ mr_union (t := {ω | ¬ G m ω}) (u := {ω | ε ≤
      |B m ω|}) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
        exact (em (G m ω)).elim (fun hG ↦ Or.inr (hω.trans (hm ω hG))) Or.inl)
    (by simpa using hbad.add (hB ε hε))
private lemma bigOpApi : RateApi P (BigOp P) where
  mono hle hf ε hε := let ⟨C, hC, hfg⟩ := hf ε hε; ⟨C, hC, hle.mp (hfg.mono fun _ hp hm ↦
    (mr_mono fun _ hω ↦ lt_of_lt_of_le hω (hm _)).trans hp)⟩
  add {f g} hf hg ε hε :=
    let ⟨C₁, hC₁, hf₁⟩ := hf (ε / 2) (half_pos hε); let ⟨C₂, hC₂, hg₂⟩ := hg (ε / 2) (half_pos hε)
    ⟨C₁ + C₂, add_pos hC₁ hC₂, hf₁.mp (hg₂.mono fun m hm₂ hm₁ ↦ (mr_union (t := {ω | C₁ <
      |f m ω|}) (u := {ω | C₂ < |g m ω|}) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢; by_contra hn; push Not at hn
        linarith [abs_add_le (f m ω) (g m ω)]).trans (by linarith))⟩
  const_mul c {f} hf ε hε := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp [not_lt.mpr zero_le_one, hε.le]⟩
    obtain ⟨C, hC, hfC⟩ := hf ε hε; have hp := abs_pos.mpr hc
    exact ⟨|c| * C, mul_pos hp hC, hfC.mono fun m hm ↦ by rwa [show {ω | |c| * C < |c * f m ω|}
      = {ω | C < |f m ω|} from Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, abs_mul,
      mul_lt_mul_iff_right₀ hp]]⟩
  sq hf ε hε := let ⟨C, hC, hfC⟩ := hf ε hε; ⟨C ^ 2, sq_pos_of_pos hC, hfC.mono fun _ hm ↦
    (mr_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, abs_pow] at hω ⊢; by_contra hle; push Not at hle
      linarith [pow_le_pow_left₀ (abs_nonneg _) hle 2]).trans hm⟩
  good {G f B} hgood hbad hB ε hε :=
    let ⟨C, hC, hBC⟩ := hB (ε / 2) (half_pos hε)
    ⟨C, hC, hgood.mp (((Metric.tendsto_nhds.mp hbad) (ε / 2) (half_pos hε)).mp (hBC.mono fun m
      h2 h1 hm ↦ (mr_union (t := {ω | ¬ G m ω}) (u := {ω | C < |B m ω|}) fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
        exact (em (G m ω)).elim (fun hG ↦ Or.inr (lt_of_lt_of_le hω (hm ω hG))) Or.inl).trans
      (by rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg] at h1; linarith)))⟩
private lemma opZero_of_bigOp_mul {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {f : ℕ → Ω → ℝ}
    (hf : BigOp P (fun m ω ↦ a m * f m ω)) : OpZero P f := fun δ hδ ↦ by
  rw [Metric.tendsto_nhds]; intro γ hγ; obtain ⟨C, hC, hfC⟩ := hf (γ / 2) (half_pos hγ)
  filter_upwards [hfC, ha.eventually_gt_atTop (C / δ)] with m hm hm_gt
  have ha_pos := lt_trans (div_pos hC hδ) hm_gt
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ((mr_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos ha_pos] at hω ⊢
    exact ((div_lt_iff₀ hδ).mp hm_gt).trans_le (mul_le_mul_of_nonneg_left hω
      ha_pos.le)).trans hm).trans_lt (half_lt_self hγ)
private lemma opZero_quarter_of_bigOp_sqrt {f : ℕ → Ω → ℝ}
    (hf : BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) * f m ω)) :
    OpZero P (fun m ω ↦ (m : ℝ) ^ ((1 : ℝ) / 4) * f m ω) := opZero_of_bigOp_mul
  ((tendsto_rpow_atTop (y := (1 : ℝ) / 4) (by norm_num)).comp tendsto_natCast_atTop_atTop)
  (bigOpApi.mono (Eventually.of_forall fun m ω ↦ le_of_eq (congrArg abs
    (by dsimp only [Function.comp_def]; rw [← mul_assoc, ← sq, rpow_quarter_sq]))) hf)
private lemma cheb_sqrt_bigOp {f : ℕ → Ω → ℝ} (hind : ∀ i j, i ≠ j → IndepFun (f i) (f j) P)
    (hLp : ∀ i, MemLp (f i) 2 P) {μ₀ V : ℝ} (hmean : ∀ i, ∫ ω, f i ω ∂P = μ₀)
    (hvar : ∀ i, Var[f i; P] ≤ V) {s : ℕ → Finset ℕ} (hs_card : ∀ m, (s m).card = m) :
    BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i ∈ s m, f i ω - μ₀)) := fun ε hε ↦ by
  let C := Real.sqrt (max V 0 / ε) + 1; have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, (eventually_ge_atTop (1 : ℕ)).mono fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hs_pos := Real.sqrt_pos.mpr hm_pos
  have hch := avg_chebyshev_of_cov_zero (Finset.card_pos.mp (by rw [hs_card m]; exact hm))
    (fun i _ ↦ hLp i) (fun i _ ↦ hmean i) (fun i _ j _ hij ↦ (hind i j hij).covariance_eq_zero
    (hLp i) (hLp j)) (fun i _ ↦ hvar i) (div_pos hC hs_pos)
  rw [hs_card m, div_pow, Real.sq_sqrt hm_pos.le, show (m : ℝ) * (C ^ 2 / m) = C ^ 2 by
    field_simp [hm_pos.ne']] at hch
  exact ((mr_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos hs_pos,
    div_le_iff₀ hs_pos, mul_comm (Real.sqrt (m : ℝ))] at hω ⊢; exact hω.le).trans hch).trans
    ((div_le_div_of_nonneg_right (le_max_left V 0) (sq_nonneg C)).trans
      (div_sqrt_add_one_sq_le (le_max_right V 0) hε))
end RateSection

private structure DataCtx (Ω 𝒵 : Type*) [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    (P : Measure Ω) [IsProbabilityMeasure P] where
  M : GANMModel Ω 𝒵 P
  X : ℕ → Ω → ℝ
  Y : ℕ → Ω → ℝ
  Z : ℕ → Ω → 𝒵
  hX : ∀ i, Measurable (X i)
  hY : ∀ i, Measurable (Y i)
  hZ : ∀ i, Measurable (Z i)
  hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω)) (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P
  hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P

private structure FoldSpec {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : DataCtx Ω 𝒵 P) (s : ℕ → Finset ℕ)
    (𝒯 : Type*) [MeasurableSpace 𝒯] where
  hs_card : ∀ m, (s m).card = m
  T : ℕ → Ω → 𝒯
  hT : ∀ m, Measurable (T m)
  gx : ℕ → 𝒯 → 𝒵 → ℝ
  gy : ℕ → 𝒯 → 𝒵 → ℝ
  hgx : ∀ m, Measurable (Function.uncurry (gx m))
  hgy : ∀ m, Measurable (Function.uncurry (gy m))
  hgx_int : ∀ m t, Integrable (fun z ↦ (gx m t z - D.M.mx z) ^ 2) (P.map D.M.Z)
  hgy_int : ∀ m t, Integrable (fun z ↦ (gy m t z - D.M.my z) ^ 2) (P.map D.M.Z)
  hind : ∀ m, IndepFun (T m) (fun ω (k : s m) ↦ (D.X k ω, D.Y k ω, D.Z k ω)) P

section ContextProofs

variable {𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] [MeasurableSpace 𝒯]
  {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def errXFn (D : DataCtx Ω 𝒵 P) (p : ℝ × ℝ × 𝒵) : ℝ := p.1 - D.M.mx p.2.2
private noncomputable def errYFn (D : DataCtx Ω 𝒵 P) (p : ℝ × ℝ × 𝒵) : ℝ := p.2.1 - D.M.my p.2.2
private lemma errXFn_meas (D : DataCtx Ω 𝒵 P) : Measurable (errXFn D) :=
  measurable_fst.sub (D.M.measurable_mx.comp (measurable_snd.comp measurable_snd))
private lemma errYFn_meas (D : DataCtx Ω 𝒵 P) : Measurable (errYFn D) :=
  (measurable_fst.comp measurable_snd).sub
    (D.M.measurable_my.comp (measurable_snd.comp measurable_snd))
private lemma d_hZ_law (D : DataCtx Ω 𝒵 P) (i : ℕ) : HasLaw (D.Z i) (P.map D.M.Z) P :=
  hasLaw_Z_of_identDistrib D.M (D.hid i)
private lemma d_hind_Z_ex (D : DataCtx Ω 𝒵 P) (i : ℕ) :
    IndepFun (D.Z i) (fun ω ↦ D.X i ω - D.M.mx (D.Z i ω)) P := by
  simpa only [Function.comp_def, id_eq, mul_div_cancel₀ _ D.M.σx_ne_zero] using
    (indepFun_stdErr_Z_of_identDistrib D.M (D.hid i)).symm.comp measurable_id
      (measurable_fst.const_mul D.M.σx)
private lemma d_hind_Z_ey (D : DataCtx Ω 𝒵 P) (i : ℕ) :
    IndepFun (D.Z i) (fun ω ↦ D.Y i ω - D.M.my (D.Z i ω)) P := by
  simpa only [Function.comp_def, id_eq, mul_div_cancel₀ _ D.M.σy_ne_zero] using
    (indepFun_stdErr_Z_of_identDistrib D.M (D.hid i)).symm.comp measurable_id
      (measurable_snd.const_mul D.M.σy)
private lemma d_hiid_comp (D : DataCtx Ω 𝒵 P) {φ : ℝ × ℝ × 𝒵 → ℝ} (hφ : Measurable φ)
    {i j : ℕ} (hij : i ≠ j) : IndepFun (fun ω ↦ φ (D.X i ω, D.Y i ω, D.Z i ω))
      (fun ω ↦ φ (D.X j ω, D.Y j ω, D.Z j ω)) P := (D.hiid.indepFun hij).comp hφ hφ
private lemma fold_hind_T_Z (D : DataCtx Ω 𝒵 P) {s : ℕ → Finset ℕ} {T : ℕ → Ω → 𝒯}
    (hind : ∀ m, IndepFun (T m) (fun ω (k : s m) ↦ (D.X k ω, D.Y k ω, D.Z k ω)) P)
    (m i : ℕ) (hi : i ∈ s m) : IndepFun (T m) (D.Z i) P := (hind m).comp measurable_id
  ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply (⟨i, hi⟩ : s m)))
private lemma fold_hind_T_pair (D : DataCtx Ω 𝒵 P) {s : ℕ → Finset ℕ} {T : ℕ → Ω → 𝒯}
    (hind : ∀ m, IndepFun (T m) (fun ω (k : s m) ↦ (D.X k ω, D.Y k ω, D.Z k ω)) P)
    {ψ : ℝ × ℝ × 𝒵 → ℝ} (hψ : Measurable ψ) (m i : ℕ) (hi : i ∈ s m) :
    IndepFun (T m) (fun ω ↦ (D.Z i ω, ψ (D.X i ω, D.Y i ω, D.Z i ω))) P := (hind m).comp
  measurable_id (((measurable_snd.comp measurable_snd).prodMk hψ).comp
    (measurable_pi_apply (⟨i, hi⟩ : s m)))

private lemma fold_hind_eps_j (D : DataCtx Ω 𝒵 P) {s : ℕ → Finset ℕ} {T : ℕ → Ω → 𝒯}
    (hT : ∀ m, Measurable (T m)) (hind : ∀ m, IndepFun (T m) (fun ω (k : s m) ↦ (D.X k ω,
      D.Y k ω, D.Z k ω)) P) {ψ : ℝ × ℝ × 𝒵 → ℝ} (hψ : Measurable ψ) (hind_Zε : ∀ i, IndepFun
      (D.Z i) (fun ω ↦ ψ (D.X i ω, D.Y i ω, D.Z i ω)) P) (m : ℕ) {i j : ℕ} (hi : i ∈ s m)
    (hj : j ∈ s m) (hij : i ≠ j) :
    IndepFun (fun ω ↦ (T m ω, D.Z i ω, ψ (D.X i ω, D.Y i ω, D.Z i ω), D.Z j ω))
      (fun ω ↦ ψ (D.X j ω, D.Y j ω, D.Z j ω)) P :=
  let hW k := (D.hX k).prodMk ((D.hY k).prodMk (D.hZ k))
  let π₁ : 𝒯 × ℝ × ℝ × 𝒵 → 𝒯 × 𝒵 × ℝ := fun p ↦ (p.1, p.2.2.2, ψ p.2)
  have hπ₁ : Measurable π₁ := by fun_prop
  (indepFun_prod_assoc (hπ₁.comp ((hT m).prodMk (hW i))) (D.hZ j) (hψ.comp (hW j))
    ((indepFun_prod_assoc (hT m) (hW i) (hW j) ((hind m).comp measurable_id
      ((measurable_pi_apply (⟨i, hi⟩ : s m)).prodMk (measurable_pi_apply (⟨j, hj⟩ : s m))))
      (D.hiid.indepFun hij)).comp hπ₁ ((measurable_snd.comp measurable_snd).prodMk hψ))
    (hind_Zε j)).comp (by fun_prop : Measurable fun q : (𝒯 × 𝒵 × ℝ) × 𝒵 ↦
      (q.1.1, q.1.2.1, q.1.2.2, q.2)) measurable_id

private structure ErrProps (D : DataCtx Ω 𝒵 P) (ψ : ℝ × ℝ × 𝒵 → ℝ) (σ2 : ℝ) : Prop where
  hψ : Measurable ψ
  hσ2 : 0 < σ2
  hLp : ∀ i, MemLp (fun ω ↦ ψ (D.X i ω, D.Y i ω, D.Z i ω)) 2 P
  hmean : ∀ i, ∫ ω, ψ (D.X i ω, D.Y i ω, D.Z i ω) ∂P = 0
  hsq : ∀ i, ∫ ω, (ψ (D.X i ω, D.Y i ω, D.Z i ω)) ^ 2 ∂P = σ2
  hind_Zε : ∀ i, IndepFun (D.Z i) (fun ω ↦ ψ (D.X i ω, D.Y i ω, D.Z i ω)) P

private lemma errXProps (D : DataCtx Ω 𝒵 P) : ErrProps D (errXFn D) (D.M.σx ^ 2) :=
  have om i := oracle_moments_of_identDistrib D.M (D.hX i) (D.hY i) (D.hZ i) (D.hid i)
  ⟨errXFn_meas D, sq_pos_of_pos D.M.σx_pos, fun i ↦ (om i).1.1, fun i ↦ (om i).1.2.1,
    fun i ↦ (om i).1.2.2, d_hind_Z_ex D⟩
private lemma errYProps (D : DataCtx Ω 𝒵 P) : ErrProps D (errYFn D) (D.M.σy ^ 2) :=
  have om i := oracle_moments_of_identDistrib D.M (D.hX i) (D.hY i) (D.hZ i) (D.hid i)
  ⟨errYFn_meas D, sq_pos_of_pos D.M.σy_pos, fun i ↦ (om i).2.1.1, fun i ↦ (om i).2.1.2.1,
    fun i ↦ (om i).2.1.2.2, d_hind_Z_ey D⟩

private noncomputable def foldO0 (D : DataCtx Ω 𝒵 P) (s : ℕ → Finset ℕ) (φ : ℝ × ℝ × 𝒵 → ℝ)
    (c : ℝ) (m : ℕ) (ω : Ω) : ℝ := (m : ℝ)⁻¹ * ∑ i ∈ s m, φ (D.X i ω, D.Y i ω, D.Z i ω) - c
private noncomputable def foldNSq (D : DataCtx Ω 𝒵 P) (s : ℕ → Finset ℕ) (T : ℕ → Ω → 𝒯)
    (g : ℕ → 𝒯 → 𝒵 → ℝ) (f : 𝒵 → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i ∈ s m, (f (D.Z i ω) - g m (T m ω) (D.Z i ω)) ^ 2
private noncomputable def foldNCross (D : DataCtx Ω 𝒵 P) (s : ℕ → Finset ℕ) (T : ℕ → Ω → 𝒯)
    (g : ℕ → 𝒯 → 𝒵 → ℝ) (f : 𝒵 → ℝ) (ψ : ℝ × ℝ × 𝒵 → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i ∈ s m, (f (D.Z i ω) - g m (T m ω) (D.Z i ω)) * ψ (D.X i ω, D.Y i ω, D.Z i ω)
private noncomputable def foldW1 (D : DataCtx Ω 𝒵 P) (s : ℕ → Finset ℕ) (F : FoldSpec D s 𝒯)
    (m : ℕ) (ω : Ω) : ℝ := (m : ℝ)⁻¹ * ∑ i ∈ s m,
  (D.M.mx (D.Z i ω) - F.gx m (F.T m ω) (D.Z i ω)) *
    (D.M.my (D.Z i ω) - F.gy m (F.T m ω) (D.Z i ω))

private lemma foldW1_abs_le (D : DataCtx Ω 𝒵 P) {s : ℕ → Finset ℕ} (F : FoldSpec D s 𝒯)
    {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (m : ℕ) (ω : Ω) : |a m * foldW1 D s F m ω| ≤
      |a m * foldNSq D s F.T F.gx D.M.mx m ω + a m * foldNSq D s F.T F.gy D.M.my m ω| := by
  dsimp only [foldW1, foldNSq]
  let dx i := D.M.mx (D.Z i ω) - F.gx m (F.T m ω) (D.Z i ω)
  let dy i := D.M.my (D.Z i ω) - F.gy m (F.T m ω) (D.Z i ω)
  have hsum : |∑ i ∈ s m, dx i * dy i| ≤ ∑ i ∈ s m, (dx i ^ 2 + dy i ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; nlinarith [sq_abs (dx i), sq_abs (dy i), sq_nonneg (|dx i| - |dy i|)])
  rw [abs_mul, abs_of_nonneg (ha m), abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity))
    (ha m)).trans_eq (by rw [Finset.sum_add_distrib]; ring)).trans (le_abs_self _)

private lemma bigOp_of_trunc {L S : ℕ → Ω → ℝ}
    (hrate : BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) * L m ω)) (hS : ∀ m ω, 0 ≤ S m ω)
    {Cfn : ℝ → ℝ → ℝ} (hCfn : ∀ ε K, 0 < ε → 0 < K → 0 < Cfn ε K)
    (hbd : ∀ ε K, 0 < ε → 0 < K → ∀ {m : ℕ}, 1 ≤ m →
      P.real {ω | Cfn ε K / (m : ℝ) ≤ S m ω} ≤ P.real {ω | K / Real.sqrt (m : ℝ) < L m ω} + ε / 2) :
    BigOp P (fun m ω ↦ (m : ℝ) * S m ω) := fun ε hε ↦ by
  obtain ⟨K, hK, hK_ev⟩ := hrate (ε / 2) (half_pos hε)
  refine ⟨Cfn ε K, hCfn ε K hε hK, hK_ev.mp ((eventually_ge_atTop (1 : ℕ)).mono fun m hm1 hm ↦ ?_)⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have h1 := (mr_mono (s := {ω | Cfn ε K < |(m : ℝ) * S m ω|}) (t := {ω | Cfn ε K / m ≤ S m ω})
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, abs_of_nonneg (mul_nonneg hm_pos.le (hS m ω))] at hω ⊢
      exact ((div_lt_iff₀ hm_pos).mpr (by linarith)).le).trans (hbd ε K hε hK hm1)
  linarith [h1, (mr_mono (set_sqrt_mul_lt_subset (Real.sqrt_pos.mpr hm_pos) _)).trans hm]

private noncomputable def taylorConst (M : GANMModel Ω 𝒵 P) : ℝ :=
  let σxy := M.ρ * M.σx * M.σy
  4 / (M.σx ^ 3 * M.σy) + 4 / (M.σx * M.σy ^ 3) + 4 * (|σxy| + 1) / (M.σx ^ 3 * M.σy ^ 3) +
    6 * (|σxy| + 1) / (M.σx ^ 5 * M.σy) + 6 * (|σxy| + 1) / (M.σx * M.σy ^ 5)

private def FoldNuisOk {D : DataCtx Ω 𝒵 P} {s : ℕ → Finset ℕ} (F : FoldSpec D s 𝒯)
    (pred : (ℕ → Ω → ℝ) → Prop) (α : ℕ → ℝ) (f : 𝒵 → ℝ) (g : ℕ → 𝒯 → 𝒵 → ℝ) : Prop :=
  pred (fun m ω ↦ (α m) ^ 2 * foldNSq D s F.T g f m ω) ∧
  pred (fun m ω ↦ (α m) ^ 2 * foldNCross D s F.T g f (errXFn D) m ω) ∧
  pred (fun m ω ↦ (α m) ^ 2 * foldNCross D s F.T g f (errYFn D) m ω)

private lemma fold_rate_core {D : DataCtx Ω 𝒵 P} {s : ℕ → Finset ℕ} (F : FoldSpec D s 𝒯)
    (pred : (ℕ → Ω → ℝ) → Prop) (R : RateApi P pred) (α : ℕ → ℝ)
    (hα : ∀ᶠ m in atTop, 1 ≤ α m) (h_to_op : ∀ {f}, pred (fun m ω ↦ α m * f m ω) → OpZero P f)
    (hor : pred (fun m ω ↦ α m * foldO0 D s (fun p ↦ errXFn D p ^ 2) (D.M.σx ^ 2) m ω) ∧
      pred (fun m ω ↦ α m * foldO0 D s (fun p ↦ errYFn D p ^ 2) (D.M.σy ^ 2) m ω) ∧ pred
      (fun m ω ↦ α m * foldO0 D s (fun p ↦ errXFn D p * errYFn D p) (D.M.ρ * D.M.σx * D.M.σy) m ω))
    (hx : FoldNuisOk F pred α D.M.mx F.gx) (hy : FoldNuisOk F pred α D.M.my F.gy) :
    pred (fun m ω ↦ (α m) ^ 2 / Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) *
      (rhoOn (s m) D.X D.Y D.Z (fun ω ↦ F.gx m (F.T m ω)) (fun ω ↦ F.gy m (F.T m ω)) ω - D.M.ρ) -
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ s m, efficientInfluenceFormula
        D.M.ρ D.M.σx D.M.σy D.M.mx D.M.my (D.X i ω) (D.Y i ω) (D.Z i ω))) := by
  let σxy := D.M.ρ * D.M.σx * D.M.σy
  let u₀ := foldO0 D s (fun p ↦ errXFn D p ^ 2) (D.M.σx ^ 2)
  let v₀ := foldO0 D s (fun p ↦ errYFn D p ^ 2) (D.M.σy ^ 2)
  let w₀ := foldO0 D s (fun p ↦ errXFn D p * errYFn D p) σxy
  let u₁ := foldNSq D s F.T F.gx D.M.mx; let v₁ := foldNSq D s F.T F.gy D.M.my
  let u₂ := foldNCross D s F.T F.gx D.M.mx (errXFn D); let w₁ := foldW1 D s F
  let v₂ := foldNCross D s F.T F.gy D.M.my (errYFn D)
  let w₂ := foldNCross D s F.T F.gx D.M.mx (errYFn D)
  let w₃ := foldNCross D s F.T F.gy D.M.my (errXFn D)
  let u m := sigmaSqOn (s m) D.X D.Z fun ω ↦ F.gx m (F.T m ω)
  let v m := sigmaSqOn (s m) D.Y D.Z fun ω ↦ F.gy m (F.T m ω)
  let w m := sigmaXYOn (s m) D.X D.Y D.Z (fun ω ↦ F.gx m (F.T m ω)) fun ω ↦ F.gy m (F.T m ω)
  have hu_eq m ω : u m ω - D.M.σx ^ 2 = u₀ m ω + u₁ m ω + 2 * u₂ m ω := by
    simpa only [u, u₀, u₁, u₂, foldO0, foldNSq, foldNCross, errXFn, F.hs_card m] using
      sigmaSqOn_sub_eq (s m) D.X D.Z D.M.mx (fun ω ↦ F.gx m (F.T m ω)) D.M.σx ω
  have hv_eq m ω : v m ω - D.M.σy ^ 2 = v₀ m ω + v₁ m ω + 2 * v₂ m ω := by
    simpa only [v, v₀, v₁, v₂, foldO0, foldNSq, foldNCross, errYFn, F.hs_card m] using
      sigmaSqOn_sub_eq (s m) D.Y D.Z D.M.my (fun ω ↦ F.gy m (F.T m ω)) D.M.σy ω
  have hw_eq m ω : w m ω - σxy = w₀ m ω + w₁ m ω + w₂ m ω + w₃ m ω := by
    simpa only [w, σxy, w₀, w₁, w₂, w₃, foldO0, foldW1, foldNCross, errXFn, errYFn, F.hs_card m]
      using sigmaXYOn_sub_eq (s m) D.X D.Y D.Z D.M.mx D.M.my (fun ω ↦ F.gx m (F.T m ω))
        (fun ω ↦ F.gy m (F.T m ω)) σxy ω
  have hw₁_sq := R.mono (Eventually.of_forall fun m ω ↦
    foldW1_abs_le D F (fun m ↦ sq_nonneg (α m)) m ω) (R.add hx.1 hy.1)
  have drop {f : ℕ → Ω → ℝ} (hf : pred (fun m ω ↦ (α m) ^ 2 * f m ω)) :
      pred (fun m ω ↦ α m * f m ω) := R.mono (hα.mono fun m hm ω ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg (α m))]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)) hf
  let eqA {f g : ℕ → Ω → ℝ} (h : ∀ m ω, f m ω = g m ω) :=
    R.mono (Eventually.of_forall fun m ω ↦ le_of_eq (congrArg abs (h m ω)))
  let linN m ω := (D.M.σx * D.M.σy)⁻¹ * (w₁ m ω + w₂ m ω + w₃ m ω) - σxy /
    (2 * D.M.σx ^ 3 * D.M.σy) * (u₁ m ω + 2 * u₂ m ω) -
    σxy / (2 * D.M.σx * D.M.σy ^ 3) * (v₁ m ω + 2 * v₂ m ω)
  let qRem m ω := (rhoOn (s m) D.X D.Y D.Z (fun ω ↦ F.gx m (F.T m ω))
    (fun ω ↦ F.gy m (F.T m ω)) ω - D.M.ρ) - ((D.M.σx * D.M.σy)⁻¹ * (w m ω - σxy) - σxy /
    (2 * D.M.σx ^ 3 * D.M.σy) * (u m ω - D.M.σx ^ 2) -
    σxy / (2 * D.M.σx * D.M.σy ^ 3) * (v m ω - D.M.σy ^ 2))
  have hlin := eqA (f := fun m ω ↦ (α m) ^ 2 * linN m ω) (fun _ _ ↦ by dsimp [linN]; ring)
    (R.sub (R.sub (R.const_mul (D.M.σx * D.M.σy)⁻¹ (R.add (R.add hw₁_sq hx.2.2) hy.2.1))
      (R.const_mul (σxy / (2 * D.M.σx ^ 3 * D.M.σy)) (R.add hx.1 (R.const_mul 2 hx.2.1))))
      (R.const_mul (σxy / (2 * D.M.σx * D.M.σy ^ 3)) (R.add hy.1 (R.const_mul 2 hy.2.2))))
  have hu_a := eqA (f := fun m ω ↦ α m * (u m ω - D.M.σx ^ 2)) (fun _ _ ↦ by rw [hu_eq]; ring)
    (R.add (R.add hor.1 (drop hx.1)) (R.const_mul 2 (drop hx.2.1)))
  have hv_a := eqA (f := fun m ω ↦ α m * (v m ω - D.M.σy ^ 2)) (fun _ _ ↦ by rw [hv_eq]; ring)
    (R.add (R.add hor.2.1 (drop hy.1)) (R.const_mul 2 (drop hy.2.2)))
  have hw_a := eqA (f := fun m ω ↦ α m * (w m ω - σxy)) (fun _ _ ↦ by rw [hw_eq]; ring)
    (R.add (R.add (R.add hor.2.2 (drop hw₁_sq)) (drop hx.2.2)) (drop hy.2.1))
  let G m ω := |u m ω - D.M.σx ^ 2| ≤ D.M.σx ^ 2 / 2 ∧
    |v m ω - D.M.σy ^ 2| ≤ D.M.σy ^ 2 / 2 ∧ |w m ω - σxy| ≤ 1
  have hbad := tendsto_mr_le_of_add3 (s := fun m ↦ {ω | ¬ G m ω})
    (h_to_op hu_a _ (div_pos (sq_pos_of_pos D.M.σx_pos) two_pos))
    (h_to_op hv_a _ (div_pos (sq_pos_of_pos D.M.σy_pos) two_pos))
    (h_to_op hw_a _ one_pos) fun m _ hω ↦ by
      simp only [Set.mem_ofPred_eq, mem_union, G, not_and_or, not_le] at hω ⊢
      rcases hω with h | h | h; exacts [Or.inl (Or.inl h.le), Or.inl (Or.inr h.le), Or.inr h.le]
  have hquad := R.good (G := G) (f := fun m ω ↦ (α m) ^ 2 * qRem m ω) (Eventually.of_forall
    fun m ω ⟨hu, hv, hw⟩ ↦ by
      have htb := taylor_quad_bound (σxy := σxy) D.M.σx_pos D.M.σy_pos hu hv hw
      rw [show σxy / (D.M.σx * D.M.σy) = D.M.ρ from by
        dsimp [σxy]; field_simp [D.M.σx_ne_zero, D.M.σy_ne_zero]] at htb
      rw [abs_mul, abs_of_nonneg (sq_nonneg (α m))]
      exact (mul_le_mul_of_nonneg_left htb (sq_nonneg _)).trans
        ((eq_of_sub_eq_zero (by dsimp [taylorConst]; ring)).trans_le (le_abs_self _)))
    hbad (R.const_mul (taylorConst D.M) (R.add (R.add (R.sq hu_a) (R.sq hv_a)) (R.sq hw_a)))
  refine R.mono ((eventually_ge_atTop (1 : ℕ)).mono fun m hm ω ↦ le_of_eq (congrArg abs ?_))
    (R.add hlin hquad)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp only [qRem, linN]; rw [hu_eq, hv_eq, hw_eq]
  simp only [efficientInfluenceFormula_eq, ← linear_part_eq_efficientInfluence D.M.σx_ne_zero
    D.M.σy_ne_zero D.M.ρ, Finset.sum_sub_distrib, Finset.sum_const, F.hs_card m, nsmul_eq_mul,
    ← Finset.mul_sum]; dsimp only [u₀, v₀, w₀, foldO0, errXFn, errYFn, σxy]
  field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']; rw [Real.sq_sqrt hm_pos.le]; ring

private lemma fold_oracle_bigOp (D : DataCtx Ω 𝒵 P) {s : ℕ → Finset ℕ}
    (hs_card : ∀ m, (s m).card = m) :
    BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) * foldO0 D s (fun p ↦ errXFn D p ^ 2) (D.M.σx ^ 2) m ω) ∧
    BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) * foldO0 D s (fun p ↦ errYFn D p ^ 2) (D.M.σy ^ 2) m ω) ∧
    BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) *
      foldO0 D s (fun p ↦ errXFn D p * errYFn D p) (D.M.ρ * D.M.σx * D.M.σy) m ω) :=
  have om i := oracle_moments_of_identDistrib D.M (D.hX i) (D.hY i) (D.hZ i) (D.hid i)
  ⟨cheb_sqrt_bigOp (fun _ _ hij ↦ d_hiid_comp D ((errXFn_meas D).pow_const 2) hij)
    (fun i ↦ (om i).2.2.1.1) (fun i ↦ (om i).1.2.2) (fun i ↦ (om i).2.2.1.2) hs_card,
   cheb_sqrt_bigOp (fun _ _ hij ↦ d_hiid_comp D ((errYFn_meas D).pow_const 2) hij)
    (fun i ↦ (om i).2.2.2.1.1) (fun i ↦ (om i).2.1.2.2) (fun i ↦ (om i).2.2.2.1.2) hs_card,
   cheb_sqrt_bigOp (fun _ _ hij ↦ d_hiid_comp D ((errXFn_meas D).mul (errYFn_meas D)) hij)
    (fun i ↦ (om i).2.2.2.2.1) (fun i ↦ (om i).2.2.2.2.2.1) (fun i ↦ (om i).2.2.2.2.2.2) hs_card⟩

private lemma fold_nuis_op {D : DataCtx Ω 𝒵 P} {s : ℕ → Finset ℕ} (F : FoldSpec D s 𝒯)
    {f : 𝒵 → ℝ} (hf : Measurable f) {g : ℕ → 𝒯 → 𝒵 → ℝ}
    (hg : ∀ m, Measurable (Function.uncurry (g m)))
    (hgi : ∀ m t, Integrable (fun z ↦ (g m t z - f z) ^ 2) (P.map D.M.Z))
    (hr : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (g m (F.T m ω) z - f z) ^ 2 ∂(P.map D.M.Z))}) atTop (𝓝 0)) :
    FoldNuisOk F (OpZero P) (fun m ↦ (m : ℝ) ^ ((1 : ℝ) / 4)) f g :=
  let cr {ψ : ℝ × ℝ × 𝒵 → ℝ} {σ2 : ℝ} (E : ErrProps D ψ σ2) :
      OpZero P (fun m ω ↦ ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * foldNCross D s F.T g f ψ m ω) :=
    let h34 : OpZero P (fun m ω ↦ (m : ℝ) ^ ((3 : ℝ) / 4) * foldNCross D s F.T g f ψ m ω) :=
      fun δ hδ ↦ (nuisance_cross_rate_op D.M D.hZ (d_hZ_law D)
        (ε_err := fun i ω ↦ ψ (D.X i ω, D.Y i ω, D.Z i ω))
        (fun i ↦ E.hψ.comp ((D.hX i).prodMk ((D.hY i).prodMk (D.hZ i)))) E.hσ2 E.hLp E.hmean
        E.hsq hf F.hT hg hgi F.hs_card (fun _ i _ ↦ E.hind_Zε i) (fold_hind_T_pair D F.hind E.hψ)
        (fun m i hi j hj hij ↦ fold_hind_eps_j D F.hT F.hind E.hψ E.hind_Zε m hi hj hij)
        hr δ hδ).congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ by
          simp only [Set.mem_ofPred_eq, foldNCross, abs_mul]
          rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
    fun ε hε ↦ (opZero_rpow_le (a := (1 : ℝ) / 2) (b := (3 : ℝ) / 4) (by norm_num) h34 ε hε).congr
      fun m ↦ congrArg P.real (Set.ext fun ω ↦ by
        simp only [Set.mem_ofPred_eq, rpow_quarter_sq, Real.sqrt_eq_rpow])
  ⟨fun ε hε ↦ (nuisance_sq_rate_op D.M D.hZ (d_hZ_law D) hf F.hT hg hgi F.hs_card
    (fold_hind_T_Z D F.hind) hr ε hε).congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq, foldNSq, rpow_quarter_sq]; rw [abs_of_nonneg (by positivity)]),
    cr (errXProps D), cr (errYProps D)⟩

private lemma fold_nuis_bigOp {D : DataCtx Ω 𝒵 P} {s : ℕ → Finset ℕ} (F : FoldSpec D s 𝒯)
    {f : 𝒵 → ℝ} (hf : Measurable f) {g : ℕ → 𝒯 → 𝒵 → ℝ}
    (hg : ∀ m, Measurable (Function.uncurry (g m)))
    (hgi : ∀ m t, Integrable (fun z ↦ (g m t z - f z) ^ 2) (P.map D.M.Z))
    (hr : BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (g m (F.T m ω) z - f z) ^ 2 ∂(P.map D.M.Z)))) :
    FoldNuisOk F (BigOp P) (fun m ↦ Real.sqrt (m : ℝ)) f g :=
  have := isProbMap P D.M.measurable_Z
  let sq_b : BigOp P (fun m ω ↦ (m : ℝ) * foldNSq D s F.T g f m ω) := bigOp_of_trunc hr
    (fun _ _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Cfn := fun ε K ↦ 2 * K ^ 2 / ε + 1) (fun _ _ _ _ ↦ by positivity) fun ε K hε _ {m} hm1 ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hbd := nuisance_sq_avg_prob_le (F.hT m) hf (hg m) (hgi m) D.hZ (d_hZ_law D)
        (Finset.card_pos.mp (by rw [F.hs_card m]; exact hm1)) (fold_hind_T_Z D F.hind m)
        (η := K / Real.sqrt (m : ℝ)) (c := (2 * K ^ 2 / ε + 1) / m) (div_pos (by positivity) hm_pos)
      rw [F.hs_card m, div_pow, Real.sq_sqrt hm_pos.le] at hbd
      refine hbd.trans (add_le_add le_rfl ?_); rw [show K ^ 2 / m / ((2 * K ^ 2 / ε + 1) / m) =
        K ^ 2 / (2 * K ^ 2 / ε + 1) by field_simp [hm_pos.ne'], div_le_iff₀ (by positivity)]
      field_simp [hε.ne']; linarith
  let cr_b {ψ : ℝ × ℝ × 𝒵 → ℝ} {σ2 : ℝ} (E : ErrProps D ψ σ2) :
      BigOp P (fun m ω ↦ (m : ℝ) * foldNCross D s F.T g f ψ m ω) :=
    have hσ2 := E.hσ2
    bigOpApi.mono (Eventually.of_forall fun _ _ ↦ le_of_eq (by simp only [abs_mul, abs_abs])) <|
      bigOp_of_trunc (S := fun m ω ↦ |foldNCross D s F.T g f ψ m ω|) hr (fun _ _ ↦ abs_nonneg _)
        (Cfn := fun ε K ↦ Real.sqrt (2 * K ^ 2 * σ2 / ε) + 1) (fun _ _ _ _ ↦ by positivity)
        fun ε K hε _ {m} hm1 ↦ by
          let C₀ := Real.sqrt (2 * K ^ 2 * σ2 / ε) + 1
          have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
          have hbd := nuisance_cross_avg_prob_le (ε := fun i ω ↦ ψ (D.X i ω, D.Y i ω, D.Z i ω))
            (F.hT m) hf (hg m) (hgi m) D.hZ (d_hZ_law D) (fun i ↦ E.hψ.comp ((D.hX i).prodMk
            ((D.hY i).prodMk (D.hZ i)))) hσ2.le E.hLp E.hmean E.hsq (Finset.card_pos.mp (by
            rw [F.hs_card m]; exact hm1)) (fun i _ ↦ E.hind_Zε i) (fold_hind_T_pair D F.hind E.hψ m)
            (fun i hi j hj hij ↦ fold_hind_eps_j D F.hT F.hind E.hψ E.hind_Zε m hi hj hij)
            (η := K / Real.sqrt (m : ℝ)) (div_pos hC₀ hm_pos)
          rw [F.hs_card m, div_pow, div_pow, Real.sq_sqrt hm_pos.le, show K ^ 2 / m * σ2 /
            (m * (C₀ ^ 2 / m ^ 2)) = K ^ 2 * σ2 / C₀ ^ 2 by field_simp [hm_pos.ne']] at hbd
          refine hbd.trans (add_le_add le_rfl ?_); rw [show K ^ 2 * σ2 / C₀ ^ 2 = (K ^ 2 * σ2) /
            (Real.sqrt ((K ^ 2 * σ2) / (ε / 2)) + 1) ^ 2 by dsimp [C₀]; ring_nf]
          exact div_sqrt_add_one_sq_le (by positivity) (half_pos hε)
  ⟨bigOp_sq_sqrt sq_b, bigOp_sq_sqrt (cr_b (errXProps D)), bigOp_sq_sqrt (cr_b (errYProps D))⟩

private lemma fold_op_expansion (D : DataCtx Ω 𝒵 P) {s : ℕ → Finset ℕ} (F : FoldSpec D s 𝒯)
    (hrx : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (F.gx m (F.T m ω) z - D.M.mx z) ^ 2 ∂(P.map D.M.Z))}) atTop (𝓝 0))
    (hry : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (F.gy m (F.T m ω) z - D.M.my z) ^ 2 ∂(P.map D.M.Z))}) atTop (𝓝 0)) :
    OpZero P (fun m ω ↦ Real.sqrt (m : ℝ) * (rhoOn (s m) D.X D.Y D.Z
        (fun ω ↦ F.gx m (F.T m ω)) (fun ω ↦ F.gy m (F.T m ω)) ω - D.M.ρ) -
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ s m, efficientInfluenceFormula
        D.M.ρ D.M.σx D.M.σy D.M.mx D.M.my (D.X i ω) (D.Y i ω) (D.Z i ω)) :=
  have hor := fold_oracle_bigOp D F.hs_card
  opZeroApi.mono ((eventually_ge_atTop (1 : ℕ)).mono fun m hm ω ↦ by
    rw [rpow_quarter_sq, div_self (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne', one_mul])
    (fold_rate_core F (OpZero P) opZeroApi (fun m ↦ (m : ℝ) ^ ((1 : ℝ) / 4))
      ((eventually_ge_atTop (1 : ℕ)).mono fun _ hm ↦ Real.one_le_rpow
        (Nat.one_le_cast.mpr hm) (by norm_num)) (fun {f} hf ↦ by
          simpa using opZero_rpow_le (a := 0) (b := (1 : ℝ) / 4) (by norm_num) hf)
      ⟨opZero_quarter_of_bigOp_sqrt hor.1, opZero_quarter_of_bigOp_sqrt hor.2.1,
        opZero_quarter_of_bigOp_sqrt hor.2.2⟩
      (fold_nuis_op F D.M.measurable_mx F.hgx F.hgx_int hrx)
      (fold_nuis_op F D.M.measurable_my F.hgy F.hgy_int hry))

private lemma fold_O_expansion (D : DataCtx Ω 𝒵 P) {s : ℕ → Finset ℕ} (F : FoldSpec D s 𝒯)
    (hrx : BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (F.gx m (F.T m ω) z - D.M.mx z) ^ 2 ∂(P.map D.M.Z))))
    (hry : BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (F.gy m (F.T m ω) z - D.M.my z) ^ 2 ∂(P.map D.M.Z)))) :
    BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * (rhoOn (s m) D.X D.Y D.Z
        (fun ω ↦ F.gx m (F.T m ω)) (fun ω ↦ F.gy m (F.T m ω)) ω - D.M.ρ) -
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ s m, efficientInfluenceFormula
        D.M.ρ D.M.σx D.M.σy D.M.mx D.M.my (D.X i ω) (D.Y i ω) (D.Z i ω))) :=
  bigOpApi.mono ((eventually_ge_atTop (1 : ℕ)).mono fun m hm ω ↦ by
    rw [sq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'])
    (fold_rate_core F (BigOp P) bigOpApi (fun m ↦ Real.sqrt (m : ℝ))
      ((eventually_ge_atTop (1 : ℕ)).mono fun _ hm ↦ by
        simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hm))
      (fun {f} hf ↦ opZero_of_bigOp_mul (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hf)
      (fold_oracle_bigOp D F.hs_card) (fold_nuis_bigOp F D.M.measurable_mx F.hgx F.hgx_int hrx)
      (fold_nuis_bigOp F D.M.measurable_my F.hgy F.hgy_int hry))

end ContextProofs

end AsymptoticInfluenceExpansion

section Theorem1AndRemark1

variable {Ω 𝒵 : Type*}

/-- Second-fold asymptotic linear expansion \eqref{eq:rho2-if}: under i.i.d. GANM observations and
$o_p(m^{-1/4})$ $L^2(P_{\mathbf{Z}})$ convergence of the first-fold nuisance estimators
$\hat m_{x1}, \hat m_{y1}$, the remainder of $m^{1/2}(\hat\rho_2 - \rho)$ around the average
efficient influence function converges to zero in probability. -/
theorem thm_rho2_if_fold {𝒯₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |Real.sqrt (m : ℝ) *
      (rhoHat2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω - M.ρ) -
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m (m + m),
        efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)|})
      atTop (𝓝 0) := by
  let D : DataCtx Ω 𝒵 P := ⟨M, X, Y, Z, hX, hY, hZ, hid, hiid⟩
  have h := fold_op_expansion D (⟨fun m ↦ by rw [Nat.card_Ico, Nat.add_sub_cancel_left],
    T1, hT1, gx1, gy1, hgx1, hgy1, hgx1_int, hgy1_int, hind1⟩ : FoldSpec D _ 𝒯₁) hrate_x1 hrate_y1
  intro ε hε; simpa only [← rhoHat2_eq_rhoOn] using h ε hε

/-- First-fold asymptotic linear expansion \eqref{eq:rho1-if}: symmetric counterpart of
`thm_rho2_if_fold` for $\hat\rho_1$ evaluated on `Finset.range m` using the second-fold nuisance
estimators $\hat m_{x2}, \hat m_{y2}$. -/
theorem thm_rho1_if_fold {𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₂] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |Real.sqrt (m : ℝ) *
      (rhoHat1 m m X Y Z (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ) -
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m,
        efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)|})
      atTop (𝓝 0) := by
  let D : DataCtx Ω 𝒵 P := ⟨M, X, Y, Z, hX, hY, hZ, hid, hiid⟩
  have h := fold_op_expansion D (⟨Finset.card_range, T2, hT2, gx2, gy2, hgx2, hgy2,
    hgx2_int, hgy2_int, hind2⟩ : FoldSpec D Finset.range 𝒯₂) hrate_x2 hrate_y2
  intro ε hε; exact (h ε hε).congr fun m ↦ congrArg P.real (Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq, D, ← rhoHat1_eq_rhoOn (n2 := m)])

private lemma crossFit_rem_eq [MeasurableSpace Ω] [MeasurableSpace 𝒵] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mxHat1 myHat1 mxHat2 myHat2 : Ω → 𝒵 → ℝ) (m : ℕ) (ω : Ω) :
    Real.sqrt ((2 * m : ℕ) : ℝ) *
        (rhoHatCrossFit m m X Y Z mxHat1 myHat1 mxHat2 myHat2 ω - M.ρ) -
      (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m),
        efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω) =
    (Real.sqrt 2)⁻¹ *
      ((Real.sqrt (m : ℝ) * (rhoHat1 m m X Y Z mxHat2 myHat2 ω - M.ρ) -
        (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m,
          efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)) +
       (Real.sqrt (m : ℝ) * (rhoHat2 m m X Y Z mxHat1 myHat1 ω - M.ρ) -
        (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.Ico m (m + m),
          efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω))) := by
  rcases eq_or_ne m 0 with rfl | _; · simp
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), mul_inv, rhoHatCrossFit_apply,
    show Finset.range (2 * m) = Finset.range (m + m) from by rw [two_mul],
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m m)]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- Theorem 1 (`thm:rho2-if`, \eqref{eq:rho-if}): under i.i.d. GANM observations and
$o_p(m^{-1/4})$ $L^2(P_{\mathbf{Z}})$ convergence of both cross-fitted nuisance estimators, the
asymptotic linear remainder of $(2m)^{1/2}(\hat\rho - \rho)$ around $(2m)^{-1/2} \sum_{i=0}^{2m-1}
\phi_{\mathrm{eff}}(X_i, Y_i, \mathbf{Z}_i)$ converges to zero in probability. -/
theorem thm_rho2_if {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y1 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y2 : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |Real.sqrt ((2 * m : ℕ) : ℝ) *
      (rhoHatCrossFit m m X Y Z (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
        (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ) -
      (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m),
        efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)|})
      atTop (𝓝 0) := by
  have h := opZeroApi.const_mul (Real.sqrt 2)⁻¹ (opZeroApi.add
    (thm_rho1_if_fold M hX hY hZ hid hiid hT2 hgx2 hgy2 hgx2_int hgy2_int hind2 hrate_x2 hrate_y2)
    (thm_rho2_if_fold M hX hY hZ hid hiid hT1 hgx1 hgy1 hgx1_int hgy1_int hind1 hrate_x1 hrate_y1))
  intro ε hε; simpa only [← crossFit_rem_eq] using h ε hε

/-- Parametric-rate remainder corollary of Theorem 1: when all four nuisance estimators attain
the parametric $O_p(m^{-1/2})$ convergence rate in $L^2(P_{\mathbf{Z}})$, the asymptotic linear
expansion remainder in \eqref{eq:rho-if} is $O_p((2m)^{-1/2})$. -/
theorem thm_rho2_if_parametric_rate {𝒯₁ 𝒯₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] [MeasurableSpace 𝒯₂] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : GANMModel Ω 𝒵 P) {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x1 : ∀ ε > 0, ∃ K > 0, ∀ᶠ (m : ℕ) in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gx1 m (T1 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))} ≤ ε)
    (hrate_y1 : ∀ ε > 0, ∃ K > 0, ∀ᶠ (m : ℕ) in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gy1 m (T1 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))} ≤ ε)
    {T2 : ℕ → Ω → 𝒯₂} (hT2 : ∀ m, Measurable (T2 m))
    {gx2 gy2 : ℕ → 𝒯₂ → 𝒵 → ℝ}
    (hgx2 : ∀ m, Measurable (Function.uncurry (gx2 m)))
    (hgy2 : ∀ m, Measurable (Function.uncurry (gy2 m)))
    (hgx2_int : ∀ m t, Integrable (fun z ↦ (gx2 m t z - M.mx z) ^ 2) (P.map M.Z))
    (hgy2_int : ∀ m t, Integrable (fun z ↦ (gy2 m t z - M.my z) ^ 2) (P.map M.Z))
    (hind2 : ∀ m, IndepFun (T2 m)
      (fun ω (k : Finset.range m) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hrate_x2 : ∀ ε > 0, ∃ K > 0, ∀ᶠ (m : ℕ) in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gx2 m (T2 m ω) z - M.mx z) ^ 2 ∂(P.map M.Z))} ≤ ε)
    (hrate_y2 : ∀ ε > 0, ∃ K > 0, ∀ᶠ (m : ℕ) in atTop, P.real {ω | K < Real.sqrt (m : ℝ) *
      Real.sqrt (∫ z, (gy2 m (T2 m ω) z - M.my z) ^ 2 ∂(P.map M.Z))} ≤ ε) :
    ∀ ε > 0, ∃ C > 0, ∀ᶠ (m : ℕ) in atTop, P.real {ω | C < Real.sqrt ((2 * m : ℕ) : ℝ) *
      |Real.sqrt ((2 * m : ℕ) : ℝ) * (rhoHatCrossFit m m X Y Z
          (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω))
          (fun ω ↦ gx2 m (T2 m ω)) (fun ω ↦ gy2 m (T2 m ω)) ω - M.ρ) -
        (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m),
          efficientInfluenceFormula M.ρ M.σx M.σy M.mx M.my (X i ω) (Y i ω) (Z i ω)|} ≤ ε := by
  let D : DataCtx Ω 𝒵 P := ⟨M, X, Y, Z, hX, hY, hZ, hid, hiid⟩
  let toBig {g : ℕ → Ω → ℝ} (hg : ∀ m ω, 0 ≤ g m ω) (h : ∀ ε > 0, ∃ K > 0, ∀ᶠ (m : ℕ) in
      atTop, P.real {ω | K < Real.sqrt (m : ℝ) * g m ω} ≤ ε) :
      BigOp P (fun m ω ↦ Real.sqrt (m : ℝ) * g m ω) := fun ε hε ↦ let ⟨K, hK, hk⟩ := h ε hε
    ⟨K, hK, hk.mono fun _ hm ↦ by simpa only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (hg _ _))] using hm⟩
  have hB := bigOpApi.add (fold_O_expansion D (⟨Finset.card_range, T2, hT2, gx2, gy2, hgx2, hgy2,
      hgx2_int, hgy2_int, hind2⟩ : FoldSpec D Finset.range 𝒯₂) (toBig (fun _ _ ↦
      Real.sqrt_nonneg _) hrate_x2) (toBig (fun _ _ ↦ Real.sqrt_nonneg _) hrate_y2))
    (fold_O_expansion D (⟨fun m ↦ by rw [Nat.card_Ico, Nat.add_sub_cancel_left], T1, hT1, gx1,
      gy1, hgx1, hgy1, hgx1_int, hgy1_int, hind1⟩ : FoldSpec D _ 𝒯₁) (toBig (fun _ _ ↦
      Real.sqrt_nonneg _) hrate_x1) (toBig (fun _ _ ↦ Real.sqrt_nonneg _) hrate_y1))
  intro ε hε; obtain ⟨C, hC, hC_ev⟩ := hB ε hε
  refine ⟨C, hC, hC_ev.mono fun m hm ↦ (le_of_eq (congrArg P.real (Set.ext fun ω ↦ ?_))).trans hm⟩
  simp only [Set.mem_ofPred_eq]; rw [crossFit_rem_eq, ← rhoHat1_eq_rhoOn (n2 := m),
    ← rhoHat2_eq_rhoOn, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc, mul_left_comm
    (Real.sqrt (m : ℝ)) (Real.sqrt 2)⁻¹, ← mul_assoc (Real.sqrt 2), mul_inv_cancel₀
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', one_mul, ← mul_add, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma slln_ico_tendsto_prob [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ} (hW_m : ∀ i, Measurable (W i)) (hint : Integrable (W 0) P)
    (hindep : Pairwise (Function.onFun (fun x1 x2 ↦ x1 ⟂ᵢ[P] x2) W))
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P) :
    OpZero P (fun m ω ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), W i ω - ∫ x, W 0 x ∂P) := by
  let μ₀ := ∫ x, W 0 x ∂P
  have hae : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), W i ω - μ₀)
      atTop (𝓝 0) := (ProbabilityTheory.strong_law_ae_real W hint hindep hident).mono fun ω hω ↦
    ((show 2 * μ₀ - μ₀ - μ₀ = 0 by ring) ▸ (((hω.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b,
      fun _ hm ↦ by omega⟩ : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)).const_mul 2).sub hω).sub
      (tendsto_const_nhds (x := μ₀))).congr' ((eventually_ge_atTop 1).mono fun m hm ↦ by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; dsimp only [Function.comp_def]
        rw [show Finset.range (2 * m) = Finset.range (m + m) from two_mul m ▸ rfl,
          ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m m)]
        push_cast; field_simp [hm_pos.ne']; ring)
  simpa only [OpZero, μ₀, sub_zero, Real.norm_eq_abs] using tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_of_tendsto_ae (fun m ↦ (((Finset.measurable_sum (Finset.Ico m (m + m))
      fun i _ ↦ hW_m i).const_mul _).sub_const _).aestronglyMeasurable) hae)

private lemma cs_opZero_of_sq_opZero_slln [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u v : ℕ → ℕ → Ω → ℝ} {s : ℕ → Finset ℕ}
    (hs_card : ∀ m, (s m).card = m)
    (hu : OpZero P (fun m ω ↦ (m : ℝ)⁻¹ * ∑ i ∈ s m, u m i ω ^ 2)) {L : ℝ} (hL : 0 ≤ L)
    (hv : OpZero P (fun m ω ↦ (m : ℝ)⁻¹ * ∑ i ∈ s m, v m i ω ^ 2 - L)) :
    OpZero P (fun m ω ↦ (m : ℝ)⁻¹ * ∑ i ∈ s m, u m i ω * v m i ω) := fun ε hε ↦ by
  let c₂ := Real.sqrt (L + 1); have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  let c₁ := ε / c₂; have hc₁ : 0 < c₁ := div_pos hε hc₂
  have hu' : Tendsto (fun m : ℕ ↦ P.real {ω | c₁ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i ∈ s m, u m i ω ^ 2})
      atTop (𝓝 0) := (hu (c₁ ^ 2) (sq_pos_of_pos hc₁)).congr fun m ↦ congrArg P.real
    (Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq]; rw [abs_of_nonneg (by positivity)])
  have hv' : Tendsto (fun m : ℕ ↦ P.real {ω | c₂ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i ∈ s m, v m i ω ^ 2})
      atTop (𝓝 0) := squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ mr_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [Real.sq_sqrt (by linarith)] at hω
    exact (le_abs_self _).trans' (by linarith)) (hv 1 one_pos)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ by
    simpa only [hs_card m, c₁, div_mul_cancel₀ ε hc₂.ne'] using
      cauchySchwarz_avg_prob_le P (u m) (v m) (s m) hc₁ hc₂) (by simpa using hu'.add hv')

private lemma biased_err_moments [MeasurableSpace Ω] [MeasurableSpace 𝒵] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DataCtx Ω 𝒵 P) {mxStar myStar : 𝒵 → ℝ}
    (hmxStar : Measurable mxStar) (hmyStar : Measurable myStar)
    (hδx_Lp : MemLp (fun ω ↦ mxStar (D.M.Z ω) - D.M.mx (D.M.Z ω)) 2 P)
    (hδy_Lp : MemLp (fun ω ↦ myStar (D.M.Z ω) - D.M.my (D.M.Z ω)) 2 P) :
    (Integrable (fun ω ↦ (D.X 0 ω - mxStar (D.Z 0 ω)) ^ 2) P ∧
      ∫ ω, (D.X 0 ω - mxStar (D.Z 0 ω)) ^ 2 ∂P =
        D.M.σx ^ 2 + ∫ ω, (mxStar (D.M.Z ω) - D.M.mx (D.M.Z ω)) ^ 2 ∂P) ∧
    (Integrable (fun ω ↦ (D.Y 0 ω - myStar (D.Z 0 ω)) ^ 2) P ∧
      ∫ ω, (D.Y 0 ω - myStar (D.Z 0 ω)) ^ 2 ∂P =
        D.M.σy ^ 2 + ∫ ω, (myStar (D.M.Z ω) - D.M.my (D.M.Z ω)) ^ 2 ∂P) ∧
    (Integrable (fun ω ↦ (D.X 0 ω - mxStar (D.Z 0 ω)) * (D.Y 0 ω - myStar (D.Z 0 ω))) P ∧
      ∫ ω, (D.X 0 ω - mxStar (D.Z 0 ω)) * (D.Y 0 ω - myStar (D.Z 0 ω)) ∂P =
        D.M.ρ * D.M.σx * D.M.σy + ∫ ω, (mxStar (D.M.Z ω) - D.M.mx (D.M.Z ω)) *
          (myStar (D.M.Z ω) - D.M.my (D.M.Z ω)) ∂P) := by
  let δx z := mxStar z - D.M.mx z; let δy z := myStar z - D.M.my z
  have hδx_m : Measurable δx := hmxStar.sub D.M.measurable_mx
  have hδy_m : Measurable δy := hmyStar.sub D.M.measurable_my
  have hid_Z : IdentDistrib D.M.Z (D.Z 0) P P :=
    (D.hid 0).symm.comp (measurable_snd.comp measurable_snd)
  have hδxZ : MemLp (fun ω ↦ δx (D.Z 0 ω)) 2 P := (hid_Z.comp hδx_m).memLp_snd hδx_Lp
  have hδyZ : MemLp (fun ω ↦ δy (D.Z 0 ω)) 2 P := (hid_Z.comp hδy_m).memLp_snd hδy_Lp
  have om := oracle_moments_of_identDistrib D.M (D.hX 0) (D.hY 0) (D.hZ 0) (D.hid 0)
  have hpair {e₁ e₂ : Ω → ℝ} {δ₁ δ₂ : 𝒵 → ℝ} (hδ₁m : Measurable δ₁) (hδ₂m : Measurable δ₂)
      (he₁ : MemLp e₁ 2 P) (he₂ : MemLp e₂ 2 P) (hδ₁Z : MemLp (fun ω ↦ δ₁ (D.Z 0 ω)) 2 P)
      (hδ₂Z : MemLp (fun ω ↦ δ₂ (D.Z 0 ω)) 2 P) (hi₁ : IndepFun (D.Z 0) e₁ P)
      (hi₂ : IndepFun (D.Z 0) e₂ P) (hm₁ : ∫ ω, e₁ ω ∂P = 0) (hm₂ : ∫ ω, e₂ ω ∂P = 0) :
      Integrable (fun ω ↦ (e₁ ω - δ₁ (D.Z 0 ω)) * (e₂ ω - δ₂ (D.Z 0 ω))) P ∧
      ∫ ω, (e₁ ω - δ₁ (D.Z 0 ω)) * (e₂ ω - δ₂ (D.Z 0 ω)) ∂P =
        (∫ ω, e₁ ω * e₂ ω ∂P) + ∫ ω, δ₁ (D.M.Z ω) * δ₂ (D.M.Z ω) ∂P := by
    refine ⟨(he₁.sub hδ₁Z).integrable_mul (he₂.sub hδ₂Z), ?_⟩
    have hc0 {δ : 𝒵 → ℝ} {e : Ω → ℝ} (hδm : Measurable δ) (he : MemLp e 2 P)
        (hi : IndepFun (D.Z 0) e P) (hm : ∫ ω, e ω ∂P = 0) : ∫ ω, δ (D.Z 0 ω) * e ω ∂P = 0 := by
      change ∫ ω, (δ ∘ D.Z 0) ω * (id ∘ e) ω ∂P = 0
      rw [IndepFun.integral_fun_mul_eq_mul_integral (hi.comp hδm measurable_id)
        (hδm.comp (D.hZ 0)).aestronglyMeasurable he.aestronglyMeasurable,
        show ∫ ω, (id ∘ e) ω ∂P = 0 from hm, mul_zero]
    have h1 : Integrable (fun ω ↦ e₁ ω * e₂ ω) P := he₁.integrable_mul he₂
    have h2 : Integrable (fun ω ↦ δ₁ (D.Z 0 ω) * e₂ ω) P := hδ₁Z.integrable_mul he₂
    have h3 : Integrable (fun ω ↦ δ₂ (D.Z 0 ω) * e₁ ω) P := hδ₂Z.integrable_mul he₁
    have h4 : Integrable (fun ω ↦ δ₁ (D.Z 0 ω) * δ₂ (D.Z 0 ω)) P := hδ₁Z.integrable_mul hδ₂Z
    have h12 : Integrable (fun ω ↦ e₁ ω * e₂ ω - δ₁ (D.Z 0 ω) * e₂ ω) P := h1.sub h2
    have h123 : Integrable (fun ω ↦ e₁ ω * e₂ ω - δ₁ (D.Z 0 ω) * e₂ ω - δ₂ (D.Z 0 ω) * e₁ ω) P :=
      h12.sub h3
    rw [show (fun ω ↦ (e₁ ω - δ₁ (D.Z 0 ω)) * (e₂ ω - δ₂ (D.Z 0 ω))) = fun ω ↦ (e₁ ω * e₂ ω -
        δ₁ (D.Z 0 ω) * e₂ ω - δ₂ (D.Z 0 ω) * e₁ ω) + δ₁ (D.Z 0 ω) * δ₂ (D.Z 0 ω) from
        funext fun _ ↦ by ring, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      hc0 hδ₁m he₂ hi₂ hm₂, hc0 hδ₂m he₁ hi₁ hm₁, sub_zero, sub_zero]
    congr 1; exact (hid_Z.symm.comp (hδ₁m.mul hδ₂m)).integral_eq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [δx, sub_sub_sub_cancel_right, ← sq, om.1.2.2] using hpair hδx_m hδx_m
      om.1.1 om.1.1 hδxZ hδxZ (d_hind_Z_ex D 0) (d_hind_Z_ex D 0) om.1.2.1 om.1.2.1
  · simpa only [δy, sub_sub_sub_cancel_right, ← sq, om.2.1.2.2] using hpair hδy_m hδy_m
      om.2.1.1 om.2.1.1 hδyZ hδyZ (d_hind_Z_ey D 0) (d_hind_Z_ey D 0) om.2.1.2.1 om.2.1.2.1
  · simpa only [δx, δy, sub_sub_sub_cancel_right, om.2.2.2.2.2.1] using hpair hδx_m hδy_m
      om.1.1 om.2.1.1 hδxZ hδyZ (d_hind_Z_ex D 0) (d_hind_Z_ey D 0) om.1.2.1 om.2.1.2.1

private lemma slutsky_corr_ratio [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u v w : ℕ → Ω → ℝ} {Lx Ly Lxy : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hu : OpZero P (fun m ω ↦ u m ω - Lx)) (hv : OpZero P (fun m ω ↦ v m ω - Ly))
    (hw : OpZero P (fun m ω ↦ w m ω - Lxy)) : OpZero P (fun m ω ↦
      w m ω / (Real.sqrt (u m ω) * Real.sqrt (v m ω)) - Lxy / (Real.sqrt Lx * Real.sqrt Ly)) :=
  let Φ : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2 / (Real.sqrt q.1 * Real.sqrt q.2.1)
  fun ε hε ↦ by
    obtain ⟨δ, hδ, hΦ⟩ := Metric.continuousAt_iff.mp ((continuousAt_snd.comp continuousAt_snd).div
      (continuousAt_fst.sqrt.mul (continuousAt_fst.comp continuousAt_snd).sqrt) (mul_ne_zero
        (Real.sqrt_pos.mpr hLx).ne' (Real.sqrt_pos.mpr hLy).ne') : ContinuousAt Φ (Lx, Ly, Lxy))
      ε hε
    exact tendsto_mr_le_of_add3 (hu δ hδ) (hv δ hδ) (hw δ hδ) fun m ω hω ↦ by
      simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢; by_contra hn; push Not at hn
      exact absurd (hΦ (x := (u m ω, v m ω, w m ω)) (by
        simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]; exact ⟨hn.1.1, hn.1.2, hn.2⟩))
        (by simpa [Φ, Real.dist_eq] using hω)

/-- Remark 1 (`rem:reg-bias`): when the first-fold nonparametric regression estimators
$\hat m_{x1}, \hat m_{y1}$ converge in $L^2(P_{\mathbf{Z}})$ probability to possibly misspecified
limits $m_x^*, m_y^*$ with biases $\delta_x = m_x^* - m_x$ and $\delta_y = m_y^* - m_y$ in
$L^2(P)$, the fold variance/covariance estimators converge in probability to
$\sigma_x^2 + E[\delta_x(\mathbf{Z})^2]$, $\sigma_y^2 + E[\delta_y(\mathbf{Z})^2]$, and
$\sigma_{xy} + E[\delta_x(\mathbf{Z})\delta_y(\mathbf{Z})]$, and $\hat\rho_2$ converges to the
corresponding ratio (which takes the $\mathrm{var}/\mathrm{cov}$ form in the paper when
$E[\delta_x(\mathbf{Z})] = E[\delta_y(\mathbf{Z})] = 0$). Any $o_p(m^{-1/4})$ rate as in
\eqref{eq:rate-cond-1} implies this $L^2(P_{\mathbf{Z}})$ consistency hypothesis. -/
theorem remark_reg_bias {𝒯₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒯₁] {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)
    {X Y : ℕ → Ω → ℝ} {Z : ℕ → Ω → 𝒵}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hZ : ∀ i, Measurable (Z i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
      (fun ω ↦ (M.X ω, M.Y ω, M.Z ω)) P P)
    (hiid : iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    {T1 : ℕ → Ω → 𝒯₁} (hT1 : ∀ m, Measurable (T1 m))
    {gx1 gy1 : ℕ → 𝒯₁ → 𝒵 → ℝ}
    (hgx1 : ∀ m, Measurable (Function.uncurry (gx1 m)))
    (hgy1 : ∀ m, Measurable (Function.uncurry (gy1 m)))
    {mxStar myStar : 𝒵 → ℝ} (hmxStar : Measurable mxStar) (hmyStar : Measurable myStar)
    (hgx1_int : ∀ m t, Integrable (fun z ↦ (gx1 m t z - mxStar z) ^ 2) (P.map M.Z))
    (hgy1_int : ∀ m t, Integrable (fun z ↦ (gy1 m t z - myStar z) ^ 2) (P.map M.Z))
    (hind1 : ∀ m, IndepFun (T1 m)
      (fun ω (k : Finset.Ico m (m + m)) ↦ (X k ω, Y k ω, Z k ω)) P)
    (hδx_Lp : MemLp (fun ω ↦ mxStar (M.Z ω) - M.mx (M.Z ω)) 2 P)
    (hδy_Lp : MemLp (fun ω ↦ myStar (M.Z ω) - M.my (M.Z ω)) 2 P)
    (hrate_x : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      δ ≤ Real.sqrt (∫ z, (gx1 m (T1 m ω) z - mxStar z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0))
    (hrate_y : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω |
      δ ≤ Real.sqrt (∫ z, (gy1 m (T1 m ω) z - myStar z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) :
    let δx : 𝒵 → ℝ := fun z ↦ mxStar z - M.mx z
    let δy : 𝒵 → ℝ := fun z ↦ myStar z - M.my z
    let Lx := M.σx ^ 2 + ∫ ω, (δx (M.Z ω)) ^ 2 ∂P
    let Ly := M.σy ^ 2 + ∫ ω, (δy (M.Z ω)) ^ 2 ∂P
    let Lxy := M.ρ * M.σx * M.σy + ∫ ω, δx (M.Z ω) * δy (M.Z ω) ∂P
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatX2Sq m m X Z (fun ω ↦ gx1 m (T1 m ω)) ω - Lx|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatY2Sq m m Y Z (fun ω ↦ gy1 m (T1 m ω)) ω - Ly|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |sigmaHatXY2 m m X Y Z
      (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω - Lxy|}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |rhoHat2 m m X Y Z
      (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω -
      Lxy / (Real.sqrt Lx * Real.sqrt Ly)|}) atTop (𝓝 0)) ∧
    (∫ ω, δx (M.Z ω) ∂P = 0 → ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatX2Sq m m X Z (fun ω ↦ gx1 m (T1 m ω)) ω -
        (M.σx ^ 2 + Var[fun ω ↦ δx (M.Z ω); P])|}) atTop (𝓝 0)) ∧
    (∫ ω, δy (M.Z ω) ∂P = 0 → ∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |sigmaHatY2Sq m m Y Z (fun ω ↦ gy1 m (T1 m ω)) ω -
        (M.σy ^ 2 + Var[fun ω ↦ δy (M.Z ω); P])|}) atTop (𝓝 0)) ∧
    (∫ ω, δx (M.Z ω) ∂P = 0 ∧ ∫ ω, δy (M.Z ω) ∂P = 0 →
      (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |sigmaHatXY2 m m X Y Z
        (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω -
        (M.ρ * M.σx * M.σy + cov[fun ω ↦ δx (M.Z ω), fun ω ↦ δy (M.Z ω); P])|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤ |rhoHat2 m m X Y Z
        (fun ω ↦ gx1 m (T1 m ω)) (fun ω ↦ gy1 m (T1 m ω)) ω -
        (M.ρ * M.σx * M.σy + cov[fun ω ↦ δx (M.Z ω), fun ω ↦ δy (M.Z ω); P]) /
          (Real.sqrt (M.σx ^ 2 + Var[fun ω ↦ δx (M.Z ω); P]) *
            Real.sqrt (M.σy ^ 2 + Var[fun ω ↦ δy (M.Z ω); P]))|}) atTop (𝓝 0))) := by
  intro δx δy Lx Ly Lxy; let D : DataCtx Ω 𝒵 P := ⟨M, X, Y, Z, hX, hY, hZ, hid, hiid⟩
  have hm := biased_err_moments D hmxStar hmyStar hδx_Lp hδy_Lp
  let s (m : ℕ) := Finset.Ico m (m + m); have hsc (m : ℕ) : (s m).card = m := by simp [s]
  have hslln {φ : ℝ × ℝ × 𝒵 → ℝ} (hφ : Measurable φ) h0 {L : ℝ}
      (hL : ∫ ω, φ (X 0 ω, Y 0 ω, Z 0 ω) ∂P = L) := hL ▸ slln_ico_tendsto_prob
    (fun i ↦ hφ.comp ((hX i).prodMk ((hY i).prodMk (hZ i)))) h0
    (fun i j hij ↦ d_hiid_comp D hφ hij) (fun i ↦ ((hid i).trans (hid 0).symm).comp hφ)
  have hq {f : 𝒵 → ℝ} (hf : Measurable f) {g : ℕ → 𝒯₁ → 𝒵 → ℝ} (hg : ∀ m, Measurable
      (Function.uncurry (g m))) (hgi : ∀ m t, Integrable (fun z ↦ (g m t z - f z) ^ 2)
      (P.map M.Z)) (hr : ∀ δ > 0, Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤ Real.sqrt (∫ z, (g m
      (T1 m ω) z - f z) ^ 2 ∂(P.map M.Z))}) atTop (𝓝 0)) : OpZero P (fun m ω ↦ (m : ℝ)⁻¹ *
      ∑ i ∈ s m, (f (Z i ω) - g m (T1 m ω) (Z i ω)) ^ 2) := fun ε hε ↦ (nuisance_sq_rate_gen M hZ
    (d_hZ_law D) hf hT1 hg hgi hsc (fold_hind_T_Z D hind1) (fun _ _ ↦ one_pos)
    (by simpa only [one_mul] using hr) ε hε).congr fun m ↦ congrArg P.real (Set.ext fun _ ↦ by
      simp only [Set.mem_ofPred_eq, one_pow, one_mul]; rw [abs_of_nonneg (by positivity)])
  have hLx_p : 0 < Lx :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos M.σx_pos) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hLy_p : 0 < Ly :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos M.σy_pos) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hex_m : Measurable (fun p : ℝ × ℝ × 𝒵 ↦ p.1 - mxStar p.2.2) := by fun_prop
  have hey_m : Measurable (fun p : ℝ × ℝ × 𝒵 ↦ p.2.1 - myStar p.2.2) := by fun_prop
  have hsx0 := hslln (hex_m.pow_const 2) hm.1.1 hm.1.2
  have hsy0 := hslln (hey_m.pow_const 2) hm.2.1.1 hm.2.1.2
  have hsxy0 := hslln (hex_m.mul hey_m) hm.2.2.1 hm.2.2.2
  have hqx := hq hmxStar hgx1 hgx1_int hrate_x; have hqy := hq hmyStar hgy1 hgy1_int hrate_y
  let oa := opZeroApi (P := P)
  have hsx : OpZero P (fun m ω ↦ sigmaHatX2Sq m m X Z (fun ω ↦ gx1 m (T1 m ω)) ω - Lx) :=
    oa.mono (Eventually.of_forall fun m ω ↦ le_of_eq (congrArg abs <| by
      have h := sigmaHatX2Sq_sub_eq m m X Z mxStar (fun ω ↦ gx1 m (T1 m ω)) (Real.sqrt Lx) ω
      rwa [Real.sq_sqrt hLx_p.le] at h)) (oa.add (oa.add hsx0 hqx)
        (oa.const_mul 2 (cs_opZero_of_sq_opZero_slln hsc hqx hLx_p.le hsx0)))
  have hsy : OpZero P (fun m ω ↦ sigmaHatY2Sq m m Y Z (fun ω ↦ gy1 m (T1 m ω)) ω - Ly) :=
    oa.mono (Eventually.of_forall fun m ω ↦ le_of_eq (congrArg abs <| by
      have h := sigmaHatY2Sq_sub_eq m m Y Z myStar (fun ω ↦ gy1 m (T1 m ω)) (Real.sqrt Ly) ω
      rwa [Real.sq_sqrt hLy_p.le] at h)) (oa.add (oa.add hsy0 hqy)
        (oa.const_mul 2 (cs_opZero_of_sq_opZero_slln hsc hqy hLy_p.le hsy0)))
  have hsxy : OpZero P (fun m ω ↦ sigmaHatXY2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω))
      (fun ω ↦ gy1 m (T1 m ω)) ω - Lxy) := oa.mono (Eventually.of_forall fun m ω ↦ le_of_eq
    (congrArg abs (sigmaHatXY2_sub_eq m m X Y Z mxStar myStar (fun ω ↦ gx1 m (T1 m ω))
      (fun ω ↦ gy1 m (T1 m ω)) Lxy ω))) (oa.add (oa.add (oa.add hsxy0
      (cs_opZero_of_sq_opZero_slln hsc hqx le_rfl (by simpa using hqy)))
      (cs_opZero_of_sq_opZero_slln hsc hqx hLy_p.le hsy0))
      (cs_opZero_of_sq_opZero_slln hsc hqy hLx_p.le hsx0))
  have hrho : OpZero P (fun m ω ↦ rhoHat2 m m X Y Z (fun ω ↦ gx1 m (T1 m ω))
      (fun ω ↦ gy1 m (T1 m ω)) ω - Lxy / (Real.sqrt Lx * Real.sqrt Ly)) := by
    simpa only [← rhoHat2_apply] using slutsky_corr_ratio hLx_p hLy_p hsx hsy hsxy
  have hv (δ : 𝒵 → ℝ) (hδ : Measurable δ) (h0 : ∫ ω, δ (M.Z ω) ∂P = 0) :
      Var[fun ω ↦ δ (M.Z ω); P] = ∫ ω, δ (M.Z ω) ^ 2 ∂P :=
    variance_of_integral_eq_zero (hδ.comp M.measurable_Z).aemeasurable h0
  have hcov (hx0 : ∫ ω, δx (M.Z ω) ∂P = 0) : cov[fun ω ↦ δx (M.Z ω), fun ω ↦ δy (M.Z ω); P] =
      ∫ ω, δx (M.Z ω) * δy (M.Z ω) ∂P := by
    rw [covariance_eq_sub hδx_Lp hδy_Lp, hx0, zero_mul, sub_zero]; rfl
  dsimp only [OpZero] at hsx hsy hsxy hrho
  exact ⟨hsx, hsy, hsxy, hrho,
    fun hx0 ↦ by simpa only [Lx, hv δx (hmxStar.sub M.measurable_mx) hx0] using hsx,
    fun hy0 ↦ by simpa only [Ly, hv δy (hmyStar.sub M.measurable_my) hy0] using hsy,
    fun ⟨hx0, hy0⟩ ↦ ⟨by simpa only [Lxy, hcov hx0] using hsxy, by
      simpa only [Lx, Ly, Lxy, hv δx (hmxStar.sub M.measurable_mx) hx0,
        hv δy (hmyStar.sub M.measurable_my) hy0, hcov hx0] using hrho⟩⟩

end Theorem1AndRemark1

end Papers.arxiv_2606_01011
