module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.GaussianConcentration
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Single-Codeword and Gaussian Codebook Success Guarantees

This module re-exports `Papers.arxiv_2602_05790.GaussianConcentration` and formalizes the
single-codeword and multi-codeword Gaussian random-coding success bounds from `arXiv:2602.05790v2`
under standard Lean axioms:

* Single-codeword success (`codewordSuccessProb`, `codewordSuccessConst`,
  `codewordSuccessProb_log_ge_of_norm`, `codewordSuccessProb_log_ge`).
* Multi-codeword Gaussian codebook success (`codebookSuccessConst`,
  `codebook_success_prob_ge_of_norm`, `codebook_success_prob_ge`).
* Norm-bounded codeword and codebook success (`codewordSuccessNormProb`, `codewordSuccessNormConst`,
  `codebookSuccessNormConst`, `codewordSuccessNormProb_log_ge_of_norm`,
  `codebook_success_norm_prob_ge_raw`, `codebook_success_norm_prob_ge`) ensuring
  $c_i^\top \Sigma_X c_i \le 65536 n^3$ for Theorem B.1.

## Main declarations

* `Papers.arxiv_2602_05790.codewordSuccessProb`
* `Papers.arxiv_2602_05790.codewordSuccessConst`
* `Papers.arxiv_2602_05790.codebookSuccessConst`
* `Papers.arxiv_2602_05790.codewordSuccessProb_log_ge_of_norm`
* `Papers.arxiv_2602_05790.codewordSuccessProb_log_ge`
* `Papers.arxiv_2602_05790.codebook_success_prob_ge_of_norm`
* `Papers.arxiv_2602_05790.codebook_success_prob_ge`
* `Papers.arxiv_2602_05790.codewordSuccessNormProb`
* `Papers.arxiv_2602_05790.codewordSuccessNormConst`
* `Papers.arxiv_2602_05790.codebookSuccessNormConst`
* `Papers.arxiv_2602_05790.codewordSuccessNormProb_log_ge_of_norm`
* `Papers.arxiv_2602_05790.codebook_success_norm_prob_ge_raw`
* `Papers.arxiv_2602_05790.codebook_success_norm_prob_ge`

## Source correspondence

* `random_coding_general.tex` (`\label{lem:codebook_success}`, lines 197–324).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory InformationTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal Matrix.Norms.L2Operator

/-! ### Integration Helpers -/

private lemma integrable_sum_and_integral_sum {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]; exact ⟨ha'.add h1, by rw [integral_add ha' h1, h2]⟩

private lemma memLp_sum_finset {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (p : ℝ≥0∞) (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod₀ hf hfg

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow hk).mono'
      (by fun_prop) (.of_forall fun _ ↦ by simp)

private lemma integral_eval_pi_gaussianReal {n : ℕ} (j : Fin n) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y : Fin n → ℝ, f (y j) ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      ∫ x : ℝ, f x ∂gaussianReal 0 1 := by
  have h := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq] at h; exact h.symm

private lemma mul_measureReal_ge_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f P) (a : ℝ) : a * P.real {ω | a ≤ f ω} ≤ ∫ ω, f ω ∂P := by
  calc
    a * P.real {ω | a ≤ f ω} = ∫ _ω in {ω | a ≤ f ω}, a ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | a ≤ f ω}, f ω ∂P := setIntegral_mono_on
      (integrableOn_const (measure_ne_top _ _)) hf_int.integrableOn
      (measurableSet_le measurable_const hf_meas) fun _ hω ↦ hω
    _ ≤ ∫ ω, f ω ∂P := setIntegral_le_integral hf_int (.of_forall hf_nn)

private lemma continuous_quadDistortion_smul {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Continuous fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX W (r • c) := by
  have heq : (fun c : EuclideanSpace ℝ (Fin n) ↦ quadDistortion SigmaX W (r • c)) =
      fun c ↦ ⟪W - r • c,
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin SigmaX) (W - r • c)⟫ := by
    ext c; rw [quadDistortion_apply, LinearMap.coe_toContinuousLinearMap']
  rw [heq]; fun_prop

/-! ### Lemmas B.2 and B.1: Single-Codeword and Gaussian Codebook Success -/

/-- Single-codeword success probability $p_n$. -/
noncomputable def codewordSuccessProb {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (Rstar η : ℝ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin n))).real
    {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
      rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η}

theorem codewordSuccessProb_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (Rstar η : ℝ) :
    codewordSuccessProb W SigmaX lam U Rstar η = (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
        rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η} := by rfl

@[simp]
theorem codewordSuccessProb_apply {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (Rstar η : ℝ) :
    codewordSuccessProb W SigmaX lam U Rstar η = (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
        rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η} := by rfl

/-- Explicit constant $c(R_\star, \eta) > 0$ in Lemma B.2. -/
noncomputable def codewordSuccessConst (Rstar η : ℝ) : ℝ :=
  400 / (Rstar * η ^ 2) +
    32768 * ((1 / (2 * (Rstar * Real.log 2) ^ 2) + 1 / (Rstar * Real.log 2)) / η ^ 2)

theorem codewordSuccessConst_def (Rstar η : ℝ) : codewordSuccessConst Rstar η =
    400 / (Rstar * η ^ 2) +
      32768 * ((1 / (2 * (Rstar * Real.log 2) ^ 2) + 1 / (Rstar * Real.log 2)) / η ^ 2) := by rfl

theorem codewordSuccessConst_pos {Rstar η : ℝ} (hR : 0 < Rstar) (hη : 0 < η) :
    0 < codewordSuccessConst Rstar η := by
  rw [codewordSuccessConst_def]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity

/-- Explicit constant $c(\varepsilon, \eta, R_\star) > 0$ in Lemma B.1. -/
noncomputable def codebookSuccessConst (ε Rstar η : ℝ) : ℝ :=
  (Rstar / ε) * codewordSuccessConst Rstar η

theorem codebookSuccessConst_def (ε Rstar η : ℝ) :
    codebookSuccessConst ε Rstar η = (Rstar / ε) * codewordSuccessConst Rstar η := by rfl

theorem codebookSuccessConst_pos {ε Rstar η : ℝ} (hε : 0 < ε) (hR : 0 < Rstar) (hη : 0 < η) :
    0 < codebookSuccessConst ε Rstar η :=
  mul_pos (div_pos hR hε) (codewordSuccessConst_pos hR hη)

/-- Norm-bounded single-codeword success probability combining distortion accuracy with the
polynomial codeword energy bound $c^\top \Sigma_X c \le 65536 n^3$. -/
noncomputable def codewordSuccessNormProb {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (Rstar η : ℝ) : ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin n))).real
    {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
        rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
      quadDistortion SigmaX 0 c ≤ 65536 * (n : ℝ) ^ 3}

theorem codewordSuccessNormProb_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (Rstar η : ℝ) :
    codewordSuccessNormProb W SigmaX lam U Rstar η = (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
          rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
        quadDistortion SigmaX 0 c ≤ 65536 * (n : ℝ) ^ 3} := by rfl

@[simp]
theorem codewordSuccessNormProb_apply {n : ℕ} (W : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (Rstar η : ℝ) :
    codewordSuccessNormProb W SigmaX lam U Rstar η = (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
          rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
        quadDistortion SigmaX 0 c ≤ 65536 * (n : ℝ) ^ 3} := by rfl

/-- Explicit constant $c_{\mathrm{norm}}(R_\star, \eta) > 0$ for `codewordSuccessNormProb`. -/
noncomputable def codewordSuccessNormConst (Rstar η : ℝ) : ℝ :=
  400 / (Rstar * η ^ 2) +
    65536 * ((1 / (2 * (Rstar * Real.log 2) ^ 2) + 1 / (Rstar * Real.log 2) + 1) / η ^ 2)

theorem codewordSuccessNormConst_def (Rstar η : ℝ) : codewordSuccessNormConst Rstar η =
    400 / (Rstar * η ^ 2) + 65536 *
      ((1 / (2 * (Rstar * Real.log 2) ^ 2) + 1 / (Rstar * Real.log 2) + 1) / η ^ 2) := by rfl

theorem codewordSuccessNormConst_pos {Rstar η : ℝ} (hR : 0 < Rstar) (hη : 0 < η) :
    0 < codewordSuccessNormConst Rstar η := by
  rw [codewordSuccessNormConst_def]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity

/-- Explicit constant $c_{\mathrm{norm}}(\varepsilon, \eta, R_\star) > 0$ for
`codebook_success_norm_prob_ge`. -/
noncomputable def codebookSuccessNormConst (ε Rstar η : ℝ) : ℝ :=
  (Rstar / ε) * codewordSuccessNormConst Rstar η

theorem codebookSuccessNormConst_def (ε Rstar η : ℝ) :
    codebookSuccessNormConst ε Rstar η = (Rstar / ε) * codewordSuccessNormConst Rstar η := by rfl

theorem codebookSuccessNormConst_pos {ε Rstar η : ℝ} (hε : 0 < ε) (hR : 0 < Rstar)
    (hη : 0 < η) : 0 < codebookSuccessNormConst ε Rstar η :=
  mul_pos (div_pos hR hε) (codewordSuccessNormConst_pos hR hη)

private lemma binary_neg_entropy_ge {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    -Real.log 2 ≤ q * Real.log q + (1 - q) * Real.log (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * q) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - q)) by positivity)
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq₀.ne'] at h1
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1q.ne'] at h2
  have hs₁ : q * ((2 * q)⁻¹ - 1) = 1 / 2 - q := by field_simp [hq₀.ne']
  have hs₂ : (1 - q) * ((2 * (1 - q))⁻¹ - 1) = 1 / 2 - (1 - q) := by field_simp [h1q.ne']
  nlinarith [mul_le_mul_of_nonneg_left h1 hq₀.le, mul_le_mul_of_nonneg_left h2 h1q.le]

private lemma log_measureReal_ge_of_klDiv {Ω : Type*} [MeasurableSpace Ω] {Q P₀ : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₀] (hkl_fin : klDiv Q P₀ ≠ ∞)
    {E : Set Ω} (hE : MeasurableSet E) (hQE : 0 < Q.real E) :
    0 < P₀.real E ∧ -((klDiv Q P₀).toReal + Real.log 2) / Q.real E ≤ Real.log (P₀.real E) := by
  obtain ⟨hQP, hint_llr⟩ := klDiv_ne_top_iff.mp hkl_fin
  have hint_kl : Integrable (fun y ↦ klFun (Q.rnDeriv P₀ y).toReal) P₀ :=
    (integrable_klFun_rnDeriv_iff hQP).mpr hint_llr
  have hp_pos : 0 < P₀.real E := by
    by_contra! hle
    have hPE0 := (measureReal_eq_zero_iff (h := measure_ne_top P₀ E)).mp
      (le_antisymm hle measureReal_nonneg)
    linarith [(measureReal_eq_zero_iff (h := measure_ne_top Q E)).mpr (hQP hPE0)]
  refine ⟨hp_pos, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl_nn : 0 ≤ (klDiv Q P₀).toReal := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := P₀) (s := Eᶜ)) with hp_c0 | hp_c_pos
  · have hc := measureReal_compl (μ := P₀) hE; simp only [probReal_univ] at hc
    rw [show P₀.real E = 1 by linarith, Real.log_one]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hQE.le
  · have hset_bound : ∀ A : Set Ω, MeasurableSet A → 0 < P₀.real A →
        Q.real A * Real.log (Q.real A / P₀.real A) + P₀.real A - Q.real A ≤
          ∫ y in A, klFun (Q.rnDeriv P₀ y).toReal ∂P₀ := fun A _ hpA ↦ by
      have hint_rn : Integrable (fun y ↦ (Q.rnDeriv P₀ y).toReal) P₀ :=
        Measure.integrable_toReal_rnDeriv
      have hset_rn : ∫ y in A, (Q.rnDeriv P₀ y).toReal ∂P₀ = Q.real A :=
        Measure.setIntegral_toReal_rnDeriv hQP A
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q) (s := A)) with hqA0 | hqA
      · rw [← hqA0]; simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero]
        have hae0 : (fun y ↦ (Q.rnDeriv P₀ y).toReal) =ᵐ[P₀.restrict A] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
            hint_rn.integrableOn).mp (hset_rn.trans hqA0.symm)
        have hae_kl : (fun y ↦ klFun (Q.rnDeriv P₀ y).toReal) =ᵐ[P₀.restrict A]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [hae0] with y hy
          change (Q.rnDeriv P₀ y).toReal = 0 at hy; rw [hy, klFun_zero]
        rw [integral_congr_ae hae_kl, setIntegral_const, smul_eq_mul, mul_one]
      · set r := Q.real A / P₀.real A; have hr : 0 < r := div_pos hqA hpA
        have htan : ∀ u : ℝ, 0 ≤ u → klFun r + Real.log r * (u - r) ≤ klFun u := fun u hu ↦ by
          rcases eq_or_lt_of_le hu with rfl | hu_pos
          · rw [klFun_zero, klFun_apply]; nlinarith
          · have hlog := Real.log_le_sub_one_of_pos (div_pos hr hu_pos)
            rw [Real.log_div hr.ne' hu_pos.ne'] at hlog
            have hs : u * (r / u - 1) = r - u := by field_simp [hu_pos.ne']
            rw [klFun_apply, klFun_apply]; nlinarith [mul_le_mul_of_nonneg_left hlog hu_pos.le]
        have hint_c : IntegrableOn (fun _ : Ω ↦ klFun r) A P₀ :=
          integrableOn_const (measure_ne_top _ _)
        have hint_s : IntegrableOn (fun y ↦ (Q.rnDeriv P₀ y).toReal - r) A P₀ :=
          hint_rn.integrableOn.sub (integrableOn_const (measure_ne_top _ _))
        have hle_int := setIntegral_mono_ae_restrict (hint_c.add (hint_s.const_mul _))
          hint_kl.integrableOn (.of_forall fun _ ↦ htan _ ENNReal.toReal_nonneg)
        change (∫ y in A, klFun r + Real.log r * ((Q.rnDeriv P₀ y).toReal - r) ∂P₀) ≤ _ at hle_int
        rw [integral_add hint_c (hint_s.const_mul _), integral_const_mul,
          integral_sub hint_rn.integrableOn (integrableOn_const (measure_ne_top _ _)),
          setIntegral_const, setIntegral_const, hset_rn] at hle_int
        simp only [smul_eq_mul, klFun_apply r] at hle_int
        have hpr : P₀.real A * r = Q.real A := by simp only [r]; field_simp [hpA.ne']
        linarith
    have hsum_kl : Q.real E * Real.log (Q.real E / P₀.real E) + P₀.real E - Q.real E +
        (Q.real Eᶜ * Real.log (Q.real Eᶜ / P₀.real Eᶜ) + P₀.real Eᶜ - Q.real Eᶜ) ≤
        (klDiv Q P₀).toReal := by
      rw [toReal_klDiv_eq_integral_klFun hQP, ← integral_add_compl hE hint_kl]
      linarith [hset_bound E hE hp_pos, hset_bound Eᶜ hE.compl hp_c_pos]
    have hP_sum : P₀.real E + P₀.real Eᶜ = 1 := by
      have hc := measureReal_compl (μ := P₀) hE; simp only [probReal_univ] at hc; linarith
    have hQ_sum : Q.real E + Q.real Eᶜ = 1 := by
      have hc := measureReal_compl (μ := Q) hE; simp only [probReal_univ] at hc; linarith
    have hd1 := Real.log_div hQE.ne' hp_pos.ne'
    rw [div_le_iff₀ hQE]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := Q) (s := Eᶜ)) with hq_c0 | hq_c_pos
    · have hq_c0' : Q.real Eᶜ = 0 := hq_c0.symm; have hq_e1 : Q.real E = 1 := by linarith
      rw [hq_e1, hq_c0'] at hsum_kl
      simp only [one_div, Real.log_inv, one_mul, zero_div, Real.log_zero, zero_mul] at hsum_kl
      rw [hq_e1]; linarith
    · have hlog_pc : Real.log (P₀.real Eᶜ) ≤ 0 := Real.log_nonpos hp_c_pos.le (by linarith)
      have hbin := binary_neg_entropy_ge hQE (by linarith : Q.real E < 1)
      rw [show 1 - Q.real E = Q.real Eᶜ by linarith] at hbin
      rw [hd1, Real.log_div hq_c_pos.ne' hp_c_pos.ne'] at hsum_kl; nlinarith

private lemma exp_le_rpow_neg_half_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u / 2 + u ^ 2 / 8) ≤ (1 + u) ^ (-1 / 2 : ℝ) := by
  have h1u : 0 < 1 + u := by linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow,
    inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.mpr h1u)]
  have hsq : (Real.exp (-u / 2 + u ^ 2 / 8) * √(1 + u)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt h1u.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-u / 2 + u ^ 2 / 8) = -(u - u ^ 2 / 4) by push_cast; ring,
      Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u - u ^ 2 / 4 by nlinarith) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    exact (show 1 + u ≤ 1 + (u - u ^ 2 / 4) + (u - u ^ 2 / 4) ^ 2 / 2 by
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]).trans hsum
  nlinarith [show 0 ≤ Real.exp (-u / 2 + u ^ 2 / 8) * √(1 + u) by positivity]

private lemma rpow_neg_half_one_add_le_exp {v : ℝ} (hv : 0 ≤ v) :
    (1 + v) ^ (-1 / 2 : ℝ) ≤ Real.exp (-v / 2 + v ^ 2 / 2) := by
  have h1v : 0 < 1 + v := by linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1v.le, ← Real.sqrt_eq_rpow,
    inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr h1v)]
  have hsq : 1 ≤ (Real.exp (-v / 2 + v ^ 2 / 2) * √(1 + v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1v.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-v / 2 + v ^ 2 / 2) = -v + v ^ 2 by push_cast; ring]
    nlinarith [mul_le_mul_of_nonneg_right
      (show 1 - v + v ^ 2 ≤ Real.exp (-v + v ^ 2) by linarith [Real.add_one_le_exp (-v + v ^ 2)])
      h1v.le, pow_nonneg hv 3]
  nlinarith [show 0 ≤ Real.exp (-v / 2 + v ^ 2 / 2) * √(1 + v) by positivity]

private lemma prob_weighted_sq_sub_one_le_zero_ge {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (1 / 4096 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
      {g | ∑ j : Fin n, w j * (g j ^ 2 - 1) ≤ 0} := by
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P₀ := inferInstance
  set S : (Fin n → ℝ) → ℝ := fun g ↦ ∑ j : Fin n, w j * (g j ^ 2 - 1)
  set F : ℝ := ∑ j : Fin n, w j ^ 2
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)) with hF0 | hF_pos
  · have hall0 : ∀ j : Fin n, w j = 0 := fun j ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hF0.symm j (Finset.mem_univ j))
    rw [show {g : Fin n → ℝ | S g ≤ 0} = Set.univ by ext g; simp [S, hall0], probReal_univ]
    norm_num
  · set t : ℝ := 1 / (8 * √F); have ht_pos : 0 < t := by positivity
    have ht2F : t ^ 2 * F = 1 / 64 := by
      rw [show t ^ 2 * F = F / (64 * √F ^ 2) by simp only [t]; ring, Real.sq_sqrt hF_pos.le,
        mul_comm 64 F, ← div_div, div_self hF_pos.ne']
    have hmgf_eval : ∀ r : ℝ, 0 < r → Integrable (fun g ↦ Real.exp (-r * S g)) P₀ ∧
        (∫ g, Real.exp (-r * S g) ∂P₀) =
          Real.exp (r * ∑ j, w j) * ∏ j : Fin n, (1 + 2 * r * w j) ^ (-1 / 2 : ℝ) := fun r hr ↦ by
      have hlt : ∀ j : Fin n, 2 * (-r) * w j < 1 := fun j ↦ by nlinarith [hw j]
      have hrew : (fun g : Fin n → ℝ ↦ Real.exp (-r * S g)) =
          fun g ↦ Real.exp (r * ∑ j, w j) * Real.exp ((-r) * ∑ j, w j * g j ^ 2) := by
        ext g; rw [← Real.exp_add]; congr 1
        simp only [S, mul_sub, mul_one, Finset.sum_sub_distrib]; ring
      have hint0 :=
        (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w (-r)).mpr hlt
      refine ⟨by rw [hrew]; exact hint0.const_mul _, ?_⟩
      rw [hrew, integral_const_mul]
      change Real.exp (r * ∑ j, w j) * mgf (fun g : Fin n → ℝ ↦ ∑ j, w j * g j ^ 2) P₀ (-r) = _
      rw [TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal hlt]; congr 2; ext j; ring_nf
    obtain ⟨hint1, hm1⟩ := hmgf_eval t ht_pos
    obtain ⟨hint2, hm2⟩ := hmgf_eval (2 * t) (by positivity)
    have hm1_lb : 129 / 128 ≤ ∫ g, Real.exp (-t * S g) ∂P₀ := by
      rw [hm1]
      have hsum_e : -(t * ∑ j : Fin n, w j) + t ^ 2 * F / 2 =
          ∑ j : Fin n, (-(2 * t * w j) / 2 + (2 * t * w j) ^ 2 / 8) := by
        simp only [F, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hprod_ge : Real.exp (-(t * ∑ j, w j) + t ^ 2 * F / 2) ≤
          ∏ j : Fin n, (1 + 2 * t * w j) ^ (-1 / 2 : ℝ) := by
        rw [hsum_e, Real.exp_sum]
        refine prod_le_prod_real _ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
        have hwj : w j ≤ √F := (le_abs_self _).trans (Real.abs_le_sqrt
          (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)))
        have h1 := mul_le_mul_of_nonneg_left hwj (show 0 ≤ 2 * t by positivity)
        have h2 : 2 * t * √F = 1 / 4 := by
          rw [show 2 * t * √F = √F / (4 * √F) by simp only [t]; ring,
            mul_comm 4 √F, ← div_div, div_self (Real.sqrt_pos.mpr hF_pos).ne']
        have := hw j; exact exp_le_rpow_neg_half_one_add (by positivity) (by linarith)
      have hexp_ge : Real.exp (1 / 128 : ℝ) ≤
          Real.exp (t * ∑ j, w j) * ∏ j : Fin n, (1 + 2 * t * w j) ^ (-1 / 2 : ℝ) := by
        rw [show (1 / 128 : ℝ) = t * ∑ j, w j + (-(t * ∑ j, w j) + t ^ 2 * F / 2) by
          rw [ht2F]; ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (1 / 128 : ℝ)]
    have hm2_ub : ∫ g, Real.exp (-(2 * t) * S g) ∂P₀ ≤ 8 / 7 := by
      rw [hm2]
      have hsum_e2 : ∑ j : Fin n, (-(2 * (2 * t) * w j) / 2 + (2 * (2 * t) * w j) ^ 2 / 2) =
          -(2 * t * ∑ j, w j) + 8 * (t ^ 2 * F) := by
        simp only [F, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hprod_le : ∏ j : Fin n, (1 + 2 * (2 * t) * w j) ^ (-1 / 2 : ℝ) ≤
          Real.exp (-(2 * t * ∑ j, w j) + 8 * (t ^ 2 * F)) := by
        rw [← hsum_e2, Real.exp_sum]
        exact prod_le_prod_real _ (fun j _ ↦ Real.rpow_nonneg (by nlinarith [hw j]) _)
          fun j _ ↦ rpow_neg_half_one_add_le_exp (by nlinarith [hw j])
      have hexp_le : Real.exp (2 * t * ∑ j, w j) *
          ∏ j : Fin n, (1 + 2 * (2 * t) * w j) ^ (-1 / 2 : ℝ) ≤ Real.exp (1 / 8 : ℝ) :=
        (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add, ht2F]; congr 1; ring)
      have h := Real.add_one_le_exp (-(1 / 8 : ℝ)); rw [Real.exp_neg] at h
      exact hexp_le.trans (by
        rw [← inv_inv (Real.exp (1 / 8))]
        exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith))
    set A0 : Set (Fin n → ℝ) := {g | S g ≤ 0}
    have hA0_meas : MeasurableSet A0 := measurableSet_le (by fun_prop) measurable_const
    have hpw : ∀ g : Fin n → ℝ, (-(1 / 40 : ℝ)) * Real.exp (-(2 * t) * S g) +
        (21 / 20 : ℝ) * Real.exp (-t * S g) - 41 / 40 ≤
        10 * A0.indicator (fun _ ↦ (1 : ℝ)) g := fun g ↦ by
      set y := Real.exp (-t * S g); have hy_pos : 0 < y := Real.exp_pos _
      rw [show Real.exp (-(2 * t) * S g) = y ^ 2 by
        simp only [y, ← Real.exp_nat_mul]; congr 1; push_cast; ring]
      by_cases hg : g ∈ A0
      · rw [Set.indicator_of_mem hg, mul_one]; nlinarith [sq_nonneg (y - 21)]
      · rw [Set.indicator_of_notMem hg, mul_zero]
        have hy_lt1 : y < 1 := Real.exp_lt_one_iff.mpr
          (by nlinarith [not_le.mp (show ¬S g ≤ 0 from hg)])
        nlinarith
    have hint_a1 : Integrable (fun g ↦ (-(1 / 40 : ℝ)) * Real.exp (-(2 * t) * S g)) P₀ :=
      hint2.const_mul _
    have hint_a2 : Integrable (fun g ↦ (21 / 20 : ℝ) * Real.exp (-t * S g)) P₀ := hint1.const_mul _
    have hint_le := integral_mono_ae ((hint_a1.add hint_a2).sub (integrable_const _))
      (((integrable_const (1 : ℝ)).indicator hA0_meas).const_mul 10) (.of_forall hpw)
    simp only [Pi.sub_apply, Pi.add_apply] at hint_le
    rw [integral_sub ((hint_a1.add hint_a2) : Integrable (fun g ↦ _ + _) P₀)
        (integrable_const (41 / 40 : ℝ)), integral_add hint_a1 hint_a2, integral_const_mul,
      integral_const_mul, integral_const, integral_const_mul, integral_indicator hA0_meas,
      setIntegral_const] at hint_le
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_one] at hint_le; linarith

private lemma prob_tilted_quad_sub_mean_le_zero_ge {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin n → ℝ) :
    (1 / 8192 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
      {g | ∑ j : Fin n, (w j * (g j ^ 2 - 1) - c j * g j) ≤ 0} := by
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P₀ := inferInstance
  set E₀ : Set (Fin n → ℝ) := {g | ∑ j : Fin n, (w j * (g j ^ 2 - 1) - c j * g j) ≤ 0}
  set negMap : (Fin n → ℝ) → (Fin n → ℝ) := fun g j ↦ -g j
  have hE₀_meas : MeasurableSet E₀ := measurableSet_le (by fun_prop) measurable_const
  have hneg_1d : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_pi : P₀.map negMap = P₀ := by
    have : ∀ _ : Fin n, SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x)) :=
      fun _ ↦ by rw [hneg_1d]; infer_instance
    simpa [P₀, negMap, hneg_1d] using Measure.pi_map_pi
      (μ := fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) (f := fun _ (x : ℝ) ↦ -x)
      fun _ ↦ measurable_neg.aemeasurable
  have hpre_eq : P₀.real (negMap ⁻¹' E₀) = P₀.real E₀ := by
    rw [← map_measureReal_apply (by fun_prop) hE₀_meas, hneg_pi]
  have hcover : {g : Fin n → ℝ | ∑ j : Fin n, w j * (g j ^ 2 - 1) ≤ 0} ⊆
      E₀ ∪ negMap ⁻¹' E₀ := fun g hg ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, E₀, negMap] at hg ⊢
    have hpos := Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun j : Fin n ↦ w j * (g j ^ 2 - 1)) (g := fun j : Fin n ↦ c j * g j)
    have hneg : ∑ j : Fin n, (w j * ((-g j) ^ 2 - 1) - c j * (-g j)) =
        (∑ j : Fin n, w j * (g j ^ 2 - 1)) + ∑ j : Fin n, c j * g j := by
      simp only [even_two.neg_pow, mul_neg, sub_neg_eq_add, Finset.sum_add_distrib]
    rcases le_total 0 (∑ j : Fin n, c j * g j) with hL | hL <;> [left; right] <;> linarith
  have h1 := prob_weighted_sq_sub_one_le_zero_ge hw
  have h2 := (measureReal_mono hcover (measure_ne_top P₀ _)).trans
    (measureReal_union_le E₀ (negMap ⁻¹' E₀))
  rw [hpre_eq] at h2; linarith

private lemma z1d_memLp_and_var (l a b : ℝ) :
    MemLp (fun x : ℝ ↦ l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) 2 (gaussianReal 0 1) ∧
    (∫ x : ℝ, l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x) ∂gaussianReal 0 1) = 0 ∧
    Var[fun x : ℝ ↦ l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x); gaussianReal 0 1] =
      l ^ 2 * (2 * b ^ 4 + 4 * a ^ 2 * b ^ 2) := by
  set γ := gaussianReal 0 1
  have hm0 : (∫ _ : ℝ, (1 : ℝ) ∂γ) = 1 := by simp [γ]
  have hm1 : (∫ x : ℝ, x ^ 1 ∂γ) = 0 := by simp [γ]
  have hm2 : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
    simpa [γ] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm3 : (∫ x : ℝ, x ^ 3 ∂γ) = 0 := by
    simpa [centralMoment, γ] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hm4 : (∫ x : ℝ, x ^ 4 ∂γ) = 3 := by
    simpa [γ] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  set c4 := l ^ 2 * b ^ 4; set c3 := -(4 * l ^ 2 * a * b ^ 3)
  set c2 := 4 * l ^ 2 * a ^ 2 * b ^ 2 - 2 * l ^ 2 * b ^ 4; set c1 := 4 * l ^ 2 * a * b ^ 3
  have hp4 := (integrable_pow_gaussianReal 4).const_mul c4
  have hp3 := (integrable_pow_gaussianReal 3).const_mul c3
  have hp2 := (integrable_pow_gaussianReal 2).const_mul c2
  have hp1 := (integrable_pow_gaussianReal 1).const_mul c1
  have hp0 : Integrable (fun _ : ℝ ↦ c4 * (1 : ℝ)) γ := (integrable_const 1).const_mul c4
  have hexp2 : (fun x : ℝ ↦ (l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) ^ 2) =
      fun x ↦ (((c4 * x ^ 4 + c3 * x ^ 3) + c2 * x ^ 2) + c1 * x ^ 1) + c4 * (1 : ℝ) := by
    ext x; simp only [c4, c3, c2, c1]; ring
  have hmem : MemLp (fun x : ℝ ↦ l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) 2 γ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (by rw [hexp2]; exact (((hp4.add hp3).add hp2).add hp1).add hp0)
  have hmean : (∫ x : ℝ, l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x) ∂γ) = 0 := by
    have hi2 := integrable_pow_gaussianReal 2
    have hsub1 : Integrable (fun x : ℝ ↦ b ^ 2 * (x ^ 2 - 1)) γ :=
      (hi2.sub (integrable_const 1)).const_mul (b ^ 2)
    have hlin : Integrable (fun x : ℝ ↦ (2 * a * b) * x) γ :=
      (by simpa using integrable_pow_gaussianReal 1 : Integrable (fun x : ℝ ↦ x) γ).const_mul _
    rw [integral_const_mul, integral_sub hsub1 hlin,
      show (fun x : ℝ ↦ b ^ 2 * (x ^ 2 - 1)) = fun x ↦ b ^ 2 * (x ^ 2 - 1) from rfl,
      integral_const_mul (b ^ 2) (fun x : ℝ ↦ x ^ 2 - 1) (μ := γ),
      integral_sub hi2 (integrable_const 1), integral_const_mul, hm2, hm0,
      show (∫ x : ℝ, x ∂γ) = 0 from by simp [γ]]; ring
  refine ⟨hmem, hmean, ?_⟩
  rw [variance_eq_sub hmem, hmean]
  change (∫ x : ℝ, (l * (b ^ 2 * (x ^ 2 - 1) - 2 * a * b * x)) ^ 2 ∂γ) - 0 ^ 2 = _
  rw [hexp2, integral_add (f := fun x : ℝ ↦ ((c4 * x ^ 4 + c3 * x ^ 3) + c2 * x ^ 2) + c1 * x ^ 1)
      (g := fun _ ↦ c4 * 1) (((hp4.add hp3).add hp2).add hp1) hp0,
    integral_add (f := fun x : ℝ ↦ (c4 * x ^ 4 + c3 * x ^ 3) + c2 * x ^ 2)
      (g := fun x ↦ c1 * x ^ 1) ((hp4.add hp3).add hp2) hp1,
    integral_add (f := fun x : ℝ ↦ c4 * x ^ 4 + c3 * x ^ 3) (g := fun x ↦ c2 * x ^ 2)
      (hp4.add hp3) hp2,
    integral_add (f := fun x : ℝ ↦ c4 * x ^ 4) (g := fun x ↦ c3 * x ^ 3) hp4 hp3,
    integral_const_mul c4, integral_const_mul c3, integral_const_mul c2,
    integral_const_mul c1, integral_const_mul c4, hm0, hm1, hm2, hm3, hm4]
  simp only [c4, c3, c2, c1]; ring

private lemma zsum_memLp_mean_var {n : ℕ} (lam a b : Fin n → ℝ) :
    MemLp (fun g : Fin n → ℝ ↦ ∑ j : Fin n,
        lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j))
      2 (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ∧
    (∫ g : Fin n → ℝ, (∑ j : Fin n, lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j))
        ∂Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 0 ∧
    Var[fun g : Fin n → ℝ ↦ ∑ j : Fin n, lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j);
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 1] =
      ∑ j : Fin n, lam j ^ 2 * (2 * b j ^ 4 + 4 * a j ^ 2 * b j ^ 2) := by
  set X : Fin n → ℝ → ℝ := fun j x ↦ lam j * (b j ^ 2 * (x ^ 2 - 1) - 2 * a j * b j * x)
  have hX_mem : ∀ j : Fin n, MemLp (X j) 2 (gaussianReal 0 1) := fun j ↦
    (z1d_memLp_and_var (lam j) (a j) (b j)).1
  have hcomp : ∀ j : Fin n, MemLp (fun g : Fin n → ℝ ↦ X j (g j)) 2
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := fun j ↦
    (hX_mem j).comp_measurePreserving (measurePreserving_eval _ j)
  obtain ⟨_, hZ_sum_int⟩ := integrable_sum_and_integral_sum
    (P := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) Finset.univ
    (fun j (g : Fin n → ℝ) ↦ X j (g j)) fun j _ ↦ (hcomp j).integrable (by norm_num)
  refine ⟨memLp_sum_finset (P := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) Finset.univ
      (fun j (g : Fin n → ℝ) ↦ X j (g j)) 2 fun j _ ↦ hcomp j, ?_, ?_⟩
  · rw [hZ_sum_int]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [integral_eval_pi_gaussianReal j (by simp only [X]; fun_prop)]
      exact (z1d_memLp_and_var (lam j) (a j) (b j)).2.1
  · rw [show (fun g : Fin n → ℝ ↦ ∑ j : Fin n, X j (g j)) = ∑ j : Fin n, fun g ↦ X j (g j) by
        ext g; simp [Finset.sum_apply], variance_sum_pi hX_mem]
    exact Finset.sum_congr rfl fun j _ ↦ (z1d_memLp_and_var (lam j) (a j) (b j)).2.2

private lemma pi_gaussianReal_eq_map_affine {n : ℕ} (μ : Fin n → ℝ) (vNN : Fin n → ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun (g : Fin n → ℝ) j ↦ μ j + √(vNN j : ℝ) * g j) =
      Measure.pi fun j : Fin n ↦ gaussianReal (μ j) (vNN j) := by
  have hcoord : ∀ j : Fin n,
      (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ μ j + √(vNN j : ℝ) * x) =
        gaussianReal (μ j) (vNN j) := fun j ↦ by
    rw [show (fun x : ℝ ↦ μ j + √(vNN j : ℝ) * x) =
        (fun z : ℝ ↦ z + μ j) ∘ (fun x : ℝ ↦ √(vNN j : ℝ) * x) by funext x; simp [add_comm],
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1; · ring
    · exact NNReal.coe_injective (by simp [Real.sq_sqrt (NNReal.coe_nonneg (vNN j))])
  have : ∀ j : Fin n,
      SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ μ j + √(vNN j : ℝ) * x)) :=
    fun j ↦ by rw [hcoord j]; infer_instance
  simpa [hcoord] using Measure.pi_map_pi (μ := fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1)
    (f := fun j (x : ℝ) ↦ μ j + √(vNN j : ℝ) * x)
    fun _ ↦ (by fun_prop : Measurable _).aemeasurable

private lemma tilted_variance_algebra {n : ℕ} {Rstar T τ : ℝ}
    (hT_pos : 0 < T) (hτ_pos : 0 < τ) (hT_lb : 2 * Real.log 2 * Rstar ≤ T)
    (hRnat_pos : 0 < Rstar * Real.log 2) {lam Wt : Fin n → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hWt_pos : 0 < ‖Wt‖)
    (hden_pos : 0 < ∑ j, lam j / (1 + lam j * T))
    (hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
      T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2)
    (hrate_eq : ∑ j, Real.log (1 + lam j * T) = 2 * (n : ℝ) * Rstar * Real.log 2) :
    ∑ j : Fin n, lam j ^ 2 * (2 * (τ / √(1 + lam j * T)) ^ 4 +
        4 * (Wt j / (1 + lam j * T)) ^ 2 * (τ / √(1 + lam j * T)) ^ 2) ≤
      (n : ℝ) * ‖Wt‖ ^ 4 * (1 / (2 * (Rstar * Real.log 2) ^ 2) + 1 / (Rstar * Real.log 2)) := by
  set Rnat := Rstar * Real.log 2; set D_den := ∑ j : Fin n, lam j / (1 + lam j * T)
  set D_num := ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2
  set D_sum := ∑ j : Fin n, Wt j ^ 2 * lam j / (1 + lam j * T)
  have hD_num_pos : 0 < D_num := by nlinarith [show 0 < τ ^ 2 * D_den by positivity]
  set t_abs := T / (2 * τ ^ 2); have ht_abs_pos : 0 < t_abs := by positivity
  have hτ2_ne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ_pos.ne'
  have h2tτ : 2 * t_abs * τ ^ 2 = T := by simp only [t_abs]; field_simp [hτ2_ne]
  have ht_Dden_le : t_abs * τ ^ 2 * D_den ≤ (n : ℝ) * Rnat := by
    have hlhs : t_abs * τ ^ 2 * D_den = 2⁻¹ * ∑ j : Fin n, lam j * T / (1 + lam j * T) := by
      rw [show t_abs * τ ^ 2 = 2⁻¹ * T by linarith, mul_assoc, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hsum_le : ∑ j : Fin n, lam j * T / (1 + lam j * T) ≤
        ∑ j : Fin n, Real.log (1 + lam j * T) := Finset.sum_le_sum fun j _ ↦ by
      have h1p : 0 < 1 + lam j * T := by nlinarith [hlam j]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p); rw [Real.log_inv] at hlog
      have hrew : 1 - (1 + lam j * T)⁻¹ = lam j * T / (1 + lam j * T) := by
        field_simp [h1p.ne']; ring
      linarith
    rw [hlhs]; simp only [Rnat]; linarith [hrate_eq]
  have hlam_T_ub : ∀ j : Fin n, lam j / (1 + lam j * T) ≤ 1 / (2 * Rnat) := fun j ↦ by
    have h1p : 0 < 1 + lam j * T := by nlinarith [hlam j]
    exact ((div_le_div_iff₀ h1p hT_pos).mpr (by linarith)).trans
      ((one_div_le_one_div hT_pos (by positivity)).mpr (by simp only [Rnat]; linarith))
  have ht_abs_lb : Rnat / ‖Wt‖ ^ 2 ≤ t_abs := by
    have ht_form : t_abs = D_den / (2 * D_num) := by
      have hTeq : T = τ ^ 2 * D_den / D_num := (eq_div_iff hD_num_pos.ne').mpr hτ_sq_eq.symm
      simp only [t_abs, hTeq]; field_simp [hτ2_ne, hD_num_pos.ne']
    have h2Dnum_le : 2 * D_num ≤ (‖Wt‖ ^ 2 / Rnat) * D_den := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1p : 0 < 1 + lam j * T := by nlinarith [hlam j]
      have hWj : Wt j ^ 2 ≤ ‖Wt‖ ^ 2 :=
        sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Wt j)
      rw [show 2 * (Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) =
          2 * (Wt j ^ 2 * (lam j / (1 + lam j * T))) * (lam j / (1 + lam j * T)) by
            field_simp [h1p.ne'],
        show ‖Wt‖ ^ 2 / Rnat * (lam j / (1 + lam j * T)) =
          2 * (‖Wt‖ ^ 2 * (1 / (2 * Rnat))) * (lam j / (1 + lam j * T)) by
            field_simp [hRnat_pos.ne']]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hWj (hlam_T_ub j) (div_nonneg (hlam j) h1p.le) (sq_nonneg _)) (by norm_num))
        (div_nonneg (hlam j) h1p.le)
    rw [ht_form, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h2Dnum_le (by positivity)).trans_eq
      (by field_simp [hRnat_pos.ne', hWt_pos.ne'])
  have hDsum_ub : D_sum ≤ (n : ℝ) * (‖Wt‖ ^ 2 / (2 * Rnat)) := by
    refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have h1p : 0 < 1 + lam j * T := by nlinarith [hlam j]
    have hWj : Wt j ^ 2 ≤ ‖Wt‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Wt j)
    rw [show Wt j ^ 2 * lam j / (1 + lam j * T) = Wt j ^ 2 * (lam j / (1 + lam j * T)) by ring]
    exact (mul_le_mul hWj (hlam_T_ub j) (div_nonneg (hlam j) h1p.le) (sq_nonneg _)).trans_eq
      (by ring)
  have hcoord : ∀ j : Fin n, lam j ^ 2 * (2 * (τ / √(1 + lam j * T)) ^ 4 +
      4 * (Wt j / (1 + lam j * T)) ^ 2 * (τ / √(1 + lam j * T)) ^ 2) ≤
      (1 / t_abs) * (Wt j ^ 2 * lam j / (1 + lam j * T)) +
        (τ ^ 2 / t_abs) * (lam j / (1 + lam j * T)) := fun j ↦ by
    have h1p : 0 < 1 + lam j * T := by nlinarith [hlam j]
    have hb2 : (τ / √(1 + lam j * T)) ^ 2 = τ ^ 2 / (1 + lam j * T) := by
      rw [div_pow, Real.sq_sqrt h1p.le]
    have hb4 : (τ / √(1 + lam j * T)) ^ 4 = τ ^ 4 / (1 + lam j * T) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hb2, div_pow]; ring
    rw [hb4, hb2, div_pow]
    have ht1 : lam j ^ 2 * (4 * (Wt j ^ 2 / (1 + lam j * T) ^ 2) * (τ ^ 2 / (1 + lam j * T))) ≤
        (1 / t_abs) * (Wt j ^ 2 * lam j / (1 + lam j * T)) := by
      rcases eq_or_lt_of_le (hlam j) with hl0 | _
      · rw [← hl0]; norm_num
      · have hsq_den : 4 * t_abs * lam j * τ ^ 2 ≤ (1 + lam j * T) ^ 2 := by
          rw [show 4 * t_abs * lam j * τ ^ 2 = 2 * lam j * (2 * t_abs * τ ^ 2) by ring, h2tτ]
          nlinarith [sq_nonneg (lam j * T)]
        rw [show lam j ^ 2 * (4 * (Wt j ^ 2 / (1 + lam j * T) ^ 2) * (τ ^ 2 / (1 + lam j * T))) =
          (Wt j ^ 2 * lam j / (1 + lam j * T)) * (4 * lam j * τ ^ 2 / (1 + lam j * T) ^ 2) by
            field_simp [h1p.ne'], mul_comm (1 / t_abs)]
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ (sq_pos_of_pos h1p) ht_abs_pos).mpr (by nlinarith)) (by positivity)
    have ht2 : lam j ^ 2 * (2 * (τ ^ 4 / (1 + lam j * T) ^ 2)) ≤
        (τ ^ 2 / t_abs) * (lam j / (1 + lam j * T)) := by
      have h1 : lam j / (1 + lam j * T) ≤ 1 / (2 * t_abs * τ ^ 2) := by
        rw [h2tτ, div_le_div_iff₀ h1p hT_pos]; linarith
      rw [show lam j ^ 2 * (2 * (τ ^ 4 / (1 + lam j * T) ^ 2)) =
          (2 * τ ^ 4 * (lam j / (1 + lam j * T))) * (lam j / (1 + lam j * T)) by
            field_simp [h1p.ne'],
        show (τ ^ 2 / t_abs) * (lam j / (1 + lam j * T)) =
          (2 * τ ^ 4 * (1 / (2 * t_abs * τ ^ 2))) * (lam j / (1 + lam j * T)) by
            field_simp [ht_abs_pos.ne', hτ_pos.ne']]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
        (div_nonneg (hlam j) h1p.le)
    linarith
  have hsum_step : ∑ j : Fin n, lam j ^ 2 * (2 * (τ / √(1 + lam j * T)) ^ 4 +
        4 * (Wt j / (1 + lam j * T)) ^ 2 * (τ / √(1 + lam j * T)) ^ 2) ≤
      (1 / t_abs) * ((n : ℝ) * (‖Wt‖ ^ 2 / (2 * Rnat))) + (1 / t_abs ^ 2) * ((n : ℝ) * Rnat) := by
    refine (Finset.sum_le_sum fun j _ ↦ hcoord j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (τ ^ 2 / t_abs) * D_den = (1 / t_abs ^ 2) * (t_abs * τ ^ 2 * D_den) by
        field_simp [ht_abs_pos.ne']]; gcongr
  have ht_inv_ub : 1 / t_abs ≤ ‖Wt‖ ^ 2 / Rnat := by
    rw [div_le_div_iff₀ ht_abs_pos hRnat_pos]
    linarith [(div_le_iff₀ (sq_pos_of_pos hWt_pos)).mp ht_abs_lb]
  have ht_inv_sq_ub : 1 / t_abs ^ 2 ≤ ‖Wt‖ ^ 4 / Rnat ^ 2 := by
    simpa [div_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity) ht_inv_ub 2
  have hs1 : (‖Wt‖ ^ 2 / Rnat) * ((n : ℝ) * (‖Wt‖ ^ 2 / (2 * Rnat))) =
      (n : ℝ) * ‖Wt‖ ^ 4 * (1 / (2 * Rnat ^ 2)) := by field_simp [hRnat_pos.ne']
  have hs2 : (‖Wt‖ ^ 4 / Rnat ^ 2) * ((n : ℝ) * Rnat) =
      (n : ℝ) * ‖Wt‖ ^ 4 * (1 / Rnat) := by field_simp [hRnat_pos.ne']
  nlinarith [mul_le_mul_of_nonneg_right ht_inv_ub
      (by positivity : 0 ≤ (n : ℝ) * (‖Wt‖ ^ 2 / (2 * Rnat))),
    mul_le_mul_of_nonneg_right ht_inv_sq_ub (by positivity : 0 ≤ (n : ℝ) * Rnat)]

private lemma kl_ratio_scalar_bound {nR Rstar η qE cVar wtNorm u Mfloor C : ℝ}
    (hnR : 1 ≤ nR) (hR : 0 < Rstar) (hη : 0 < η) (hwt : η / 20 < wtNorm ^ 2)
    (hMfloor : 2 ≤ Mfloor) (hq_floor : 1 / Mfloor ≤ qE) (hcheb : 1 - qE ≤ cVar * u)
    (hcVar_nn : 0 ≤ cVar) (hu_nn : 0 ≤ u) (hu_eq : nR * u = Rstar * wtNorm ^ 4)
    (hc_eq : C = 400 / (Rstar * η ^ 2) + 4 * Mfloor * cVar) :
    (nR * Real.log 2 + Real.log 2) / qE ≤ Real.log 2 * nR * (1 + C * u) := by
  have hqE_pos : 0 < qE := lt_of_lt_of_le (by positivity) hq_floor
  have hcu_nn : 0 ≤ cVar * u := mul_nonneg hcVar_nn hu_nn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_qE : 1 / qE ≤ 1 + 2 * Mfloor * cVar * u := by
    rcases le_or_gt (cVar * u) (1 / 2) with hcu | hcu
    · have h1cu_pos : 0 < 1 - cVar * u := by linarith
      have h1 := (one_div_le_one_div hqE_pos h1cu_pos).mpr (by linarith)
      have h2 : 1 / (1 - cVar * u) ≤ 1 + 2 * cVar * u := by rw [div_le_iff₀ h1cu_pos]; nlinarith
      nlinarith
    · have h1 : 1 / qE ≤ Mfloor := by
        rw [div_le_iff₀ hqE_pos]
        exact (mul_one_div_cancel (by positivity : Mfloor ≠ 0)).symm.trans_le
          (mul_le_mul_of_nonneg_left hq_floor (by positivity))
      nlinarith
  have hprod : (nR * Real.log 2 + Real.log 2) / qE ≤
      Real.log 2 * (nR + 1) * (1 + 2 * Mfloor * cVar * u) := by
    rw [div_eq_mul_one_div, show nR * Real.log 2 + Real.log 2 = Real.log 2 * (nR + 1) by ring]
    exact mul_le_mul_of_nonneg_left hinv_qE (by positivity)
  have h1_ub : 1 ≤ (400 / (Rstar * η ^ 2)) * (nR * u) := by
    have hwt4 : (η / 20) ^ 2 < wtNorm ^ 4 := by
      simpa [← pow_mul] using sq_lt_sq' (by linarith [norm_nonneg wtNorm]) hwt
    rw [hu_eq, show (400 / (Rstar * η ^ 2)) * (Rstar * wtNorm ^ 4) =
      (400 / η ^ 2) * wtNorm ^ 4 by field_simp [hR.ne', hη.ne']]
    have h400 : (400 / η ^ 2) * (η / 20) ^ 2 = 1 := by field_simp [hη.ne']; ring
    nlinarith [show 0 < 400 / η ^ 2 by positivity]
  have hstep : (nR + 1) * (2 * Mfloor * cVar * u) ≤ 4 * Mfloor * cVar * (nR * u) :=
    (mul_le_mul_of_nonneg_right (by linarith : nR + 1 ≤ 2 * nR)
      (by positivity : 0 ≤ 2 * Mfloor * cVar * u)).trans_eq (by ring)
  have hpoly : (nR + 1) * (1 + 2 * Mfloor * cVar * u) ≤ nR * (1 + C * u) := by
    rw [hc_eq]
    have hlhs : (nR + 1) * (1 + 2 * Mfloor * cVar * u) =
        nR + 1 + (nR + 1) * (2 * Mfloor * cVar * u) := by ring
    have hrhs : nR * (1 + (400 / (Rstar * η ^ 2) + 4 * Mfloor * cVar) * u) =
        nR + (400 / (Rstar * η ^ 2)) * (nR * u) + 4 * Mfloor * cVar * (nR * u) := by ring
    linarith
  exact hprod.trans (by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hpoly hlog2_pos.le).trans_eq (by ring))

private lemma tilted_affine_coord_eq {w l T τ v g : ℝ} (hτ : τ ≠ 0) (h1p : 0 < 1 + l * T)
    (hv : v = (1 + l * T)⁻¹) :
    w - τ * ((T / τ) * w * l / (1 + l * T) + √v * g) =
      w / (1 + l * T) - (τ / √(1 + l * T)) * g := by
  have h1p0 : 1 + l * T ≠ 0 := h1p.ne'
  rw [mul_add, ← sub_sub,
    show τ * ((T / τ) * w * l / (1 + l * T)) = T * w * l / (1 + l * T) by
      rw [mul_div_assoc', ← mul_assoc τ, ← mul_assoc τ, mul_div_cancel₀ T hτ],
    show w - T * w * l / (1 + l * T) = w / (1 + l * T) by
      rw [eq_div_iff h1p0, sub_mul, div_mul_cancel₀ _ h1p0]; ring,
    show τ * (√v * g) = (τ / √(1 + l * T)) * g by rw [hv, Real.sqrt_inv]; ring]

private lemma tilted_chiSq_tail_le {n : ℕ} (hn : 0 < n) {T τ : ℝ} (hT_pos : 0 < T)
    (hτ_pos : 0 < τ) (lam Wt : Fin n → ℝ) (hlam : ∀ j : Fin n, 0 ≤ lam j)
    (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hτ_sq_eq : τ ^ 2 * (∑ j : Fin n, lam j / (1 + lam j * T)) =
      T * ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) :
    (Measure.pi fun j : Fin n ↦
        gaussianReal ((T / τ) * Wt j * lam j / (1 + lam j * T))
          (Real.toNNReal (1 + lam j * T)⁻¹)).real
        {y : Fin n → ℝ | 65536 * (n : ℝ) ^ 3 < ∑ j : Fin n, lam j * y j ^ 2} ≤
      1 / (32768 * (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let v : Fin n → ℝ := fun j ↦ (1 + lam j * T)⁻¹
  let vNN : Fin n → ℝ≥0 := fun j ↦ Real.toNNReal (v j)
  let μ : Fin n → ℝ := fun j ↦ (T / τ) * Wt j * lam j / (1 + lam j * T)
  have hv_pos : ∀ j : Fin n, 0 < v j := fun j ↦ inv_pos.mpr (by nlinarith [hlam j])
  have hvNN_coe : ∀ j : Fin n, (vNN j : ℝ) = v j := fun j ↦ Real.coe_toNNReal _ (hv_pos j).le
  let Q : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ gaussianReal (μ j) (vNN j)
  have : IsProbabilityMeasure Q := inferInstance
  have hint_j : ∀ j : Fin n, Integrable (fun y : Fin n → ℝ ↦ lam j * y j ^ 2) Q := fun j ↦ by
    have h1d : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (μ j) (vNN j)) :=
      ((memLp_id_gaussianReal (μ := μ j) (v := vNN j) (2 : ℝ≥0)).integrable_norm_pow
        (by norm_num)).mono' (by fun_prop) (.of_forall fun _ ↦ by simp)
    exact ((measurePreserving_eval (fun j ↦ gaussianReal (μ j) (vNN j))
      j).integrable_comp_of_integrable h1d).const_mul (lam j)
  obtain ⟨hint_S, hint_eq_sum⟩ := integrable_sum_and_integral_sum Finset.univ
    (fun j (y : Fin n → ℝ) ↦ lam j * y j ^ 2) fun j _ ↦ hint_j j
  have hint_Q : ∫ y : Fin n → ℝ, (∑ j : Fin n, lam j * y j ^ 2) ∂Q ≤ 2 * (n : ℝ) ^ 2 := by
    rw [hint_eq_sum]
    have hterm : ∀ j : Fin n, ∫ y : Fin n → ℝ, lam j * y j ^ 2 ∂Q =
        lam j * (μ j ^ 2 + v j) := fun j ↦ by
      rw [integral_const_mul]
      have hev := integral_map (μ := Q) (measurable_pi_apply j).aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
      rw [(measurePreserving_eval (fun j ↦ gaussianReal (μ j) (vNN j)) j).map_eq,
        TauCeti.Probability.integral_sq_gaussianReal (μ j) (vNN j), hvNN_coe j] at hev
      change lam j * (∫ y : Fin n → ℝ, y j ^ 2 ∂Q) = _
      rw [← hev]; ring
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have hlam_le_n : ∀ j : Fin n, lam j ≤ (n : ℝ) := fun j ↦
      hsum ▸ Finset.single_le_sum (fun i _ ↦ hlam i) (Finset.mem_univ j)
    have hμ_sum : ∑ j : Fin n, μ j ^ 2 = T * ∑ j : Fin n, lam j / (1 + lam j * T) := by
      have hrew : ∑ j : Fin n, μ j ^ 2 =
          (T ^ 2 / τ ^ 2) * ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2 := by
        simp only [μ, Finset.mul_sum, div_pow, mul_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hτ_pos.ne')]; nlinarith [hτ_sq_eq]
    have hTD : T * ∑ j : Fin n, lam j / (1 + lam j * T) ≤ (n : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (?_ : _ ≤ (1 : ℝ))).trans_eq
        (by simp)
      have h1p : 0 < 1 + lam j * T := by nlinarith [hlam j]
      rw [show T * (lam j / (1 + lam j * T)) = (lam j * T) / (1 + lam j * T) by ring]
      exact (div_le_one h1p).mpr (by linarith)
    have h1 : ∑ j : Fin n, lam j * μ j ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hm1 := (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlam_le_n j)
        (sq_nonneg (μ j))).trans_eq (Finset.mul_sum Finset.univ _ _).symm
      exact hm1.trans ((mul_le_mul_of_nonneg_left (hμ_sum ▸ hTD) hn_pos.le).trans_eq (sq _).symm)
    have h2 : ∑ j : Fin n, lam j * v j ≤ (n : ℝ) ^ 2 := by
      have hm2 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ mul_le_mul_of_nonneg_left
        (inv_le_one_of_one_le₀ (by nlinarith [hlam j] : 1 ≤ 1 + lam j * T)) (hlam j)
      simp only [mul_one, hsum] at hm2; nlinarith
    linarith
  have hmarkov := (mul_measureReal_ge_le_integral (by fun_prop)
    (fun _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (sq_nonneg _))
    hint_S (65536 * (n : ℝ) ^ 3)).trans hint_Q
  have hmono : Q.real {y : Fin n → ℝ | 65536 * (n : ℝ) ^ 3 < ∑ j : Fin n, lam j * y j ^ 2} ≤
      Q.real {y : Fin n → ℝ | 65536 * (n : ℝ) ^ 3 ≤ ∑ j : Fin n, lam j * y j ^ 2} :=
    measureReal_mono (fun _ (hy : _ < _) ↦ show 65536 * (n : ℝ) ^ 3 ≤ _ from le_of_lt hy)
      (measure_ne_top _ _)
  have hdiv : Q.real {y : Fin n → ℝ | 65536 * (n : ℝ) ^ 3 ≤ ∑ j : Fin n, lam j * y j ^ 2} ≤
      1 / (32768 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc Q.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2} * (32768 * (n : ℝ))
      _ = (65536 * (n : ℝ) ^ 3 * Q.real {y | 65536 * (n : ℝ) ^ 3 ≤ ∑ j, lam j * y j ^ 2}) /
            (2 * (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']; ring
      _ ≤ (2 * (n : ℝ) ^ 2) / (2 * (n : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hmarkov (by positivity)
      _ = 1 := div_self (by positivity)
  exact hmono.trans hdiv

private lemma tail_wt_bound {n : ℕ} (hn_pos : 0 < (n : ℝ)) {η wtNorm : ℝ} (hη : 0 < η)
    (hsmall : η / 20 < wtNorm ^ 2) :
    1 / (32768 * (n : ℝ)) ≤ (1 / η ^ 2) * (wtNorm ^ 4 / (n : ℝ)) := by
  have hwt4 : (η / 20) ^ 2 < wtNorm ^ 4 := by
    simpa [← pow_mul] using sq_lt_sq' (by linarith) hsmall
  have h400 : (400 / η ^ 2) * (η / 20) ^ 2 = 1 := by field_simp [hη.ne']; ring
  have hone : 1 ≤ (400 / η ^ 2) * wtNorm ^ 4 :=
    h400 ▸ mul_le_mul_of_nonneg_left hwt4.le (by positivity)
  have hdiv : 1 / (n : ℝ) ≤ (400 / η ^ 2) * (wtNorm ^ 4 / (n : ℝ)) := by
    simpa [mul_div_assoc] using div_le_div_of_nonneg_right hone hn_pos.le
  calc 1 / (32768 * (n : ℝ))
    _ = (1 / 32768) * (1 / (n : ℝ)) := by ring
    _ ≤ (1 / 32768) * ((400 / η ^ 2) * (wtNorm ^ 4 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ ≤ (1 / η ^ 2) * (wtNorm ^ 4 / (n : ℝ)) := by
        rw [show (1 / 32768 : ℝ) * ((400 / η ^ 2) * (wtNorm ^ 4 / (n : ℝ))) =
          (400 / 32768) * ((1 / η ^ 2) * (wtNorm ^ 4 / (n : ℝ))) by ring]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)

private lemma codewordSuccess_large_wt_both {n : ℕ} {Rstar η T τ : ℝ}
    (hn : 0 < n) (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hη : 0 < η)
    (hT_pos : 0 < T) (hτ_pos : 0 < τ) (hT_lb : 2 * Real.log 2 * Rstar ≤ T)
    (lam Wt : Fin n → ℝ) (hlam : ∀ j : Fin n, 0 ≤ lam j)
    (hsum : ∑ j : Fin n, lam j = (n : ℝ)) (hsmall : η / 20 < ‖Wt‖ ^ 2) (hWt_pos : 0 < ‖Wt‖)
    (hden_pos : 0 < ∑ j : Fin n, lam j / (1 + lam j * T))
    (hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
      T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2)
    (hrate_eq : ∑ j, Real.log (1 + lam j * T) = 2 * (n : ℝ) * Rstar * Real.log 2)
    (hD_eq : (n : ℝ) * rcDistortionVecParam lam Wt T =
      ∑ j : Fin n, Wt j ^ 2 * lam j / (1 + lam j * T)) :
    (0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
          {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
            (n : ℝ) * (rcDistortionVecParam lam Wt T + η)} ∧
        -Real.log 2 * (n : ℝ) * Rstar *
            (1 + codewordSuccessConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ))) ≤
          Real.log ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
            {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
              (n : ℝ) * (rcDistortionVecParam lam Wt T + η)})) ∧
      (0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
          {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
              (n : ℝ) * (rcDistortionVecParam lam Wt T + η) ∧
            ∑ j : Fin n, lam j * y j ^ 2 ≤ 65536 * (n : ℝ) ^ 3} ∧
        -Real.log 2 * (n : ℝ) * Rstar *
            (1 + codewordSuccessNormConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ))) ≤
          Real.log ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
            {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
                (n : ℝ) * (rcDistortionVecParam lam Wt T + η) ∧
              ∑ j : Fin n, lam j * y j ^ 2 ≤ 65536 * (n : ℝ) ^ 3})) := by
  have hn_pos_r : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P₀ := inferInstance
  let D_den := ∑ j : Fin n, lam j / (1 + lam j * T)
  let D_num := ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2
  let Dstar := rcDistortionVecParam lam Wt T
  let E : Set (Fin n → ℝ) :=
    {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤ (n : ℝ) * (Dstar + η)}
  let Enorm : Set (Fin n → ℝ) :=
    {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤ (n : ℝ) * (Dstar + η) ∧
      ∑ j : Fin n, lam j * y j ^ 2 ≤ 65536 * (n : ℝ) ^ 3}
  have hE_meas : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hEnorm_meas : MeasurableSet Enorm := hE_meas.inter <| measurableSet_le
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).pow_const 2)) measurable_const
  let v : Fin n → ℝ := fun j ↦ (1 + lam j * T)⁻¹
  let vNN : Fin n → ℝ≥0 := fun j ↦ Real.toNNReal (v j)
  let μ : Fin n → ℝ := fun j ↦ (T / τ) * Wt j * lam j / (1 + lam j * T)
  have hv_pos : ∀ j : Fin n, 0 < v j := fun j ↦ inv_pos.mpr (by nlinarith [hlam j])
  have hvNN_coe : ∀ j : Fin n, (vNN j : ℝ) = v j := fun j ↦ Real.coe_toNNReal _ (hv_pos j).le
  have hvNN_ne : ∀ j : Fin n, vNN j ≠ 0 := fun j h0 ↦ by
    have := hvNN_coe j; rw [h0, NNReal.coe_zero] at this; linarith [hv_pos j]
  let Q : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ gaussianReal (μ j) (vNN j)
  have : IsProbabilityMeasure Q := inferInstance
  have hkl_fin : klDiv Q P₀ ≠ ∞ :=
    klDiv_pi_gaussianReal_ne_top μ (fun _ ↦ 0) hvNN_ne fun _ ↦ one_ne_zero
  have hkl_eq : (klDiv Q P₀).toReal = (n : ℝ) * Rstar * Real.log 2 := by
    have hraw := toReal_klDiv_pi_gaussianReal μ (fun _ : Fin n ↦ (0 : ℝ))
      hvNN_ne fun _ ↦ one_ne_zero
    change (klDiv Q P₀).toReal = _ at hraw; rw [hraw]
    have hμ_sq_sum : ∑ j : Fin n, μ j ^ 2 = T * D_den := by
      have hrew : ∑ j : Fin n, μ j ^ 2 = (T ^ 2 / τ ^ 2) * D_num := by
        simp only [μ, D_num, Finset.mul_sum, div_pow, mul_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hτ_pos.ne')]; nlinarith [hτ_sq_eq]
    have hv_sum : ∑ j : Fin n, (v j - 1) = -(T * D_den) := by
      simp only [v, D_den, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        field_simp [(by nlinarith [hlam j] : 1 + lam j * T ≠ 0)]; ring
    have htot : ∑ j : Fin n, (Real.log (((1 : ℝ≥0) : ℝ) / (vNN j : ℝ)) +
        ((vNN j : ℝ) + (μ j - 0) ^ 2) / ((1 : ℝ≥0) : ℝ) - 1) =
        (∑ j : Fin n, Real.log (1 + lam j * T)) +
          ((∑ j : Fin n, (v j - 1)) + ∑ j : Fin n, μ j ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [NNReal.coe_one, div_one, sub_zero, hvNN_coe j, v, one_div, inv_inv]; ring
    rw [htot, hv_sum, hμ_sq_sum, hrate_eq]; ring
  let a : Fin n → ℝ := fun j ↦ Wt j / (1 + lam j * T)
  let b : Fin n → ℝ := fun j ↦ τ / √(1 + lam j * T)
  let Zsum : (Fin n → ℝ) → ℝ := fun g ↦
    ∑ j : Fin n, lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j)
  have hab_mean : ∑ j : Fin n, lam j * (a j ^ 2 + b j ^ 2) = (n : ℝ) * Dstar := by
    have hb_sum : ∑ j : Fin n, lam j * b j ^ 2 = T * D_num := by
      rw [← hτ_sq_eq]; simp only [b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (by nlinarith [hlam j] : 0 ≤ 1 + lam j * T)]; ring
    simp_rw [mul_add, Finset.sum_add_distrib]; rw [hb_sum]
    simp only [a, div_pow, D_num, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ ↦ show lam j * (Wt j ^ 2 / (1 + lam j * T) ^ 2) +
        T * (Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) =
        Wt j ^ 2 * lam j / (1 + lam j * T) by
      field_simp [(by nlinarith [hlam j] : 1 + lam j * T ≠ 0)]), hD_eq]
  have hQE_pull : Q.real E = P₀.real {g | Zsum g ≤ (n : ℝ) * η} := by
    change (Measure.pi fun j : Fin n ↦ gaussianReal (μ j) (vNN j)).real E = _
    rw [← pi_gaussianReal_eq_map_affine μ vNN, map_measureReal_apply (by fun_prop) hE_meas]
    congr 1; ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, Zsum]
    have hcoord : ∀ j : Fin n, Wt j - τ * (μ j + √(vNN j : ℝ) * g j) = a j - b j * g j :=
      fun j ↦ by
        rw [hvNN_coe j]; exact tilted_affine_coord_eq hτ_pos.ne' (by nlinarith [hlam j]) rfl
    have hsum_id : ∑ j : Fin n, lam j * (Wt j - τ * (μ j + √(vNN j : ℝ) * g j)) ^ 2 =
        (∑ j : Fin n, lam j * (a j ^ 2 + b j ^ 2)) +
          ∑ j : Fin n, lam j * (b j ^ 2 * (g j ^ 2 - 1) - 2 * a j * b j * g j) := by
      have h1 : ∑ j : Fin n, lam j * (Wt j - τ * (μ j + √(vNN j : ℝ) * g j)) ^ 2 =
          ∑ j : Fin n, lam j * (a j - b j * g j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
      rw [h1, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_id, hab_mean]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hQE_floor : (1 / 8192 : ℝ) ≤ Q.real E := by
    rw [hQE_pull]
    refine le_trans ?_ (measureReal_mono
      (show {g : Fin n → ℝ | Zsum g ≤ 0} ⊆ {g | Zsum g ≤ (n : ℝ) * η} from fun g hg ↦ by
        change Zsum g ≤ 0 at hg; change Zsum g ≤ _
        linarith only [hg, show (0 : ℝ) ≤ (n : ℝ) * η by positivity])
      (measure_ne_top _ _))
    rw [show {g : Fin n → ℝ | Zsum g ≤ 0} = {g | ∑ j : Fin n,
        ((lam j * b j ^ 2) * (g j ^ 2 - 1) - (2 * lam j * a j * b j) * g j) ≤ 0} by
      ext g; simp only [Set.mem_ofPred_eq, Zsum]
      exact iff_of_eq (congrArg (· ≤ 0) (Finset.sum_congr rfl fun _ _ ↦ by ring))]
    exact prob_tilted_quad_sub_mean_le_zero_ge (fun j ↦ mul_nonneg (hlam j) (sq_nonneg _)) _
  obtain ⟨hZ_mem, hZ_mean, hZ_var_eq⟩ := zsum_memLp_mean_var lam a b
  have hvar_bound : Var[Zsum; P₀] ≤ (n : ℝ) * ‖Wt‖ ^ 4 *
      (1 / (2 * (Rstar * Real.log 2) ^ 2) + 1 / (Rstar * Real.log 2)) :=
    hZ_var_eq.trans_le (tilted_variance_algebra hT_pos hτ_pos hT_lb (by positivity) hlam
      hWt_pos hden_pos hτ_sq_eq hrate_eq)
  let cVar : ℝ := (1 / (2 * (Rstar * Real.log 2) ^ 2) + 1 / (Rstar * Real.log 2)) / η ^ 2
  have hcheb : 1 - Q.real E ≤ cVar * (‖Wt‖ ^ 4 / (n : ℝ)) := by
    rw [hQE_pull]
    have hc := measureReal_compl (μ := P₀) (measurableSet_le (by fun_prop : Measurable Zsum)
      (measurable_const (a := (n : ℝ) * η)))
    have hcompl_eq : ({g : Fin n → ℝ | Zsum g ≤ (n : ℝ) * η})ᶜ = {g | (n : ℝ) * η < Zsum g} := by
      ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [probReal_univ, hcompl_eq] at hc; rw [← hc]
    have hch_real : P₀.real {g | (n : ℝ) * η ≤ |Zsum g - P₀[Zsum]|} ≤
        Var[Zsum; P₀] / ((n : ℝ) * η) ^ 2 := by
      rw [measureReal_def,
        ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Zsum P₀) (sq_nonneg _))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq hZ_mem (by positivity))
    refine ((measureReal_mono (show {g : Fin n → ℝ | (n : ℝ) * η < Zsum g} ⊆
        {g | (n : ℝ) * η ≤ |Zsum g - P₀[Zsum]|} from fun g hg ↦ by
      change (n : ℝ) * η < Zsum g at hg; change (n : ℝ) * η ≤ |Zsum g - P₀[Zsum]|
      rw [hZ_mean, sub_zero]; exact le_of_lt hg |>.trans (le_abs_self _))
      (measure_ne_top _ _)).trans
      (hch_real.trans (div_le_div_of_nonneg_right hvar_bound (sq_nonneg _)))).trans_eq ?_
    simp only [cVar]; field_simp [hn_pos_r.ne', hη.ne']
  have hc1 : codewordSuccessConst Rstar η = 400 / (Rstar * η ^ 2) + 4 * 8192 * cVar := by
    rw [codewordSuccessConst_def]; simp only [cVar]; ring
  obtain ⟨hp_pos, hdpi⟩ :=
    log_measureReal_ge_of_klDiv hkl_fin hE_meas (by linarith only [hQE_floor])
  rw [hkl_eq] at hdpi
  have hub_num := kl_ratio_scalar_bound hnR hR hη hsmall (by norm_num : (2 : ℝ) ≤ 8192) hQE_floor
    hcheb (by positivity) (by positivity) (by field_simp [hn_pos_r.ne']) hc1
  rw [neg_div, neg_le] at hdpi
  have hneg_l : -Real.log 2 * (n : ℝ) * Rstar *
      (1 + codewordSuccessConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ))) = -(Real.log 2 * ((n : ℝ) * Rstar) *
      (1 + codewordSuccessConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ)))) := by ring
  let Tail : Set (Fin n → ℝ) := {y | 65536 * (n : ℝ) ^ 3 < ∑ j : Fin n, lam j * y j ^ 2}
  have hQTail := tilted_chiSq_tail_le hn hT_pos hτ_pos lam Wt hlam hsum hτ_sq_eq
  have hcompl_sub : Enormᶜ ⊆ Eᶜ ∪ Tail := fun y hy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Enorm, E, Tail, not_and,
      not_le] at hy ⊢
    by_cases h1 : ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤ (n : ℝ) * (Dstar + η)
    · exact Or.inr (hy h1)
    · exact Or.inl (lt_of_not_ge h1)
  have hQ_compl_le : 1 - Q.real Enorm ≤ (1 - Q.real E) + Q.real Tail := by
    have hc1' := measureReal_compl (μ := Q) hEnorm_meas
    have hc2' := measureReal_compl (μ := Q) hE_meas
    rw [probReal_univ] at hc1' hc2'
    linarith only [hc1', hc2', (measureReal_mono hcompl_sub (measure_ne_top Q _)).trans
      (measureReal_union_le Eᶜ Tail)]
  have hTail_le_one : 1 / (32768 * (n : ℝ)) ≤ 1 / 32768 :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hn_ge1])
  have hQEnorm_floor : (1 / 16384 : ℝ) ≤ Q.real Enorm :=
    by linarith only [hQ_compl_le, hQTail, hTail_le_one, hQE_floor]
  let cVarNorm : ℝ := cVar + 1 / η ^ 2
  have hchebNorm : 1 - Q.real Enorm ≤ cVarNorm * (‖Wt‖ ^ 4 / (n : ℝ)) := by
    calc 1 - Q.real Enorm
      _ ≤ (1 - Q.real E) + Q.real Tail := hQ_compl_le
      _ ≤ cVar * (‖Wt‖ ^ 4 / (n : ℝ)) + (1 / η ^ 2) * (‖Wt‖ ^ 4 / (n : ℝ)) :=
          add_le_add hcheb (hQTail.trans (tail_wt_bound hn_pos_r hη hsmall))
      _ = cVarNorm * (‖Wt‖ ^ 4 / (n : ℝ)) := by simp only [cVarNorm]; ring
  have hc2 : codewordSuccessNormConst Rstar η = 400 / (Rstar * η ^ 2) + 4 * 16384 * cVarNorm := by
    rw [codewordSuccessNormConst_def]; simp only [cVarNorm, cVar]; ring
  obtain ⟨hp_norm_pos, hdpi_norm⟩ :=
    log_measureReal_ge_of_klDiv hkl_fin hEnorm_meas (by linarith only [hQEnorm_floor])
  rw [hkl_eq] at hdpi_norm
  have hub_norm := kl_ratio_scalar_bound hnR hR hη hsmall (by norm_num : (2 : ℝ) ≤ 16384)
    hQEnorm_floor hchebNorm (by positivity) (by positivity) (by field_simp [hn_pos_r.ne']) hc2
  rw [neg_div, neg_le] at hdpi_norm
  have hneg_ln : -Real.log 2 * (n : ℝ) * Rstar *
      (1 + codewordSuccessNormConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ))) =
      -(Real.log 2 * ((n : ℝ) * Rstar) *
        (1 + codewordSuccessNormConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ)))) := by ring
  exact ⟨⟨hp_pos, by rw [hneg_l]; exact neg_le.mp (hdpi.trans hub_num)⟩,
    ⟨hp_norm_pos, by rw [hneg_ln]; exact neg_le.mp (hdpi_norm.trans hub_norm)⟩⟩

private lemma codewordSuccessProb_and_norm_log_ge_of_norm {n : ℕ} {Rstar η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hη : 0 < η)
    (W : EuclideanSpace ℝ (Fin n)) {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hSigma : SigmaX = U * Matrix.diagonal lam * Uᵀ) :
    (0 < codewordSuccessProb W SigmaX lam U Rstar η ∧
        -Real.log 2 * (n : ℝ) * Rstar *
            (1 + codewordSuccessConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))) ≤
          Real.log (codewordSuccessProb W SigmaX lam U Rstar η)) ∧
      (0 < codewordSuccessNormProb W SigmaX lam U Rstar η ∧
        -Real.log 2 * (n : ℝ) * Rstar *
            (1 + codewordSuccessNormConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))) ≤
          Real.log (codewordSuccessNormProb W SigmaX lam U Rstar η)) := by
  have hn_pos_r : 0 < (n : ℝ) := by
    by_contra! hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hR.le]
  have hn : 0 < n := Nat.cast_pos.mp hn_pos_r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Wt : Fin n → ℝ := Uᵀ *ᵥ W.ofLp
  set τ : ℝ := tauVec lam Wt Rstar
  set T : ℝ := rcParamOfRate lam Rstar
  have hpos_sum : 0 < ∑ j : Fin n, lam j := hsum ▸ hn_pos_r
  have hT_pos : 0 < T := rcParamOfRate_pos hn hlam hpos_sum hR
  have hT_lb : 2 * Real.log 2 * Rstar ≤ T := (rcParamOfRate_bounds_of_sum_eq_n hn hlam hsum hR).1
  set P₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have : IsProbabilityMeasure P₀ := inferInstance
  set E : Set (Fin n → ℝ) :=
    {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
      (n : ℝ) * (rcDistortionVecParam lam Wt T + η)}
  set Enorm : Set (Fin n → ℝ) :=
    {y | ∑ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
        (n : ℝ) * (rcDistortionVecParam lam Wt T + η) ∧
      ∑ j : Fin n, lam j * y j ^ 2 ≤ 65536 * (n : ℝ) ^ 3}
  have hcont₁ : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦
      (1 / (n : ℝ)) * quadDistortion (U * Matrix.diagonal lam * Uᵀ) W (τ • c) :=
    continuous_const.mul (continuous_quadDistortion_smul _ W τ)
  have hpull_id : ∀ y : Fin n → ℝ, Uᵀ *ᵥ (τ • WithLp.toLp 2 (U *ᵥ y)).ofLp = τ • y := fun y ↦ by
    change Uᵀ *ᵥ (τ • (U *ᵥ y)) = τ • y
    rw [mulVec_smul, mulVec_mulVec, orthogonalGroup_transpose_mul hU, one_mulVec]
  have hp_eq : codewordSuccessProb W SigmaX lam U Rstar η = P₀.real E := by
    rw [codewordSuccessProb_apply, hSigma, tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU hlam,
      ← map_orthogonal_pi_gaussianReal_eq_stdGaussian hU,
      map_measureReal_apply (by fun_prop) (measurableSet_le hcont₁.measurable measurable_const)]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E,
      quadDistortion_orthogonal_diagonal, rcDistortionVec_def, one_div, inv_mul_le_iff₀ hn_pos_r]
    rw [hpull_id y]; simp only [Pi.smul_apply, smul_eq_mul]; rfl
  have hpn_eq : codewordSuccessNormProb W SigmaX lam U Rstar η = P₀.real Enorm := by
    rw [codewordSuccessNormProb_apply, hSigma, tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU hlam]
    have hcont₂ : Continuous fun c : EuclideanSpace ℝ (Fin n) ↦
        quadDistortion (U * Matrix.diagonal lam * Uᵀ) 0 c := by
      simpa using continuous_quadDistortion_smul (U * Matrix.diagonal lam * Uᵀ) 0 1
    have hmS : MeasurableSet {c : EuclideanSpace ℝ (Fin n) |
        (1 / (n : ℝ)) * quadDistortion (U * Matrix.diagonal lam * Uᵀ) W (τ • c) ≤
          rcDistortionVec lam Wt Rstar + η ∧
        quadDistortion (U * Matrix.diagonal lam * Uᵀ) 0 c ≤ 65536 * (n : ℝ) ^ 3} :=
      (measurableSet_le hcont₁.measurable measurable_const).inter
        (measurableSet_le hcont₂.measurable measurable_const)
    change (stdGaussian (EuclideanSpace ℝ (Fin n))).real _ = _
    rw [← map_orthogonal_pi_gaussianReal_eq_stdGaussian hU,
      map_measureReal_apply (by fun_prop) hmS]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Enorm,
      quadDistortion_orthogonal_diagonal, rcDistortionVec_def, one_div, inv_mul_le_iff₀ hn_pos_r,
      show Uᵀ *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 from mulVec_zero Uᵀ,
      Pi.zero_apply, zero_sub, neg_sq]
    rw [hpull_id y, show Uᵀ *ᵥ (U *ᵥ y) = y from by
      rw [mulVec_mulVec, orthogonalGroup_transpose_mul hU, one_mulVec]]
    simp only [Pi.smul_apply, smul_eq_mul]; rfl
  rw [hp_eq, hpn_eq]
  have hden_pos : 0 < ∑ j : Fin n, lam j / (1 + lam j * T) := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < lam j₀ := by
      by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ ↦ hall j]
    exact lt_of_lt_of_le (div_pos hj₀ (by nlinarith))
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (hlam j) (by nlinarith [hlam j]))
        (Finset.mem_univ j₀))
  set S₀ : (Fin n → ℝ) → ℝ := fun y ↦ ∑ j : Fin n, lam j * y j ^ 2
  have hS₀_half : (1 / 2 : ℝ) ≤ P₀.real {y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)} := by
    have hexp1 : Real.exp (-(1 / 8 : ℝ) * 8) ≤ 1 / 2 := by
      rw [show -(1 / 8 : ℝ) * 8 = -1 by norm_num, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos 1)).mpr
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have htail : P₀.real {y | (n : ℝ) * (1 + 8) < S₀ y} ≤ 1 / 2 :=
      ((measureReal_mono (show {y : Fin n → ℝ | (n : ℝ) * (1 + 8) < S₀ y} ⊆
          {y | (n : ℝ) * (1 + 8) ≤ S₀ y} from fun _ (hy : (n : ℝ) * (1 + 8) < S₀ _) ↦
        le_of_lt hy) (measure_ne_top _ _)).trans
        (measureReal_weighted_chiSq_ge_le hn hlam hsum (by norm_num))).trans hexp1
    have hc0 := measureReal_compl (μ := P₀)
      (measurableSet_le (by fun_prop : Measurable S₀) (measurable_const (a := (n : ℝ) * (1 + 8))))
    have hcompl_S₀ : ({y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)})ᶜ =
        {y | (n : ℝ) * (1 + 8) < S₀ y} := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [probReal_univ, hcompl_S₀] at hc0; rw [hc0] at htail; linarith
  have hhalf_finish : ∀ {A : Set (Fin n → ℝ)}, (1 / 2 : ℝ) ≤ P₀.real A →
      (0 < P₀.real A ∧ -Real.log 2 * (n : ℝ) * Rstar *
        (1 + codewordSuccessConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ))) ≤ Real.log (P₀.real A)) ∧
      (0 < P₀.real A ∧ -Real.log 2 * (n : ℝ) * Rstar *
        (1 + codewordSuccessNormConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ))) ≤ Real.log (P₀.real A)) := by
    intro A hA
    have hlog_ge : -Real.log 2 ≤ Real.log (P₀.real A) := by
      have h := Real.log_le_log (by norm_num) hA; rwa [one_div, Real.log_inv] at h
    have h1 := le_mul_of_one_le_right hlog2_pos.le hnR
    have hc_pos := codewordSuccessConst_pos hR hη
    have hcn_pos := codewordSuccessNormConst_pos hR hη
    have hc_nn : 0 ≤ codewordSuccessConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ)) := by positivity
    have hcn_nn : 0 ≤ codewordSuccessNormConst Rstar η * (‖Wt‖ ^ 4 / (n : ℝ)) := by positivity
    exact ⟨⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩
  have hS₀_le_norm : ∀ y : Fin n → ℝ, S₀ y ≤ (n : ℝ) * (1 + 8) → S₀ y ≤ 65536 * (n : ℝ) ^ 3 :=
    fun y hy ↦ hy.trans (by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_left hn_ge1 hn_pos_r.le])
  have hD_nn : 0 ≤ rcDistortionVecParam lam Wt T := by
    rw [rcDistortionVecParam_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (hlam j)) (by nlinarith [hlam j]))
  rcases eq_or_lt_of_le (tauVec_nonneg lam Wt Rstar) with hτ0 | hτ_pos
  · have hτ_eq := (tauVec_def lam Wt Rstar).symm.trans hτ0.symm
    have hnum0 : T * ∑ j : Fin n, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp hτ_eq with h1 | h2
      · exact (Real.sqrt_eq_zero (mul_nonneg hT_pos.le (Finset.sum_nonneg fun _ _ ↦
          div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))).mp h1
      · exact absurd h2 (Real.sqrt_pos.mpr hden_pos).ne'
    have hsum_num0 := (mul_eq_zero.mp hnum0).resolve_left hT_pos.ne'
    have hall0 : ∀ j : Fin n, lam j * Wt j ^ 2 = 0 := fun j ↦ by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).mp hsum_num0
        j (Finset.mem_univ j)
      have hmul0 := (div_eq_zero_iff.mp hj0).resolve_right (pow_ne_zero 2 (by nlinarith [hlam j]))
      rcases mul_eq_zero.mp hmul0 with hw0 | hl0 <;> simp [sq_eq_zero_iff.mp ‹_›]
    have hτ_z : τ = 0 := hτ0.symm
    have hE_univ : E = Set.univ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, E]
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [hτ_z, zero_mul, sub_zero, hall0 j]]; positivity
    have hEnorm_ge : (1 / 2 : ℝ) ≤ P₀.real Enorm := hS₀_half.trans (measureReal_mono
      (show {y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)} ⊆ Enorm from fun y hy ↦ by
        have hyE : y ∈ E := hE_univ ▸ Set.mem_univ y; exact ⟨hyE, hS₀_le_norm y hy⟩)
      (measure_ne_top _ _))
    exact ⟨(hhalf_finish (hE_univ ▸ by rw [probReal_univ]; norm_num)).1,
      (hhalf_finish hEnorm_ge).2⟩
  · by_cases hsmall : ‖Wt‖ ^ 2 ≤ η / 20
    · have hτ_sq : τ ^ 2 ≤ η / 20 :=
        (sq_le_sq' (by linarith [norm_nonneg Wt]) (tauVec_le_norm hlam Wt Rstar)).trans hsmall
      have hsub_E : {y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)} ⊆ E := fun y hy ↦ by
        simp only [Set.mem_ofPred_eq, S₀, E] at hy ⊢
        have hterm : ∀ j : Fin n, lam j * (Wt j - τ * y j) ^ 2 ≤
            (η / 10) * lam j + (η / 10) * (lam j * y j ^ 2) := fun j ↦ by
          have hWj :=
            (sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm Wt j)).trans hsmall
          have hτy := mul_le_mul_of_nonneg_right hτ_sq (sq_nonneg (y j))
          nlinarith [sq_nonneg (Wt j + τ * y j), hlam j]
        refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]; nlinarith
      have hsub_Enorm : {y : Fin n → ℝ | S₀ y ≤ (n : ℝ) * (1 + 8)} ⊆ Enorm :=
        fun y hy ↦ ⟨hsub_E hy, hS₀_le_norm y hy⟩
      exact ⟨(hhalf_finish (hS₀_half.trans (measureReal_mono hsub_E (measure_ne_top _ _)))).1,
        (hhalf_finish (hS₀_half.trans (measureReal_mono hsub_Enorm (measure_ne_top _ _)))).2⟩
    · push Not at hsmall
      have hWt_pos : 0 < ‖Wt‖ := lt_of_lt_of_le hτ_pos (tauVec_le_norm hlam Wt Rstar)
      have hτ_sq_eq : τ ^ 2 * (∑ j, lam j / (1 + lam j * T)) =
          T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2 := by
        rw [show τ = √(T * ∑ j, Wt j ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) /
            √(∑ j, lam j / (1 + lam j * T)) from tauVec_def lam Wt Rstar, div_pow,
          Real.sq_sqrt (mul_nonneg hT_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity)),
          Real.sq_sqrt hden_pos.le, div_mul_cancel₀ _ hden_pos.ne']
      have hrate_eq : ∑ j : Fin n, Real.log (1 + lam j * T) = 2 * (n : ℝ) * Rstar * Real.log 2 := by
        have hrc := rcRateParam_rcParamOfRate hn hlam hpos_sum hR
        rw [rcRateParam_apply] at hrc; simp_rw [Real.logb, ← Finset.sum_div] at hrc
        field_simp [hn_pos_r.ne', hlog2_pos.ne'] at hrc; linarith
      have hD_eq : (n : ℝ) * rcDistortionVecParam lam Wt T =
          ∑ j : Fin n, Wt j ^ 2 * lam j / (1 + lam j * T) := by
        rw [rcDistortionVecParam_apply, ← mul_assoc, mul_one_div_cancel hn_pos_r.ne', one_mul]
      exact codewordSuccess_large_wt_both hn hnR hR hη hT_pos hτ_pos hT_lb lam Wt hlam hsum
        hsmall hWt_pos hden_pos hτ_sq_eq hrate_eq hD_eq

private lemma rpow_le_of_log2_bound {Rstar C : ℝ} {n : ℕ} (hR : 0 < Rstar) (hC : 0 < C)
    (u : ℝ) (hu : 0 ≤ u) {p : ℝ}
    (hlog : -Real.log 2 * (n : ℝ) * Rstar * (1 + C * u) ≤ Real.log p) :
    -Real.log 2 * (n : ℝ) * Rstar * (1 + C * u) ≤ Real.log p ∧
      -(n : ℝ) * Rstar * (1 + C * u) ≤ Real.log p := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have hexp1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp1
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith)
  exact ⟨hlog, le_trans (by nlinarith [show 0 ≤ (n : ℝ) * Rstar * (1 + C * u) by positivity]) hlog⟩

/-- **Lemma B.2** (general $\|U^\top W\|_\infty$ form,
`random_coding_general.tex`, lines 208–217 & 294). -/
theorem codewordSuccessProb_log_ge_of_norm {n : ℕ} {Rstar η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hη : 0 < η)
    (W : EuclideanSpace ℝ (Fin n)) {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hSigma : SigmaX = U * Matrix.diagonal lam * Uᵀ) :
    0 < codewordSuccessProb W SigmaX lam U Rstar η ∧
      -Real.log 2 * (n : ℝ) * Rstar *
          (1 + codewordSuccessConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))) ≤
        Real.log (codewordSuccessProb W SigmaX lam U Rstar η) ∧
      -(n : ℝ) * Rstar *
          (1 + codewordSuccessConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))) ≤
        Real.log (codewordSuccessProb W SigmaX lam U Rstar η) := by
  have h := (codewordSuccessProb_and_norm_log_ge_of_norm hnR hR hη W hU hlam hsum hSigma).1
  exact ⟨h.1, rpow_le_of_log2_bound hR (codewordSuccessConst_pos hR hη) _ (by positivity) h.2⟩

/-- Norm-bounded single-codeword success log-probability lower bound. -/
theorem codewordSuccessNormProb_log_ge_of_norm {n : ℕ} {Rstar η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hη : 0 < η)
    (W : EuclideanSpace ℝ (Fin n)) {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hSigma : SigmaX = U * Matrix.diagonal lam * Uᵀ) :
    0 < codewordSuccessNormProb W SigmaX lam U Rstar η ∧
      -Real.log 2 * (n : ℝ) * Rstar *
          (1 + codewordSuccessNormConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))) ≤
        Real.log (codewordSuccessNormProb W SigmaX lam U Rstar η) ∧
      -(n : ℝ) * Rstar *
          (1 + codewordSuccessNormConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))) ≤
        Real.log (codewordSuccessNormProb W SigmaX lam U Rstar η) := by
  have h := (codewordSuccessProb_and_norm_log_ge_of_norm hnR hR hη W hU hlam hsum hSigma).2
  exact ⟨h.1, rpow_le_of_log2_bound hR (codewordSuccessNormConst_pos hR hη) _ (by positivity) h.2⟩

private lemma wt_norm_rpow_le {n : ℕ} {α : ℝ} (hn_pos : 0 < (n : ℝ))
    {Wt : Fin n → ℝ} (hnorm : ‖Wt‖ ≤ (n : ℝ) ^ α) :
    ‖Wt‖ ^ 4 / (n : ℝ) ≤ (n : ℝ) ^ (4 * α - 1) := by
  have hrpow : ((n : ℝ) ^ α) ^ 4 / (n : ℝ) = (n : ℝ) ^ (4 * α - 1) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) 4, ← Real.rpow_mul hn_pos.le,
      Real.rpow_sub hn_pos, Real.rpow_one]; ring_nf
  exact hrpow ▸ div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 4) hn_pos.le

/-- **Lemma B.2** (`\label{lem:codeword_success}`, `random_coding_general.tex`). -/
theorem codewordSuccessProb_log_ge {n : ℕ} {α Rstar η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hη : 0 < η)
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) :
    0 < codewordSuccessProb W SigmaX lam U Rstar η ∧
      -Real.log 2 * (n : ℝ) * Rstar * (1 + codewordSuccessConst Rstar η * (n : ℝ) ^ (4 * α - 1)) ≤
        Real.log (codewordSuccessProb W SigmaX lam U Rstar η) ∧
      -(n : ℝ) * Rstar * (1 + codewordSuccessConst Rstar η * (n : ℝ) ^ (4 * α - 1)) ≤
        Real.log (codewordSuccessProb W SigmaX lam U Rstar η) := by
  rcases (isAdmissibleWSigma_iff α W SigmaX U lam).mp hAdm with ⟨hU, hlam, hsum, hSigma, hnorm⟩
  obtain ⟨hp_pos, hlog2_bd, hlog_bd⟩ :=
    codewordSuccessProb_log_ge_of_norm hnR hR hη W hU hlam hsum hSigma
  have hn_pos : 0 < (n : ℝ) := by
    by_contra! hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hR.le]
  have hpow_le := wt_norm_rpow_le hn_pos hnorm
  have hc_pos := codewordSuccessConst_pos hR hη
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hp_pos, le_trans ?_ hlog2_bd, le_trans ?_ hlog_bd⟩
  · nlinarith [mul_le_mul_of_nonneg_left hpow_le
      (show 0 ≤ Real.log 2 * (n : ℝ) * Rstar * codewordSuccessConst Rstar η by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left hpow_le
      (show 0 ≤ (n : ℝ) * Rstar * codewordSuccessConst Rstar η by positivity)]

private lemma measureReal_pi_exists_ge_of_single {n M : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) {p_lb : ℝ}
    (hp : p_lb ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real S) :
    1 - Real.exp (-((M : ℝ) * p_lb)) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | ∃ i : Fin M, C i ∈ S} := by
  set μ₁ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set μM := Measure.pi fun _ : Fin M ↦ μ₁
  set Succ : Set (Fin M → EuclideanSpace ℝ (Fin n)) := {C | ∃ i : Fin M, C i ∈ S}
  have hSucc_meas : MeasurableSet Succ := by
    rw [show Succ = ⋃ i : Fin M, (fun C : Fin M → EuclideanSpace ℝ (Fin n) ↦ C i) ⁻¹' S by
      ext C; simp [Succ]]
    exact MeasurableSet.iUnion fun i ↦ hS.preimage (measurable_pi_apply i)
  have hfail_prob : μM.real Succᶜ = (1 - μ₁.real S) ^ M := by
    rw [show Succᶜ = Set.univ.pi fun _ : Fin M ↦ Sᶜ by ext C; simp [Succ],
      measureReal_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    congr 1; have hc := measureReal_compl (μ := μ₁) hS; rw [probReal_univ] at hc; exact hc
  have h1p_exp : (1 - μ₁.real S) ^ M ≤ Real.exp (-((M : ℝ) * μ₁.real S)) := by
    have hp_le1 : μ₁.real S ≤ 1 := measureReal_le_one
    refine (pow_le_pow_left₀ (a := 1 - μ₁.real S) (b := Real.exp (-(μ₁.real S))) (by linarith)
      (by linarith [Real.add_one_le_exp (-(μ₁.real S))]) M).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_le : Real.exp (-((M : ℝ) * μ₁.real S)) ≤ Real.exp (-((M : ℝ) * p_lb)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg M)))
  have hc := measureReal_compl (μ := μM) hSucc_meas; rw [probReal_univ] at hc
  change 1 - _ ≤ μM.real Succ; linarith

/-- **Lemma B.1** (general $\|U^\top W\|_\infty$ form). -/
theorem codebook_success_prob_ge_of_norm {n M : ℕ} {Rstar ε η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hε : 0 < ε) (hη : 0 < η)
    (hM : (2 : ℝ) ^ ((n : ℝ) * (Rstar + ε)) ≤ (M : ℝ))
    (W : EuclideanSpace ℝ (Fin n)) {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hlam : ∀ j : Fin n, 0 ≤ lam j) (hsum : ∑ j : Fin n, lam j = (n : ℝ))
    (hSigma : SigmaX = U * Matrix.diagonal lam * Uᵀ) :
    1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε *
          (1 - codebookSuccessConst ε Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))))) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | ∃ i : Fin M, (1 / (n : ℝ)) * quadDistortion SigmaX W
            (tauMatrix W SigmaX Rstar • C i) ≤ rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η} := by
  obtain ⟨hp_pos, hlog2_bd, _⟩ :=
    codewordSuccessProb_log_ge_of_norm hnR hR hη W hU hlam hsum hSigma
  set S : Set (EuclideanSpace ℝ (Fin n)) := {c | (1 / (n : ℝ)) * quadDistortion SigmaX W
    (tauMatrix W SigmaX Rstar • c) ≤ rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η}
  have hS_meas : MeasurableSet S := measurableSet_le
    (continuous_const.mul (continuous_quadDistortion_smul SigmaX W _)).measurable measurable_const
  set q := (2 : ℝ) ^ ((n : ℝ) * ε *
    (1 - codebookSuccessConst ε Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))))
  have hp_lb : (2 : ℝ) ^ (-(n : ℝ) * Rstar *
      (1 + codewordSuccessConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ)))) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real S := by
    rw [show (stdGaussian (EuclideanSpace ℝ (Fin n))).real S =
        codewordSuccessProb W SigmaX lam U Rstar η from rfl,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hp_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hMp_ge : q ≤ (M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
      (1 + codewordSuccessConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ)))) := by
    rw [show q = (2 : ℝ) ^ ((n : ℝ) * (Rstar + ε)) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
        (1 + codewordSuccessConst Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ)))) by
      simp only [q, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
      rw [codebookSuccessConst_def]; field_simp [hε.ne']; ring]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  exact (by linarith [Real.exp_le_exp.mpr (neg_le_neg hMp_ge)] :
    1 - Real.exp (-q) ≤ 1 - Real.exp (-((M : ℝ) * _))).trans
      (measureReal_pi_exists_ge_of_single hS_meas hp_lb)

/-- **Lemma B.1** (Gaussian Book Success,
`random_coding_general.tex`). -/
theorem codebook_success_prob_ge {n M : ℕ} {α Rstar ε η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hε : 0 < ε) (hη : 0 < η)
    (hM : (2 : ℝ) ^ ((n : ℝ) * (Rstar + ε)) ≤ (M : ℝ))
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) :
    1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε *
          (1 - codebookSuccessConst ε Rstar η * (n : ℝ) ^ (4 * α - 1)))) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | (1 / (n : ℝ)) * codebookMinDistortion
            (Finset.univ.image fun i : Fin M ↦ tauMatrix W SigmaX Rstar • C i) SigmaX W ≤
          rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η} := by
  rcases (isAdmissibleWSigma_iff α W SigmaX U lam).mp hAdm with ⟨hU, hlam, hsum, hSigma, hnorm⟩
  have hn_pos : 0 < (n : ℝ) := by
    by_contra! hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hR.le]
  have hpow_le := wt_norm_rpow_le hn_pos hnorm
  have hc_pos := codebookSuccessConst_pos hε hR hη
  have hexp_mono : (2 : ℝ) ^ ((n : ℝ) * ε *
      (1 - codebookSuccessConst ε Rstar η * (n : ℝ) ^ (4 * α - 1))) ≤
      (2 : ℝ) ^ ((n : ℝ) * ε *
        (1 - codebookSuccessConst ε Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hm := mul_le_mul_of_nonneg_left hpow_le
        (show 0 ≤ (n : ℝ) * ε * codebookSuccessConst ε Rstar η by positivity)
      nlinarith)
  have h1 : 1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε *
      (1 - codebookSuccessConst ε Rstar η * (n : ℝ) ^ (4 * α - 1)))) ≤
      1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε *
        (1 - codebookSuccessConst ε Rstar η * (‖Uᵀ *ᵥ W.ofLp‖ ^ 4 / (n : ℝ))))) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hexp_mono)]
  refine (h1.trans (codebook_success_prob_ge_of_norm hnR hR hε hη hM W hU hlam hsum hSigma)).trans
    (measureReal_mono (fun C ⟨i₀, hi₀⟩ ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hi₀ ⊢
  exact (mul_le_mul_of_nonneg_left (codebookMinDistortion_le_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)) SigmaX W) (by positivity)).trans hi₀

/-- Raw codebook-size form of norm-bounded Gaussian codebook success (for polynomial $\tau$-grid
overhead in Theorem B.1). -/
theorem codebook_success_norm_prob_ge_raw {n M : ℕ} {α Rstar η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hη : 0 < η)
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) :
    1 - Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
          (1 + codewordSuccessNormConst Rstar η * (n : ℝ) ^ (4 * α - 1))))) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | ∃ i : Fin M,
          (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • C i) ≤
            rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
          quadDistortion SigmaX 0 (C i) ≤ 65536 * (n : ℝ) ^ 3} := by
  rcases (isAdmissibleWSigma_iff α W SigmaX U lam).mp hAdm with ⟨hU, hlam, hsum, hSigma, hnorm⟩
  obtain ⟨hp_pos, hlog2_bd, _⟩ :=
    codewordSuccessNormProb_log_ge_of_norm hnR hR hη W hU hlam hsum hSigma
  have hn_pos : 0 < (n : ℝ) := by
    by_contra! hle; linarith [mul_nonpos_of_nonneg_of_nonpos hR.le hle]
  have hpow_le := wt_norm_rpow_le hn_pos hnorm
  have hcn_pos := codewordSuccessNormConst_pos hR hη
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set S : Set (EuclideanSpace ℝ (Fin n)) :=
    {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
        rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
      quadDistortion SigmaX 0 c ≤ 65536 * (n : ℝ) ^ 3}
  have hS_meas : MeasurableSet S := by
    rw [show S =
        {c | (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • c) ≤
          rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η} ∩
        {c | quadDistortion SigmaX 0 c ≤ 65536 * (n : ℝ) ^ 3} from rfl]
    exact (measurableSet_le
      (continuous_const.mul (continuous_quadDistortion_smul SigmaX W _)).measurable
      measurable_const).inter (measurableSet_le
        (by simpa using (continuous_quadDistortion_smul SigmaX 0 1).measurable) measurable_const)
  have hp_lb : (2 : ℝ) ^ (-(n : ℝ) * Rstar *
      (1 + codewordSuccessNormConst Rstar η * (n : ℝ) ^ (4 * α - 1))) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real S := by
    rw [show (stdGaussian (EuclideanSpace ℝ (Fin n))).real S =
        codewordSuccessNormProb W SigmaX lam U Rstar η from rfl,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hp_pos]
    refine Real.exp_le_exp.mpr (le_trans ?_ hlog2_bd)
    nlinarith [mul_le_mul_of_nonneg_left hpow_le
      (show 0 ≤ Real.log 2 * (n : ℝ) * Rstar * codewordSuccessNormConst Rstar η by positivity)]
  exact measureReal_pi_exists_ge_of_single hS_meas hp_lb

/-- Rate-bounded form of norm-bounded Gaussian codebook success. -/
theorem codebook_success_norm_prob_ge {n M : ℕ} {α Rstar ε η : ℝ}
    (hnR : 1 ≤ (n : ℝ) * Rstar) (hR : 0 < Rstar) (hε : 0 < ε) (hη : 0 < η)
    (hM : (2 : ℝ) ^ ((n : ℝ) * (Rstar + ε)) ≤ (M : ℝ))
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) :
    1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε *
          (1 - codebookSuccessNormConst ε Rstar η * (n : ℝ) ^ (4 * α - 1)))) ≤
      (Measure.pi fun _ : Fin M ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {C | ∃ i : Fin M,
          (1 / (n : ℝ)) * quadDistortion SigmaX W (tauMatrix W SigmaX Rstar • C i) ≤
            rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + η ∧
          quadDistortion SigmaX 0 (C i) ≤ 65536 * (n : ℝ) ^ 3} := by
  have hMp_ge : (2 : ℝ) ^ ((n : ℝ) * ε *
      (1 - codebookSuccessNormConst ε Rstar η * (n : ℝ) ^ (4 * α - 1))) ≤
      (M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
        (1 + codewordSuccessNormConst Rstar η * (n : ℝ) ^ (4 * α - 1))) := by
    rw [show (n : ℝ) * ε * (1 - codebookSuccessNormConst ε Rstar η * (n : ℝ) ^ (4 * α - 1)) =
        (n : ℝ) * (Rstar + ε) + -(n : ℝ) * Rstar *
          (1 + codewordSuccessNormConst Rstar η * (n : ℝ) ^ (4 * α - 1)) by
        rw [codebookSuccessNormConst_def]; field_simp [hε.ne']; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have h1 : 1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * ε *
      (1 - codebookSuccessNormConst ε Rstar η * (n : ℝ) ^ (4 * α - 1)))) ≤
      1 - Real.exp (-((M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
        (1 + codewordSuccessNormConst Rstar η * (n : ℝ) ^ (4 * α - 1))))) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hMp_ge)]
  exact h1.trans (codebook_success_norm_prob_ge_raw hnR hR hη hAdm)

end Papers.arxiv_2602_05790
