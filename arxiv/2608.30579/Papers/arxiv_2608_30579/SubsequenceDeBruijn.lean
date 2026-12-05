module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.ConditionalFisherConvergence
public import Papers.arxiv_2608_30579.GaussianSmoothCondCLT
public import Papers.arxiv_2608_30579.NormSumTailMoment

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Conditional de Bruijn–Tonelli Identity and Dyadic Subsequence Convergence

Joint measurability of Gaussian-smoothed Fisher information, Tonelli decomposition of conditional
differential entropy into smoothed entropy minus an integrated Fisher integral (Section 4 Eqs.
(4.7), (4.21)), and convergence along dyadic subsequences $2^m n_0$ via Proposition 3.2,
Eq. (4.20), and dominated convergence (`arXiv:2608.30579v1`, Section 4).

## Main declarations

- `Papers.«arxiv-2608.30579».integrable_variance_piNormSumKernel`,
  `Papers.«arxiv-2608.30579».condVariance_piNormSumKernel_eq`: conditional variance integrability
  and invariance on the product kernel `piNormSumKernel κ n`.
- `Papers.«arxiv-2608.30579».condDiffEntropy_piNormSumKernel_eq_smoothed_sub_lintegral`:
  conditional de Bruijn–Tonelli identity linking `condDiffEntropy (piNormSumKernel κ k)` to
  `smoothedPiNormSumKernel κ k 1` and the `t ∈ (0, 1)` Fisher integral.
- `Papers.«arxiv-2608.30579».tendsto_integral_gaussianSmoothedFisherInfo_dyadic`:
  dyadic smoothed Fisher convergence `𝔼[J(W_{2^m n₀} + √t G | η_{2^m n₀})] → (σ² + t)⁻¹`.
- `Papers.«arxiv-2608.30579».tendsto_condDiffEntropy_piNormSumKernel_dyadic`:
  dyadic conditional differential entropy convergence along `2^m n₀` via dominated convergence.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 4 (`\label{sec:proof}`), Eqs. (4.6)–(4.22), lines 480–582.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Joint measurability and conditional de Bruijn–Tonelli identity -/

section ConditionalDeBruijnTonelli

private lemma gaussianPDFReal_eq_formula (x t z : ℝ) :
    gaussianPDFReal x t.toNNReal z =
      (Real.sqrt (2 * Real.pi * (t.toNNReal : ℝ)))⁻¹ *
        Real.exp (-(z - x) ^ 2 / (2 * (t.toNNReal : ℝ))) := by
  rw [gaussianPDFReal_def]

private noncomputable def gaussianSmoothedFisherInfoJoint {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) (p : 𝓨 × ℝ) : ℝ :=
  let g : (𝓨 × ℝ × ℝ) → ℝ := fun q ↦ ∫ x, gaussianPDFReal x q.2.2.toNNReal q.2.1 ∂(κ q.1)
  let d : (𝓨 × ℝ × ℝ) → ℝ :=
    fun q ↦ ∫ x, (x - q.2.1) / q.2.2 * gaussianPDFReal x q.2.2.toNNReal q.2.1 ∂(κ q.1)
  ∫ z, (d (p.1, z, p.2)) ^ 2 / g (p.1, z, p.2)

private lemma measurable_gaussianSmoothedFisherInfoJoint {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] :
    Measurable (gaussianSmoothedFisherInfoJoint κ) := by
  let κ' : Kernel (𝓨 × ℝ × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have _ : IsMarkovKernel κ' := inferInstance
  have hpdf_sm : StronglyMeasurable (Function.uncurry fun (q : 𝓨 × ℝ × ℝ) (x : ℝ) ↦
      gaussianPDFReal x q.2.2.toNNReal q.2.1) := by
    have heq : (Function.uncurry fun (q : 𝓨 × ℝ × ℝ) (x : ℝ) ↦
          gaussianPDFReal x q.2.2.toNNReal q.2.1) =
        fun r : (𝓨 × ℝ × ℝ) × ℝ ↦
          (Real.sqrt (2 * Real.pi * (r.1.2.2.toNNReal : ℝ)))⁻¹ *
            Real.exp (-(r.1.2.1 - r.2) ^ 2 / (2 * (r.1.2.2.toNNReal : ℝ))) := by
      ext ⟨q, x⟩; exact gaussianPDFReal_eq_formula x q.2.2 q.2.1
    rw [heq]
    have hnn : Measurable (fun r : (𝓨 × ℝ × ℝ) × ℝ ↦ (r.1.2.2.toNNReal : ℝ)) := by fun_prop
    exact (Measurable.mul
      (Measurable.inv (Real.continuous_sqrt.measurable.comp (measurable_const.mul hnn)))
      (Real.measurable_exp.comp (((((measurable_fst.comp (measurable_snd.comp measurable_fst)).sub
        measurable_snd).pow_const 2).neg).div (measurable_const.mul hnn)))).stronglyMeasurable
  have hg_m : Measurable (fun q : 𝓨 × ℝ × ℝ ↦
      ∫ x, gaussianPDFReal x q.2.2.toNNReal q.2.1 ∂(κ q.1)) :=
    (hpdf_sm.integral_kernel_prod_right (κ := κ')).measurable
  have hscore_sm : StronglyMeasurable (Function.uncurry fun (q : 𝓨 × ℝ × ℝ) (x : ℝ) ↦
      (x - q.2.1) / q.2.2 * gaussianPDFReal x q.2.2.toNNReal q.2.1) := by
    have h1 : Measurable (fun r : (𝓨 × ℝ × ℝ) × ℝ ↦
        (r.2 - r.1.2.1) / r.1.2.2) := by fun_prop
    exact h1.stronglyMeasurable.mul hpdf_sm
  have hd_m : Measurable (fun q : 𝓨 × ℝ × ℝ ↦
      ∫ x, (x - q.2.1) / q.2.2 * gaussianPDFReal x q.2.2.toNNReal q.2.1 ∂(κ q.1)) :=
    (hscore_sm.integral_kernel_prod_right (κ := κ')).measurable
  let φ : (𝓨 × ℝ) × ℝ → 𝓨 × ℝ × ℝ := fun r ↦ (r.1.1, r.2, r.1.2)
  have hφ : Measurable φ :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hkern_sm : StronglyMeasurable (Function.uncurry fun (p : 𝓨 × ℝ) (z : ℝ) ↦
      (∫ x, (x - z) / p.2 * gaussianPDFReal x p.2.toNNReal z ∂(κ p.1)) ^ 2 /
        (∫ x, gaussianPDFReal x p.2.toNNReal z ∂(κ p.1))) :=
    (((hd_m.comp hφ).pow_const 2).div (hg_m.comp hφ)).stronglyMeasurable
  exact (hkern_sm.integral_kernel_prod_right (κ := Kernel.const (𝓨 × ℝ) volume)).measurable

private lemma gaussianSmoothedFisherInfoJoint_eq_of_pos {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] (y : 𝓨) {t : ℝ} (ht : 0 < t) :
    gaussianSmoothedFisherInfoJoint κ (y, t) = gaussianSmoothedFisherInfo (κ y) t := by
  rw [gaussianSmoothedFisherInfoJoint, gaussianSmoothedFisherInfo_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [deriv_gaussianSmoothedPDF (κ y) ht z, gaussianSmoothedPDF_def]

private lemma measurable_integral_gaussianSmoothedFisherInfo {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] (ν : Measure 𝓨) [IsProbabilityMeasure ν] :
    Measurable (fun t : ℝ ↦
      if 0 < t then ∫ y, gaussianSmoothedFisherInfo (κ y) t ∂ν else 0) := by
  have hm_int : Measurable (fun t : ℝ ↦ ∫ y, gaussianSmoothedFisherInfoJoint κ (y, t) ∂ν) := by
    have hsm : StronglyMeasurable (Function.uncurry fun (t : ℝ) (y : 𝓨) ↦
        gaussianSmoothedFisherInfoJoint κ (y, t)) :=
      ((measurable_gaussianSmoothedFisherInfoJoint κ).comp measurable_swap).stronglyMeasurable
    exact (hsm.integral_kernel_prod_right (κ := Kernel.const ℝ ν)).measurable
  have heq : (fun t : ℝ ↦ if 0 < t then ∫ y, gaussianSmoothedFisherInfo (κ y) t ∂ν else 0) =
      fun t : ℝ ↦ if 0 < t then ∫ y, gaussianSmoothedFisherInfoJoint κ (y, t) ∂ν else 0 := by
    ext t; split_ifs with ht
    · exact integral_congr_ae (ae_of_all _ fun y ↦
        (gaussianSmoothedFisherInfoJoint_eq_of_pos κ y ht).symm)
    · rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) hm_int measurable_const

/-- Integrability of `y ↦ Var[id; piNormSumKernel κ n y]` under `νPi ν₀ n` when `n ≥ 1`. -/
lemma integrable_variance_piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun y : Fin n → 𝓨 ↦ Var[id; piNormSumKernel κ n y]) (νPi ν₀ n) := by
  have h2_pi : ∀ᵐ y : Fin n → 𝓨 ∂(νPi ν₀ n), ∀ i : Fin n, MemLp id 2 (κ (y i)) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).quasiMeasurePreserving.ae h2
  have hae : (fun y : Fin n → 𝓨 ↦ Var[id; piNormSumKernel κ n y]) =ᵐ[νPi ν₀ n]
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Var[id; κ (y i)] := by
    filter_upwards [h2_pi] with y hy
    rw [piNormSumKernel_apply, variance_id_map (by fun_prop)]
    change Var[fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i;
        Measure.pi fun i : Fin n ↦ κ (y i)] = _
    rw [variance_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    congr 1
    simpa [Finset.sum_fn] using variance_sum_pi (μ := fun i : Fin n ↦ κ (y i))
      (X := fun _ : Fin n ↦ id) hy
  have hint_sum : Integrable (fun y : Fin n → 𝓨 ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, Var[id; κ (y i)]) (νPi ν₀ n) := by
    have _ := hn
    rw [νPi_def]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).integrable_comp_of_integrable
        hvar_int).const_mul _
  exact hint_sum.congr hae.symm

/-- Conditional variance invariance for `piNormSumKernel κ n` under `νPi ν₀ n` when `n ≥ 1`. -/
lemma condVariance_piNormSumKernel_eq {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    {n : ℕ} (hn : 1 ≤ n) :
    condVariance (piNormSumKernel κ n) (νPi ν₀ n) = condVariance κ ν₀ := by
  have h2_pi : ∀ᵐ y : Fin n → 𝓨 ∂(νPi ν₀ n), ∀ i : Fin n, MemLp id 2 (κ (y i)) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).quasiMeasurePreserving.ae h2
  have hae : (fun y : Fin n → 𝓨 ↦ Var[id; piNormSumKernel κ n y]) =ᵐ[νPi ν₀ n]
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Var[id; κ (y i)] := by
    filter_upwards [h2_pi] with y hy
    rw [piNormSumKernel_apply, variance_id_map (by fun_prop)]
    change Var[fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i;
        Measure.pi fun i : Fin n ↦ κ (y i)] = _
    rw [variance_const_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    congr 1
    simpa [Finset.sum_fn] using variance_sum_pi (μ := fun i : Fin n ↦ κ (y i))
      (X := fun _ : Fin n ↦ id) hy
  have hint_i (i : Fin n) : Integrable (fun y : Fin n → 𝓨 ↦ Var[id; κ (y i)])
      (Measure.pi fun _ : Fin n ↦ ν₀) :=
    (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).integrable_comp_of_integrable hvar_int
  rw [condVariance_def, integral_congr_ae hae, integral_const_mul, νPi_def,
    integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hterm (i : Fin n) : ∫ y : Fin n → 𝓨, Var[id; κ (y i)] ∂(Measure.pi fun _ : Fin n ↦ ν₀) =
      condVariance κ ν₀ := by
    have hmap := (measurePreserving_eval (fun _ : Fin n ↦ ν₀) i).map_eq
    rw [condVariance_def]
    conv_rhs => rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (by rw [hmap]; exact hvar_int.aestronglyMeasurable)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

private lemma integrable_variance_smoothedPiNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun y : Fin n → 𝓨 ↦ Var[id; smoothedPiNormSumKernel κ n t y]) (νPi ν₀ n) := by
  have hae : (fun y : Fin n → 𝓨 ↦ Var[id; smoothedPiNormSumKernel κ n t y]) =ᵐ[νPi ν₀ n]
      fun y ↦ Var[id; piNormSumKernel κ n y] + t := by
    filter_upwards [ae_memLp_id_two_piNormSumKernel κ h2 n] with y hy
    rw [smoothedPiNormSumKernel_apply, variance_id_conv_gaussianReal_eq hy ht]
  exact ((integrable_variance_piNormSumKernel κ h2 hvar_int hn).add
    (integrable_const t)).congr hae.symm

private lemma condVariance_smoothedPiNormSumKernel_eq {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    condVariance (smoothedPiNormSumKernel κ n t) (νPi ν₀ n) = condVariance κ ν₀ + t := by
  have hae : (fun y : Fin n → 𝓨 ↦ Var[id; smoothedPiNormSumKernel κ n t y]) =ᵐ[νPi ν₀ n]
      fun y ↦ Var[id; piNormSumKernel κ n y] + t := by
    filter_upwards [ae_memLp_id_two_piNormSumKernel κ h2 n] with y hy
    rw [smoothedPiNormSumKernel_apply, variance_id_conv_gaussianReal_eq hy ht]
  rw [condVariance_def, integral_congr_ae hae,
    integral_add (integrable_variance_piNormSumKernel κ h2 hvar_int hn) (integrable_const t),
    integral_const, probReal_univ, one_smul, ← condVariance_def,
    condVariance_piNormSumKernel_eq κ h2 hvar_int hn]

private lemma condDiffEntropy_smoothedPiNormSumKernel_finite {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    ⊥ < condDiffEntropy (smoothedPiNormSumKernel κ n t) (νPi ν₀ n) ∧
      condDiffEntropy (smoothedPiNormSumKernel κ n t) (νPi ν₀ n) < ⊤ := by
  let κ_s := smoothedPiNormSumKernel κ n t
  let κ₀ := piNormSumKernel κ n
  let ν := νPi ν₀ n
  have h2_0 := ae_memLp_id_two_piNormSumKernel κ h2 n
  have h2_s : ∀ᵐ y ∂ν, MemLp id 2 (κ_s y) := by
    filter_upwards [h2_0] with y hy
    rw [smoothedPiNormSumKernel_apply]; exact memLp_id_two_conv_gaussianReal hy t.toNNReal
  have hvar_0 := integrable_variance_piNormSumKernel κ h2 hvar_int hn
  have hvar_s := integrable_variance_smoothedPiNormSumKernel κ h2 hvar_int ht hn
  have hlow_ae : ∀ᵐ y ∂ν,
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ₀ y] + t)) -
        Var[id; κ₀ y] / (2 * t) : ℝ) : EReal) ≤ diffEntropy (κ_s y) := by
    filter_upwards [h2_0] with y hy₀
    rw [smoothedPiNormSumKernel_apply, diffEntropy_conv_gaussianReal_eq_gaussian_sub_klDiv hy₀ ht]
    have hkl_le := klDiv_conv_gaussianReal_add_le hy₀ ht
    have hkl_ne : klDiv (κ₀ y ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂(κ₀ y)) (Var[id; κ₀ y] + t).toNNReal) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
    rw [← EReal.coe_ennreal_toReal hkl_ne, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hto : (klDiv (κ₀ y ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂(κ₀ y)) (Var[id; κ₀ y] + t).toNNReal)).toReal ≤
        Var[id; κ₀ y] / (2 * t) :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) hkl_le
    linarith
  have hlog_int : Integrable (fun y ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ₀ y] + t))) ν := by
    have hlt_bd (y : Fin n → 𝓨) :
        |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ₀ y] + t))| ≤
          2⁻¹ * (|Real.log (2 * Real.pi * Real.exp 1)| + |Real.log t| +
            t⁻¹ * Var[id; κ₀ y]) := by
      have hv_nn := variance_nonneg id (κ₀ y)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
        Real.log_mul (by positivity) (by positivity)]
      have hlog_bd : |Real.log (Var[id; κ₀ y] + t)| ≤ |Real.log t| + t⁻¹ * Var[id; κ₀ y] := by
        have h1 : Real.log t ≤ Real.log (Var[id; κ₀ y] + t) :=
          Real.log_le_log ht (by linarith)
        have h2' : Real.log (Var[id; κ₀ y] + t) ≤ Real.log t + t⁻¹ * Var[id; κ₀ y] := by
          have hdiv := Real.log_le_sub_one_of_pos (by positivity : 0 < (Var[id; κ₀ y] + t) / t)
          rw [Real.log_div (by positivity) ht.ne'] at hdiv
          have heq : (Var[id; κ₀ y] + t) / t - 1 = t⁻¹ * Var[id; κ₀ y] := by
            field_simp [ht.ne']; ring
          linarith
        rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log t), le_abs_self (Real.log t)]
      rw [add_assoc]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add le_rfl hlog_bd)) (by positivity)
    refine (((integrable_const (|Real.log (2 * Real.pi * Real.exp 1)| + |Real.log t|)).add
      (hvar_0.const_mul t⁻¹)).const_mul 2⁻¹).mono'
      ((Real.measurable_log.comp (measurable_const.mul
        ((measurable_condVariance κ₀).add measurable_const))).const_mul
          2⁻¹).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hlt_bd y)
  have hint_low : Integrable (fun y ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ₀ y] + t)) -
        Var[id; κ₀ y] / (2 * t)) ν :=
    hlog_int.sub (hvar_0.div_const (2 * t))
  have hbot : ⊥ < condDiffEntropy κ_s ν := by
    have hcoe : ⊥ < ((∫ y, (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ₀ y] + t)) -
        Var[id; κ₀ y] / (2 * t)) ∂ν : ℝ) : EReal) := EReal.bot_lt_coe _
    rw [← erealExpect_coe_of_integrable hint_low] at hcoe
    refine hcoe.trans_le ?_
    rw [condDiffEntropy_def]
    exact erealExpect_mono_ae hlow_ae
  have htop : condDiffEntropy κ_s ν < ⊤ := by
    have hnn : 0 ≤ condVariance κ ν₀ := by
      rw [condVariance_def]; exact integral_nonneg fun _ ↦ variance_nonneg _ _
    have hσ_pos : 0 < condVariance κ_s ν := by
      rw [condVariance_smoothedPiNormSumKernel_eq κ h2 hvar_int ht hn]; linarith
    exact (condDiffEntropy_le_log_condVariance κ_s h2_s hvar_s hσ_pos).trans_lt (EReal.coe_lt_top _)
  exact ⟨hbot, htop⟩

private lemma toENNReal_neg_coe_ennreal (z : ℝ≥0∞) : (-((z : ℝ≥0∞) : EReal)).toENNReal = 0 := by
  rcases eq_or_ne z ∞ with rfl | hz
  · simp
  · rw [← EReal.coe_ennreal_toReal hz, ← EReal.coe_neg, EReal.toENNReal_eq_zero_iff]
    exact EReal.coe_nonpos.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)

private lemma toENNReal_neg_neg_coe_ennreal (z : ℝ≥0∞) :
    (-(-((z : ℝ≥0∞) : EReal))).toENNReal = z := by
  rw [neg_neg]
  rcases eq_or_ne z ∞ with rfl | hz
  · simp
  · rw [← EReal.coe_ennreal_toReal hz]
    rcases (ENNReal.toReal_nonneg : 0 ≤ z.toReal).eq_or_lt with h0 | hpos
    · rw [← h0, EReal.coe_zero, EReal.toENNReal_zero, ← ENNReal.ofReal_toReal hz, ← h0,
        ENNReal.ofReal_zero]
    · conv_lhs => rw [← Real.coe_toNNReal _ hpos.le, ← EReal.coe_nnreal_eq_coe_real]
      rw [EReal.toENNReal_coe, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hpos.le,
        ENNReal.ofReal_toReal hz]

/-- Conditional de Bruijn–Tonelli identity (Section 4, Eqs. (4.7) and (4.21)):
expresses `condDiffEntropy (piNormSumKernel κ k) (νPi ν₀ k)` in `EReal` as the finite smoothed
entropy minus `2⁻¹` times the `(0, 1)` `lintegral` of expected smoothed conditional Fisher info. -/
theorem condDiffEntropy_piNormSumKernel_eq_smoothed_sub_lintegral {𝓨 : Type*}
    [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨}
    [IsProbabilityMeasure ν₀] (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y))
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀) {k : ℕ} (hk : 1 ≤ k) :
    condDiffEntropy (piNormSumKernel κ k) (νPi ν₀ k) =
      condDiffEntropy (smoothedPiNormSumKernel κ k 1) (νPi ν₀ k) -
        (((2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (∫ y : Fin k → 𝓨,
            gaussianSmoothedFisherInfo (piNormSumKernel κ k y) t ∂(νPi ν₀ k)) : ℝ≥0∞) : EReal) := by
  let κ_k := piNormSumKernel κ k
  let κ_s := smoothedPiNormSumKernel κ k 1
  let ν := νPi ν₀ k
  have h2_k := ae_memLp_id_two_piNormSumKernel κ h2 k
  have h2_s : ∀ᵐ y ∂ν, MemLp id 2 (κ_s y) := by
    filter_upwards [h2_k] with y hy
    rw [smoothedPiNormSumKernel_apply]; exact memLp_id_two_conv_gaussianReal hy (1 : ℝ).toNNReal
  have hvar_s := integrable_variance_smoothedPiNormSumKernel κ h2 hvar_int one_pos hk
  have hpos_1 : ∫⁻ y, (diffEntropy (κ_s y)).toENNReal ∂ν < ∞ :=
    lintegral_diffEntropy_toENNReal_lt_top κ_s h2_s hvar_s
  let F_pos := gaussianSmoothedFisherInfoJoint κ_k
  have hF_m : Measurable F_pos := measurable_gaussianSmoothedFisherInfoJoint κ_k
  let I : (Fin k → 𝓨) → ℝ≥0∞ := fun y ↦
    (2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (F_pos (y, t))
  have hI_m : Measurable I := by
    refine Measurable.const_mul ?_ (2⁻¹ : ℝ≥0∞)
    have hjoint : Measurable (fun q : (Fin k → 𝓨) × ℝ ↦ ENNReal.ofReal (F_pos q)) :=
      hF_m.ennreal_ofReal
    exact hjoint.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
  let f₁ : (Fin k → 𝓨) → EReal := fun y ↦ diffEntropy (κ_s y)
  let f₂ : (Fin k → 𝓨) → EReal := fun y ↦ -((I y : ℝ≥0∞) : EReal)
  have hf₁_m : AEMeasurable f₁ ν := aemeasurable_diffEntropy_kernel κ_s h2_s
  have hf₂_m : AEMeasurable f₂ ν :=
    (continuous_neg.measurable.comp (continuous_coe_ennreal_ereal.measurable.comp
      hI_m)).aemeasurable
  have hpos_2 : ∫⁻ y, (f₂ y).toENNReal ∂ν < ∞ := by
    have h0 : ∀ y, (f₂ y).toENNReal = 0 := fun y ↦ toENNReal_neg_coe_ennreal (I y)
    simp only [h0, lintegral_zero]; exact ENNReal.zero_lt_top
  have hae_sum : (fun y ↦ diffEntropy (κ_k y)) =ᵐ[ν] fun y ↦ f₁ y + f₂ y := by
    filter_upwards [h2_k] with y hy
    rw [diffEntropy_eq_conv_gaussianReal_sub_lintegral_fisherInfo hy one_pos,
      ← smoothedPiNormSumKernel_apply κ k 1 y, sub_eq_add_neg]
    dsimp only [f₁, f₂, I]
    refine congrArg (fun z : ℝ≥0∞ ↦
      diffEntropy (κ_s y) + -(((2⁻¹ : ℝ≥0∞) * z : ℝ≥0∞) : EReal)) ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [F_pos, κ_k]
    rw [locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht.1,
      gaussianSmoothedFisherInfoJoint_eq_of_pos (piNormSumKernel κ k) y ht.1]
  have hf₂_expect : erealExpect f₂ ν = -((∫⁻ y, I y ∂ν : ℝ≥0∞) : EReal) := by
    rw [erealExpect_def]
    have h0 : ∫⁻ y, (f₂ y).toENNReal ∂ν = 0 := by
      simp only [f₂, toENNReal_neg_coe_ennreal, lintegral_zero]
    have hneg : ∫⁻ y, (-f₂ y).toENNReal ∂ν = ∫⁻ y, I y ∂ν := by
      simp only [f₂, toENNReal_neg_neg_coe_ennreal]
    rw [h0, hneg, EReal.coe_ennreal_zero, zero_sub]
  have htonelli : ∫⁻ y, I y ∂ν = (2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∫ y, gaussianSmoothedFisherInfo (κ_k y) t ∂ν) := by
    have hI_int_m : Measurable (fun y : Fin k → 𝓨 ↦
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (F_pos (y, t))) :=
      hF_m.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    rw [show (∫⁻ y, I y ∂ν) =
        (2⁻¹ : ℝ≥0∞) * ∫⁻ y, (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (F_pos (y, t))) ∂ν from
      lintegral_const_mul _ hI_int_m]
    congr 1
    have hswap := lintegral_lintegral_swap (μ := ν) (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (f := fun y t ↦ ENNReal.ofReal (F_pos (y, t))) hF_m.ennreal_ofReal.aemeasurable
    rw [hswap]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have heq_y : (fun y ↦ ENNReal.ofReal (F_pos (y, t))) =
        fun y ↦ ENNReal.ofReal (gaussianSmoothedFisherInfo (κ_k y) t) :=
      funext fun y ↦ congrArg ENNReal.ofReal
        (gaussianSmoothedFisherInfoJoint_eq_of_pos κ_k y ht.1)
    have hint_J : Integrable (fun y ↦ gaussianSmoothedFisherInfo (κ_k y) t) ν :=
      Integrable.of_bound
        (measurable_gaussianSmoothedFisherInfo κ_k ht.1).aestronglyMeasurable t⁻¹
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (gaussianSmoothedFisherInfo_nonneg _ ht.1)]
          exact gaussianSmoothedFisherInfo_le_inv _ ht.1)
    rw [heq_y, ofReal_integral_eq_lintegral_ofReal hint_J
      (ae_of_all _ fun y ↦ gaussianSmoothedFisherInfo_nonneg _ ht.1)]
  rw [condDiffEntropy_def, erealExpect_congr_ae hae_sum, erealExpect_add hf₁_m hf₂_m hpos_1 hpos_2,
    hf₂_expect, htonelli, ← condDiffEntropy_def, sub_eq_add_neg]

end ConditionalDeBruijnTonelli

/-! ### Smoothed Fisher convergence along $2^m n_0$ and subsequence entropic CLT -/

section SubsequenceDeBruijn

private def piDblEquiv (𝓨 : Type*) [MeasurableSpace 𝓨] {n m : ℕ} (h : n + n = m) :
    (Fin n → 𝓨) × (Fin n → 𝓨) ≃ᵐ (Fin m → 𝓨) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ 𝓨) (finSumFinEquiv.trans (finCongr h))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ 𝓨))).symm

private lemma measurePreserving_piDblEquiv {𝓨 : Type*} [MeasurableSpace 𝓨] (ν₀ : Measure 𝓨)
    [IsProbabilityMeasure ν₀] {n m : ℕ} (h : n + n = m) :
    MeasurePreserving (piDblEquiv 𝓨 h) ((νPi ν₀ n).prod (νPi ν₀ n)) (νPi ν₀ m) := by
  rw [νPi_def, νPi_def]
  exact ((measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ν₀)).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin m ↦ ν₀)
      (finSumFinEquiv.trans (finCongr h))).symm)).symm

private lemma piNormSumKernel_dbl_scaledConv {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {n m : ℕ} (hn : 1 ≤ n) (h : n + n = m)
    (p : (Fin n → 𝓨) × (Fin n → 𝓨)) :
    scaledConv (piNormSumKernel κ n p.1) (piNormSumKernel κ n p.2) (1 / Real.sqrt 2) =
      piNormSumKernel κ m (piDblEquiv 𝓨 h p) := by
  let f : Fin n ⊕ Fin n ≃ Fin m := finSumFinEquiv.trans (finCongr h)
  have _ : IsProbabilityMeasure
      ((piNormSumKernel κ n p.1).map ((1 / Real.sqrt 2) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure
      ((piNormSumKernel κ n p.2).map (Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  have h1m : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num),
      show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv]
  have hcf_pi {k : ℕ} (y : Fin k → 𝓨) (v : ℝ) :
      charFun (piNormSumKernel κ k y) v = ∏ i : Fin k, charFun (κ (y i)) ((Real.sqrt k)⁻¹ * v) := by
    rw [piNormSumKernel_apply, charFun_map_mul_comp (by fun_prop),
      iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [(measurePreserving_eval (fun j : Fin k ↦ κ (y j)) i).map_eq]
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [scaledConv_def, h1m, charFun_conv, charFun_map_mul, charFun_map_mul, hcf_pi, hcf_pi, hcf_pi]
  have hm_eq : (m : ℝ) = 2 * (n : ℝ) := by exact_mod_cast h.symm.trans (two_mul n).symm
  have hmul : (Real.sqrt n)⁻¹ * ((1 / Real.sqrt 2) * u) = (Real.sqrt m)⁻¹ * u := by
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rw [hm_eq, Real.sqrt_mul (by norm_num)]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']
  simp_rw [hmul]
  have hsum1 (i : Fin n) : piDblEquiv 𝓨 h p (f (Sum.inl i)) = p.1 i := by
    change Equiv.piCongrLeft (fun _ ↦ 𝓨) f (Sum.elim p.1 p.2) (f (Sum.inl i)) = p.1 i
    rw [Equiv.piCongrLeft_apply_apply]; rfl
  have hsum2 (j : Fin n) : piDblEquiv 𝓨 h p (f (Sum.inr j)) = p.2 j := by
    change Equiv.piCongrLeft (fun _ ↦ 𝓨) f (Sum.elim p.1 p.2) (f (Sum.inr j)) = p.2 j
    rw [Equiv.piCongrLeft_apply_apply]; rfl
  rw [Fintype.prod_equiv f.symm (fun i ↦ charFun (κ (piDblEquiv 𝓨 h p i)) ((Real.sqrt m)⁻¹ * u))
      (fun s ↦ charFun (κ (piDblEquiv 𝓨 h p (f s))) ((Real.sqrt m)⁻¹ * u))
      (fun i ↦ by rw [f.apply_symm_apply]),
    Fintype.prod_sum_type]
  simp_rw [hsum1, hsum2]

/-- Dyadic smoothed conditional Fisher-information convergence (Section 4, Eq. (4.19)):
`∫ y, gaussianSmoothedFisherInfo (piNormSumKernel κ (2^m * n₀) y) t ∂(νPi ν₀ (2^m * n₀)) →
(condVariance κ ν₀ + t)⁻¹`. -/
theorem tendsto_integral_gaussianSmoothedFisherInfo_dyadic {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦
      ∫ y : Fin (2 ^ m * n₀) → 𝓨,
        gaussianSmoothedFisherInfo (piNormSumKernel κ (2 ^ m * n₀) y) t
        ∂(νPi ν₀ (2 ^ m * n₀)))
      atTop (𝓝 ((condVariance κ ν₀ + t)⁻¹)) := by
  let φ : ℕ → ℕ := fun m ↦ 2 ^ m * n₀
  have hφ_pos (m : ℕ) : 1 ≤ φ m := Nat.mul_pos (pow_pos (by norm_num) m) hn₀
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
      have hp : m < 2 ^ m := Nat.lt_two_pow_self
      exact hm.trans (le_trans hp.le (Nat.le_mul_of_pos_right _ hn₀))⟩
  let κ₀ : ∀ m, Kernel (Fin (φ m) → 𝓨) ℝ := fun m ↦ piNormSumKernel κ (φ m)
  let κs : ∀ m, Kernel (Fin (φ m) → 𝓨) ℝ := fun m ↦ smoothedPiNormSumKernel κ (φ m) t
  let νs : ∀ m, Measure (Fin (φ m) → 𝓨) := fun m ↦ νPi ν₀ (φ m)
  have hκ_ae (m : ℕ) : κs m =ᵐ[νs m] fun y ↦ κ₀ m y ∗ gaussianReal 0 t.toNNReal :=
    EventuallyEq.of_eq (funext fun y ↦ smoothedPiNormSumKernel_apply κ (φ m) t y)
  have h2₀ (m : ℕ) : ∀ᵐ y ∂(νs m), MemLp id 2 (κ₀ m y) := ae_memLp_id_two_piNormSumKernel κ h2 (φ m)
  have hvar_int_m (m : ℕ) : Integrable (fun y ↦ Var[id; κs m y]) (νs m) :=
    integrable_variance_smoothedPiNormSumKernel κ h2 hvar_int ht (hφ_pos m)
  obtain ⟨l, hl_lim, htail⟩ :=
    exists_uniform_tailSecondMoment_piNormSumKernel_conv_gaussianReal κ ν₀ h2 hvar_int ht
  have htail_conv (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 ≤ R) :
      condTailSecondMoment (smoothedPiNormSumKernel κ n t) (νPi ν₀ n) R ≤ l R := by
    rw [condTailSecondMoment_def, νPi_def]
    simpa only [smoothedPiNormSumKernel_apply] using htail n hn R hR
  have htail_m (m : ℕ) (R : ℝ) (hR : 0 ≤ R) : condTailSecondMoment (κs m) (νs m) R ≤ l R :=
    htail_conv (φ m) (hφ_pos m) R hR
  set s2 := condVariance κ ν₀
  have hvar_lim : Tendsto (fun m ↦ condVariance (κs m) (νs m)) atTop (𝓝 (s2 + t)) :=
    tendsto_const_nhds.congr fun m ↦ (condVariance_smoothedPiNormSumKernel_eq κ h2 hvar_int ht
      (hφ_pos m)).symm
  let H_lim : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (s2 + t))
  have hH_toReal_lim : Tendsto (fun m ↦ (condDiffEntropy (κs m) (νs m)).toReal) atTop (𝓝 H_lim) :=
    tendsto_condDiffEntropy_smoothedPiNormSumKernel κ h2 hvar_int ht hl_lim htail_conv hφ_pos hφ_top
  have hH_lim : Tendsto (fun m ↦ condDiffEntropy (κs m) (νs m)) atTop (𝓝 (H_lim : EReal)) := by
    have hfin (m : ℕ) := condDiffEntropy_smoothedPiNormSumKernel_finite κ h2 hvar_int ht (hφ_pos m)
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hH_toReal_lim).congr fun m ↦
      EReal.coe_toReal (hfin m).2.ne (hfin m).1.ne'
  let lam : ℝ := 1 / Real.sqrt 2
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr two_pos), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hlam1.le⟩
  have hjump_eq (m : ℕ) :
      erealExpect (fun yy ↦ diffEntropy (scaledConv (κs m yy.1) (κs m yy.2) lam))
          ((νs m).prod (νs m)) =
        condDiffEntropy (κs (m + 1)) (νs (m + 1)) := by
    have hdbl : φ m + φ m = φ (m + 1) := by dsimp only [φ]; rw [pow_succ]; ring
    let e := piDblEquiv 𝓨 hdbl
    have hmp := measurePreserving_piDblEquiv ν₀ hdbl
    have hsc_pt (p : (Fin (φ m) → 𝓨) × (Fin (φ m) → 𝓨)) :
        scaledConv (κs m p.1) (κs m p.2) lam = κs (m + 1) (e p) := by
      dsimp only [κs]
      rw [smoothedPiNormSumKernel_apply, smoothedPiNormSumKernel_apply,
        scaledConv_conv_gaussianReal _ _ hlam_icc t.toNNReal,
        piNormSumKernel_dbl_scaledConv κ (hφ_pos m) hdbl p,
        ← smoothedPiNormSumKernel_apply κ (φ (m + 1)) t (e p)]
    simp_rw [hsc_pt]
    have h2_dbl : ∀ᵐ y ∂(νs (m + 1)), MemLp id 2 (κs (m + 1) y) := by
      filter_upwards [h2₀ (m + 1)] with y hy
      rw [smoothedPiNormSumKernel_apply]; exact memLp_id_two_conv_gaussianReal hy t.toNNReal
    have hm_ent : AEMeasurable (fun y ↦ diffEntropy (κs (m + 1) y)) ((νs m).prod (νs m) |>.map e) :=
      by rw [hmp.map_eq]; exact aemeasurable_diffEntropy_kernel _ h2_dbl
    rw [condDiffEntropy_def]; dsimp only [νs]
    rw [← hmp.map_eq, erealExpect_map e.measurable.aemeasurable hm_ent]
  have hjump_lim : Tendsto (fun m ↦
      (erealExpect (fun yy ↦ diffEntropy (scaledConv (κs m yy.1) (κs m yy.2) lam))
        ((νs m).prod (νs m))).toReal - (condDiffEntropy (κs m) (νs m)).toReal)
      atTop (𝓝 0) := by
    simp_rw [hjump_eq]
    simpa only [Function.comp_apply, sub_self] using
      (hH_toReal_lim.comp (tendsto_add_atTop_nat 1)).sub hH_toReal_lim
  have hJ_lim := condLocationFisherInfo_tendsto_inv_variance_of_gaussianSmoothed κ₀ κs νs ht
    hκ_ae h2₀ hvar_int_m hl_lim htail_m hvar_lim (EReal.bot_lt_coe H_lim) hH_lim hlam0 hlam1
    hjump_lim
  refine hJ_lim.congr fun m ↦ ?_
  rw [condLocationFisherInfo_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only [κs, κ₀]
    rw [smoothedPiNormSumKernel_apply,
      locationFisherInfo_conv_gaussianReal_eq_smoothedFisherInfo ht,
      ENNReal.toReal_ofReal (gaussianSmoothedFisherInfo_nonneg _ ht)])

private lemma intervalIntegral_inv_add_pos {s2 : ℝ} (hs2 : 0 < s2) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (s2 + t)⁻¹ = Real.log ((s2 + 1) / s2) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (s2 + t)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_inv₀.comp (continuous_const.add continuous_id).continuousOn ?_
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (add_pos_of_pos_of_nonneg hs2 ht.1).ne'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ Real.log (s2 + x)) (s2 + t)⁻¹ t :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : s2 + t ≠ 0 := (add_pos_of_pos_of_nonneg hs2 ht.1).ne'
      exact ((Real.hasDerivAt_log hpos).comp t ((hasDerivAt_const t s2).add
        (hasDerivAt_id t))).congr_deriv (by ring)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero,
    Real.log_div (by positivity) hs2.ne']

/-- Dyadic conditional differential entropy convergence (Section 4, Eq. (4.22)):
assuming `⊥ < condDiffEntropy (piNormSumKernel κ n₀) (νPi ν₀ n₀)`, dominated convergence gives
`condDiffEntropy (piNormSumKernel κ (2^m * n₀)) (νPi ν₀ (2^m * n₀)) → (1/2) log(2πe σ²)`. -/
theorem tendsto_condDiffEntropy_piNormSumKernel_dyadic {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν₀ : Measure 𝓨} [IsProbabilityMeasure ν₀]
    (h2 : ∀ᵐ y ∂ν₀, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν₀)
    (hs2 : 0 < condVariance κ ν₀) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hbot : ⊥ < condDiffEntropy (piNormSumKernel κ n₀) (νPi ν₀ n₀)) :
    Tendsto (fun m : ℕ ↦
      condDiffEntropy (piNormSumKernel κ (2 ^ m * n₀)) (νPi ν₀ (2 ^ m * n₀)))
      atTop (𝓝 ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν₀) : ℝ) : EReal)) := by
  let φ : ℕ → ℕ := fun m ↦ 2 ^ m * n₀
  have hφ_pos (m : ℕ) : 1 ≤ φ m := Nat.mul_pos (pow_pos (by norm_num) m) hn₀
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
      have hp : m < 2 ^ m := Nat.lt_two_pow_self
      exact hm.trans (le_trans hp.le (Nat.le_mul_of_pos_right _ hn₀))⟩
  let J : ℕ → ℝ → ℝ := fun k t ↦
    if 0 < t then ∫ y : Fin k → 𝓨,
      gaussianSmoothedFisherInfo (piNormSumKernel κ k y) t ∂(νPi ν₀ k) else 0
  have hJ_m (k : ℕ) : Measurable (J k) :=
    measurable_integral_gaussianSmoothedFisherInfo (piNormSumKernel κ k) (νPi ν₀ k)
  have hJ_nn (k : ℕ) (t : ℝ) : 0 ≤ J k t := by
    dsimp only [J]; split_ifs with ht
    · exact integral_nonneg fun y ↦ gaussianSmoothedFisherInfo_nonneg _ ht
    · exact le_rfl
  have hJ_n₀_int_lt_top :
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (J n₀ t) < ∞ := by
    have hdeB := condDiffEntropy_piNormSumKernel_eq_smoothed_sub_lintegral κ h2 hvar_int hn₀
    have hfin := condDiffEntropy_smoothedPiNormSumKernel_finite κ h2 hvar_int one_pos hn₀
    rw [hdeB] at hbot
    set I := ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∫ y : Fin n₀ → 𝓨,
        gaussianSmoothedFisherInfo (piNormSumKernel κ n₀ y) t ∂(νPi ν₀ n₀))
    have hmul_ne : (2⁻¹ : ℝ≥0∞) * I ≠ ∞ := by
      intro hinf
      rw [hinf, EReal.coe_ennreal_top, ← EReal.coe_toReal hfin.2.ne hfin.1.ne',
        EReal.sub_top] at hbot
      exact lt_irrefl _ hbot
    have hI_lt : I < ∞ := by
      rcases eq_or_ne I ∞ with hI | hI
      · exfalso; apply hmul_ne; rw [hI, ENNReal.mul_top (by norm_num)]
      · exact hI.lt_top
    refine hI_lt.trans_eq' (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_)
    dsimp only [J]; simp only [ht.1, ↓reduceIte]
  have hJ_n₀_intOn : IntegrableOn (J n₀) (Set.Ioo (0 : ℝ) 1) volume := by
    refine ⟨(hJ_m n₀).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    refine hJ_n₀_int_lt_top.trans_eq' (setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_)
    rw [Real.eNorm_of_nonneg (hJ_nn n₀ t)]
  have hJ_dom (m : ℕ) : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖J (φ m) t‖ ≤ J n₀ t := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (hJ_nn (φ m) t)]
    dsimp only [J]; simp only [ht.1, ↓reduceIte]
    exact integral_gaussianSmoothedFisherInfo_piNormSumKernel_dyadic_le κ ν₀ ht.1 m n₀
  have hJ_ae_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun m ↦ J (φ m) t) atTop (𝓝 ((condVariance κ ν₀ + t)⁻¹)) := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    have hlim := tendsto_integral_gaussianSmoothedFisherInfo_dyadic κ h2 hvar_int hn₀ ht.1
    exact hlim.congr fun m ↦ by dsimp only [J, φ]; simp only [ht.1, ↓reduceIte]
  have hJ_int_lim : Tendsto (fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, J (φ m) t)
      atTop (𝓝 (Real.log ((condVariance κ ν₀ + 1) / condVariance κ ν₀))) := by
    rw [← intervalIntegral_inv_add_pos hs2]
    exact tendsto_integral_of_dominated_convergence (J n₀)
      (fun m ↦ (hJ_m (φ m)).aestronglyMeasurable) hJ_n₀_intOn hJ_dom hJ_ae_pt
  have hJ_int_nn (m : ℕ) : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, J (φ m) t :=
    setIntegral_nonneg measurableSet_Ioo fun t _ ↦ hJ_nn (φ m) t
  have hJ_intOn_m (m : ℕ) : IntegrableOn (J (φ m)) (Set.Ioo (0 : ℝ) 1) volume :=
    hJ_n₀_intOn.mono' (hJ_m (φ m)).aestronglyMeasurable (hJ_dom m)
  obtain ⟨l, hl_lim, htail⟩ :=
    exists_uniform_tailSecondMoment_piNormSumKernel_conv_gaussianReal κ ν₀ h2 hvar_int one_pos
  have htail_conv (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 ≤ R) :
      condTailSecondMoment (smoothedPiNormSumKernel κ n 1) (νPi ν₀ n) R ≤ l R := by
    rw [condTailSecondMoment_def, νPi_def]
    simpa only [smoothedPiNormSumKernel_apply] using htail n hn R hR
  have hs_lim : Tendsto (fun m : ℕ ↦
      (condDiffEntropy (smoothedPiNormSumKernel κ (φ m) 1) (νPi ν₀ (φ m))).toReal)
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (condVariance κ ν₀ + 1)))) :=
    tendsto_condDiffEntropy_smoothedPiNormSumKernel κ h2 hvar_int one_pos hl_lim htail_conv
      hφ_pos hφ_top
  have hreal_lim : Tendsto (fun m : ℕ ↦
      (condDiffEntropy (smoothedPiNormSumKernel κ (φ m) 1) (νPi ν₀ (φ m))).toReal -
        2⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1, J (φ m) t)
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν₀))) := by
    have hlog_eq : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (condVariance κ ν₀ + 1)) -
        2⁻¹ * Real.log ((condVariance κ ν₀ + 1) / condVariance κ ν₀) =
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * condVariance κ ν₀) := by
      rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [hs2.ne', (by positivity : (0 : ℝ) < condVariance κ ν₀ + 1).ne']
    rw [← hlog_eq]
    exact hs_lim.sub (hJ_int_lim.const_mul 2⁻¹)
  refine (continuous_coe_real_ereal.continuousAt.tendsto.comp hreal_lim).congr fun m ↦ ?_
  have hfin := condDiffEntropy_smoothedPiNormSumKernel_finite κ h2 hvar_int one_pos (hφ_pos m)
  have heq_I : (2⁻¹ : ℝ≥0∞) * ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (∫ y : Fin (φ m) → 𝓨,
        gaussianSmoothedFisherInfo (piNormSumKernel κ (φ m) y) t ∂(νPi ν₀ (φ m))) =
      ENNReal.ofReal (2⁻¹ * ∫ t in Set.Ioo (0 : ℝ) 1, J (φ m) t) := by
    have hof : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (∫ y : Fin (φ m) → 𝓨,
          gaussianSmoothedFisherInfo (piNormSumKernel κ (φ m) y) t ∂(νPi ν₀ (φ m))) =
        ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, J (φ m) t) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hJ_intOn_m m)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun _ _ ↦ hJ_nn _ _))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [J]; simp only [ht.1, ↓reduceIte]
    rw [hof, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  dsimp only [Function.comp_def]
  rw [condDiffEntropy_piNormSumKernel_eq_smoothed_sub_lintegral κ h2 hvar_int (hφ_pos m), heq_I,
    EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (by positivity) (hJ_int_nn m))]
  conv_rhs => rw [← EReal.coe_toReal hfin.2.ne hfin.1.ne', ← EReal.coe_sub]

end SubsequenceDeBruijn

end Papers.arxiv_2608_30579
