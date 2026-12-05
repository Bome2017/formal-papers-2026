module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreelakshmi N, Saparya Suresh, Sudheesh K.
   Kattumannil, "Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices",
   arXiv:2603.17327 (v1), https://arxiv.org/abs/2603.17327. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17327.SenIndex

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Moments.Chebyshev

/-!
# Asymptotic Normality for the Sen Poverty Index Estimator

This module formalizes Section 2.1 (Theorem 3, repaired) of Sreelakshmi, Suresh, and
Kattumannil (2026) for the Sen poverty index $S$:

- Computes the exact first-order Hoeffding projections $h_1(x) = g_1(x) - \Delta_1$ and
  $h_2(x) = g_2^{\mathrm{H}}(x) - \Delta_2$ of the degree-$2$ $U$-statistics $U_1$ and $U_2$
  (`uStatProj1_senKernel1_eq`, `uStatProj1_senKernel2_eq`).
- Derives the repaired asymptotic variance
  $$\sigma^2 = \frac{16\sigma_1^2}{z^2 F(z)^2} + \frac{4 S^2 \sigma_2^2}{F(z)^2} -
    \frac{16 S \sigma_{12}}{z F(z)^2}$$
  (`senAsympVar`, `senAsympVar_eq_four_var_linComb`).
- Proves $\sqrt{n}(\widehat{S}_n - S) \xrightarrow{d} \mathcal{N}(0, \sigma^2)$ via Hoeffding
  projection CLT and Slutsky's theorem (`tendstoInDistribution_senEstimator_normal`).

## Formalization notes

See `README.md#formalization-notes` (Item 1) and `Counterexamples.lean` for the variance
formula in Theorem 3 of `arXiv:2603.17327v1`.
-/

@[expose] public section

namespace Papers.arxiv_2603_17327

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### 1. First-Order Hoeffding Projections and Repaired Theorem 3 -/

section SenAsymptoticNormality

/-- First-order conditional expectation $g_1(x) = \mathbb{E}[\psi_1(x, X_2)]$ of the Sen
numerator kernel $\psi_1$:
$$g_1(x) = \frac{1}{2}\Big(z F(z) + x(F(x) - F(z)) -
  \int_{(0, x]} y\,d\mu(y)\Big)\mathbf{1}_{x \le z}.$$ -/
noncomputable def senProj1 (μ : Measure ℝ) (z x : ℝ) : ℝ :=
  if x ≤ z then
    (1 / 2) * (z * cdf μ z + x * (cdf μ x - cdf μ z) - ∫ y in Set.Ioc 0 x, y ∂μ)
  else 0

lemma senProj1_def (μ : Measure ℝ) (z x : ℝ) :
    senProj1 μ z x =
      if x ≤ z then
        (1 / 2) * (z * cdf μ z + x * (cdf μ x - cdf μ z) - ∫ y in Set.Ioc 0 x, y ∂μ)
      else 0 := rfl

/-- First-order conditional expectation $g_2^{\mathrm{H}}(x) = \mathbb{E}[\psi_2(x, X_2)] =
\frac{1}{2}(\mathbf{1}_{x \le z} + F(z))$ of the Sen denominator kernel $\psi_2$. -/
noncomputable def senProj2 (μ : Measure ℝ) (z x : ℝ) : ℝ :=
  (1 / 2) * ((if x ≤ z then (1 : ℝ) else 0) + cdf μ z)

lemma senProj2_def (μ : Measure ℝ) (z x : ℝ) :
    senProj2 μ z x = (1 / 2) * ((if x ≤ z then (1 : ℝ) else 0) + cdf μ z) := rfl

/-- Centered first-order Hoeffding projection $h_1(x) = g_1(x) - \Delta_1$ of $\psi_1$. -/
noncomputable def senCenteredProj1 (μ : Measure ℝ) (z x : ℝ) : ℝ :=
  senProj1 μ z x - senDelta1 μ z

lemma senCenteredProj1_def (μ : Measure ℝ) (z x : ℝ) :
    senCenteredProj1 μ z x = senProj1 μ z x - senDelta1 μ z := rfl

/-- Centered first-order Hoeffding projection $h_2(x) = \frac{1}{2}(\mathbf{1}_{x \le z} - F(z))$
of $\psi_2$. -/
noncomputable def senCenteredProj2 (μ : Measure ℝ) (z x : ℝ) : ℝ :=
  senProj2 μ z x - senDelta2 μ z

lemma senCenteredProj2_def (μ : Measure ℝ) (z x : ℝ) :
    senCenteredProj2 μ z x = senProj2 μ z x - senDelta2 μ z := rfl

/-- Covariance $\sigma_{12} = \mathrm{Cov}(h_1(X), h_2(X)) = \frac{1}{2}\Delta_1(1 - F(z))$
between the first-order Hoeffding projections of $U_1$ and $U_2$. -/
noncomputable def senCov12 (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (1 / 2) * senDelta1 μ z * (1 - cdf μ z)

lemma senCov12_def (μ : Measure ℝ) (z : ℝ) :
    senCov12 μ z = (1 / 2) * senDelta1 μ z * (1 - cdf μ z) := rfl

/-- Asymptotic variance $\sigma^2$ in the repaired central limit theorem for $\widehat{S}$:
$$\sigma^2 = \frac{16 \sigma_1^2}{z^2 F(z)^2} + \frac{4 S^2 \sigma_2^2}{F(z)^2} -
  \frac{16 S \sigma_{12}}{z F(z)^2},$$
where $\sigma_1^2 = \mathrm{Var}(h_1(X))$, $\sigma_2^2 = \mathrm{Var}(h_2(X))$, and
$\sigma_{12} = \frac{1}{2}\Delta_1(1 - F(z))$. -/
noncomputable def senAsympVar (μ : Measure ℝ) (z : ℝ) : ℝ :=
  let Fz := cdf μ z
  let S := senIndexRatio μ z
  let s1 := Var[senCenteredProj1 μ z; μ]
  let s2 := Var[senCenteredProj2 μ z; μ]
  let s12 := senCov12 μ z
  16 * s1 / (z ^ 2 * Fz ^ 2) + 4 * S ^ 2 * s2 / Fz ^ 2 - 16 * S * s12 / (z * Fz ^ 2)

lemma senAsympVar_def (μ : Measure ℝ) (z : ℝ) :
    senAsympVar μ z =
      16 * Var[senCenteredProj1 μ z; μ] / (z ^ 2 * (cdf μ z) ^ 2) +
        4 * (senIndexRatio μ z) ^ 2 * Var[senCenteredProj2 μ z; μ] / (cdf μ z) ^ 2 -
        16 * senIndexRatio μ z * senCov12 μ z / (z * (cdf μ z) ^ 2) := rfl

private lemma ae_nonneg_of_Iic_zero {μ : Measure ℝ} (hpos : μ (Set.Iic 0) = 0) :
    ∀ᵐ a ∂μ, 0 ≤ a := by
  have h0 : ∀ᵐ a ∂μ, 0 < a := by rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
  filter_upwards [h0] with a ha using ha.le

private lemma ae_nonneg_pi2 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 0 ∧ 0 ≤ y 1 := by
  have hae0 : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 0 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae hpos_ae
  have hae1 : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae hpos_ae
  filter_upwards [hae0, hae1] with y h0 h1 using ⟨h0, h1⟩

private lemma senDelta1_nonneg_of_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (_hz : 0 ≤ z) : 0 ≤ senDelta1 μ z := by
  rw [senDelta1_def]
  refine integral_nonneg_of_ae ?_
  have h0_fst : ∀ᵐ p ∂(μ.prod μ), 0 ≤ p.1 := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ 0 ≤ p.1} ⊆ {a : ℝ | ¬ 0 ≤ a} ×ˢ Set.univ :=
      fun p hp ↦ ⟨hp, trivial⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, ae_iff.mp hpos, zero_mul]
  filter_upwards [h0_fst] with p hp
  split_ifs with h1
  · exact sub_nonneg.mpr (h1.1.le.trans h1.2)
  · exact le_rfl

private lemma integral_senKernel1_eq_senDelta1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    ∫ y : Fin 2 → ℝ, senKernel1 z y ∂(Measure.pi fun _ : Fin 2 ↦ μ) = senDelta1 μ z := by
  have h1 := (integral_senUStat1_and_senUStat2 μ hpos hz (by omega : 2 ≤ 2)).1
  have h2 : senUStat1 z = senKernel1 z := by
    funext y
    rw [senUStat1_def, empiricalUStat_def]
    let e0 : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
    have huniq : ∀ e : Fin 2 ↪o Fin 2, e = e0 := fun e ↦ by
      ext i; fin_cases i
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 0).1 = 0; omega
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 1).1 = 1; omega
    rw [Fintype.sum_eq_single e0 (fun e he ↦ absurd (huniq e) he)]
    simp [e0]
  rwa [h2] at h1

private lemma integral_senKernel2_eq_senDelta2 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    ∫ y : Fin 2 → ℝ, senKernel2 z y ∂(Measure.pi fun _ : Fin 2 ↦ μ) = senDelta2 μ z := by
  have h1 := (integral_senUStat1_and_senUStat2 μ hpos hz (by omega : 2 ≤ 2)).2
  have h2 : senUStat2 z = senKernel2 z := by
    funext y
    rw [senUStat2_def, empiricalUStat_def]
    let e0 : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
    have huniq : ∀ e : Fin 2 ↪o Fin 2, e = e0 := fun e ↦ by
      ext i; fin_cases i
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 0).1 = 0; omega
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 1).1 = 1; omega
    rw [Fintype.sum_eq_single e0 (fun e he ↦ absurd (huniq e) he)]
    simp [e0]
  rwa [h2] at h1

private lemma senDelta1_le_z_mul_senDelta2_of_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    senDelta1 μ z ≤ z * senDelta2 μ z := by
  have h1 := integral_senKernel1_eq_senDelta1 μ hpos hz
  have h2 := integral_senKernel2_eq_senDelta2 μ hpos hz
  rw [← h1, ← h2, ← integral_const_mul]
  refine integral_mono_ae ?_ ?_ ?_
  · refine Integrable.of_bound (measurable_senKernel1 z).aestronglyMeasurable z ?_
    filter_upwards [ae_nonneg_pi2 hpos] with y hy using abs_senKernel1_le hz hy.1 hy.2
  · refine (Integrable.of_bound (measurable_senKernel2 z).aestronglyMeasurable 1 ?_).const_mul z
    exact ae_of_all _ fun y ↦ abs_senKernel2_le z y
  · filter_upwards [ae_nonneg_pi2 hpos] with y hy
    exact (senKernel1_nonneg_and_le_mul_senKernel2 hz hy.1 hy.2).2

private lemma abs_senDelta1_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    |senDelta1 μ z| ≤ z := by
  have h0 := senDelta1_nonneg_of_ae μ hpos hz
  have h1 := senDelta1_le_z_mul_senDelta2_of_ae μ hpos hz
  have h2 : senDelta2 μ z ≤ 1 := by rw [senDelta2_def]; exact cdf_le_one μ z
  rw [abs_of_nonneg h0]; nlinarith

private lemma abs_senDelta2_le (μ : Measure ℝ) (z : ℝ) :
    |senDelta2 μ z| ≤ 1 := by
  rw [senDelta2_def, abs_of_nonneg (cdf_nonneg μ z)]; exact cdf_le_one μ z

private lemma memLp_senKernel1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    MemLp (senKernel1 z) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
  memLp_of_bounded (a := -z) (b := z)
    ((ae_nonneg_pi2 hpos_ae).mono fun _ hy ↦
      Set.mem_Icc.mpr (abs_le.mp (abs_senKernel1_le hz hy.1 hy.2)))
    (measurable_senKernel1 z).aestronglyMeasurable 2

private lemma memLp_senKernel2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    MemLp (senKernel2 z) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
  memLp_of_bounded (a := -1) (b := 1)
    (ae_of_all _ fun y ↦ Set.mem_Icc.mpr (abs_le.mp (abs_senKernel2_le z y)))
    (measurable_senKernel2 z).aestronglyMeasurable 2

private lemma integral_finCons_fin2 (μ : Measure ℝ)
    (f : (Fin 2 → ℝ) → ℝ) (x : ℝ) :
    ∫ u : Fin 1 → ℝ, f (Fin.cons x u) ∂(Measure.pi fun _ : Fin 1 ↦ μ) =
      ∫ y : ℝ, f ![x, y] ∂μ := by
  have hcons (u : Fin 1 → ℝ) :
      f (Fin.cons x u) = f ![x, MeasurableEquiv.funUnique (Fin 1) ℝ u] := by
    congr 1; funext i; fin_cases i <;> rfl
  simp_rw [hcons]
  exact (measurePreserving_funUnique μ (Fin 1)).integral_comp' (g := fun y : ℝ ↦ f ![x, y])

/-- Exact first-order Hoeffding projection identity
`uStatProj1 μ (senKernel1 z) x = senCenteredProj1 μ z x`
for an atomless probability measure supported on $(0, \infty)$. -/
theorem uStatProj1_senKernel1_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    uStatProj1 μ (senKernel1 z) x = senCenteredProj1 μ z x := by
  have hpos_ae := ae_nonneg_of_Iic_zero hpos
  have hmean1 : uStatMean μ (senKernel1 z) = senDelta1 μ z := by
    rw [uStatMean_def]; exact integral_senKernel1_eq_senDelta1 μ hpos_ae hz.le
  rw [uStatProj1_eq_integral_finCons, hmean1, senCenteredProj1, senProj1, integral_finCons_fin2]
  congr 1
  by_cases hxz : x ≤ z
  · simp only [hxz, ↓reduceIte]
    have h_ae : (fun y : ℝ ↦ senKernel1 z ![x, y]) =ᵐ[μ]
        fun y : ℝ ↦ (Set.Ioc x z).indicator (fun _ ↦ (1 / 2) * (z - x)) y +
          (Set.Ioc 0 x).indicator (fun w ↦ (1 / 2) * (z - w)) y := by
      have h0 : ∀ᵐ y ∂μ, 0 < y := by rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
      have hne_x : ∀ᵐ y ∂μ, y ≠ x := ae_iff.mpr (by simp [measure_singleton x])
      filter_upwards [h0, hne_x] with y hy0 hyx
      simp only [senKernel1_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.indicator_apply, Set.mem_Ioc]
      rcases lt_trichotomy y x with hyx_lt | rfl | hyx_gt
      · have h1 : ¬ (x < y ∧ y ≤ z) := fun h ↦ by linarith [h.1]
        have h2 : y < x ∧ x ≤ z := ⟨hyx_lt, hxz⟩
        have h4 : 0 < y ∧ y ≤ x := ⟨hy0, hyx_lt.le⟩
        simp only [h1, h2, h4, ↓reduceIte, and_self]; ring
      · exact absurd rfl hyx
      · by_cases hyz : y ≤ z
        · have h1 : x < y ∧ y ≤ z := ⟨hyx_gt, hyz⟩
          have h2 : ¬ (y < x ∧ x ≤ z) := fun h ↦ by linarith [h.1]
          have h4 : ¬ (0 < y ∧ y ≤ x) := fun h ↦ by linarith [h.2]
          simp only [h1, h2, h4, ↓reduceIte, and_self]; ring
        · have h1 : ¬ (x < y ∧ y ≤ z) := fun h ↦ hyz h.2
          have h2 : ¬ (y < x ∧ x ≤ z) := fun h ↦ by linarith [h.1]
          have h4 : ¬ (0 < y ∧ y ≤ x) := fun h ↦ by linarith [h.2]
          simp only [h1, h2, h4, ↓reduceIte]; ring
    have hint1 : Integrable ((Set.Ioc x z).indicator (fun _ : ℝ ↦ (1 / 2) * (z - x))) μ :=
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator measurableSet_Ioc
    have hint2 : Integrable ((Set.Ioc 0 x).indicator (fun w : ℝ ↦ (1 / 2) * (z - w))) μ := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
      refine IntegrableOn.of_bound (measure_lt_top _ _)
        ((aestronglyMeasurable_const.sub aestronglyMeasurable_id).const_mul _)
        ((1 / 2) * (z + |x|)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hy_abs : |y| ≤ |x| := by
        rw [abs_of_pos hy.1]; exact hy.2.trans (le_abs_self x)
      have hz_abs : |z - y| ≤ z + |x| := by
        calc |z - y| ≤ |z| + |y| := abs_sub _ _
          _ = z + |y| := by rw [abs_of_pos hz]
          _ ≤ z + |x| := by linarith
      nlinarith
    rw [integral_congr_ae h_ae, integral_add hint1 hint2,
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.measureReal_Ioc_eq_cdf_sub μ hxz, smul_eq_mul]
    have hint_sub : ∫ y in Set.Ioc 0 x, (1 / 2) * (z - y) ∂μ =
        (1 / 2) * z * cdf μ x - (1 / 2) * ∫ y in Set.Ioc 0 x, y ∂μ := by
      have hid_int : IntegrableOn (fun y : ℝ ↦ y) (Set.Ioc 0 x) μ :=
        IntegrableOn.of_bound (measure_lt_top _ _) aestronglyMeasurable_id |x|
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              rw [Real.norm_eq_abs, abs_of_pos hy.1]; exact hy.2.trans (le_abs_self x))
      simp_rw [mul_sub]
      rw [integral_sub (integrableOn_const (hs := measure_ne_top _ _)) (hid_int.const_mul _),
        integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        integral_const_mul, smul_eq_mul]
      by_cases hx0 : 0 ≤ x
      · rw [Measure.measureReal_Ioc_eq_cdf_sub μ hx0]
        have hcdf0 : cdf μ 0 = 0 := by
          rw [cdf_eq_real, Measure.real, hpos, ENNReal.toReal_zero]
        rw [hcdf0]
        ring
      · push Not at hx0
        rw [Set.Ioc_eq_empty_of_le hx0.le, measureReal_empty]
        have hcdf0 : cdf μ 0 = 0 := by
          rw [cdf_eq_real, Measure.real, hpos, ENNReal.toReal_zero]
        have hcdfx : cdf μ x = 0 := by
          have : cdf μ x ≤ cdf μ 0 := (monotone_cdf μ) hx0.le
          linarith [cdf_nonneg μ x]
        simp [hcdfx]
    rw [hint_sub]
    ring
  · simp only [hxz, ↓reduceIte]
    have hzero : (fun y : ℝ ↦ senKernel1 z ![x, y]) = fun _ ↦ 0 := by
      funext y
      simp only [senKernel1_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : ¬ (x < y ∧ y ≤ z) := fun h ↦ hxz (h.1.le.trans h.2)
      have h2 : ¬ (y < x ∧ x ≤ z) := fun h ↦ hxz h.2
      simp only [h1, h2, ↓reduceIte]; ring
    rw [hzero, integral_zero]

/-- Exact first-order Hoeffding projection identity
`uStatProj1 μ (senKernel2 z) = senCenteredProj2 μ z`. -/
theorem uStatProj1_senKernel2_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) (x : ℝ) :
    uStatProj1 μ (senKernel2 z) x = senCenteredProj2 μ z x := by
  have hmean2 : uStatMean μ (senKernel2 z) = senDelta2 μ z := by
    rw [uStatMean_def]; exact integral_senKernel2_eq_senDelta2 μ hpos hz
  rw [uStatProj1_eq_integral_finCons, hmean2, senCenteredProj2, senProj2, integral_finCons_fin2]
  congr 1
  simp only [senKernel2_def, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
  have hite0 (a : ℝ) : (if ![x, a] 0 ≤ z then (1 : ℝ) else 0) = if x ≤ z then (1 : ℝ) else 0 := by
    by_cases h : x ≤ z <;> simp [h]
  have hite1 (a : ℝ) : (if ![x, a] 1 ≤ z then (1 : ℝ) else 0) = if a ≤ z then (1 : ℝ) else 0 := by
    by_cases h : a ≤ z <;> simp [h]
  simp_rw [hite0, hite1]
  have hint_y : Integrable (fun y : ℝ ↦ if y ≤ z then (1 : ℝ) else 0) μ :=
    Integrable.of_bound
      (((measurable_const (a := (1 : ℝ))).indicator (s := Set.Iic z)
        measurableSet_Iic).aestronglyMeasurable.congr
        (ae_of_all _ fun y ↦ by by_cases h : y ≤ z <;> simp [h]))
      1 (ae_of_all _ fun y ↦ by split_ifs <;> norm_num)
  have hy_eq : ∫ y : ℝ, (if y ≤ z then (1 : ℝ) else 0) ∂μ = cdf μ z := by
    have hset : (fun y : ℝ ↦ if y ≤ z then (1 : ℝ) else 0) =
        (Set.Iic z).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      funext y; simp [Set.indicator_apply]
    rw [hset, integral_indicator measurableSet_Iic, integral_const,
      measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, mul_one,
      cdf_eq_real]
  by_cases hxz : x ≤ z
  · simp only [hxz, ↓reduceIte]
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_y, integral_const,
      probReal_univ, one_smul, hy_eq]
    ring
  · simp only [hxz, ↓reduceIte, zero_add]
    rw [integral_const_mul, hy_eq]
    ring

/-- Measurability and $\mu$-a.e. boundedness of `senProj1 μ z`. -/
lemma measurable_and_ae_bounded_senProj1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z) :
    Measurable (senProj1 μ z) ∧ ∀ᵐ x ∂μ, |senProj1 μ z x| ≤ 2 * z := by
  have hmeas_int : Measurable (fun x : ℝ ↦ ∫ y in Set.Ioc 0 x, y ∂μ) := by
    have hset_eq : (fun x : ℝ ↦ ∫ y in Set.Ioc 0 x, y ∂μ) =
        fun x : ℝ ↦ ∫ y : ℝ, (Set.Ioc 0 x).indicator (fun w ↦ w) y ∂μ := by
      funext x; rw [integral_indicator measurableSet_Ioc]
    rw [hset_eq]
    have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ (Set.Ioc 0 p.1).indicator (fun w ↦ w) p.2) :=
      measurable_snd.indicator ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
    exact hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨?_, ?_⟩
  · unfold senProj1
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    exact ((measurable_const.add (measurable_id.mul
      ((monotone_cdf μ).measurable.sub measurable_const))).sub hmeas_int).const_mul _
  · have h0 : ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
    filter_upwards [h0] with x hx0
    unfold senProj1
    split_ifs with hxz
    · have hint_nn : 0 ≤ ∫ y in Set.Ioc 0 x, y ∂μ :=
        setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hy.1.le
      have hint_le : ∫ y in Set.Ioc 0 x, y ∂μ ≤ z := by
        calc ∫ y in Set.Ioc 0 x, y ∂μ ≤ ∫ _ in Set.Ioc 0 x, z ∂μ := by
              refine setIntegral_mono_on
                (IntegrableOn.of_bound (measure_lt_top _ _) aestronglyMeasurable_id z
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
                      rw [Real.norm_eq_abs, abs_of_pos hy.1]; exact hy.2.trans hxz))
                (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Ioc ?_
              intro y hy; exact hy.2.trans hxz
          _ = z * μ.real (Set.Ioc 0 x) := by
              simp [Measure.real, mul_comm]
          _ ≤ z * 1 := mul_le_mul_of_nonneg_left
                (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one) hz.le
          _ = z := mul_one z
      have hcdf_mono : cdf μ x ≤ cdf μ z := (monotone_cdf μ) hxz
      have hcdf_nn : 0 ≤ cdf μ x := cdf_nonneg μ x
      have hcdf_le1 : cdf μ z ≤ 1 := cdf_le_one μ z
      rw [abs_le]; constructor <;> nlinarith
    · simp [hz.le]

/-- Variance and covariance identities relating `senAsympVar μ z` to the linear combination
$h_{\mathrm{lin}}(x) = \frac{2}{z F(z)} h_1(x) - \frac{S}{F(z)} h_2(x)$. -/
theorem senAsympVar_eq_four_var_linComb (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z) (hFz : 0 < cdf μ z) :
    senAsympVar μ z =
      4 * Var[fun x : ℝ ↦ (2 / (z * cdf μ z)) * senCenteredProj1 μ z x -
        (senIndexRatio μ z / cdf μ z) * senCenteredProj2 μ z x; μ] := by
  have hpos_ae := ae_nonneg_of_Iic_zero hpos
  obtain ⟨hm1, hb1⟩ := measurable_and_ae_bounded_senProj1 μ hpos hz
  have hD1_abs : |senDelta1 μ z| ≤ z := abs_senDelta1_le μ hpos_ae hz.le
  have hmem1 : MemLp (senCenteredProj1 μ z) 2 μ := by
    refine memLp_of_bounded (a := -(3 * z)) (b := 3 * z) ?_
      (hm1.sub measurable_const).aestronglyMeasurable 2
    filter_upwards [hb1] with x hx
    have h1 := abs_le.mp hx
    have h2 := abs_le.mp hD1_abs
    dsimp only [Pi.sub_apply]
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hm2 : Measurable (senCenteredProj2 μ z) := by
    unfold senCenteredProj2 senProj2
    exact (((measurable_const.ite measurableSet_Iic measurable_const).add
      measurable_const).const_mul _).sub measurable_const
  have hmem2 : MemLp (senCenteredProj2 μ z) 2 μ := by
    refine memLp_of_bounded (a := -2) (b := 2) (ae_of_all _ fun x ↦ ?_)
      hm2.aestronglyMeasurable 2
    rw [senCenteredProj2_def, senProj2_def, senDelta2_def]
    have h1 := cdf_nonneg μ z
    have h2 := cdf_le_one μ z
    split_ifs <;> exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hmean1 : ∫ x, senCenteredProj1 μ z x ∂μ = 0 := by
    simp_rw [← uStatProj1_senKernel1_eq μ hpos hz]
    exact integral_uStatProj1 μ ((memLp_senKernel1 μ hpos_ae hz.le).integrable one_le_two)
  have hmean2 : ∫ x, senCenteredProj2 μ z x ∂μ = 0 := by
    simp_rw [← uStatProj1_senKernel2_eq μ hpos_ae hz.le]
    exact integral_uStatProj1 μ ((memLp_senKernel2 μ z).integrable one_le_two)
  have hcov_eq : cov[senCenteredProj1 μ z, senCenteredProj2 μ z; μ] = senCov12 μ z := by
    rw [covariance_eq_sub hmem1 hmem2, hmean1, hmean2, mul_zero, sub_zero]
    have hprod_eq : (fun x : ℝ ↦ senCenteredProj1 μ z x * senCenteredProj2 μ z x) =
        fun x : ℝ ↦ (1 / 2) * (senProj1 μ z x - senDelta1 μ z * (if x ≤ z then (1 : ℝ) else 0) -
          senProj1 μ z x * cdf μ z + senDelta1 μ z * cdf μ z) := by
      funext x
      rw [senCenteredProj1_def, senCenteredProj2_def, senProj1_def, senProj2_def, senDelta2_def]
      split_ifs <;> ring
    simp only [Pi.mul_apply]
    rw [hprod_eq, integral_const_mul]
    have hint_g1 : Integrable (senProj1 μ z) μ :=
      (hmem1.integrable one_le_two).add (integrable_const (senDelta1 μ z)) |>.congr
        (ae_of_all _ fun x ↦ by simp [senCenteredProj1])
    have hint_ind : Integrable (fun x : ℝ ↦ senDelta1 μ z * (if x ≤ z then (1 : ℝ) else 0)) μ :=
      (Integrable.of_bound
        (((measurable_const (a := (1 : ℝ))).indicator (s := Set.Iic z)
          measurableSet_Iic).aestronglyMeasurable.congr
          (ae_of_all _ fun x ↦ by by_cases h : x ≤ z <;> simp [h]))
        1 (ae_of_all _ fun x ↦ by split_ifs <;> norm_num)).const_mul _
    have hint_lhs : Integrable (fun x : ℝ ↦
        (senProj1 μ z x - senDelta1 μ z * (if x ≤ z then (1 : ℝ) else 0)) -
          senProj1 μ z x * cdf μ z) μ :=
      ((hint_g1.sub hint_ind).sub (hint_g1.mul_const (cdf μ z))).congr
        (ae_of_all _ fun x ↦ by simp)
    rw [integral_add hint_lhs (integrable_const (senDelta1 μ z * cdf μ z)),
      integral_sub ((hint_g1.sub hint_ind).congr (ae_of_all _ fun x ↦ by simp))
        (hint_g1.mul_const (cdf μ z)),
      integral_sub hint_g1 hint_ind, integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have hg1_mean : ∫ x, senProj1 μ z x ∂μ = senDelta1 μ z := by
      have : ∫ x, (senProj1 μ z x - senDelta1 μ z) ∂μ = 0 := hmean1
      rw [integral_sub hint_g1 (integrable_const (senDelta1 μ z)),
        integral_const, probReal_univ, one_smul, sub_eq_zero] at this
      exact this
    have hind_mean : ∫ x : ℝ, (if x ≤ z then (1 : ℝ) else 0) ∂μ = cdf μ z := by
      have hset : (fun x : ℝ ↦ if x ≤ z then (1 : ℝ) else 0) =
          (Set.Iic z).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
        funext x; simp [Set.indicator_apply]
      rw [hset, integral_indicator measurableSet_Iic, integral_const,
        measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul, mul_one,
        cdf_eq_real]
    rw [hg1_mean, hind_mean, senCov12]
    ring
  let a := 2 / (z * cdf μ z)
  let b := senIndexRatio μ z / cdf μ z
  have hvar_sub : Var[fun x : ℝ ↦ a * senCenteredProj1 μ z x - b * senCenteredProj2 μ z x; μ] =
      a ^ 2 * Var[senCenteredProj1 μ z; μ] + b ^ 2 * Var[senCenteredProj2 μ z; μ] -
        2 * a * b * cov[senCenteredProj1 μ z, senCenteredProj2 μ z; μ] := by
    have hsub_eq : (fun x : ℝ ↦ a * senCenteredProj1 μ z x - b * senCenteredProj2 μ z x) =
        (fun x ↦ a * senCenteredProj1 μ z x) + (fun x ↦ (-b) * senCenteredProj2 μ z x) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [hsub_eq, variance_add (hmem1.const_mul a) (hmem2.const_mul (-b)),
      variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right]
    ring
  rw [hvar_sub, hcov_eq, senAsympVar]
  dsimp only [a, b]
  field_simp [hz.ne', hFz.ne']
  ring

private lemma integrable_senKernel1_sub_delta1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    Integrable (fun y : ℝ ↦ senKernel1 z ![x, y] - senDelta1 μ z) μ := by
  refine (Integrable.of_bound
    ((measurable_senKernel1 z).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact measurable_id)).aestronglyMeasurable (z + |x|) ?_).sub
    (integrable_const (senDelta1 μ z))
  filter_upwards [hpos_ae] with y hy0
  rw [Real.norm_eq_abs]
  change |senKernel1 z ![x, y]| ≤ z + |x|
  rw [senKernel1_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hb1 : |(if x < y ∧ y ≤ z then z - x else 0)| ≤ z + |x| := by
    split_ifs with h1
    · rw [abs_of_nonneg (by linarith [h1.1, h1.2])]; linarith [le_abs_self x, neg_le_abs x]
    · rw [abs_zero]; exact add_nonneg hz.le (abs_nonneg x)
  have hb2 : |(if y < x ∧ x ≤ z then z - y else 0)| ≤ z + |x| := by
    split_ifs with h2
    · rw [abs_of_nonneg (by linarith [hy0, h2.2])]; linarith [abs_nonneg x]
    · rw [abs_zero]; exact add_nonneg hz.le (abs_nonneg x)
  calc |((if x < y ∧ y ≤ z then z - x else 0) + (if y < x ∧ x ≤ z then z - y else 0)) / 2|
      = |(if x < y ∧ y ≤ z then z - x else 0) + (if y < x ∧ x ≤ z then z - y else 0)| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ ((z + |x|) + (z + |x|)) / 2 := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
    _ = z + |x| := by ring

private lemma integrable_senKernel2_sub_delta2 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z x : ℝ) :
    Integrable (fun y : ℝ ↦ senKernel2 z ![x, y] - senDelta2 μ z) μ :=
  (Integrable.of_bound
    ((measurable_senKernel2 z).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact measurable_id)).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ abs_senKernel2_le z ![x, y])).sub (integrable_const (senDelta2 μ z))

private lemma integral_senKernel1_sub_delta1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0)
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    ∫ y : ℝ, (senKernel1 z ![x, y] - senDelta1 μ z) ∂μ = senCenteredProj1 μ z x := by
  have hint1 := integrable_senKernel1_sub_delta1 μ hpos_ae hz x
  have h1 := uStatProj1_senKernel1_eq μ hpos hz x
  rw [uStatProj1_eq_integral_finCons, uStatMean_def,
    integral_senKernel1_eq_senDelta1 μ hpos_ae hz.le, integral_finCons_fin2] at h1
  rw [integral_sub ((hint1.add (integrable_const (senDelta1 μ z))).congr
    (ae_of_all _ fun y ↦ by simp)) (integrable_const (senDelta1 μ z)),
    integral_const, probReal_univ, one_smul, h1, senCenteredProj1]

private lemma integral_senKernel2_sub_delta2 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    ∫ y : ℝ, (senKernel2 z ![x, y] - senDelta2 μ z) ∂μ = senCenteredProj2 μ z x := by
  have hint2 := integrable_senKernel2_sub_delta2 μ z x
  have h2 := uStatProj1_senKernel2_eq μ hpos_ae hz.le x
  rw [uStatProj1_eq_integral_finCons, uStatMean_def,
    integral_senKernel2_eq_senDelta2 μ hpos_ae hz.le, integral_finCons_fin2] at h2
  rw [integral_sub ((hint2.add (integrable_const (senDelta2 μ z))).congr
    (ae_of_all _ fun y ↦ by simp)) (integrable_const (senDelta2 μ z)),
    integral_const, probReal_univ, one_smul, h2, senCenteredProj2]

/-- **Theorem 3 (Repaired asymptotic normality of $\widehat{S}$, `\label{thm_sen2}`)**:
for an atomless probability measure $\mu$ on $\mathbb{R}$ supported on $(0, \infty)$ with
$z > 0$, $F(z) > 0$, and $\sigma^2 = \mathrm{senAsympVar}\,\mu\,z > 0$,
$$\sqrt{n}(\widehat{S}_n - S) \xrightarrow{d} \mathcal{N}(0, \sigma^2).$$ -/
theorem tendstoInDistribution_senEstimator_normal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z) (hFz : 0 < cdf μ z)
    (hvar_pos : 0 < senAsympVar μ z) :
    have : IsProbabilityMeasure (gaussianReal (0 : ℝ) ⟨senAsympVar μ z, hvar_pos.le⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal (0 : ℝ)
        ⟨senAsympVar μ z, hvar_pos.le⟩
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * (senEstimator z x - senIndexRatio μ z))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal (0 : ℝ) ⟨senAsympVar μ z, hvar_pos.le⟩) := by
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) ⟨senAsympVar μ z, hvar_pos.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal (0 : ℝ)
      ⟨senAsympVar μ z, hvar_pos.le⟩
  have hpos_ae := ae_nonneg_of_Iic_zero hpos
  let Fz := cdf μ z
  have hFz_pos : 0 < Fz := hFz
  let S := senIndexRatio μ z
  let hLin (y : Fin 2 → ℝ) : ℝ :=
    (2 / (z * Fz)) * (senKernel1 z y - senDelta1 μ z) -
      (S / Fz) * (senKernel2 z y - senDelta2 μ z)
  have hhLin_meas : Measurable hLin :=
    (((measurable_senKernel1 z).sub measurable_const).const_mul _).sub
      (((measurable_senKernel2 z).sub measurable_const).const_mul _)
  have hhLin_sym : IsSymmetricKernel hLin := by
    intro σ y
    dsimp [hLin]
    rw [isSymmetricKernel_senKernel1 z σ y, isSymmetricKernel_senKernel2 z σ y]
  have hhLin_mem2 : MemLp hLin 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
    refine memLp_of_bounded (a := -(4 * z / (z * Fz) + 2 * |S| / Fz))
      (b := 4 * z / (z * Fz) + 2 * |S| / Fz) ?_ hhLin_meas.aestronglyMeasurable 2
    have hD1_abs : |senDelta1 μ z| ≤ z := abs_senDelta1_le μ hpos_ae hz.le
    have hD2_abs : |senDelta2 μ z| ≤ 1 := abs_senDelta2_le μ z
    filter_upwards [ae_nonneg_pi2 hpos_ae] with y hy
    have hk1 := abs_senKernel1_le hz.le hy.1 hy.2
    have hk2 := abs_senKernel2_le z y
    dsimp [hLin]
    have hpos_a : 0 < 2 / (z * Fz) := by positivity
    have hnn_b : 0 ≤ |S| / Fz := by positivity
    have hterm1 : |(2 / (z * Fz)) * (senKernel1 z y - senDelta1 μ z)| ≤ 4 * z / (z * Fz) := by
      rw [abs_mul, abs_of_pos hpos_a]
      have hd : |senKernel1 z y - senDelta1 μ z| ≤ 2 * z :=
        (abs_sub _ _).trans (by linarith)
      calc (2 / (z * Fz)) * |senKernel1 z y - senDelta1 μ z|
            ≤ (2 / (z * Fz)) * (2 * z) := mul_le_mul_of_nonneg_left hd hpos_a.le
        _ = 4 * z / (z * Fz) := by ring
    have hterm2 : |(S / Fz) * (senKernel2 z y - senDelta2 μ z)| ≤ 2 * |S| / Fz := by
      rw [abs_mul, abs_div, abs_of_pos hFz_pos]
      have hd : |senKernel2 z y - senDelta2 μ z| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      calc (|S| / Fz) * |senKernel2 z y - senDelta2 μ z|
            ≤ (|S| / Fz) * 2 := mul_le_mul_of_nonneg_left hd hnn_b
        _ = 2 * |S| / Fz := by ring
    have htot := abs_sub ((2 / (z * Fz)) * (senKernel1 z y - senDelta1 μ z))
      ((S / Fz) * (senKernel2 z y - senDelta2 μ z))
    exact Set.mem_Icc.mpr (abs_le.mp (by linarith))
  have hhLin_mean : uStatMean μ hLin = 0 := by
    rw [uStatMean_def]; dsimp [hLin]
    have hint1 : Integrable (fun y : Fin 2 → ℝ ↦ senKernel1 z y - senDelta1 μ z)
        (Measure.pi fun _ : Fin 2 ↦ μ) :=
      ((memLp_senKernel1 μ hpos_ae hz.le).integrable one_le_two).sub
        (integrable_const (senDelta1 μ z))
    have hint2 : Integrable (fun y : Fin 2 → ℝ ↦ senKernel2 z y - senDelta2 μ z)
        (Measure.pi fun _ : Fin 2 ↦ μ) :=
      ((memLp_senKernel2 μ z).integrable one_le_two).sub (integrable_const (senDelta2 μ z))
    rw [integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, integral_sub ((hint1.add (integrable_const (senDelta1 μ z))).congr
        (ae_of_all _ fun y ↦ by simp)) (integrable_const (senDelta1 μ z)),
      integral_sub ((hint2.add (integrable_const (senDelta2 μ z))).congr
        (ae_of_all _ fun y ↦ by simp)) (integrable_const (senDelta2 μ z)),
      integral_const, integral_const, probReal_univ, one_smul,
      integral_senKernel1_eq_senDelta1 μ hpos_ae hz.le,
      integral_senKernel2_eq_senDelta2 μ hpos_ae hz.le]
    ring
  have hproj_lin : uStatProj1 μ hLin =
      fun x : ℝ ↦ (2 / (z * Fz)) * senCenteredProj1 μ z x -
        (S / Fz) * senCenteredProj2 μ z x := by
    funext x
    rw [uStatProj1_eq_integral_finCons, hhLin_mean, sub_zero, integral_finCons_fin2]
    dsimp [hLin]
    have hint1 := integrable_senKernel1_sub_delta1 μ hpos_ae hz x
    have hint2 := integrable_senKernel2_sub_delta2 μ z x
    rw [integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul, integral_senKernel1_sub_delta1 μ hpos hpos_ae hz x,
      integral_senKernel2_sub_delta2 μ hpos_ae hz x]
  have hclt_lin : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * empiricalUStat 2 hLin x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal (0 : ℝ) ⟨senAsympVar μ z, hvar_pos.le⟩) := by
    have h0 := tendstoInDistribution_orderedUStatistic (r := 1) μ hhLin_sym hhLin_mem2
    simp_rw [← empiricalUStat_eq_orderedUStatistic hhLin_sym, hhLin_mean, sub_zero] at h0
    have hv_eq : NNReal.mk (((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ hLin; μ])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
        ⟨senAsympVar μ z, hvar_pos.le⟩ := by
      apply Subtype.ext
      change ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ hLin; μ] = senAsympVar μ z
      rw [senAsympVar_eq_four_var_linComb μ hpos hz hFz, hproj_lin]
      norm_num
      rfl
    have hpm_eq :
        (⟨(gaussianReal 0 (NNReal.mk (((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ hLin; μ])
          (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)))).map (id : ℝ → ℝ),
          by infer_instance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 ⟨senAsympVar μ z, hvar_pos.le⟩).map (id : ℝ → ℝ),
          by infer_instance⟩ := by
      apply Subtype.ext
      exact congrArg (fun v : ℝ≥0 ↦ (gaussianReal 0 v).map (id : ℝ → ℝ)) hv_eq
    refine ⟨h0.forall_aemeasurable, by fun_prop, ?_⟩
    have h0_t := h0.tendsto
    simp only [Nat.cast_one] at h0_t
    exact hpm_eq ▸ h0_t
  let Z_n (n : ℕ) (x : Fin n → ℝ) : ℝ := √(n : ℝ) * empiricalUStat 2 hLin x
  let Y_n (n : ℕ) (x : Fin n → ℝ) : ℝ := senUStat2 z x / Fz
  have hY_meas (n : ℕ) : AEMeasurable (Y_n n) (Measure.pi fun _ : Fin n ↦ μ) :=
    ((measurable_empiricalUStat (measurable_senKernel2 z)
      fun i ↦ measurable_pi_apply i).div_const Fz).aemeasurable
  have hY_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ μ).real {x : Fin n → ℝ | ε ≤ |Y_n n x - 1|}) atTop (𝓝 0) := by
    intro ε hε
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_const_nhds (x := 4 / (ε * Fz) ^ 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) |>.eventually
          (gt_mem_nhds (by rw [mul_zero]; exact hδ))] with n hn hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    let πn := Measure.pi fun _ : Fin n ↦ μ
    have hmem2 (e : Fin 2 ↪o Fin n) :
        MemLp (fun x : Fin n → ℝ ↦ senKernel2 z (x ∘ e)) 2 πn :=
      memLp_of_bounded (a := -1) (b := 1)
        (ae_of_all _ fun x ↦ Set.mem_Icc.mpr (abs_le.mp (abs_senKernel2_le z (x ∘ e))))
        ((measurable_senKernel2 z).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))).aestronglyMeasurable 2
    have hvar := variance_empiricalUStat_le (d := 2) (n := n) (hd := by decide) (hdn := by omega)
      measurable_pi_apply (iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
        (X := fun _ (a : ℝ) ↦ a) (fun _ ↦ aemeasurable_id))
      (measurable_senKernel2 z) hmem2 (V := 1) fun e ↦ by
        change Var[fun x : Fin n → ℝ ↦ senKernel2 z (x ∘ e); πn] ≤ 1
        rw [variance_eq_sub (hmem2 e)]
        have hsq_le : ∫ x, (senKernel2 z (x ∘ e)) ^ 2 ∂πn ≤ 1 := by
          calc ∫ x, (senKernel2 z (x ∘ e)) ^ 2 ∂πn ≤ ∫ _, (1 : ℝ) ∂πn := by
                refine integral_mono_ae (hmem2 e).integrable_sq (integrable_const (1 : ℝ))
                  (ae_of_all _ fun x ↦ ?_)
                have := pow_le_pow_left₀ (abs_nonneg _) (abs_senKernel2_le z (x ∘ e)) 2
                rw [sq_abs] at this
                exact this.trans_eq (one_pow 2)
            _ = 1 := by simp
        simp only [Pi.pow_apply]
        linarith [sq_nonneg (∫ x, senKernel2 z (x ∘ e) ∂πn)]
    have hcheb_enn := ProbabilityTheory.meas_ge_le_variance_div_sq
      (X := senUStat2 z) (memLp_empiricalUStat hmem2) (mul_pos hε hFz_pos)
    rw [(integral_senUStat1_and_senUStat2 μ hpos_ae hz.le hn).2, senDelta2_def] at hcheb_enn
    have hcheb : πn.real {x : Fin n → ℝ | ε * Fz ≤ |senUStat2 z x - Fz|} ≤
        Var[senUStat2 z; πn] / (ε * Fz) ^ 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    have hsub_ev : {x : Fin n → ℝ | ε ≤ |Y_n n x - 1|} ⊆
        {x : Fin n → ℝ | ε * Fz ≤ |senUStat2 z x - Fz|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Y_n] at hx ⊢
      have heq : Y_n n x - 1 = (senUStat2 z x - Fz) / Fz := by
        dsimp [Y_n]; field_simp [hFz_pos.ne']
      rw [heq, abs_div, abs_of_pos hFz_pos, le_div_iff₀ hFz_pos] at hx
      exact hx
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbound : (((2 : ℕ) : ℝ) ^ 2 / (n : ℝ) * 1) / (ε * Fz) ^ 2 =
        (4 / (ε * Fz) ^ 2) * (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
      norm_num
    exact ((measureReal_mono hsub_ev).trans (hcheb.trans
      (div_le_div_of_nonneg_right hvar (by positivity)))).trans_lt (by rwa [hbound])
  have hdiv :=
    hclt_lin.div_of_tendsto_measure_abs_sub_ge (one_ne_zero : (1 : ℝ) ≠ 0) hY_meas hY_prob
  simp only [div_one] at hdiv
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv
    (fun n ↦ (measurable_const.mul ((measurable_senEstimator z).sub measurable_const)).aemeasurable)
    fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_ge_atTop 2,
    (Metric.tendsto_nhds.mp (hY_prob (1 / 2) (by norm_num))) η hη] with n hn hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt ⊢
  have hsub : {x : Fin n → ℝ | ε ≤ dist (√(n : ℝ) * (senEstimator z x - S)) (Z_n n x / Y_n n x)} ⊆
      {x : Fin n → ℝ | 1 / 2 ≤ |Y_n n x - 1|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_contra! hnot
    have hY_pos : 0 < Y_n n x := by linarith [(abs_lt.mp hnot).1]
    have hU2_pos : 0 < senUStat2 z x := by
      dsimp [Y_n] at hY_pos
      exact (div_pos_iff_of_pos_right hFz_pos).mp hY_pos
    have hid_eq : √(n : ℝ) * (senEstimator z x - S) = Z_n n x / Y_n n x := by
      dsimp [Z_n, Y_n]
      have hch_ne : ((n.choose 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
      have hU_lin : empiricalUStat 2 hLin x =
          (2 / (z * Fz)) * (senUStat1 z x - senDelta1 μ z) -
            (S / Fz) * (senUStat2 z x - senDelta2 μ z) := by
        rw [senUStat1_def, senUStat2_def, empiricalUStat_def, empiricalUStat_def,
          empiricalUStat_def]
        dsimp only [hLin]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul]
        field_simp [hz.ne', hFz_pos.ne', hch_ne]
      rw [hU_lin, senEstimator_def]
      dsimp [S]
      rw [senIndexRatio_def, senDelta2_def]
      field_simp [hz.ne', hFz_pos.ne', hU2_pos.ne']
      ring
    rw [hid_eq, dist_self] at hx
    linarith
  exact (measureReal_mono hsub).trans_lt hlt

end SenAsymptoticNormality

end Papers.arxiv_2603_17327
