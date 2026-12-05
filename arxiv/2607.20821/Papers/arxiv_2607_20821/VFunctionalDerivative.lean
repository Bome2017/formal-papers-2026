module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Basic
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.Probability.Cdf
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# V-Functionals, Counterexample, and Repaired Quasi-Hadamard Derivatives

Formalizes multivariate $V$-functionals, empirical $V$-statistics, exact multilinear expansions,
the counterexample refuting literal sup-norm quasi-Hadamard differentiability under `\label{ass:vg}`
alone, and two repaired forms of `\label{prop:vg_derivative}` Part (a) for `arXiv:2607.20821v1`,
inside `namespace Papers.arxiv_2607_20821`.

## Main declarations

- `Papers.arxiv_2607_20821.vFunctional`, `Papers.arxiv_2607_20821.vMarginalKernel`,
  `Papers.arxiv_2607_20821.empVFunctional`,
  `Papers.arxiv_2607_20821.empVFunctional_eq_vFunctional_empiricalMeasure`
- `Papers.arxiv_2607_20821.vFunctional_add_smul_expand`,
  `Papers.arxiv_2607_20821.vFunctional_signed_expand`,
  `Papers.arxiv_2607_20821.abs_vFunctional_signed_sub_linear_le`
- `Papers.arxiv_2607_20821.counterexampleKernel`,
  `Papers.arxiv_2607_20821.counterexampleMeasure`,
  `Papers.arxiv_2607_20821.abs_cdf_counterexampleMeasure_sub_le`,
  `Papers.arxiv_2607_20821.tendstoUniformly_normalized_cdf_counterexample`,
  `Papers.arxiv_2607_20821.tendsto_atTop_counterexample_quotient`
- `Papers.arxiv_2607_20821.boundedVariationOn_measureReal_Iic`,
  `Papers.arxiv_2607_20821.vectorMeasure_measureReal_Iic`,
  `Papers.arxiv_2607_20821.integral_sub_eq_lim_sub_integral_leftLim_vectorMeasure`,
  `Papers.arxiv_2607_20821.integral_sub_eq_neg_integral_leftLim_vectorMeasure`,
  `Papers.arxiv_2607_20821.tendsto_integral_sub_of_tendstoUniformly_bv`,
  `Papers.arxiv_2607_20821.tendsto_vFunctional_quotient_of_boundedVariation` (Form A),
  `Papers.arxiv_2607_20821.tendsto_vFunctional_product_quotient_of_tendstoUniformly` (Form B)

## Source correspondence

Corresponds to Appendix E of
`ball_codifference.tex`:
- `\label{eq:Vg}`: `vFunctional`, `vMarginalKernel`, `empVFunctional`,
  `empVFunctional_eq_vFunctional_empiricalMeasure`.
- `\label{eq:product_expansion}`: `vFunctional_add_smul_expand`, `vFunctional_signed_expand`,
  `abs_vFunctional_signed_sub_linear_le`.
- `\label{ass:vg}` and literal `\label{prop:vg_derivative}` counterexample:
  `counterexampleKernel`, `counterexampleMeasure`, `vFunctional_counterexampleKernel_unitUniform`,
  `vMarginalKernel_counterexampleKernel_unitUniform`, `abs_cdf_counterexampleMeasure_sub_le`,
  `tendstoUniformly_normalized_cdf_counterexample`, `tendsto_atTop_counterexample_quotient`.
- `\label{prop:vg_derivative}` Part (a) repairs (for `q = 1`): `boundedVariationOn_measureReal_Iic`,
  `vectorMeasure_measureReal_Iic`, `integral_sub_eq_lim_sub_integral_leftLim_vectorMeasure`,
  `integral_sub_eq_neg_integral_leftLim_vectorMeasure`,
  `tendsto_integral_sub_of_tendstoUniformly_bv`,
  `tendsto_vFunctional_quotient_of_boundedVariation` (Form A), and
  `tendsto_vFunctional_product_quotient_of_tendstoUniformly` (Form B).

## Formalization Notes

In Appendix E, the proof of `\label{prop:vg_derivative}` claims that any
sup-norm convergent sequence $(v_n)$ of tangent perturbations has uniformly bounded total variation.
This is false and causes literal sup-norm quasi-Hadamard differentiability tangentially to
$\mathbb{C}^q$ to fail under `\label{ass:vg}` alone, as shown by `counterexampleKernel` under
`unitUniformMeasure` and `counterexampleMeasure`. Form A repairs Part (a) on $\mathbb{R}$ ($q = 1$)
by assuming uniform bounded total variation on perturbations; Form B assumes product bounded
variation on the kernel $g$ itself for full sup-norm differentiability ($q = 1$). The multilinear
expansions (`vFunctional_add_smul_expand`, `vFunctional_signed_expand`) hold for arbitrary
measurable spaces $\alpha$ (including $\mathbb{R}^q$). Part (b) (unconditional $V$-statistic CLT for
arbitrary $\alpha$ and Stieltjes covariance identity for $q = 1$) is formalized in
`Papers/arxiv_2607_20821/VFunctionalCLT.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. V-Functionals, Marginal Kernels, Empirical V-Statistics, and Multilinear Expansion -/

section VFunctionalDefs

variable {α : Type*} [MeasurableSpace α]

/-- The multivariate $V$-functional
$V_g(F) = \int g(x_1, \dots, x_m) \, \mathrm{d}F^{\otimes m}(x)$. -/
noncomputable def vFunctional (m : ℕ) (g : (Fin m → α) → ℝ) (F : Measure α) : ℝ :=
  ∫ x, g x ∂(Measure.pi fun _ : Fin m ↦ F)

/-- Defining formula for `vFunctional`. -/
lemma vFunctional_def (m : ℕ) (g : (Fin m → α) → ℝ) (F : Measure α) :
    vFunctional m g F = ∫ x, g x ∂(Measure.pi fun _ : Fin m ↦ F) := rfl

@[simp]
lemma vFunctional_const (m : ℕ) (F : Measure α) [IsProbabilityMeasure F] (c : ℝ) :
    vFunctional m (fun _ ↦ c) F = c := by
  rw [vFunctional_def, integral_const, probReal_univ, one_smul]

/-- Linearity of `vFunctional` in kernel addition. -/
theorem vFunctional_add {m : ℕ} {g₁ g₂ : (Fin m → α) → ℝ} {F : Measure α}
    (h₁ : Integrable g₁ (Measure.pi fun _ : Fin m ↦ F))
    (h₂ : Integrable g₂ (Measure.pi fun _ : Fin m ↦ F)) :
    vFunctional m (fun x ↦ g₁ x + g₂ x) F = vFunctional m g₁ F + vFunctional m g₂ F := by
  rw [vFunctional_def, vFunctional_def, vFunctional_def, integral_add h₁ h₂]

/-- Scalar homogeneity of `vFunctional`. -/
theorem vFunctional_smul (m : ℕ) (c : ℝ) (g : (Fin m → α) → ℝ) (F : Measure α) :
    vFunctional m (fun x ↦ c * g x) F = c * vFunctional m g F := by
  rw [vFunctional_def, vFunctional_def, integral_const_mul]

/-- Absolute bound on `vFunctional` for bounded measurable kernels under a finite measure. -/
theorem abs_vFunctional_le {m : ℕ} {g : (Fin m → α) → ℝ} {F : Measure α} [IsFiniteMeasure F]
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    |vFunctional m g F| ≤ M * (F.real Set.univ) ^ m := by
  rw [vFunctional_def]
  have hint : Integrable (fun x ↦ |g x|) (Measure.pi fun _ : Fin m ↦ F) :=
    (Integrable.of_bound hg_meas.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd x)).abs
  refine (abs_integral_le_integral_abs).trans ((integral_mono hint (integrable_const M)
    hg_bd).trans_eq ?_)
  rw [integral_const, smul_eq_mul, mul_comm, measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, measureReal_def]

/-- The $i$-th marginal kernel
$g_{i, F}(x) = \int g(\mathrm{update}\,y\,i\,x)\,\mathrm{d}F^{\otimes m}(y)$. -/
noncomputable def vMarginalKernel (m : ℕ) (g : (Fin m → α) → ℝ) (F : Measure α) (i : Fin m)
    (x : α) : ℝ :=
  ∫ y, g (Function.update y i x) ∂(Measure.pi fun _ : Fin m ↦ F)

/-- Defining formula for `vMarginalKernel`. -/
lemma vMarginalKernel_def (m : ℕ) (g : (Fin m → α) → ℝ) (F : Measure α) (i : Fin m) (x : α) :
    vMarginalKernel m g F i x =
      ∫ y, g (Function.update y i x) ∂(Measure.pi fun _ : Fin m ↦ F) := rfl

@[simp]
lemma vMarginalKernel_const (m : ℕ) (F : Measure α) [IsProbabilityMeasure F] (c : ℝ)
    (i : Fin m) (x : α) : vMarginalKernel m (fun _ ↦ c) F i x = c := by
  rw [vMarginalKernel_def, integral_const, probReal_univ, one_smul]

/-- Measurability of `vMarginalKernel` for measurable kernels. -/
theorem measurable_vMarginalKernel {m : ℕ} {g : (Fin m → α) → ℝ} (F : Measure α)
    [IsFiniteMeasure F] (hg : Measurable g) (i : Fin m) :
    Measurable (vMarginalKernel m g F i) := by
  have hmeas_upd : Measurable (fun p : α × (Fin m → α) ↦ g (Function.update p.2 i p.1)) :=
    hg.comp (measurable_pi_iff.mpr fun j ↦ by
      classical
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact measurable_fst
      · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_snd)
  exact hmeas_upd.stronglyMeasurable.integral_prod_right.measurable

/-- Pointwise absolute bound on `vMarginalKernel` under a probability measure. -/
theorem abs_vMarginalKernel_le {m : ℕ} {g : (Fin m → α) → ℝ} {F : Measure α}
    [IsProbabilityMeasure F] (hg : Measurable g) {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M)
    (i : Fin m) (x : α) : |vMarginalKernel m g F i x| ≤ M := by
  rw [vMarginalKernel_def]
  have hmeas_y : Measurable (fun y : Fin m → α ↦ g (Function.update y i x)) :=
    hg.comp (measurable_pi_iff.mpr fun j ↦ by
      classical
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne hj]; exact measurable_pi_apply j)
  have hint : Integrable (fun y ↦ |g (Function.update y i x)|) (Measure.pi fun _ : Fin m ↦ F) :=
    (Integrable.of_bound hmeas_y.aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hg_bd _)).abs
  refine (abs_integral_le_integral_abs).trans ((integral_mono hint (integrable_const M)
    fun _ ↦ hg_bd _).trans_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

/-- The empirical $V$-statistic
$V_g(F_n) = n^{-m} \sum_{\iota : \mathrm{Fin}\,m \to \mathrm{Fin}\,n} g(x \circ \iota)$
on a finite sample $x : \mathrm{Fin}\,n \to \alpha$. -/
noncomputable def empVFunctional {α : Type*} (m n : ℕ) (g : (Fin m → α) → ℝ)
    (x : Fin n → α) : ℝ :=
  ((n : ℝ) ^ m)⁻¹ * ∑ ι : Fin m → Fin n, g (x ∘ ι)

/-- Defining formula for `empVFunctional`. -/
lemma empVFunctional_def {α : Type*} (m n : ℕ) (g : (Fin m → α) → ℝ) (x : Fin n → α) :
    empVFunctional m n g x = ((n : ℝ) ^ m)⁻¹ * ∑ ι : Fin m → Fin n, g (x ∘ ι) := rfl

@[simp]
lemma empVFunctional_const {α : Type*} (m : ℕ) {n : ℕ} (hn : 0 < n) (c : ℝ) (x : Fin n → α) :
    empVFunctional m n (fun _ ↦ c) x = c := by
  rw [empVFunctional_def, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  have hne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')
  push_cast; field_simp [hne]

@[simp]
lemma empVFunctional_zero_right {α : Type*} {m : ℕ} (hm : 0 < m) (g : (Fin m → α) → ℝ)
    (x : Fin 0 → α) : empVFunctional m 0 g x = 0 := by
  rw [empVFunctional_def, Nat.cast_zero, zero_pow hm.ne', inv_zero, zero_mul]

private lemma pi_empiricalFiniteMeasure {m n : ℕ} (x : Fin n → α) :
    Measure.pi (fun _ : Fin m ↦ (TauCeti.Probability.empiricalFiniteMeasure x : Measure α)) =
      ∑ ι : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ • Measure.dirac (x ∘ ι) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), ← Finset.mul_sum]
  have hind (ι : Fin m → Fin n) :
      (Set.univ.pi s).indicator (1 : (Fin m → α) → ℝ≥0∞) (x ∘ ι) =
        ∏ i : Fin m, (s i).indicator (1 : α → ℝ≥0∞) (x (ι i)) := by
    classical
    by_cases h : ∀ i : Fin m, x (ι i) ∈ s i
    · rw [Set.indicator_of_mem (fun i _ ↦ h i), Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (h i), Pi.one_apply]).symm
    · rw [Set.indicator_of_notMem (fun hm : (x ∘ ι) ∈ Set.univ.pi s ↦ h fun i ↦
        hm i (Set.mem_univ i))]
      push Not at h; obtain ⟨i₀, hi₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind, ← Fintype.prod_sum (fun (i : Fin m) (j : Fin n) ↦
    (s i).indicator (1 : α → ℝ≥0∞) (x j))]
  rw [show ((n : ℝ≥0∞) ^ m)⁻¹ = ∏ _ : Fin m, (n : ℝ≥0∞)⁻¹ by
      rw [ENNReal.inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_mul_distrib]
  exact (Finset.prod_congr rfl fun i _ ↦ by
    rw [TauCeti.Probability.empiricalFiniteMeasure_apply (hs i), Fintype.card_fin]).symm

/-- For $n > 0$ and measurable `g`, the empirical $V$-statistic equals the $V$-functional evaluated
at the empirical finite measure `TauCeti.Probability.empiricalFiniteMeasure x`. -/
theorem empVFunctional_eq_vFunctional_empiricalFiniteMeasure {m n : ℕ} (hn : 0 < n)
    {g : (Fin m → α) → ℝ} (hg : Measurable g) (x : Fin n → α) :
    empVFunctional m n g x =
      vFunctional m g (TauCeti.Probability.empiricalFiniteMeasure x : Measure α) := by
  rw [vFunctional_def, pi_empiricalFiniteMeasure x, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac' g _ hg.stronglyMeasurable, smul_eq_mul]
    rw [← Finset.mul_sum, empVFunctional_def]
    congr 1; rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  · intro ι _
    exact (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')))

/-- For `[NeZero n]` ($n > 0$) and measurable `g`, the empirical $V$-statistic equals the
$V$-functional evaluated at `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empVFunctional_eq_vFunctional_empiricalMeasure {m n : ℕ} [NeZero n]
    {g : (Fin m → α) → ℝ} (hg : Measurable g) (x : Fin n → α) :
    empVFunctional m n g x =
      vFunctional m g (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [empVFunctional_eq_vFunctional_empiricalFiniteMeasure (NeZero.pos n) hg x,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]

end VFunctionalDefs

/-! ### 2. Multilinear Expansion and Remainder Bounds -/

section MultilinearExpansion

variable {α : Type*} [MeasurableSpace α]

private noncomputable def signedPiIntegral {m : ℕ} (μp μm : Fin m → Measure α)
    (g : (Fin m → α) → ℝ) : ℝ :=
  ∑ S : Finset (Fin m), (-1 : ℝ) ^ S.card *
    ∫ x, g x ∂(Measure.pi fun i ↦ if i ∈ S then μm i else μp i)

private noncomputable def coordFiberIntegral {m : ℕ} (i : Fin m)
    (ρ : {j : Fin m // j ≠ i} → Measure α) (g : (Fin m → α) → ℝ) (a : α) : ℝ :=
  ∫ u : {j : Fin m // j ≠ i} → α,
    g (fun j ↦ if hj : j = i then a else u ⟨j, hj⟩) ∂(Measure.pi ρ)

private lemma integrable_pi_of_bounded {m : ℕ} {g : (Fin m → α) → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) (μ : Fin m → Measure α) [∀ i, IsFiniteMeasure (μ i)] :
    Integrable g (Measure.pi μ) :=
  Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd x)

private lemma signedPiIntegral_zero_right {m : ℕ} (μp : Fin m → Measure α)
    [∀ i, IsFiniteMeasure (μp i)] (g : (Fin m → α) → ℝ) :
    signedPiIntegral μp (fun _ ↦ 0) g = ∫ x, g x ∂(Measure.pi μp) := by
  classical
  rw [signedPiIntegral, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hSne
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    have hpi : Measure.pi (fun i ↦ if i ∈ S then (0 : Measure α) else μp i) = 0 := by
      have : ∀ i, SigmaFinite (if i ∈ S then (0 : Measure α) else μp i) := fun i ↦ by
        split_ifs <;> infer_instance
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp [hpi]
  · intro hem; exact absurd (Finset.mem_univ ∅) hem

private lemma finset_sum_split_at {m : ℕ} (i : Fin m) (f : Finset (Fin m) → ℝ) :
    ∑ S : Finset (Fin m), f S =
      ∑ S ∈ (Finset.univ.erase i).powerset, (f S + f (insert i S)) := by
  classical
  have hnot : i ∉ Finset.univ.erase i := Finset.notMem_erase i _
  have hpow : (Finset.univ : Finset (Finset (Fin m))) =
      (Finset.univ.erase i).powerset ∪ ((Finset.univ.erase i).powerset.image (insert i)) := by
    rw [← Finset.powerset_insert (Finset.univ.erase i) i,
      Finset.insert_erase (Finset.mem_univ i)]; ext S; simp
  have hdisj : Disjoint (Finset.univ.erase i).powerset
      ((Finset.univ.erase i).powerset.image (insert i)) := by
    rw [Finset.disjoint_left]; rintro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact hnot (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self i T))
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_add_distrib]
  intro T₁ hT₁ T₂ hT₂ hEq; ext j
  by_cases hj : j = i
  · subst hj; exact ⟨fun h ↦ absurd h fun hm ↦ hnot (Finset.mem_powerset.mp hT₁ hm),
      fun h ↦ absurd h fun hm ↦ hnot (Finset.mem_powerset.mp hT₂ hm)⟩
  · simpa [Finset.mem_insert, hj] using Finset.ext_iff.mp hEq j

private lemma measurable_piSplit_fn {m : ℕ} (i : Fin m) {g : (Fin m → α) → ℝ} (hg : Measurable g) :
    Measurable (fun p : α × ({j : Fin m // j ≠ i} → α) ↦
      g (fun j ↦ if hj : j = i then p.1 else p.2 ⟨j, hj⟩)) :=
  hg.comp (measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp only [↓reduceDIte]; exact measurable_fst
    · simp only [hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : {k : Fin m // k ≠ i})).comp measurable_snd)

private lemma integral_pi_split_at {m : ℕ} (i : Fin m) (ν : Fin m → Measure α)
    [∀ j, IsFiniteMeasure (ν j)] {g : (Fin m → α) → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    ∫ x, g x ∂(Measure.pi ν) =
      ∫ a, coordFiberIntegral i (fun j ↦ ν j.1) g a ∂(ν i) := by
  classical
  let G := fun p : α × ({j : Fin m // j ≠ i} → α) ↦
    g (fun j ↦ if hj : j = i then p.1 else p.2 ⟨j, hj⟩)
  have hG_int : Integrable G ((ν i).prod (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ ν j.1)) :=
    Integrable.of_bound (measurable_piSplit_fn i hg).aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hg_bd _)
  have hmp := TauCeti.measurePreserving_piSplitAt ν i
  have hcomp : ∫ x, g x ∂(Measure.pi ν) =
      ∫ x, G (Equiv.piSplitAt i (fun _ : Fin m ↦ α) x) ∂(Measure.pi ν) := by
    congr 1; funext x; dsimp [G, Equiv.piSplitAt]; congr 1; funext j
    by_cases hj : j = i <;> simp [hj]
  rw [hcomp, ← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hG_int.aestronglyMeasurable), hmp.map_eq, integral_prod G hG_int]
  rfl

private lemma signedPiIntegral_split_coord {m : ℕ} (i : Fin m) (μp μm : Fin m → Measure α)
    [∀ j, IsFiniteMeasure (μp j)] [∀ j, IsFiniteMeasure (μm j)]
    {g : (Fin m → α) → ℝ} (hg : Measurable g) {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    signedPiIntegral μp μm g =
      ∑ S ∈ (Finset.univ.erase i).powerset, (-1 : ℝ) ^ S.card *
        (∫ a, coordFiberIntegral i (fun j ↦ if j.1 ∈ S then μm j.1 else μp j.1) g a ∂(μp i) -
         ∫ a, coordFiberIntegral i (fun j ↦ if j.1 ∈ S then μm j.1 else μp j.1) g a ∂(μm i)) := by
  classical
  rw [signedPiIntegral, finset_sum_split_at i]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hiS : i ∉ S := fun h ↦ Finset.notMem_erase i _ (Finset.mem_powerset.mp hS h)
  have h1 : ∀ j, IsFiniteMeasure (if j ∈ S then μm j else μp j) := fun _ ↦ by
    split_ifs <;> infer_instance
  have h2 : ∀ j, IsFiniteMeasure (if j ∈ insert i S then μm j else μp j) := fun _ ↦ by
    split_ifs <;> infer_instance
  rw [integral_pi_split_at i _ hg hg_bd, integral_pi_split_at i _ hg hg_bd,
    Finset.card_insert_of_notMem hiS, pow_succ, mul_neg_one]
  have hpi : (fun j : {j : Fin m // j ≠ i} ↦ if j.1 ∈ insert i S then μm j.1 else μp j.1) =
      fun j : {j : Fin m // j ≠ i} ↦ if j.1 ∈ S then μm j.1 else μp j.1 := by
    funext j; simp [Finset.mem_insert, j.2]
  simp only [hiS, ↓reduceIte, Finset.mem_insert_self, hpi]; ring

private lemma integrable_coordFiberIntegral {m : ℕ} (i : Fin m)
    (ρ : {j : Fin m // j ≠ i} → Measure α) [∀ j, IsFiniteMeasure (ρ j)]
    (ν : Measure α) [IsFiniteMeasure ν] {g : (Fin m → α) → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    Integrable (coordFiberIntegral i ρ g) ν := by
  have hmeas_int : Measurable (coordFiberIntegral i ρ g) :=
    (measurable_piSplit_fn i hg).stronglyMeasurable.integral_prod_right.measurable
  refine Integrable.of_bound hmeas_int.aestronglyMeasurable
    (M * (Measure.pi ρ).real Set.univ) (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, coordFiberIntegral]
  have hmeas_u : Measurable (fun u : {j : Fin m // j ≠ i} → α ↦
      g (fun j ↦ if hj : j = i then a else u ⟨j, hj⟩)) :=
    (measurable_piSplit_fn i hg).comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun u ↦ |g (fun j ↦ if hj : j = i then a else u ⟨j, hj⟩)|)
      (Measure.pi ρ) :=
    (Integrable.of_bound hmeas_u.aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hg_bd _)).abs
  refine (abs_integral_le_integral_abs).trans ((integral_mono hint (integrable_const M)
    fun _ ↦ hg_bd _).trans_eq ?_)
  rw [integral_const, smul_eq_mul, mul_comm]

private instance isFiniteMeasure_ofReal_smul (c : ℝ) (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩

private instance isFiniteMeasure_update {m : ℕ} [DecidableEq (Fin m)] (μ : Fin m → Measure α)
    [∀ j, IsFiniteMeasure (μ j)] (i : Fin m) (ν : Measure α) [IsFiniteMeasure ν] (j : Fin m) :
    IsFiniteMeasure (Function.update μ i ν j) := by
  by_cases hj : j = i
  · rw [hj, Function.update_self]; infer_instance
  · rw [Function.update_of_ne hj]; infer_instance

private lemma signedPiIntegral_update_congr {m : ℕ} (i : Fin m) (μp μm : Fin m → Measure α)
    [∀ j, IsFiniteMeasure (μp j)] [∀ j, IsFiniteMeasure (μm j)]
    {νp νm : Measure α} [IsFiniteMeasure νp] [IsFiniteMeasure νm]
    (hrel : μp i + νm = νp + μm i) {g : (Fin m → α) → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    signedPiIntegral (Function.update μp i νp) (Function.update μm i νm) g =
      signedPiIntegral μp μm g := by
  rw [signedPiIntegral_split_coord i _ _ hg hg_bd, signedPiIntegral_split_coord i _ _ hg hg_bd]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hpi' : (fun j : {j : Fin m // j ≠ i} ↦
      if j.1 ∈ S then Function.update μm i νm j.1 else Function.update μp i νp j.1) =
      fun j : {j : Fin m // j ≠ i} ↦ if j.1 ∈ S then μm j.1 else μp j.1 := by
    funext j; simp [Function.update_of_ne j.2]
  simp only [Function.update_self, hpi']
  have hfin_ρ : ∀ j : {j : Fin m // j ≠ i},
      IsFiniteMeasure (if j.1 ∈ S then μm j.1 else μp j.1) := fun _ ↦ by
    split_ifs <;> infer_instance
  have hint_fn (κ : Measure α) [IsFiniteMeasure κ] :=
    integrable_coordFiberIntegral i (fun j : {j : Fin m // j ≠ i} ↦
      if j.1 ∈ S then μm j.1 else μp j.1) κ hg hg_bd
  have hadd1 := integral_add_measure (hint_fn (μp i)) (hint_fn νm)
  have hadd2 := integral_add_measure (hint_fn νp) (hint_fn (μm i))
  rw [hrel] at hadd1; congr 1; linarith

private lemma signedPiIntegral_congr_measures {m : ℕ} (μp μm νp νm : Fin m → Measure α)
    [∀ i, IsFiniteMeasure (μp i)] [∀ i, IsFiniteMeasure (μm i)]
    [∀ i, IsFiniteMeasure (νp i)] [∀ i, IsFiniteMeasure (νm i)]
    (hrel : ∀ i, μp i + νm i = νp i + μm i) {g : (Fin m → α) → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    signedPiIntegral μp μm g = signedPiIntegral νp νm g := by
  classical
  suffices h : ∀ T : Finset (Fin m),
      signedPiIntegral (fun i ↦ if i ∈ T then νp i else μp i)
        (fun i ↦ if i ∈ T then νm i else μm i) g = signedPiIntegral μp μm g by
    simpa using (h Finset.univ).symm
  intro T; induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have h1 : ∀ j, IsFiniteMeasure (if j ∈ T then νp j else μp j) := fun _ ↦ by
      split_ifs <;> infer_instance
    have h2 : ∀ j, IsFiniteMeasure (if j ∈ T then νm j else μm j) := fun _ ↦ by
      split_ifs <;> infer_instance
    have hu (A B : Fin m → Measure α) : (fun j ↦ if j ∈ insert i T then A j else B j) =
        Function.update (fun j ↦ if j ∈ T then A j else B j) i (A i) := by
      funext j; by_cases hj : j = i <;> simp [hj, Finset.mem_insert]
    rw [hu νp μp, hu νm μm, signedPiIntegral_update_congr i _ _ (by simp [hi, hrel i]) hg hg_bd, ih]

private lemma signedPiIntegral_update_add_smul {m : ℕ} (i : Fin m) (μp μm : Fin m → Measure α)
    [∀ j, IsFiniteMeasure (μp j)] [∀ j, IsFiniteMeasure (μm j)] {h : ℝ} (hh : 0 ≤ h)
    {Ap Am Bp Bm : Measure α} [IsFiniteMeasure Ap] [IsFiniteMeasure Am]
    [IsFiniteMeasure Bp] [IsFiniteMeasure Bm] {g : (Fin m → α) → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    signedPiIntegral (Function.update μp i (Ap + ENNReal.ofReal h • Bp))
        (Function.update μm i (Am + ENNReal.ofReal h • Bm)) g =
      signedPiIntegral (Function.update μp i Ap) (Function.update μm i Am) g +
        h * signedPiIntegral (Function.update μp i Bp) (Function.update μm i Bm) g := by
  have : IsFiniteMeasure (Ap + ENNReal.ofReal h • Bp) := isFiniteMeasureAdd
  have : IsFiniteMeasure (Am + ENNReal.ofReal h • Bm) := isFiniteMeasureAdd
  rw [signedPiIntegral_split_coord i _ _ hg hg_bd, signedPiIntegral_split_coord i _ _ hg hg_bd,
    signedPiIntegral_split_coord i _ _ hg hg_bd, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hpi (C D : Measure α) :
      (fun j : {j : Fin m // j ≠ i} ↦
        if j.1 ∈ S then Function.update μm i D j.1 else Function.update μp i C j.1) =
        fun j : {j : Fin m // j ≠ i} ↦ if j.1 ∈ S then μm j.1 else μp j.1 := by
    funext j; simp [Function.update_of_ne j.2]
  simp only [Function.update_self, hpi]
  have hfin_ρ : ∀ j : {j : Fin m // j ≠ i},
      IsFiniteMeasure (if j.1 ∈ S then μm j.1 else μp j.1) := fun _ ↦ by
    split_ifs <;> infer_instance
  have hint_fn (κ : Measure α) [IsFiniteMeasure κ] :=
    integrable_coordFiberIntegral i (fun j : {j : Fin m // j ≠ i} ↦
      if j.1 ∈ S then μm j.1 else μp j.1) κ hg hg_bd
  rw [integral_add_measure (hint_fn Ap) (hint_fn (ENNReal.ofReal h • Bp)),
    integral_add_measure (hint_fn Am) (hint_fn (ENNReal.ofReal h • Bm)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hh, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma signedPiIntegral_add_smul_expand {m : ℕ} (T : Finset (Fin m)) {h : ℝ} (hh : 0 ≤ h)
    (Ap Am Bp Bm : Fin m → Measure α) [∀ i, IsFiniteMeasure (Ap i)]
    [∀ i, IsFiniteMeasure (Am i)] [∀ i, IsFiniteMeasure (Bp i)]
    [∀ i, IsFiniteMeasure (Bm i)] {g : (Fin m → α) → ℝ} (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    signedPiIntegral (fun i ↦ if i ∈ T then Ap i + ENNReal.ofReal h • Bp i else Ap i)
      (fun i ↦ if i ∈ T then Am i + ENNReal.ofReal h • Bm i else Am i) g =
      ∑ S ∈ T.powerset, h ^ S.card * signedPiIntegral
        (fun i ↦ if i ∈ S then Bp i else Ap i) (fun i ↦ if i ∈ S then Bm i else Am i) g := by
  classical
  induction T using Finset.induction_on generalizing Ap Am with
  | empty => simp
  | insert i T hi ih =>
    have : ∀ j, IsFiniteMeasure (Ap j + ENNReal.ofReal h • Bp j) := fun _ ↦ isFiniteMeasureAdd
    have : ∀ j, IsFiniteMeasure (Am j + ENNReal.ofReal h • Bm j) := fun _ ↦ isFiniteMeasureAdd
    have h1 : ∀ j, IsFiniteMeasure (if j ∈ T then Ap j + ENNReal.ofReal h • Bp j else Ap j) :=
      fun _ ↦ by split_ifs <;> infer_instance
    have h2 : ∀ j, IsFiniteMeasure (if j ∈ T then Am j + ENNReal.ofReal h • Bm j else Am j) :=
      fun _ ↦ by split_ifs <;> infer_instance
    let Ap' : Fin m → Measure α := fun j ↦ if j = i then Bp i else Ap j
    let Am' : Fin m → Measure α := fun j ↦ if j = i then Bm i else Am j
    have h1' : ∀ j, IsFiniteMeasure (Ap' j) := fun _ ↦ by dsimp [Ap']; split_ifs <;> infer_instance
    have h2' : ∀ j, IsFiniteMeasure (Am' j) := fun _ ↦ by dsimp [Am']; split_ifs <;> infer_instance
    have hins (X Y : Fin m → Measure α) : (fun j ↦ if j ∈ insert i T then X j else Y j) =
        Function.update (fun j ↦ if j ∈ T then X j else Y j) i (X i) := by
      funext j; by_cases hj : j = i <;> simp [hj, Finset.mem_insert]
    have hupd0 (X Y : Fin m → Measure α) :
        Function.update (fun j ↦ if j ∈ T then X j else Y j) i (Y i) =
          fun j ↦ if j ∈ T then X j else Y j := by
      funext j; by_cases hj : j = i <;> simp [hj, hi]
    rw [hins (fun j ↦ Ap j + ENNReal.ofReal h • Bp j) Ap,
      hins (fun j ↦ Am j + ENNReal.ofReal h • Bm j) Am,
      signedPiIntegral_update_add_smul i _ _ hh hg hg_bd, hupd0 _ Ap, hupd0 _ Am,
      show Function.update (fun j ↦ if j ∈ T then Ap j + ENNReal.ofReal h • Bp j else Ap j)
          i (Bp i) = fun j ↦ if j ∈ T then Ap' j + ENNReal.ofReal h • Bp j else Ap' j from
        funext fun j ↦ by by_cases hj : j = i <;> simp [Ap', hj, hi],
      show Function.update (fun j ↦ if j ∈ T then Am j + ENNReal.ofReal h • Bm j else Am j)
          i (Bm i) = fun j ↦ if j ∈ T then Am' j + ENNReal.ofReal h • Bm j else Am' j from
        funext fun j ↦ by by_cases hj : j = i <;> simp [Am', hj, hi],
      ih, ih Ap' Am', Finset.mul_sum, Finset.powerset_insert T i, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hiS : i ∉ S := fun h ↦ hi (Finset.mem_powerset.mp hS h)
        rw [← mul_assoc, Finset.card_insert_of_notMem hiS, pow_succ, mul_comm h (h ^ S.card)]
        congr 2 <;> funext j <;> by_cases hj : j = i <;> simp [Ap', Am', hj, hiS, Finset.mem_insert]
      · intro S₁ hS₁ S₂ hS₂ hEq; ext j
        by_cases hj : j = i
        · subst hj; exact ⟨fun h ↦ absurd h fun hm ↦ hi (Finset.mem_powerset.mp hS₁ hm),
            fun h ↦ absurd h fun hm ↦ hi (Finset.mem_powerset.mp hS₂ hm)⟩
        · simpa [Finset.mem_insert, hj] using Finset.ext_iff.mp hEq j
    · rw [Finset.disjoint_left]; rintro S hS1 hS2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hS2
      exact hi (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self i U))

/-- Fubini theorem for `vMarginalKernel`: integrating $g$ against the product
measure that puts $\nu$ at coordinate $i$ and $F$ on all other coordinates equals $\int g_{i, F}
\,\mathrm{d}\nu$. -/
theorem integral_vMarginalKernel {m : ℕ} {g : (Fin m → α) → ℝ} {F ν : Measure α}
    [IsProbabilityMeasure F] [IsFiniteMeasure ν] (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) (i : Fin m) :
    ∫ y, g y ∂(Measure.pi fun j : Fin m ↦ if j = i then ν else F) =
      ∫ x, vMarginalKernel m g F i x ∂ν := by
  classical
  have hfin : ∀ j : Fin m, IsFiniteMeasure (if j = i then ν else F) := fun _ ↦ by
    split_ifs <;> infer_instance
  rw [integral_pi_split_at i (fun j ↦ if j = i then ν else F) hg hg_bd]
  simp only [↓reduceIte]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hpi_eq : (fun j : {j : Fin m // j ≠ i} ↦ if j.1 = i then ν else F) = fun _ ↦ F := by
    funext j; simp [j.2]
  rw [coordFiberIntegral, hpi_eq]
  have hmeas_upd : Measurable (fun y : Fin m → α ↦ g (Function.update y i x)) :=
    hg.comp (measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne hj]; exact measurable_pi_apply j)
  rw [vMarginalKernel_def,
    integral_pi_split_at i (fun _ : Fin m ↦ F) hmeas_upd (fun y ↦ hg_bd (Function.update y i x))]
  have hinner (a : α) :
      coordFiberIntegral i (fun _ ↦ F) (fun y ↦ g (Function.update y i x)) a =
        ∫ u : {j : Fin m // j ≠ i} → α,
          g (fun j ↦ if hj : j = i then x else u ⟨j, hj⟩) ∂(Measure.pi fun _ ↦ F) := by
    dsimp [coordFiberIntegral]; congr 1; funext u; congr 1; funext j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

/-- For a probability measure $F$, integrating `vMarginalKernel m g F i` against $F$ recovers
`vFunctional m g F`. -/
theorem integral_vMarginalKernel_self {m : ℕ} {g : (Fin m → α) → ℝ} {F : Measure α}
    [IsProbabilityMeasure F] (hg : Measurable g)
    {M : ℝ} (hg_bd : ∀ y, |g y| ≤ M) (i : Fin m) :
    ∫ x, vMarginalKernel m g F i x ∂F = vFunctional m g F := by
  have h := (integral_vMarginalKernel (F := F) (ν := F) hg hg_bd i).symm
  rwa [show (fun j : Fin m ↦ if j = i then F else F) = fun _ ↦ F from funext fun _ ↦ ite_self _]
    at h

/-- Exact multilinear expansion of $V_g(F + h \nu)$ for a finite measure perturbation $\nu$ and
$h \ge 0$. -/
theorem vFunctional_add_smul_expand {m : ℕ} {g : (Fin m → α) → ℝ} {F ν : Measure α}
    [IsFiniteMeasure F] [IsFiniteMeasure ν] {h : ℝ} (hh : 0 ≤ h)
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    vFunctional m g (F + ENNReal.ofReal h • ν) =
      ∑ S : Finset (Fin m), h ^ S.card *
        ∫ x, g x ∂(Measure.pi fun i ↦ if i ∈ S then ν else F) := by
  classical
  have hfin : IsFiniteMeasure (F + ENNReal.ofReal h • ν) := isFiniteMeasureAdd
  rw [vFunctional_def, ← signedPiIntegral_zero_right (fun _ : Fin m ↦ F + ENNReal.ofReal h • ν) g,
    show (fun _ : Fin m ↦ F + ENNReal.ofReal h • ν) =
      fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then F + ENNReal.ofReal h • ν else F from
      funext fun _ ↦ by simp,
    show (fun _ : Fin m ↦ (0 : Measure α)) =
      fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then (0 : Measure α) + ENNReal.ofReal h • 0
      else 0 from funext fun _ ↦ by simp,
    signedPiIntegral_add_smul_expand Finset.univ hh (fun _ ↦ F) (fun _ ↦ 0)
      (fun _ ↦ ν) (fun _ ↦ 0) hg hg_bd]
  simp only [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hfinS : ∀ i : Fin m, IsFiniteMeasure (if i ∈ S then ν else F) := fun _ ↦ by
    split_ifs <;> infer_instance
  simp only [ite_self]; rw [signedPiIntegral_zero_right]

private lemma signedPiIntegral_if_zero_eq {m : ℕ} (S : Finset (Fin m)) (F νp νm : Measure α)
    [IsFiniteMeasure F] [IsFiniteMeasure νp] [IsFiniteMeasure νm] (g : (Fin m → α) → ℝ) :
    signedPiIntegral (fun i ↦ if i ∈ S then νp else F) (fun i ↦ if i ∈ S then νm else 0) g =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
        ∫ x, g x ∂(Measure.pi fun i ↦ if i ∈ T then νm else if i ∈ S then νp else F) := by
  classical
  rw [signedPiIntegral, ← Finset.sum_subset (Finset.subset_univ S.powerset)]
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    congr 2; congr 1; funext i
    by_cases hi : i ∈ T
    · simp [hi, hTS hi]
    · simp [hi]
  · intro T _ hT
    obtain ⟨i₀, hi₀T, hi₀S⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr hT)
    have hpi0 : Measure.pi (fun i ↦
        if i ∈ T then (if i ∈ S then νm else (0 : Measure α))
        else (if i ∈ S then νp else F)) = 0 := by
      have : ∀ i, SigmaFinite (if i ∈ T then (if i ∈ S then νm else (0 : Measure α))
          else (if i ∈ S then νp else F)) := fun _ ↦ by split_ifs <;> infer_instance
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀T, hi₀S])
    simp [hpi0]

/-- Exact multilinear expansion of $V_g(F^*) - V_g(F)$ when $F^* + h \nu^- = F + h \nu^+$ with
$h \ge 0$, separating the zero-order, first-order marginal, and $r \ge 2$ remainder terms. -/
theorem vFunctional_signed_expand {m : ℕ} {g : (Fin m → α) → ℝ} {F F_star νp νm : Measure α}
    [IsProbabilityMeasure F] [IsFiniteMeasure F_star] [IsFiniteMeasure νp] [IsFiniteMeasure νm]
    {h : ℝ} (hh : 0 ≤ h) (hrel : F_star + ENNReal.ofReal h • νm = F + ENNReal.ofReal h • νp)
    (hg : Measurable g) {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    vFunctional m g F_star - vFunctional m g F =
      h * ∑ i : Fin m, (∫ x, vMarginalKernel m g F i x ∂νp - ∫ x, vMarginalKernel m g F i x ∂νm) +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ 2 ≤ S.card), h ^ S.card *
          ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
            ∫ x, g x ∂(Measure.pi fun i ↦ if i ∈ T then νm else if i ∈ S then νp else F) := by
  classical
  have hfin_sum : IsFiniteMeasure (F + ENNReal.ofReal h • νp) := isFiniteMeasureAdd
  rw [vFunctional_def, ← signedPiIntegral_zero_right (fun _ : Fin m ↦ F_star) g,
    signedPiIntegral_congr_measures (fun _ ↦ F_star) (fun _ ↦ 0)
      (fun _ ↦ F + ENNReal.ofReal h • νp) (fun _ ↦ ENNReal.ofReal h • νm)
      (fun _ ↦ by simpa using hrel) hg hg_bd,
    show (fun _ : Fin m ↦ F + ENNReal.ofReal h • νp) =
      fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then F + ENNReal.ofReal h • νp else F from
      funext fun _ ↦ by simp,
    show (fun _ : Fin m ↦ ENNReal.ofReal h • νm) =
      fun i ↦ if i ∈ (Finset.univ : Finset (Fin m)) then 0 + ENNReal.ofReal h • νm else 0 from
      funext fun _ ↦ by simp,
    signedPiIntegral_add_smul_expand Finset.univ hh (fun _ ↦ F) (fun _ ↦ 0)
      (fun _ ↦ νp) (fun _ ↦ νm) hg hg_bd]
  simp only [Finset.powerset_univ]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m))),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ∅) (fun S : Finset (Fin m) ↦
      S.card = 1)]
  have h1set : (Finset.univ.erase ∅).filter (fun S : Finset (Fin m) ↦ S.card = 1) =
      (Finset.univ : Finset (Fin m)).image singleton := by
    ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true,
      Finset.mem_image, true_and]
    exact ⟨fun ⟨_, h1⟩ ↦ (Finset.card_eq_one.mp h1).imp fun i hi ↦ hi.symm,
      fun ⟨i, hi⟩ ↦ ⟨hi ▸ Finset.singleton_ne_empty i, hi ▸ Finset.card_singleton i⟩⟩
  have h2set : (Finset.univ.erase ∅).filter (fun S : Finset (Fin m) ↦ ¬S.card = 1) =
      (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ 2 ≤ S.card) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, and_true,
      true_and]
    exact ⟨fun ⟨h0, h1⟩ ↦ Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr h0))) (Ne.symm h1),
      fun h2 ↦ ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), by omega⟩⟩
  have hterm1 (i : Fin m) :
      h ^ ({i} : Finset (Fin m)).card *
        signedPiIntegral (fun j ↦ if j ∈ ({i} : Finset (Fin m)) then νp else F)
          (fun j ↦ if j ∈ ({i} : Finset (Fin m)) then νm else 0) g =
        h * (∫ x, vMarginalKernel m g F i x ∂νp - ∫ x, vMarginalKernel m g F i x ∂νm) := by
    rw [Finset.card_singleton, pow_one, signedPiIntegral_if_zero_eq,
      show ({i} : Finset (Fin m)).powerset = {∅, {i}} by ext T; simp [Finset.subset_singleton_iff],
      Finset.sum_pair (Finset.singleton_ne_empty i).symm, Finset.card_empty, pow_zero, one_mul,
      Finset.card_singleton, pow_one, neg_one_mul,
      show (fun j : Fin m ↦ if j ∈ (∅ : Finset (Fin m)) then νm else
          if j ∈ ({i} : Finset (Fin m)) then νp else F) = fun j ↦ if j = i then νp else F from
        funext fun _ ↦ by simp,
      show (fun j : Fin m ↦ if j ∈ ({i} : Finset (Fin m)) then νm else
          if j ∈ ({i} : Finset (Fin m)) then νp else F) = fun j ↦ if j = i then νm else F from
        funext fun j ↦ by by_cases hj : j = i <;> simp [hj],
      integral_vMarginalKernel hg hg_bd i, integral_vMarginalKernel hg hg_bd i]
    ring
  simp only [Finset.card_empty, pow_zero, Finset.notMem_empty, ↓reduceIte, one_mul,
    signedPiIntegral_zero_right, ← vFunctional_def]
  rw [h1set, h2set, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h),
    Finset.sum_congr rfl fun i _ ↦ hterm1 i, ← Finset.mul_sum]
  simp_rw [signedPiIntegral_if_zero_eq]; ring

private lemma abs_signedPiIntegral_le {m : ℕ} (μp μm : Fin m → Measure α)
    [∀ i, IsFiniteMeasure (μp i)] [∀ i, IsFiniteMeasure (μm i)]
    {g : (Fin m → α) → ℝ} (hg : Measurable g) {M : ℝ} (hg_bd : ∀ x, |g x| ≤ M) :
    |signedPiIntegral μp μm g| ≤
      M * ∏ i : Fin m, ((μp i).real Set.univ + (μm i).real Set.univ) := by
  classical
  rw [signedPiIntegral]
  have hterm (S : Finset (Fin m)) :
      |(-1 : ℝ) ^ S.card * ∫ x, g x ∂(Measure.pi fun i ↦ if i ∈ S then μm i else μp i)| ≤
        M * ∏ i : Fin m, (if i ∈ S then (μm i).real Set.univ else (μp i).real Set.univ) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hfin : ∀ i, IsFiniteMeasure (if i ∈ S then μm i else μp i) := fun _ ↦ by
      split_ifs <;> infer_instance
    refine (abs_integral_le_integral_abs).trans ((integral_mono
      (integrable_pi_of_bounded hg hg_bd _).abs (integrable_const M) hg_bd).trans_eq ?_)
    rw [integral_const, smul_eq_mul, mul_comm, measureReal_def, Measure.pi_univ,
      ENNReal.toReal_prod]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ ↦ hterm S).trans_eq ?_)
  rw [← Finset.mul_sum]; congr 1
  rw [show (∏ i : Fin m, ((μp i).real Set.univ + (μm i).real Set.univ)) =
      ∏ i : Fin m, ((μm i).real Set.univ + (μp i).real Set.univ) from
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _,
    Finset.prod_add, Finset.powerset_univ]
  refine (Finset.sum_congr rfl fun S _ ↦ ?_).symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S),
    show Finset.univ.filter (fun i ↦ i ∈ S) = S by ext i; simp,
    show Finset.univ.filter (fun i ↦ ¬i ∈ S) = Finset.univ \ S by ext i; simp]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ hi ↦ by simp [hi])
    (Finset.prod_congr rfl fun _ hi ↦ by simp [Finset.mem_sdiff.mp hi])

/-- $O(h^2)$ remainder bound for the signed multilinear expansion in terms of `|g| ≤ M` and
the total perturbation mass `νp.real Set.univ + νm.real Set.univ`. -/
theorem abs_vFunctional_signed_sub_linear_le {m : ℕ} {g : (Fin m → α) → ℝ}
    {F F_star νp νm : Measure α} [IsProbabilityMeasure F] [IsFiniteMeasure F_star]
    [IsFiniteMeasure νp] [IsFiniteMeasure νm] {h : ℝ} (hh : 0 ≤ h)
    (hrel : F_star + ENNReal.ofReal h • νm = F + ENNReal.ofReal h • νp) (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ x, |g x| ≤ M) :
    |vFunctional m g F_star - vFunctional m g F -
        h * ∑ i : Fin m,
          (∫ x, vMarginalKernel m g F i x ∂νp - ∫ x, vMarginalKernel m g F i x ∂νm)| ≤
      M * ∑ r ∈ Finset.Icc 2 m,
        (m.choose r : ℝ) * (h * (νp.real Set.univ + νm.real Set.univ)) ^ r := by
  classical
  rw [vFunctional_signed_expand hh hrel hg hg_bd, add_sub_cancel_left]
  let C_v : ℝ := νp.real Set.univ + νm.real Set.univ
  have hCv : 0 ≤ C_v := add_nonneg measureReal_nonneg measureReal_nonneg
  have hterm (S : Finset (Fin m)) :
      |h ^ S.card * ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card *
          ∫ x, g x ∂(Measure.pi fun i ↦ if i ∈ T then νm else if i ∈ S then νp else F)| ≤
        M * (h * C_v) ^ S.card := by
    have h1 : ∀ i, IsFiniteMeasure (if i ∈ S then νp else F) := fun _ ↦ by
      split_ifs <;> infer_instance
    have h2 : ∀ i, IsFiniteMeasure (if i ∈ S then νm else (0 : Measure α)) := fun _ ↦ by
      split_ifs <;> infer_instance
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh _), ← signedPiIntegral_if_zero_eq]
    have hbd := abs_signedPiIntegral_le (fun i ↦ if i ∈ S then νp else F)
      (fun i ↦ if i ∈ S then νm else 0) hg hg_bd
    have hprod : ∏ i : Fin m, ((if i ∈ S then νp else F).real Set.univ +
          (if i ∈ S then νm else (0 : Measure α)).real Set.univ) ≤ C_v ^ S.card := by
      simp_rw [show ∀ i : Fin m, (if i ∈ S then νp else F).real Set.univ +
          (if i ∈ S then νm else (0 : Measure α)).real Set.univ =
          if i ∈ S then νp.real Set.univ + νm.real Set.univ else 1 from
        fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, probReal_univ]]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S),
        Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.prod_eq_one (s := Finset.univ.filter fun i ↦ ¬i ∈ S)
          (fun _ hi ↦ by simp [(Finset.mem_filter.mp hi).2]),
        mul_one, Finset.prod_congr rfl (g := fun _ ↦ C_v) (fun _ hi ↦ by simp [hi, C_v])]
      exact le_of_eq (Finset.prod_const C_v)
    have hmul := mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hprod hM))
      (pow_nonneg hh S.card)
    linarith [show h ^ S.card * (M * C_v ^ S.card) = M * (h * C_v) ^ S.card by rw [mul_pow]; ring]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ ↦ hterm S).trans ?_)
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hM
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 2 m) (g := Finset.card)
    (fun S hS ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2,
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)⟩)]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hsub : ((Finset.univ : Finset (Finset (Fin m))).filter fun S ↦ 2 ≤ S.card).filter
      (fun S ↦ S.card = r) = (Finset.univ : Finset (Fin m)).powersetCard r := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2 ▸ (Finset.mem_Icc.mp hr).1, h2⟩⟩
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
    Finset.sum_const, hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end MultilinearExpansion

/-! ### 3. Counterexample to Literal Sup-Norm Quasi-Hadamard Differentiability -/

section Counterexample

/-- Rational-grid indicator kernel on `Fin 2 → ℝ`: `1` when both coordinates are rational, and `0`
otherwise. -/
noncomputable def counterexampleKernel (x : Fin 2 → ℝ) : ℝ :=
  ({y : Fin 2 → ℝ | y 0 ∈ Set.range ((↑) : ℚ → ℝ) ∧ y 1 ∈ Set.range ((↑) : ℚ → ℝ)}).indicator
    (fun _ ↦ (1 : ℝ)) x

/-- Defining formula for `counterexampleKernel`. -/
lemma counterexampleKernel_def (x : Fin 2 → ℝ) :
    counterexampleKernel x = ({y : Fin 2 → ℝ | y 0 ∈ Set.range ((↑) : ℚ → ℝ) ∧
      y 1 ∈ Set.range ((↑) : ℚ → ℝ)}).indicator (fun _ ↦ (1 : ℝ)) x := rfl

/-- `counterexampleKernel` is Borel measurable. -/
theorem measurable_counterexampleKernel : Measurable counterexampleKernel := by
  have hQ : MeasurableSet (Set.range ((↑) : ℚ → ℝ)) :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet
  exact measurable_const.indicator
    ((hQ.preimage (measurable_pi_apply 0)).inter (hQ.preimage (measurable_pi_apply 1)))

/-- Pointwise bound `|counterexampleKernel x| ≤ 1`. -/
theorem abs_counterexampleKernel_le_one (x : Fin 2 → ℝ) : |counterexampleKernel x| ≤ 1 := by
  classical
  rw [counterexampleKernel_def, Set.indicator_apply]; split_ifs <;> norm_num

private lemma unitUniformMeasure_range_rat :
    unitUniformMeasure (Set.range ((↑) : ℚ → ℝ)) = 0 := by
  rw [unitUniformMeasure_def]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans
    ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume).le) bot_le

/-- Under `unitUniformMeasure`, `counterexampleKernel` has $V$-functional value `0`. -/
theorem vFunctional_counterexampleKernel_unitUniform :
    vFunctional 2 counterexampleKernel unitUniformMeasure = 0 := by
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure),
      counterexampleKernel x = 0 := by
    filter_upwards [(measurePreserving_eval (fun _ : Fin 2 ↦ unitUniformMeasure) 0)
      |>.quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr unitUniformMeasure_range_rat)] with x hx
    rw [counterexampleKernel_def, Set.indicator_of_notMem]; exact fun h ↦ hx h.1
  rw [vFunctional_def, integral_congr_ae hae, integral_zero]

/-- Under `unitUniformMeasure`, both marginal kernels of `counterexampleKernel` vanish identically,
so each marginal kernel has global total variation `0` and zero integration-by-parts boundary
terms. -/
theorem vMarginalKernel_counterexampleKernel_unitUniform (i : Fin 2) (x : ℝ) :
    vMarginalKernel 2 counterexampleKernel unitUniformMeasure i x = 0 := by
  have hstep (j : Fin 2) (hj : j ≠ i) :
      ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ unitUniformMeasure),
        counterexampleKernel (Function.update y i x) = 0 := by
    filter_upwards [(measurePreserving_eval (fun _ : Fin 2 ↦ unitUniformMeasure) j)
      |>.quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr unitUniformMeasure_range_rat)] with y hy
    rw [counterexampleKernel_def, Set.indicator_of_notMem]; rintro ⟨h0, h1⟩
    fin_cases i <;> fin_cases j <;> simp at hj
    · exact hy (by simpa using h1)
    · exact hy (by simpa using h0)
  fin_cases i
  · simpa [vMarginalKernel_def] using integral_congr_ae (hstep 1 (by decide))
  · simpa [vMarginalKernel_def] using integral_congr_ae (hstep 0 (by decide))

/-- The marginal kernels of `counterexampleKernel` under `unitUniformMeasure` have globally bounded
variation (with total variation `0`). -/
theorem boundedVariationOn_vMarginalKernel_counterexampleKernel (i : Fin 2) :
    BoundedVariationOn (vMarginalKernel 2 counterexampleKernel unitUniformMeasure i) Set.univ ∧
      eVariationOn (vMarginalKernel 2 counterexampleKernel unitUniformMeasure i) Set.univ = 0 := by
  have hev :
      eVariationOn (vMarginalKernel 2 counterexampleKernel unitUniformMeasure i) Set.univ = 0 := by
    rw [funext (vMarginalKernel_counterexampleKernel_unitUniform i)]
    exact eVariationOn.constant_on (Set.subsingleton_of_forall_eq (0 : ℝ) fun _ ⟨_, _, h⟩ ↦ h.symm)
  exact ⟨by rw [BoundedVariationOn, hev]; exact ENNReal.zero_ne_top, hev⟩

/-- Uniform discrete measure on $\{j / 2^n \mid 1 \le j \le 2^n\}$ built from
`uniformFinMeasure`. -/
noncomputable def counterexampleMeasure (n : ℕ) : Measure ℝ :=
  (uniformFinMeasure (2 ^ n) (Nat.one_le_pow n 2 zero_lt_two)).map
    (fun j : Fin (2 ^ n) ↦ ((j.val + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))

/-- Defining formula for `counterexampleMeasure`. -/
lemma counterexampleMeasure_def (n : ℕ) :
    counterexampleMeasure n =
      (uniformFinMeasure (2 ^ n) (Nat.one_le_pow n 2 zero_lt_two)).map
        (fun j : Fin (2 ^ n) ↦ ((j.val + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := rfl

/-- Each `counterexampleMeasure n` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCounterexampleMeasure (n : ℕ) :
    IsProbabilityMeasure (counterexampleMeasure n) :=
  ⟨by rw [counterexampleMeasure_def,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma uniformFinMeasure_real_finset {N : ℕ} (hN : 1 ≤ N) (A : Finset (Fin N)) :
    (uniformFinMeasure N hN).real (A : Set (Fin N)) = (A.card : ℝ) / (N : ℝ) := by
  rw [← show (⋃ k ∈ A, ({k} : Set (Fin N))) = (A : Set (Fin N)) by ext j; simp,
    measureReal_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
  simp only [uniformFinMeasure_real_singleton, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Uniform $2^{-n}$ Kolmogorov distance bound between `counterexampleMeasure n` and
`unitUniformMeasure`. -/
theorem abs_cdf_counterexampleMeasure_sub_le (n : ℕ) (x : ℝ) :
    |cdf (counterexampleMeasure n) x - cdf unitUniformMeasure x| ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  classical
  let N : ℕ := 2 ^ n
  have hN : 1 ≤ N := Nat.one_le_pow n 2 zero_lt_two
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f : Fin N → ℝ := fun j ↦ ((j.val + 1 : ℕ) : ℝ) / (N : ℝ)
  rw [cdf_eq_real, counterexampleMeasure_def,
    map_measureReal_apply (measurable_of_countable f) measurableSet_Iic,
    show f ⁻¹' Set.Iic x =
      ((Finset.univ.filter fun j : Fin N ↦ f j ≤ x : Finset (Fin N)) : Set (Fin N)) by
        ext j; simp, uniformFinMeasure_real_finset hN, cdf_unitUniformMeasure]
  by_cases hx0 : x < 0
  · rw [Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_le.mpr (lt_trans hx0
        (div_pos (by positivity) hN_pos)),
      Finset.card_empty, Nat.cast_zero, zero_div, min_eq_left (hx0.le.trans zero_le_one),
      max_eq_left hx0.le, sub_self, abs_zero]
    positivity
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · rw [Finset.filter_eq_self.mpr fun j _ ↦
          le_trans ((div_le_one hN_pos).mpr (by exact_mod_cast j.isLt)) hx1,
        Finset.card_univ, Fintype.card_fin, div_self hN_pos.ne', min_eq_right hx1,
        max_eq_right zero_le_one, sub_self, abs_zero]
      positivity
    · push Not at hx1
      let k : ℕ := Nat.floor ((N : ℝ) * x)
      have hk_lt : k < N := (Nat.floor_lt (mul_nonneg hN_pos.le hx0)).mpr (by nlinarith)
      have hk_le : (k : ℝ) ≤ (N : ℝ) * x := Nat.floor_le (mul_nonneg hN_pos.le hx0)
      have hk_gt : (N : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ f j ≤ x) =
          Finset.univ.filter (fun j : Fin N ↦ j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        rw [div_le_iff₀ hN_pos, mul_comm x (N : ℝ), ← Nat.le_floor_iff (mul_nonneg hN_pos.le hx0),
          Nat.succ_le_iff]
      have hcard : (Finset.univ.filter (fun j : Fin N ↦ j.val < k)).card = k :=
        (Finset.card_bij (fun j _ ↦ j.val)
          (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hk_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
          (Finset.card_range k)
      rw [hfilt, hcard, min_eq_left hx1.le, max_eq_right hx0,
        show (k : ℝ) / (N : ℝ) - x = ((k : ℝ) - (N : ℝ) * x) / (N : ℝ) by field_simp [hN_pos.ne'],
        abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos, inv_mul_cancel₀ hN_pos.ne', abs_le]
      constructor <;> linarith

private lemma sq_le_four_mul_two_pow (n : ℕ) : n ^ 2 ≤ 4 * 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | k; · norm_num
    · norm_num
    · norm_num
    · norm_num
    · linarith [ih (k + 3) (by omega),
        show (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 by nlinarith [Nat.zero_le k],
        show 2 * (4 * 2 ^ (k + 3)) = 4 * 2 ^ (k + 4) by rw [pow_succ]; ring]

/-- The normalized CDF perturbation $(F_n^*(x) - F(x)) / h_n$ with $h_n = (n + 1)^{-1}$ converges
uniformly to `0` on `ℝ`, even though its total variation diverges. -/
theorem tendstoUniformly_normalized_cdf_counterexample :
    TendstoUniformly
      (fun (n : ℕ) (x : ℝ) ↦
        (cdf (counterexampleMeasure n) x - cdf unitUniformMeasure x) / (((n : ℝ) + 1)⁻¹))
      (fun _ ↦ 0) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε)
  refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2pow_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  rw [Real.dist_eq, zero_sub, abs_neg, div_inv_eq_mul, abs_mul, abs_of_pos hn1_pos]
  have h1 := mul_le_mul_of_nonneg_right (abs_cdf_counterexampleMeasure_sub_le n x) hn1_pos.le
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ 8 * ((2 ^ n : ℕ) : ℝ) := by
    have hn' : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * 2 ^ (n + 1) : ℝ) := by
      exact_mod_cast sq_le_four_mul_two_pow (n + 1)
    push_cast at hn' ⊢
    linarith [show (4 : ℝ) * (2 : ℝ) ^ (n + 1) = 8 * (2 : ℝ) ^ n by rw [pow_succ]; ring]
  have hbound : ((2 ^ n : ℕ) : ℝ)⁻¹ * ((n : ℝ) + 1) ≤ 8 / ((n : ℝ) + 1) := by
    rw [inv_mul_eq_div, div_le_div_iff₀ h2pow_pos hn1_pos]; nlinarith [hsq]
  refine lt_of_le_of_lt (h1.trans hbound) ((div_lt_iff₀ hn1_pos).mpr ?_)
  nlinarith [Nat.cast_le (α := ℝ).mpr hn, (div_lt_iff₀ hε).mp hN]

/-- Because `counterexampleMeasure n` is supported on rational points,
$V_{\mathrm{counterexampleKernel}}(F_n^*) = 1$ for every $n$. -/
theorem vFunctional_counterexampleKernel_counterexampleMeasure (n : ℕ) :
    vFunctional 2 counterexampleKernel (counterexampleMeasure n) = 1 := by
  let S : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hcompl : counterexampleMeasure n Sᶜ = 0 := by
    rw [counterexampleMeasure_def, Measure.map_apply (measurable_of_countable _)
      (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.compl,
      show (fun j : Fin (2 ^ n) ↦ ((j.val + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ⁻¹' Sᶜ = ∅ by
        ext j; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_not, Set.mem_range, S]
        exact ⟨(((j.val + 1 : ℕ) : ℚ) / ((2 ^ n : ℕ) : ℚ)), by push_cast; rfl⟩,
      measure_empty]
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ counterexampleMeasure n),
      counterexampleKernel x = 1 := by
    filter_upwards [(measurePreserving_eval (fun _ : Fin 2 ↦ counterexampleMeasure n) 0)
        |>.quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr hcompl),
      (measurePreserving_eval (fun _ : Fin 2 ↦ counterexampleMeasure n) 1)
        |>.quasiMeasurePreserving.ae (compl_mem_ae_iff.mpr hcompl)] with x hx0 hx1
    have hmem : x ∈ {y : Fin 2 → ℝ | y 0 ∈ S ∧ y 1 ∈ S} :=
      ⟨by simpa [S] using hx0, by simpa [S] using hx1⟩
    exact Set.indicator_of_mem hmem _
  rw [vFunctional_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Exact formula `(V_g(F_n^*) - V_g(F)) / h_n = n + 1` for the counterexample sequence. -/
theorem counterexample_quotient_eq (n : ℕ) :
    (vFunctional 2 counterexampleKernel (counterexampleMeasure n) -
        vFunctional 2 counterexampleKernel unitUniformMeasure) / (((n : ℝ) + 1)⁻¹) =
      (n : ℝ) + 1 := by
  rw [vFunctional_counterexampleKernel_counterexampleMeasure,
    vFunctional_counterexampleKernel_unitUniform, sub_zero, div_inv_eq_mul, one_mul]

/-- The difference quotient `(V_g(F_n^*) - V_g(F)) / h_n` diverges to `+∞`, refuting literal
sup-norm quasi-Hadamard differentiability under boundedness and marginal BV assumptions alone. -/
theorem tendsto_atTop_counterexample_quotient :
    Tendsto (fun n : ℕ ↦
        (vFunctional 2 counterexampleKernel (counterexampleMeasure n) -
          vFunctional 2 counterexampleKernel unitUniformMeasure) / (((n : ℝ) + 1)⁻¹))
      atTop atTop := by
  simp_rw [counterexample_quotient_eq]
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- The difference quotient `(V_g(F_n^*) - V_g(F)) / h_n` does not converge to `0`. -/
theorem not_tendsto_zero_counterexample_quotient :
    ¬ Tendsto (fun n : ℕ ↦
        (vFunctional 2 counterexampleKernel (counterexampleMeasure n) -
          vFunctional 2 counterexampleKernel unitUniformMeasure) / (((n : ℝ) + 1)⁻¹))
      atTop (𝓝 0) :=
  not_tendsto_nhds_of_tendsto_atTop tendsto_atTop_counterexample_quotient 0

end Counterexample

/-! ### 4. Repaired Quasi-Hadamard Differentiability (Forms A and B) -/

section RepairedQuasiHadamard

/-- Every finite Borel measure `ν` on `ℝ` has a globally bounded-variation cumulative function
`x ↦ ν.real (Set.Iic x)`. -/
theorem boundedVariationOn_measureReal_Iic (ν : Measure ℝ) [IsFiniteMeasure ν] :
    BoundedVariationOn (fun x : ℝ ↦ ν.real (Set.Iic x)) Set.univ := by
  refine (Monotone.monotoneOn (fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy))
    Set.univ).boundedVariationOn (C := ν.real Set.univ) fun x _ ↦ ?_
  rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _)

private lemma measureReal_eq_mul_normProb (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P),
      ∀ s : Set ℝ, ν.real s = ν.real Set.univ * P.real s := by
  let P : Measure ℝ := (ν Set.univ)⁻¹ • ν
  refine ⟨P, ⟨by dsimp [P]; rw [smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr hν) (measure_ne_top ν Set.univ)]⟩,
    fun s ↦ ?_⟩
  rw [show P.real s = (((ν Set.univ)⁻¹ • ν) s).toReal from rfl, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def,
    mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.mpr
      ⟨Measure.measure_univ_ne_zero.mpr hν, measure_ne_top ν Set.univ⟩)]

private lemma tendsto_measureReal_Iic_atBot (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun x : ℝ ↦ ν.real (Set.Iic x)) atBot (𝓝 0) := by
  by_cases hν : ν = 0
  · subst hν; simp only [measureReal_zero, Pi.zero_apply]; exact tendsto_const_nhds
  · obtain ⟨P, _, hP⟩ := measureReal_eq_mul_normProb ν hν
    simpa only [mul_zero] using ((tendsto_cdf_atBot P).const_mul (ν.real Set.univ)).congr
      fun x ↦ by rw [cdf_eq_real, ← hP]

private lemma tendsto_measureReal_Iic_atTop (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun x : ℝ ↦ ν.real (Set.Iic x)) atTop (𝓝 (ν.real Set.univ)) := by
  by_cases hν : ν = 0
  · subst hν; simp only [measureReal_zero, Pi.zero_apply]; exact tendsto_const_nhds
  · obtain ⟨P, _, hP⟩ := measureReal_eq_mul_normProb ν hν
    simpa only [mul_one] using ((tendsto_cdf_atTop P).const_mul (ν.real Set.univ)).congr
      fun x ↦ by rw [cdf_eq_real, ← hP]

private lemma tendsto_measureReal_Iic_nhdsLT (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    Tendsto (fun y : ℝ ↦ ν.real (Set.Iic y)) (𝓝[<] x) (𝓝 (ν.real (Set.Iio x))) := by
  by_cases hν : ν = 0
  · subst hν; simp only [measureReal_zero, Pi.zero_apply]; exact tendsto_const_nhds
  · obtain ⟨P, _, hP⟩ := measureReal_eq_mul_normProb ν hν
    have h1 : Tendsto (cdf P) (𝓝[<] x) (𝓝 (P.real (Set.Iio x))) := by
      simpa only [Measure.leftLim_cdf] using (monotone_cdf P).tendsto_leftLim x
    rw [show (fun y : ℝ ↦ ν.real (Set.Iic y)) = fun y ↦ ν.real Set.univ * cdf P y from
      funext fun y ↦ by rw [hP, cdf_eq_real], hP (Set.Iio x)]
    exact tendsto_const_nhds.mul h1

/-- The Stieltjes signed measure associated with `x ↦ ν.real (Set.Iic x)` equals
`ν.toSignedMeasure`. -/
theorem vectorMeasure_measureReal_Iic (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (boundedVariationOn_measureReal_Iic ν).vectorMeasure = ν.toSignedMeasure := by
  refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [BoundedVariationOn.vectorMeasure_Icc _ hab,
    Measure.toSignedMeasure_apply_measurable measurableSet_Icc]
  have hleft : Function.leftLim (fun x ↦ ν.real (Set.Iic x)) a = ν.real (Set.Iio a) :=
    leftLim_eq_of_tendsto (tendsto_measureReal_Iic_nhdsLT ν a)
  have hright : Function.rightLim (fun x ↦ ν.real (Set.Iic x)) b = ν.real (Set.Iic b) := by
    by_cases hν : ν = 0
    · subst hν; simp only [measureReal_zero, Pi.zero_apply]
      exact continuousWithinAt_const.rightLim_eq
    · obtain ⟨P, _, hP⟩ := measureReal_eq_mul_normProb ν hν
      have hcdf : (fun x : ℝ ↦ ν.real (Set.Iic x)) = fun x ↦ ν.real Set.univ * cdf P x :=
        funext fun x ↦ by rw [hP, cdf_eq_real]
      have hrc : ContinuousWithinAt (fun x ↦ ν.real Set.univ * cdf P x) (Set.Ici b) b :=
        continuousWithinAt_const.mul ((cdf P).right_continuous b)
      rw [hcdf, hrc.rightLim_eq, cdf_eq_real, ← hP]
  have hdisj : Disjoint (Set.Iio a) (Set.Icc a b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2.1 hx1
  rw [hright, hleft, show Set.Iic b = Set.Iio a ∪ Set.Icc a b by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
      exact ⟨fun hx ↦ (lt_or_ge x a).imp id fun hge ↦ ⟨hge, hx⟩,
        Or.rec (fun hlt ↦ hlt.le.trans hab) fun h ↦ h.2⟩,
    measureReal_union hdisj measurableSet_Icc, add_sub_cancel_left]

private lemma abs_integral_vectorMeasure_le (σ : SignedMeasure ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hbd : ∀ x, |f x| ≤ C) :
    |∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]| ≤ C * σ.variation.real Set.univ := by
  have hint_var : Integrable f σ.variation := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)
  have hv := (SignedMeasure.totalVariation_eq_variation σ).symm
  rw [MeasureTheory.VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hint_var]
  have hbound (μ : Measure ℝ) [IsFiniteMeasure μ] (hint : Integrable f μ) :
      |∫ x, f x ∂μ| ≤ C * μ.real Set.univ :=
    (abs_integral_le_integral_abs).trans <|
      (integral_mono hint.abs (integrable_const C) hbd).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm])
  have hsum : σ.toJordanDecomposition.posPart.real Set.univ +
      σ.toJordanDecomposition.negPart.real Set.univ = σ.variation.real Set.univ := by
    rw [← measureReal_add_apply, ← SignedMeasure.totalVariation,
      SignedMeasure.totalVariation_eq_variation]
  calc |∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart|
      ≤ |∫ x, f x ∂σ.toJordanDecomposition.posPart| +
          |∫ x, f x ∂σ.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ C * σ.toJordanDecomposition.posPart.real Set.univ +
          C * σ.toJordanDecomposition.negPart.real Set.univ :=
        add_le_add (hbound _ (hv ▸ hint_var).left_of_add_measure)
          (hbound _ (hv ▸ hint_var).right_of_add_measure)
    _ = C * σ.variation.real Set.univ := by rw [← mul_add, hsum]

/-- One-dimensional integration by parts for a right-continuous globally BV function against the
difference of two finite Borel measures on `ℝ`. -/
theorem integral_sub_eq_lim_sub_integral_leftLim_vectorMeasure (νp νm : Measure ℝ)
    [IsFiniteMeasure νp] [IsFiniteMeasure νm] (φ : BoundedVariationFun ℝ ℝ)
    (hφ_rc : ∀ x, ContinuousWithinAt φ (Set.Ici x) x) :
    ∫ x, φ x ∂νp - ∫ x, φ x ∂νm =
      (νp.real Set.univ - νm.real Set.univ) * Filter.limUnder atTop (⇑φ) -
        ∫ᵛ x, Function.leftLim (fun y : ℝ ↦ νp.real (Set.Iic y) - νm.real (Set.Iic y)) x
          ∂[ContinuousLinearMap.mul ℝ ℝ; φ.boundedVariationOn.vectorMeasure] := by
  let v : ℝ → ℝ := fun x ↦ νp.real (Set.Iic x) - νm.real (Set.Iic x)
  have hv_bv : BoundedVariationOn v Set.univ :=
    _root_.BoundedVariationOn.sub (boundedVariationOn_measureReal_Iic νp)
      (boundedVariationOn_measureReal_Iic νm)
  have hv_vec : hv_bv.vectorMeasure = νp.toSignedMeasure - νm.toSignedMeasure := by
    refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
    rw [hv_bv.vectorMeasure_Icc hab, sub_apply]
    have hr := rightLim_eq_of_tendsto
      (((boundedVariationOn_measureReal_Iic νp).tendsto_rightLim b).sub
        ((boundedVariationOn_measureReal_Iic νm).tendsto_rightLim b))
    have hl := leftLim_eq_of_tendsto
      (((boundedVariationOn_measureReal_Iic νp).tendsto_leftLim a).sub
        ((boundedVariationOn_measureReal_Iic νm).tendsto_leftLim a))
    have hp := congrArg (fun σ : SignedMeasure ℝ ↦ σ (Set.Icc a b))
      (vectorMeasure_measureReal_Iic νp)
    have hm := congrArg (fun σ : SignedMeasure ℝ ↦ σ (Set.Icc a b))
      (vectorMeasure_measureReal_Iic νm)
    rw [(boundedVariationOn_measureReal_Iic νp).vectorMeasure_Icc hab] at hp
    rw [(boundedVariationOn_measureReal_Iic νm).vectorMeasure_Icc hab] at hm
    rw [hr, hl, ← hp, ← hm]; ring
  have hibp := hv_bv.setIntegral_leftLim_vectorMeasure_eq_sub φ.boundedVariationOn
    (s := Set.univ) (B := ContinuousLinearMap.mul ℝ ℝ)
  rw [VectorMeasure.setIntegral_univ, VectorMeasure.setIntegral_univ] at hibp
  have hmul_flip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by ext; simp
  have hφ_right : Function.rightLim (⇑φ) = ⇑φ := funext fun x ↦ (hφ_rc x).rightLim_eq
  have hφ_meas : Measurable (⇑φ) := φ.boundedVariationOn.measurable
  have hφ_int (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (⇑φ) μ :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable φ.supNorm
      (ae_of_all _ fun x ↦ φ.norm_apply_le_supNorm x)
  have hbilin :
      (hv_bv.bilinear_comp φ.boundedVariationOn (ContinuousLinearMap.mul ℝ ℝ)).vectorMeasure
        Set.univ = (νp.real Set.univ - νm.real Set.univ) * Filter.limUnder atTop (⇑φ) := by
    rw [BoundedVariationOn.vectorMeasure_univ]; simp only [ContinuousLinearMap.mul_apply']
    have htop := ((tendsto_measureReal_Iic_atTop νp).sub (tendsto_measureReal_Iic_atTop νm)).mul
      φ.boundedVariationOn.tendsto_atTop_limUnder
    have hbot : Tendsto (fun x ↦ v x * φ x) atBot (𝓝 0) := by
      simpa only [sub_self, zero_mul] using ((tendsto_measureReal_Iic_atBot νp).sub
        (tendsto_measureReal_Iic_atBot νm)).mul φ.boundedVariationOn.tendsto_atBot_limUnder
    rw [htop.limUnder_eq, hbot.limUnder_eq, sub_zero]
  rw [hmul_flip, hφ_right, hv_vec,
    MeasureTheory.VectorMeasure.integral_mul_toSignedMeasure_sub (hφ_int νp) (hφ_int νm),
    hbilin] at hibp
  linarith

/-- One-dimensional integration by parts when `νp.real Set.univ = νm.real Set.univ` (for instance
for probability measures): the boundary term vanishes. -/
theorem integral_sub_eq_neg_integral_leftLim_vectorMeasure (νp νm : Measure ℝ)
    [IsFiniteMeasure νp] [IsFiniteMeasure νm] (hmass : νp.real Set.univ = νm.real Set.univ)
    (φ : BoundedVariationFun ℝ ℝ) (hφ_rc : ∀ x, ContinuousWithinAt φ (Set.Ici x) x) :
    ∫ x, φ x ∂νp - ∫ x, φ x ∂νm =
      -∫ᵛ x, Function.leftLim (fun y : ℝ ↦ νp.real (Set.Iic y) - νm.real (Set.Iic y)) x
        ∂[ContinuousLinearMap.mul ℝ ℝ; φ.boundedVariationOn.vectorMeasure] := by
  rw [integral_sub_eq_lim_sub_integral_leftLim_vectorMeasure νp νm φ hφ_rc, hmass, sub_self,
    zero_mul, zero_sub]

private lemma leftLim_measureReal_Iic_sub (νp νm : Measure ℝ) [IsFiniteMeasure νp]
    [IsFiniteMeasure νm] (x : ℝ) :
    Function.leftLim (fun y : ℝ ↦ νp.real (Set.Iic y) - νm.real (Set.Iic y)) x =
      νp.real (Set.Iio x) - νm.real (Set.Iio x) :=
  leftLim_eq_of_tendsto
    ((tendsto_measureReal_Iic_nhdsLT νp x).sub (tendsto_measureReal_Iic_nhdsLT νm x))

private lemma measurable_leftLim_diff_Iic (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    Measurable (Function.leftLim fun y : ℝ ↦ μ₁.real (Set.Iic y) - μ₂.real (Set.Iic y)) := by
  rw [funext (leftLim_measureReal_Iic_sub μ₁ μ₂)]
  exact (Monotone.measurable fun _ _ hxy ↦ measureReal_mono (Set.Iio_subset_Iio hxy)).sub
    (Monotone.measurable fun _ _ hxy ↦ measureReal_mono (Set.Iio_subset_Iio hxy))

private lemma integrable_leftLim_diff_Iic (σ : SignedMeasure ℝ) (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    σ.Integrable (Function.leftLim fun y : ℝ ↦ μ₁.real (Set.Iic y) - μ₂.real (Set.Iic y)) :=
  Integrable.of_bound (measurable_leftLim_diff_Iic μ₁ μ₂).aestronglyMeasurable
    (μ₁.real Set.univ + μ₂.real Set.univ) (ae_of_all _ fun x ↦ by
      rw [leftLim_measureReal_Iic_sub, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add
        ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _)))
        ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _)))))

private lemma tendsto_mass_diff_of_tendstoUniformly {νp νm : ℕ → Measure ℝ}
    [∀ n, IsFiniteMeasure (νp n)] [∀ n, IsFiniteMeasure (νm n)]
    {νlimp νlimm : Measure ℝ} [IsFiniteMeasure νlimp] [IsFiniteMeasure νlimm]
    (hconv : TendstoUniformly (fun n x ↦ (νp n).real (Set.Iic x) - (νm n).real (Set.Iic x))
      (fun x ↦ νlimp.real (Set.Iic x) - νlimm.real (Set.Iic x)) atTop) :
    Tendsto (fun n ↦ (νp n).real Set.univ - (νm n).real Set.univ) atTop
      (𝓝 (νlimp.real Set.univ - νlimm.real Set.univ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hconv (ε / 2) (half_pos hε)] with n hn
  have ht1 := ((tendsto_measureReal_Iic_atTop (νp n)).sub
    (tendsto_measureReal_Iic_atTop (νm n))).sub
    ((tendsto_measureReal_Iic_atTop νlimp).sub (tendsto_measureReal_Iic_atTop νlimm))
  rw [Real.dist_eq]
  exact (le_of_tendsto ht1.abs (Eventually.of_forall fun x ↦ by
    simpa only [Real.dist_eq, abs_sub_comm] using (hn x).le)).trans_lt (half_lt_self hε)

private lemma tendsto_integral_vectorMeasure_of_uniform_leftLim (σ : SignedMeasure ℝ)
    {fn : ℕ → ℝ → ℝ} {f_lim : ℝ → ℝ}
    (hfn_meas : ∀ n, Measurable (fn n)) (hf_meas : Measurable f_lim)
    (hfn_int : ∀ n, σ.Integrable (fn n)) (hf_int : σ.Integrable f_lim)
    (hunif : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |fn n x - f_lim x| ≤ δ) :
    Tendsto (fun n ↦ ∫ᵛ x, fn n x ∂[ContinuousLinearMap.mul ℝ ℝ; σ]) atTop
      (𝓝 (∫ᵛ x, f_lim x ∂[ContinuousLinearMap.mul ℝ ℝ; σ])) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let V : ℝ := σ.variation.real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  filter_upwards [hunif (ε / (2 * (V + 1))) (by positivity)] with n hn
  rw [Real.dist_eq, ← VectorMeasure.integral_sub (hfn_int n) hf_int]
  refine (abs_integral_vectorMeasure_le σ ((hfn_meas n).sub hf_meas) hn).trans_lt ?_
  calc ε / (2 * (V + 1)) * V < ε / (2 * (V + 1)) * (2 * (V + 1)) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **BV convergence under uniform cumulative convergence**: if `νp n - νm n` converges uniformly
in cumulative function to `νlimp - νlimm`, then `∫ φ d(νp n) - ∫ φ d(νm n)` converges to
`∫ φ dνlimp - ∫ φ dνlimm` for every right-continuous `φ : BoundedVariationFun ℝ ℝ`. -/
theorem tendsto_integral_sub_of_tendstoUniformly_bv {νp νm : ℕ → Measure ℝ}
    [∀ n, IsFiniteMeasure (νp n)] [∀ n, IsFiniteMeasure (νm n)]
    {νlimp νlimm : Measure ℝ} [IsFiniteMeasure νlimp] [IsFiniteMeasure νlimm]
    (φ : BoundedVariationFun ℝ ℝ) (hφ_rc : ∀ x, ContinuousWithinAt φ (Set.Ici x) x)
    (hconv : TendstoUniformly (fun n x ↦ (νp n).real (Set.Iic x) - (νm n).real (Set.Iic x))
      (fun x ↦ νlimp.real (Set.Iic x) - νlimm.real (Set.Iic x)) atTop) :
    Tendsto (fun n ↦ ∫ x, φ x ∂(νp n) - ∫ x, φ x ∂(νm n)) atTop
      (𝓝 (∫ x, φ x ∂νlimp - ∫ x, φ x ∂νlimm)) := by
  let σ : SignedMeasure ℝ := φ.boundedVariationOn.vectorMeasure
  have hv_bv (n : ℕ) := _root_.BoundedVariationOn.sub
    (boundedVariationOn_measureReal_Iic (νp n)) (boundedVariationOn_measureReal_Iic (νm n))
  have hv_lim_bv := _root_.BoundedVariationOn.sub
    (boundedVariationOn_measureReal_Iic νlimp) (boundedVariationOn_measureReal_Iic νlimm)
  have hint_conv := tendsto_integral_vectorMeasure_of_uniform_leftLim σ
    (fun n ↦ measurable_leftLim_diff_Iic (νp n) (νm n))
    (measurable_leftLim_diff_Iic νlimp νlimm)
    (fun n ↦ integrable_leftLim_diff_Iic σ (νp n) (νm n))
    (integrable_leftLim_diff_Iic σ νlimp νlimm) fun δ hδ ↦
      (Metric.tendstoUniformly_iff.mp hconv δ hδ).mono fun n hn x ↦
        le_of_tendsto (((hv_bv n).tendsto_leftLim x).sub (hv_lim_bv.tendsto_leftLim x)).abs
          (Eventually.of_forall fun y ↦ by
            simpa only [Pi.sub_apply, Real.dist_eq, abs_sub_comm] using (hn y).le)
  have hlim_fn := (((tendsto_mass_diff_of_tendstoUniformly hconv).mul
    (tendsto_const_nhds (x := Filter.limUnder atTop (⇑φ)))).sub hint_conv).congr fun n ↦
      (integral_sub_eq_lim_sub_integral_leftLim_vectorMeasure (νp n) (νm n) φ hφ_rc).symm
  rwa [← integral_sub_eq_lim_sub_integral_leftLim_vectorMeasure νlimp νlimm φ hφ_rc] at hlim_fn

/-- **Repaired `\label{prop:vg_derivative}` Part (a) — Form A**: under uniformly bounded total
variation `(νp n).real Set.univ + (νm n).real Set.univ ≤ C_v` of signed perturbations
`F_star n + h n • νm n = F + h n • νp n`, uniform cumulative convergence, and continuous globally BV
marginals $g_{i, F}$, the difference quotient $(V_g(F_n^*) - V_g(F)) / h_n$ converges to
$-\sum_{i=1}^m \int v_{\lim}(x-)\,\mathrm{d}\mu_{g_{i, F}}(x)$. -/
theorem tendsto_vFunctional_quotient_of_boundedVariation {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    {F : Measure ℝ} [IsProbabilityMeasure F] (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ x, |g x| ≤ M) (G : Fin m → BoundedVariationFun ℝ ℝ)
    (hG_cont : ∀ i, Continuous (G i)) (hG_eq : ∀ i x, vMarginalKernel m g F i x = G i x)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_tendsto : Tendsto h atTop (𝓝 0))
    {F_star νp νm : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_star n)]
    [∀ n, IsFiniteMeasure (νp n)] [∀ n, IsFiniteMeasure (νm n)]
    (hrel : ∀ n, F_star n + ENNReal.ofReal (h n) • νm n = F + ENNReal.ofReal (h n) • νp n)
    {C_v : ℝ} (hmass : ∀ n, (νp n).real Set.univ + (νm n).real Set.univ ≤ C_v)
    {νlimp νlimm : Measure ℝ} [IsFiniteMeasure νlimp] [IsFiniteMeasure νlimm]
    (hconv : TendstoUniformly (fun n x ↦ (νp n).real (Set.Iic x) - (νm n).real (Set.Iic x))
      (fun x ↦ νlimp.real (Set.Iic x) - νlimm.real (Set.Iic x)) atTop) :
    Tendsto (fun n ↦ (vFunctional m g (F_star n) - vFunctional m g F) / h n) atTop
      (𝓝 (-∑ i : Fin m, ∫ᵛ x, Function.leftLim (fun y : ℝ ↦ νlimp.real (Set.Iic y) -
          νlimm.real (Set.Iic y)) x ∂[ContinuousLinearMap.mul ℝ ℝ;
            (G i).boundedVariationOn.vectorMeasure])) := by
  have hmass_eq_n (n : ℕ) : (νp n).real Set.univ = (νm n).real Set.univ := by
    have huniv := congrArg (fun μ : Measure ℝ ↦ μ.real Set.univ) (hrel n)
    rw [measureReal_add_apply, measureReal_add_apply] at huniv
    simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hh_pos n).le] at huniv
    simp only [← measureReal_def, probReal_univ] at huniv
    nlinarith [hh_pos n]
  have hmass_lim : νlimp.real Set.univ = νlimm.real Set.univ := by
    have h0 : Tendsto (fun n ↦ (νp n).real Set.univ - (νm n).real Set.univ) atTop (𝓝 0) := by
      simp_rw [hmass_eq_n, sub_self]; exact tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_mass_diff_of_tendstoUniformly hconv) h0)
  let L : Fin m → ℝ := fun i ↦ ∫ x, G i x ∂νlimp - ∫ x, G i x ∂νlimm
  rw [show -∑ i : Fin m, ∫ᵛ x, Function.leftLim (fun y : ℝ ↦ νlimp.real (Set.Iic y) -
        νlimm.real (Set.Iic y)) x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (G i).boundedVariationOn.vectorMeasure] = ∑ i : Fin m, L i by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_sub_eq_neg_integral_leftLim_vectorMeasure
      νlimp νlimm hmass_lim (G i) (fun x ↦ (hG_cont i).continuousWithinAt)).symm]
  have hlin_lim : Tendsto (fun n ↦ ∑ i : Fin m,
      (∫ x, vMarginalKernel m g F i x ∂(νp n) - ∫ x, vMarginalKernel m g F i x ∂(νm n))) atTop
      (𝓝 (∑ i : Fin m, L i)) := by
    have hcomp (i : Fin m) : Tendsto (fun n ↦
        ∫ x, vMarginalKernel m g F i x ∂(νp n) - ∫ x, vMarginalKernel m g F i x ∂(νm n))
        atTop (𝓝 (L i)) := by
      simp_rw [hG_eq i]
      exact tendsto_integral_sub_of_tendstoUniformly_bv (G i)
        (fun x ↦ (hG_cont i).continuousWithinAt) hconv
    classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hcomp i).add ih
  have hrem_zero : Tendsto (fun n ↦
      (vFunctional m g (F_star n) - vFunctional m g F) / h n -
        ∑ i : Fin m, (∫ x, vMarginalKernel m g F i x ∂(νp n) -
          ∫ x, vMarginalKernel m g F i x ∂(νm n))) atTop (𝓝 0) := by
    let C : ℝ := M * ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℝ) * C_v ^ r
    have hCv : 0 ≤ C_v := (add_nonneg measureReal_nonneg measureReal_nonneg).trans (hmass 0)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa only [zero_mul] using hh_tendsto.mul_const C)
    filter_upwards [hh_tendsto.eventually (gt_mem_nhds zero_lt_one)] with n hn1
    dsimp only [Function.comp_apply]
    have hn_pos := hh_pos n
    have hrem := abs_vFunctional_signed_sub_linear_le hn_pos.le (hrel n) hg hM hg_bd
    rw [show (vFunctional m g (F_star n) - vFunctional m g F) / h n -
          ∑ i : Fin m, (∫ x, vMarginalKernel m g F i x ∂(νp n) -
            ∫ x, vMarginalKernel m g F i x ∂(νm n)) =
        (vFunctional m g (F_star n) - vFunctional m g F -
          h n * ∑ i : Fin m, (∫ x, vMarginalKernel m g F i x ∂(νp n) -
            ∫ x, vMarginalKernel m g F i x ∂(νm n))) / h n by field_simp [hn_pos.ne'],
      abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    refine hrem.trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (g := fun r ↦ (m.choose r : ℝ) * (h n ^ 2 * C_v ^ r)) fun r hr ↦ ?_)
      hM).trans_eq ?_)
    · rw [mul_pow]
      have hsum_nn : 0 ≤ (νp n).real Set.univ + (νm n).real Set.univ :=
        add_nonneg measureReal_nonneg measureReal_nonneg
      have hpow_mass :
          ((νp n).real Set.univ + (νm n).real Set.univ) ^ r ≤ C_v ^ r :=
        pow_le_pow_left₀ hsum_nn (hmass n) r
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_of_le_one hn_pos.le hn1.le (Finset.mem_Icc.mp hr).1) hpow_mass
          (pow_nonneg hsum_nn r) (sq_nonneg _))
        (Nat.cast_nonneg _)
    · simp_rw [show ∀ r : ℕ, (m.choose r : ℝ) * (h n ^ 2 * C_v ^ r) =
        h n ^ 2 * ((m.choose r : ℝ) * C_v ^ r) from fun _ ↦ by ring, ← Finset.mul_sum]
      dsimp [C]; ring
  simpa using hrem_zero.add hlin_lim

private lemma vFunctional_finTwo_mul (f₁ f₂ : BoundedVariationFun ℝ ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    vFunctional 2 (fun x : Fin 2 → ℝ ↦ f₁ (x 0) * f₂ (x 1)) μ =
      (∫ x, f₁ x ∂μ) * (∫ x, f₂ x ∂μ) := by
  rw [vFunctional_def, show (fun x : Fin 2 → ℝ ↦ f₁ (x 0) * f₂ (x 1)) =
      fun x ↦ (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) (MeasurableEquiv.finTwoArrow x) from rfl,
    (measurePreserving_finTwoArrow μ).integral_comp'
      (g := fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2)]
  exact integral_prod_mul (⇑f₁) (⇑f₂)

/-- **Repaired `\label{prop:vg_derivative}` Part (a) — Form B**: for a separable product-BV kernel
$g(x_0, x_1) = f_1(x_0) f_2(x_1)$ with right-continuous $f_1, f_2 \in BV(\mathbb{R})$, full
sup-norm quasi-Hadamard differentiability holds tangentially to continuous bounded functions
$v_{\lim}$ **without** any bounded-total-variation assumption on the perturbations $(v_n)$. -/
theorem tendsto_vFunctional_product_quotient_of_tendstoUniformly {F : Measure ℝ}
    [IsProbabilityMeasure F] (f₁ f₂ : BoundedVariationFun ℝ ℝ)
    (hf₁_rc : ∀ x, ContinuousWithinAt f₁ (Set.Ici x) x)
    (hf₂_rc : ∀ x, ContinuousWithinAt f₂ (Set.Ici x) x)
    {h : ℕ → ℝ} (hh_pos : ∀ n, 0 < h n) (hh_tendsto : Tendsto h atTop (𝓝 0))
    {F_star : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_star n)]
    {v_lim : ℝ → ℝ} (hv_cont : Continuous v_lim) {B : ℝ} (hv_bd : ∀ x, |v_lim x| ≤ B)
    (hconv : TendstoUniformly (fun n x ↦ (cdf (F_star n) x - cdf F x) / h n) v_lim atTop) :
    Tendsto (fun n ↦
        (vFunctional 2 (fun x : Fin 2 → ℝ ↦ f₁ (x 0) * f₂ (x 1)) (F_star n) -
          vFunctional 2 (fun x : Fin 2 → ℝ ↦ f₁ (x 0) * f₂ (x 1)) F) / h n) atTop
      (𝓝 (-((∫ y, f₂ y ∂F) *
          ∫ᵛ x, v_lim x ∂[ContinuousLinearMap.mul ℝ ℝ; f₁.boundedVariationOn.vectorMeasure] +
        (∫ x, f₁ x ∂F) *
          ∫ᵛ x, v_lim x ∂[ContinuousLinearMap.mul ℝ ℝ; f₂.boundedVariationOn.vectorMeasure]))) := by
  have hdiff_lim (f : BoundedVariationFun ℝ ℝ)
      (hf_rc : ∀ x, ContinuousWithinAt f (Set.Ici x) x) :
      Tendsto (fun n ↦ (∫ x, f x ∂(F_star n) - ∫ x, f x ∂F) / h n) atTop
        (𝓝 (-∫ᵛ x, v_lim x
          ∂[ContinuousLinearMap.mul ℝ ℝ; f.boundedVariationOn.vectorMeasure])) := by
    let σ : SignedMeasure ℝ := f.boundedVariationOn.vectorMeasure
    let fn : ℕ → ℝ → ℝ := fun n x ↦
      Function.leftLim (fun y : ℝ ↦ (F_star n).real (Set.Iic y) - F.real (Set.Iic y)) x / h n
    have hmeas_fn (n : ℕ) : Measurable (fn n) :=
      (measurable_leftLim_diff_Iic (F_star n) F).div_const _
    have hint_fn (n : ℕ) : σ.Integrable (fn n) :=
      Integrable.of_bound (hmeas_fn n).aestronglyMeasurable (2 / h n) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp [fn]
        rw [leftLim_measureReal_Iic_sub, abs_div, abs_of_pos (hh_pos n)]
        refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (hh_pos n).le <;>
          linarith [measureReal_le_one (μ := F_star n) (s := Set.Iio x),
            measureReal_le_one (μ := F) (s := Set.Iio x),
            @measureReal_nonneg _ _ (F_star n) (Set.Iio x),
            @measureReal_nonneg _ _ F (Set.Iio x)])
    have hint_lim : σ.Integrable v_lim :=
      Integrable.of_bound hv_cont.measurable.aestronglyMeasurable B
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hv_bd x)
    have hquot (n : ℕ) : (∫ x, f x ∂(F_star n) - ∫ x, f x ∂F) / h n =
        -∫ᵛ x, fn n x ∂[ContinuousLinearMap.mul ℝ ℝ; σ] := by
      rw [integral_sub_eq_neg_integral_leftLim_vectorMeasure (F_star n) F
        (by rw [probReal_univ, probReal_univ]) f hf_rc, neg_div, div_eq_inv_mul,
        ← MeasureTheory.VectorMeasure.integral_const_mul]
      congr 1; exact MeasureTheory.VectorMeasure.integral_congr_ae
        (ae_of_all _ fun _ ↦ by dsimp [fn]; rw [div_eq_inv_mul])
    simp_rw [hquot]
    refine (tendsto_integral_vectorMeasure_of_uniform_leftLim σ hmeas_fn hv_cont.measurable
      hint_fn hint_lim fun δ hδ ↦ (Metric.tendstoUniformly_iff.mp hconv δ hδ).mono fun n hn x ↦ by
        have hv_n_bv := _root_.BoundedVariationOn.sub
          (boundedVariationOn_measureReal_Iic (F_star n)) (boundedVariationOn_measureReal_Iic F)
        have h1 : Tendsto (fun y ↦ (cdf (F_star n) y - cdf F y) / h n) (𝓝[<] x) (𝓝 (fn n x)) := by
          simp_rw [cdf_eq_real]; exact (hv_n_bv.tendsto_leftLim x).div_const (h n)
        exact le_of_tendsto (h1.sub (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).abs
          (Eventually.of_forall fun y ↦ by
            simpa only [Real.dist_eq, abs_sub_comm] using (hn y).le)).neg
  have h1 := hdiff_lim f₁ hf₁_rc
  have h2 := hdiff_lim f₂ hf₂_rc
  have hid (n : ℕ) : (vFunctional 2 (fun x : Fin 2 → ℝ ↦ f₁ (x 0) * f₂ (x 1)) (F_star n) -
        vFunctional 2 (fun x : Fin 2 → ℝ ↦ f₁ (x 0) * f₂ (x 1)) F) / h n =
      ((∫ x, f₁ x ∂(F_star n) - ∫ x, f₁ x ∂F) / h n) * (∫ y, f₂ y ∂F) +
        (∫ x, f₁ x ∂F) * ((∫ y, f₂ y ∂(F_star n) - ∫ y, f₂ y ∂F) / h n) +
        h n * (((∫ x, f₁ x ∂(F_star n) - ∫ x, f₁ x ∂F) / h n) *
          ((∫ y, f₂ y ∂(F_star n) - ∫ y, f₂ y ∂F) / h n)) := by
    rw [vFunctional_finTwo_mul f₁ f₂ (F_star n), vFunctional_finTwo_mul f₁ f₂ F]
    have hn_ne : h n ≠ 0 := (hh_pos n).ne'
    field_simp [hn_ne]; ring
  simp_rw [hid]
  let I₁ : ℝ := ∫ᵛ x, v_lim x ∂[ContinuousLinearMap.mul ℝ ℝ; f₁.boundedVariationOn.vectorMeasure]
  let I₂ : ℝ := ∫ᵛ x, v_lim x ∂[ContinuousLinearMap.mul ℝ ℝ; f₂.boundedVariationOn.vectorMeasure]
  have hlim : Tendsto (fun n ↦
        ((∫ x, f₁ x ∂(F_star n) - ∫ x, f₁ x ∂F) / h n) * (∫ y, f₂ y ∂F) +
          (∫ x, f₁ x ∂F) * ((∫ y, f₂ y ∂(F_star n) - ∫ y, f₂ y ∂F) / h n) +
          h n * (((∫ x, f₁ x ∂(F_star n) - ∫ x, f₁ x ∂F) / h n) *
            ((∫ y, f₂ y ∂(F_star n) - ∫ y, f₂ y ∂F) / h n))) atTop
      (𝓝 (-I₁ * (∫ y, f₂ y ∂F) + (∫ x, f₁ x ∂F) * (-I₂) + 0 * (-I₁ * (-I₂)))) :=
    ((h1.mul_const (∫ y, f₂ y ∂F)).add (tendsto_const_nhds.mul h2)).add
      (hh_tendsto.mul (h1.mul h2))
  have hlim_eq : -I₁ * (∫ y, f₂ y ∂F) + (∫ x, f₁ x ∂F) * (-I₂) + 0 * (-I₁ * (-I₂)) =
      -((∫ y, f₂ y ∂F) * I₁ + (∫ x, f₁ x ∂F) * I₂) := by ring
  rwa [hlim_eq] at hlim

end RepairedQuasiHadamard

end Papers.arxiv_2607_20821
