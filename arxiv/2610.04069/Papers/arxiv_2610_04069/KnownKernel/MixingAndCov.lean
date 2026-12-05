module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Papers.arxiv_2610_04069.KnownKernel.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Known-Kernel Look-Ahead Estimators: L²(π) Mixing and Covariance Contributions

Formalizes the uniform `L²(π)` geometric mixing contraction and Lemma A.1
(`lem:covariance-contributions`) of Appendix 1 (`appendix1.tex`) in `arXiv:2610.04069v1`:

* **Uniform `L²(π)` contraction and geometric mixing**: `memLp_integralOp_pow`,
  `integral_integralOp_pow_eq`, `integral_sq_integralOp_pow_le`, `ae_memLp_pow_apply`,
  `ae_integralOp_pow_add_eq`, `integral_sq_integralOp_pow_sub_le_of_tvDist`,
  `IsUniformlyErgodic.integral_sq_integralOp_pow_sub_le`,
  `integral_sq_integralOp_pow_sub_le_centered_of_tvDist`, and `l2_pow_sub_integral_le_centered`.
* **Lemma A.1 (`lem:covariance-contributions`)**: `cov_lookAheadContrib_fun_eq_tsum_of_le`,
  `cov_lookAheadContrib_fun_eq_integral_of_le`, `cov_lookAheadContrib_fun_eq_of_isMarkovScheme`,
  and `cov_lookAheadContrib_fun_eq_integral`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. L²(π) Contraction and Geometric Mixing -/

section L2Mixing

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma memLp_integralOp_pow_aux {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    MemLp ((P ^ k).integralOp f) 2 π ∧
      (∀ᵐ y ∂π, MemLp f 2 ((P ^ k) y)) ∧
      Integrable (fun y ↦ ∫ z, f z ^ 2 ∂((P ^ k) y)) π ∧
      (∫ y, (∫ z, f z ^ 2 ∂((P ^ k) y)) ∂π = ∫ z, f z ^ 2 ∂π) ∧
      ∫ y, ((P ^ k).integralOp f y) ^ 2 ∂π ≤ ∫ z, f z ^ 2 ∂π := by
  let κ : Kernel 𝒳 𝒳 := P ^ k
  have hf_meas : Measurable f := measurable_of_countable f
  have hkf_meas : Measurable (κ.integralOp f) := κ.measurable_integralOp hf_meas
  have hbind_eq : π.bind κ = κ ∘ₘ π := rfl
  have hbind_mem : MemLp f 2 (π.bind κ) := by rw [hbind_eq, hπ.pow_comp k]; exact hf
  obtain ⟨hae_mem, hint_sq_bind⟩ :=
    (Measure.memLp_two_bind_iff κ.measurable hf_meas.aestronglyMeasurable).mp hbind_mem
  have hint_sq : Integrable (fun y ↦ ∫ z, f z ^ 2 ∂(κ y)) π := by
    simpa only [Real.norm_eq_abs, sq_abs] using hint_sq_bind
  have hpoint_ae : ∀ᵐ y ∂π, (κ.integralOp f y) ^ 2 ≤ ∫ z, f z ^ 2 ∂(κ y) := by
    filter_upwards [hae_mem] with y hy
    have hvar := variance_nonneg f (κ y)
    rw [variance_eq_sub hy] at hvar
    simp_rw [Pi.pow_apply] at hvar
    rw [Kernel.integralOp_apply]
    linarith
  have hnorm_sq : Integrable (fun y ↦ (κ.integralOp f y) ^ 2) π :=
    Integrable.mono' hint_sq (hkf_meas.pow_const 2).aestronglyMeasurable <|
      hpoint_ae.mono fun y hy ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (κ.integralOp f y))] using hy
  have hmem_op : MemLp (κ.integralOp f) 2 π :=
    (memLp_two_iff_integrable_sq hkf_meas.aestronglyMeasurable).mpr hnorm_sq
  have hfsq_bind : Integrable (fun z ↦ f z ^ 2) (π.bind κ) := by
    rw [hbind_eq, hπ.pow_comp k]; exact hf.integrable_sq
  have hint_bind_sq : ∫ y, (∫ z, f z ^ 2 ∂(κ y)) ∂π = ∫ z, f z ^ 2 ∂π := by
    rw [← Measure.integral_bind κ.aemeasurable hfsq_bind, hbind_eq, hπ.pow_comp k]
  exact ⟨hmem_op, hae_mem, hint_sq, hint_bind_sq,
    (integral_mono_ae hnorm_sq hint_sq hpoint_ae).trans_eq hint_bind_sq⟩

/-- For an invariant measure `π` and `f ∈ L²(π)`, `(P ^ k).integralOp f ∈ L²(π)`. -/
theorem memLp_integralOp_pow {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    MemLp ((P ^ k).integralOp f) 2 π :=
  (memLp_integralOp_pow_aux hπ hf k).1

/-- For an invariant measure `π` and `f ∈ L²(π)`, `f ∈ L²((P ^ k) y)` for `π`-a.e. `y`. -/
theorem ae_memLp_pow_apply {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    ∀ᵐ y ∂π, MemLp f 2 ((P ^ k) y) :=
  (memLp_integralOp_pow_aux hπ hf k).2.1

/-- `L²(π)` contraction of `(P ^ k).integralOp` under an invariant measure `π`. -/
theorem integral_sq_integralOp_pow_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    ∫ y, ((P ^ k).integralOp f y) ^ 2 ∂π ≤ ∫ z, f z ^ 2 ∂π :=
  (memLp_integralOp_pow_aux hπ hf k).2.2.2.2

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
/-- For an invariant probability measure `π` and `f ∈ L²(π)`,
`∫ y, (P ^ k).integralOp f y ∂π = ∫ z, f z ∂π`. -/
theorem integral_integralOp_pow_eq {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    ∫ y, (P ^ k).integralOp f y ∂π = ∫ z, f z ∂π := by
  let κ : Kernel 𝒳 𝒳 := P ^ k
  have hbind_eq : π.bind κ = κ ∘ₘ π := rfl
  have hint_bind : Integrable f (π.bind κ) := by
    rw [hbind_eq, hπ.pow_comp k]; exact hf.integrable one_le_two
  simp_rw [Kernel.integralOp_apply]
  rw [← Measure.integral_bind κ.aemeasurable hint_bind, hbind_eq, hπ.pow_comp k]

/-- Semigroup property `(P ^ (l + m)).integralOp f y = (P ^ m).integralOp ((P ^ l).integralOp f) y`
for `π`-a.e. `y` when `f ∈ L²(π)`. -/
theorem ae_integralOp_pow_add_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (m l : ℕ) :
    ∀ᵐ y ∂π, (P ^ (l + m)).integralOp f y = (P ^ m).integralOp ((P ^ l).integralOp f) y := by
  filter_upwards [ae_memLp_pow_apply hπ hf (l + m)] with y hy
  have hpow : (P ^ (l + m) : Kernel 𝒳 𝒳) = (P ^ l) ∘ₖ (P ^ m) := Kernel.pow_add P l m
  have hint : Integrable f (((P ^ l : Kernel 𝒳 𝒳) ∘ₖ (P ^ m)) y) := by
    rw [← hpow]; exact hy.integrable one_le_two
  rw [hpow, Kernel.integralOp_apply, Kernel.integralOp_apply]
  simp_rw [Kernel.integralOp_apply]
  exact Kernel.integral_comp hint

private lemma summable_singleton_mul_abs_of_integrable {μ : Measure 𝒳} {g : 𝒳 → ℝ}
    (hg : Integrable g μ) :
    Summable fun z : 𝒳 ↦ μ.real {z} * |g z| := by
  have h := hg
  rw [← Measure.sum_smul_dirac μ] at h
  simpa only [Measure.real, Real.norm_eq_abs] using h.summable_of_dirac

/-- `L²(π)` geometric mixing contraction in terms of an explicit pointwise TV bound
`tvDist ((P ^ n) x) π ≤ C * ρ ^ n`. -/
theorem integral_sq_integralOp_pow_sub_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ0 : 0 ≤ ρ) (htv : ∀ (n : ℕ) (x : 𝒳), tvDist ((P ^ n) x) π ≤ C * ρ ^ n)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (n : ℕ) :
    ∫ x, ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2 ∂π ≤
      2 * C * ρ ^ n * ∫ z, f z ^ 2 ∂π := by
  have haux := memLp_integralOp_pow_aux hπ hf n
  have hlhs_int : Integrable (fun x ↦ ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2) π :=
    (haux.1.sub (memLp_const _)).integrable_sq
  have hrhs_int : Integrable
      (fun x ↦ C * ρ ^ n * (∫ z, f z ^ 2 ∂((P ^ n) x) + ∫ z, f z ^ 2 ∂π)) π :=
    (haux.2.2.1.add (integrable_const _)).const_mul _
  have hpi_int1 : Integrable f π := hf.integrable one_le_two
  have hpi_int2 : Integrable (fun z ↦ f z ^ 2) π := hf.integrable_sq
  have hsum_pi1 := summable_singleton_mul_abs_of_integrable hpi_int1
  have hsum_pi2 : Summable fun z ↦ π.real {z} * f z ^ 2 := by
    simpa only [abs_of_nonneg (sq_nonneg (f _))] using
      summable_singleton_mul_abs_of_integrable hpi_int2
  have hae_le : ∀ᵐ x ∂π, ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2 ≤
      C * ρ ^ n * (∫ z, f z ^ 2 ∂((P ^ n) x) + ∫ z, f z ^ 2 ∂π) := by
    filter_upwards [haux.2.1] with x hx
    let p : 𝒳 → ℝ := fun z ↦ ((P ^ n) x).real {z}
    let q : 𝒳 → ℝ := fun z ↦ π.real {z}
    have hx_int1 : Integrable f ((P ^ n) x) := hx.integrable one_le_two
    have hx_int2 : Integrable (fun z ↦ f z ^ 2) ((P ^ n) x) := hx.integrable_sq
    have hsum_x1 := summable_singleton_mul_abs_of_integrable hx_int1
    have hsum_x2 : Summable fun z ↦ p z * f z ^ 2 := by
      simpa only [abs_of_nonneg (sq_nonneg (f _))] using
        summable_singleton_mul_abs_of_integrable hx_int2
    have hsum_pf : Summable fun z ↦ p z * f z := hsum_x1.of_norm_bounded fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    have hsum_qf : Summable fun z ↦ q z * f z := hsum_pi1.of_norm_bounded fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    have habs_pq (z : 𝒳) : |p z - q z| ≤ p z + q z :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
    have hsum_abs {w : 𝒳 → ℝ} (hw : ∀ z, 0 ≤ w z)
        (h1 : Summable fun z ↦ p z * w z) (h2 : Summable fun z ↦ q z * w z) :
        Summable fun z ↦ |p z - q z| * w z :=
      Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (abs_nonneg _) (hw z))
        (fun z ↦ by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (habs_pq z) (hw z))
        (h1.add h2)
    have hsum_abs1 := hsum_abs (fun z ↦ abs_nonneg (f z)) hsum_x1 hsum_pi1
    have hsum_abs2 := hsum_abs (fun z ↦ sq_nonneg (f z)) hsum_x2 hsum_pi2
    have hdiff_eq : (P ^ n).integralOp f x - ∫ z, f z ∂π = ∑' z : 𝒳, (p z - q z) * f z := by
      rw [Kernel.integralOp_apply, integral_countable hx_int1, integral_countable hpi_int1]
      simp_rw [smul_eq_mul, sub_mul]
      exact (hsum_pf.tsum_sub hsum_qf).symm
    have hsum_diff : Summable fun z ↦ (p z - q z) * f z :=
      (hsum_pf.sub hsum_qf).congr fun z ↦ (sub_mul _ _ _).symm
    have habs_diff : |(P ^ n).integralOp f x - ∫ z, f z ∂π| ≤
        ∑' z : 𝒳, |p z - q z| * |f z| := by
      rw [hdiff_eq, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hsum_diff.norm).trans_eq ?_
      exact tsum_congr fun z ↦ by rw [Real.norm_eq_abs, abs_mul]
    have hsum_tv : Summable fun z ↦ |p z - q z| := summable_abs_measureReal_singleton_sub
    have htsum_tv : ∑' z : 𝒳, |p z - q z| = tvDist ((P ^ n) x) π :=
      (tvDist_eq_tsum_abs_singleton (μ := (P ^ n) x) (ν := π)).symm
    have hcs_sq : (∑' z : 𝒳, |p z - q z| * |f z|) ^ 2 ≤
        (∑' z : 𝒳, |p z - q z|) * (∑' z : 𝒳, |p z - q z| * f z ^ 2) := by
      refine le_of_tendsto (hsum_abs1.hasSum.pow 2) (.of_forall fun s ↦ ?_)
      have hrew : ∑ z ∈ s, |p z - q z| * |f z| =
          ∑ z ∈ s, Real.sqrt |p z - q z| * (Real.sqrt |p z - q z| * |f z|) :=
        Finset.sum_congr rfl fun z _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      rw [hrew]
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq s (fun z ↦ Real.sqrt |p z - q z|)
        (fun z ↦ Real.sqrt |p z - q z| * |f z|)
      have h1 : ∑ z ∈ s, (Real.sqrt |p z - q z|) ^ 2 = ∑ z ∈ s, |p z - q z| :=
        Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (abs_nonneg _)
      have h2 : ∑ z ∈ s, (Real.sqrt |p z - q z| * |f z|) ^ 2 = ∑ z ∈ s, |p z - q z| * f z ^ 2 :=
        Finset.sum_congr rfl fun z _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [h1, h2] at hfin
      exact hfin.trans (mul_le_mul
        (hsum_tv.sum_le_tsum s fun _ _ ↦ abs_nonneg _)
        (hsum_abs2.sum_le_tsum s fun z _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg (f z)))
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg (f z)))
        (tsum_nonneg fun _ ↦ abs_nonneg _))
    have hsum_rhs : ∑' z : 𝒳, |p z - q z| * f z ^ 2 ≤
        ∫ z, f z ^ 2 ∂((P ^ n) x) + ∫ z, f z ^ 2 ∂π := by
      calc ∑' z : 𝒳, |p z - q z| * f z ^ 2
          ≤ ∑' z : 𝒳, (p z + q z) * f z ^ 2 :=
            hsum_abs2.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_right (habs_pq z) (sq_nonneg _))
              ((hsum_x2.add hsum_pi2).congr fun z ↦ by ring)
        _ = (∑' z : 𝒳, p z * f z ^ 2) + (∑' z : 𝒳, q z * f z ^ 2) := by
            simp_rw [add_mul]; exact hsum_x2.tsum_add hsum_pi2
        _ = ∫ z, f z ^ 2 ∂((P ^ n) x) + ∫ z, f z ^ 2 ∂π := by
            rw [integral_countable hx_int2, integral_countable hpi_int2]
            simp_rw [smul_eq_mul, p, q]
    calc ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2
        = |(P ^ n).integralOp f x - ∫ z, f z ∂π| ^ 2 := (sq_abs _).symm
      _ ≤ (∑' z : 𝒳, |p z - q z| * |f z|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
      _ ≤ (∑' z : 𝒳, |p z - q z|) * (∑' z : 𝒳, |p z - q z| * f z ^ 2) := hcs_sq
      _ ≤ (C * ρ ^ n) * (∫ z, f z ^ 2 ∂((P ^ n) x) + ∫ z, f z ^ 2 ∂π) := by
          rw [htsum_tv]
          exact mul_le_mul (htv n x) hsum_rhs
            (tsum_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (sq_nonneg (f z)))
            (mul_nonneg hC (pow_nonneg hρ0 n))
  calc ∫ x, ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2 ∂π
      ≤ ∫ x, C * ρ ^ n * (∫ z, f z ^ 2 ∂((P ^ n) x) + ∫ z, f z ^ 2 ∂π) ∂π :=
        integral_mono_ae hlhs_int hrhs_int hae_le
    _ = C * ρ ^ n * (∫ x, ∫ z, f z ^ 2 ∂((P ^ n) x) ∂π + ∫ _ : 𝒳, ∫ z, f z ^ 2 ∂π ∂π) := by
        rw [integral_const_mul, integral_add haux.2.2.1 (integrable_const _)]
    _ = 2 * C * ρ ^ n * ∫ z, f z ^ 2 ∂π := by
        rw [haux.2.2.2.1, integral_const, probReal_univ, one_smul]; ring

/-- **Uniform `L²(π)` geometric mixing contraction**: under uniform ergodicity, the centered
`n`-step operator `(P ^ n).integralOp f - π(f)` contracts geometrically in `L²(π)`. -/
theorem IsUniformlyErgodic.integral_sq_integralOp_pow_sub_le
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) :
    ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ∫ x, ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2 ∂π ≤
        2 * C * ρ ^ n * ∫ z, f z ^ 2 ∂π := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  exact ⟨C, hC, ρ, hρ0, hρ1, fun n ↦
    integral_sq_integralOp_pow_sub_le_of_tvDist hπ hC.le hρ0 htv hf n⟩

/-- Centered `L²(π)` geometric mixing contraction in terms of an explicit TV bound. -/
theorem integral_sq_integralOp_pow_sub_le_centered_of_tvDist {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (htv : ∀ (n : ℕ) (x : 𝒳), tvDist ((P ^ n) x) π ≤ C * ρ ^ n)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (n : ℕ) :
    ∫ x, ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2 ∂π ≤
      2 * C * ρ ^ n * ∫ z, (f z - ∫ w, f w ∂π) ^ 2 ∂π := by
  let f₀ : 𝒳 → ℝ := fun z ↦ f z - ∫ w, f w ∂π
  have hpi0 : ∫ z, f₀ z ∂π = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _)]
    simp [probReal_univ]
  have hae_eq : ∀ᵐ x ∂π, ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2 =
      ((P ^ n).integralOp f₀ x - ∫ z, f₀ z ∂π) ^ 2 := by
    filter_upwards [ae_memLp_pow_apply hπ hf n] with x hx
    have hop0 : (P ^ n).integralOp f₀ x = (P ^ n).integralOp f x - ∫ w, f w ∂π := by
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply,
        integral_sub (hx.integrable one_le_two) (integrable_const _)]
      simp [probReal_univ]
    rw [hop0, hpi0, sub_zero]
  rw [integral_congr_ae hae_eq]
  exact integral_sq_integralOp_pow_sub_le_of_tvDist hπ hC hρ0 htv (hf.sub (memLp_const _)) n

/-- **Centered `L²(π)` geometric mixing contraction**: under uniform ergodicity,
the centered `L²(π)` error is bounded by `2 * C * ρ ^ n * ∫ (f - π(f))^2 ∂π`. -/
theorem l2_pow_sub_integral_le_centered
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) :
    ∃ C > (0 : ℝ), ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ∫ x, ((P ^ n).integralOp f x - ∫ z, f z ∂π) ^ 2 ∂π ≤
        2 * C * ρ ^ n * ∫ z, (f z - ∫ w, f w ∂π) ^ 2 ∂π := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  exact ⟨C, hC, ρ, hρ0, hρ1, fun n ↦
    integral_sq_integralOp_pow_sub_le_centered_of_tvDist hπ hC.le hρ0 htv hf n⟩

end L2Mixing

/-! ### 2. Lemma A.1: Covariance of Look-Ahead Contributions -/

section LemmaA1

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

omit [MeasurableSingletonClass 𝒳] in
private lemma markovChainLaw_map_pair_add {ν : Measure 𝒳} [IsFiniteMeasure ν]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] (m d : ℕ) :
    (markovChainLaw ν P).map (fun x : ℕ → 𝒳 ↦ (x m, x (m + d))) =
      ((P ^ m : Kernel 𝒳 𝒳) ∘ₘ ν) ⊗ₘ (P ^ d) := by
  have hpre : Measurable fun x : ℕ → 𝒳 ↦ fun i : Fin (m + 1) ↦ x i.1 := by fun_prop
  have hshift : Measurable ((shift 𝒳)^[m]) := measurable_shift_iterate m
  have hlast : Measurable fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m) :=
    measurable_pi_apply (Fin.last m)
  let eval_d : (ℕ → 𝒳) → 𝒳 := fun y ↦ y d
  have heval : Measurable eval_d := measurable_pi_apply d
  have h1 : (markovChainLaw ν P).map (fun x : ℕ → 𝒳 ↦ (x m, (shift 𝒳)^[m] x)) =
      ((P ^ m : Kernel 𝒳 𝒳) ∘ₘ ν) ⊗ₘ P.markovChainKernel := by
    have hcomp_prod := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν P m
    have hpush := congrArg (Measure.map (Prod.map (fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m))
      (id : (ℕ → 𝒳) → (ℕ → 𝒳)))) hcomp_prod
    rw [Measure.map_map (hlast.prodMap measurable_id) (hpre.prodMk hshift),
      Measure.map_prodMap_compProd_comap _ _ hlast, Measure.map_map hlast hpre] at hpush
    have heq1 : (Prod.map (fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m)) id ∘
        fun x : ℕ → 𝒳 ↦ (fun i : Fin (m + 1) ↦ x i.1, (shift 𝒳)^[m] x)) =
        fun x ↦ (x m, (shift 𝒳)^[m] x) := by ext x <;> simp
    have heq2 : ((fun w : Fin (m + 1) → 𝒳 ↦ w (Fin.last m)) ∘
        fun (x : ℕ → 𝒳) (i : Fin (m + 1)) ↦ x i.1) = fun x ↦ x m := by ext x; simp
    rw [heq1, heq2, Measure.markovChainLaw_map_eval] at hpush
    exact hpush
  have hpush2 := congrArg (Measure.map (Prod.map (id : 𝒳 → 𝒳) eval_d)) h1
  rw [Measure.map_map (measurable_id.prodMap heval) ((measurable_pi_apply m).prodMk hshift),
    ← Measure.compProd_map heval, Kernel.markovChainKernel_map_eval] at hpush2
  have heq3 : (Prod.map (id : 𝒳 → 𝒳) eval_d ∘ fun x : ℕ → 𝒳 ↦ (x m, (shift 𝒳)^[m] x)) =
      fun x ↦ (x m, x (m + d)) := by
    ext x
    · rfl
    · simp [eval_d, shift_iterate_apply, Nat.add_comm]
  rwa [heq3] at hpush2

omit [MeasurableSingletonClass 𝒳] in
private lemma isMarkovScheme_hasLaw_pair_of_le {X : ℕ → Ω → 𝒳} {π : Measure 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {Q : Measure Ω} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (hX : IsMarkovScheme X π P Q) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    HasLaw (fun ω ↦ (X i ω, X j ω)) (π ⊗ₘ (P ^ (j - i))) Q := by
  have hm := isMarkovScheme_iff.mp hX
  have hpair_meas : Measurable (fun x : ℕ → 𝒳 ↦ (x (i - 1), x ((i - 1) + (j - i)))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hl := (hasLaw_map hpair_meas.aemeasurable).comp hm
  have heq_fn : (fun x : ℕ → 𝒳 ↦ (x (i - 1), x ((i - 1) + (j - i)))) ∘
      (fun ω m ↦ X (m + 1) ω) = fun ω ↦ (X i ω, X j ω) := by
    ext ω
    · simp [Nat.sub_add_cancel hi]
    · simp [show (i - 1) + (j - i) + 1 = j by omega]
  rw [heq_fn, markovChainLaw_map_pair_add (i - 1) (j - i), hπ.pow_comp (i - 1)] at hl
  exact hl

private lemma cov_lookAheadContrib_fun_pair_aux {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π)
    (k l : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Integrable (fun p : 𝒳 × 𝒳 ↦ (P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2)
        (π ⊗ₘ (P ^ (j - i))) ∧
      cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X j ω); Q] =
        (∫ p : 𝒳 × 𝒳, (P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2
          ∂(π ⊗ₘ (P ^ (j - i)))) - (∫ y, f y ∂π) ^ 2 := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hj : 1 ≤ j := hi.trans hij
  let g₁ : 𝒳 → ℝ := (P ^ k).integralOp f
  let g₂ : 𝒳 → ℝ := (P ^ l).integralOp f
  have hX₁ : MemLp (fun ω ↦ g₁ (X i ω)) 2 Q :=
    (hX.hasLaw_stationary hπ hi).memLp_comp (memLp_integralOp_pow hπ hf k)
  have hX₂ : MemLp (fun ω ↦ g₂ (X j ω)) 2 Q :=
    (hX.hasLaw_stationary hπ hj).memLp_comp (memLp_integralOp_pow hπ hf l)
  have hm (r s : ℕ) (hs : 1 ≤ s) :
      ∫ ω, (P ^ r).integralOp f (X s ω) ∂Q = ∫ y, f y ∂π := by
    have hc := (hX.hasLaw_stationary hπ hs).integral_comp
      (f := (P ^ r).integralOp f)
      ((P ^ r).measurable_integralOp (measurable_of_countable f)).aestronglyMeasurable
    exact hc.trans (integral_integralOp_pow_eq hπ hf r)
  have hpair := isMarkovScheme_hasLaw_pair_of_le hπ hX hi hij
  let F : 𝒳 × 𝒳 → ℝ := fun p ↦ g₁ p.1 * g₂ p.2
  have hF_meas : Measurable F :=
    (((P ^ k).measurable_integralOp (measurable_of_countable f)).comp measurable_fst).mul
      (((P ^ l).measurable_integralOp (measurable_of_countable f)).comp measurable_snd)
  have hF_int : Integrable F (π ⊗ₘ (P ^ (j - i))) := by
    rw [← hpair.map_eq]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hpair.aemeasurable).mpr
      (hX₁.integrable_mul hX₂)
  refine ⟨hF_int, ?_⟩
  rw [covariance_eq_sub hX₁ hX₂, hm k i hi, hm l j hj, ← sq]
  congr 1
  exact hpair.integral_comp hF_meas.aestronglyMeasurable

/-- **Lemma A.1 (`lem:covariance-contributions`), `i ≤ j` double-sum form**: under stationary
`IsMarkovScheme X π P Q`, for `f ∈ L²(π)` and `1 ≤ i ≤ j`,
`cov[(P^k f)(X_i), (P^l f)(X_j); Q]` equals the double `tsum` over `(y, z)`. -/
theorem cov_lookAheadContrib_fun_eq_tsum_of_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π)
    (k l : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    Summable (fun p : 𝒳 × 𝒳 ↦
        π.real {p.1} * ((P ^ (j - i)) p.1).real {p.2} *
          |(P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2|) ∧
      cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X j ω); Q] =
        ∑' y : 𝒳, ∑' z : 𝒳,
          π.real {y} * ((P ^ (j - i)) y).real {z} *
            (P ^ k).integralOp f y * (P ^ l).integralOp f z - (∫ y, f y ∂π) ^ 2 := by
  obtain ⟨hF_int, hcov⟩ := cov_lookAheadContrib_fun_pair_aux hπ hX hf k l hi hij
  have hsingleton_real (p : 𝒳 × 𝒳) :
      (π ⊗ₘ (P ^ (j - i))).real {p} = π.real {p.1} * ((P ^ (j - i)) p.1).real {p.2} := by
    have hp : ({p} : Set (𝒳 × 𝒳)) = {p.1} ×ˢ {p.2} := by
      ext q; simp only [Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    rw [Measure.real, hp, Measure.compProd_apply_prod (measurableSet_singleton _)
      (measurableSet_singleton _), lintegral_singleton, ENNReal.toReal_mul, mul_comm]
    rfl
  have hsum_abs : Summable fun p : 𝒳 × 𝒳 ↦
      π.real {p.1} * ((P ^ (j - i)) p.1).real {p.2} *
        |(P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2| := by
    have h := hF_int
    rw [← Measure.sum_smul_dirac (π ⊗ₘ (P ^ (j - i)))] at h
    refine h.summable_of_dirac.congr fun p ↦ ?_
    rw [Real.norm_eq_abs, ← hsingleton_real p, Measure.real]
  have hsum_prod : Summable fun p : 𝒳 × 𝒳 ↦
      π.real {p.1} * ((P ^ (j - i)) p.1).real {p.2} *
        ((P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2) :=
    hsum_abs.of_norm_bounded fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
  refine ⟨hsum_abs, ?_⟩
  rw [hcov, integral_countable hF_int]
  simp_rw [smul_eq_mul, hsingleton_real]
  rw [hsum_prod.tsum_prod]
  congr 1
  exact tsum_congr fun y ↦ tsum_congr fun z ↦ by ring

/-- **Lemma A.1 (`lem:covariance-contributions`), integral-operator form (`i ≤ j`)**:
`cov[(P^k f)(X_i), (P^l f)(X_j); Q] = ∫ y, (P^k f)(y) * (P^(l + (j - i)) f)(y) ∂π - π(f)^2`. -/
theorem cov_lookAheadContrib_fun_eq_integral_of_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π)
    (k l : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X j ω); Q] =
      ∫ y, (P ^ k).integralOp f y * (P ^ (l + (j - i))).integralOp f y ∂π -
        (∫ y, f y ∂π) ^ 2 := by
  obtain ⟨hF_int, hcov⟩ := cov_lookAheadContrib_fun_pair_aux hπ hX hf k l hi hij
  rw [hcov, Measure.integral_compProd hF_int]
  congr 1
  have hinner (y : 𝒳) :
      ∫ z, (P ^ k).integralOp f y * (P ^ l).integralOp f z ∂((P ^ (j - i)) y) =
        (P ^ k).integralOp f y * (P ^ (j - i)).integralOp ((P ^ l).integralOp f) y := by
    rw [integral_const_mul]
    congr 1
    exact (Kernel.integralOp_apply (P ^ (j - i)) ((P ^ l).integralOp f) y).symm
  simp_rw [hinner]
  exact integral_congr_ae <| (ae_integralOp_pow_add_eq hπ hf (j - i) l).mono fun y hy ↦ by
    dsimp only; rw [hy]

/-- **Lemma A.1 (`lem:covariance-contributions`), full piecewise double-`tsum` form**: for
`f ∈ L²(π)`, `k, l : ℕ`, and `1 ≤ i, j`, computes `cov[(P^k f)(X_i), (P^l f)(X_j); Q]`. -/
theorem cov_lookAheadContrib_fun_eq_of_isMarkovScheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π)
    (k l : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X j ω); Q] =
      if i ≤ j then
        ∑' y : 𝒳, ∑' z : 𝒳,
          π.real {y} * ((P ^ (j - i)) y).real {z} *
            (P ^ k).integralOp f y * (P ^ l).integralOp f z - (∫ y, f y ∂π) ^ 2
      else
        ∑' y : 𝒳, ∑' z : 𝒳,
          π.real {y} * ((P ^ (i - j)) y).real {z} *
            (P ^ l).integralOp f y * (P ^ k).integralOp f z - (∫ y, f y ∂π) ^ 2 := by
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    exact (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hX hf k l hi hij).2
  · simp only [hij, ↓reduceIte]
    rw [covariance_comm]
    exact (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hX hf l k hj (le_of_not_ge hij)).2

/-- **Lemma A.1 (`lem:covariance-contributions`), piecewise integral-operator form**: for
`f ∈ L²(π)`, `k, l : ℕ`, and `1 ≤ i, j`. -/
theorem cov_lookAheadContrib_fun_eq_integral {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π)
    (k l : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X j ω); Q] =
      if i ≤ j then
        ∫ y, (P ^ k).integralOp f y * (P ^ (l + (j - i))).integralOp f y ∂π -
          (∫ y, f y ∂π) ^ 2
      else
        ∫ y, (P ^ l).integralOp f y * (P ^ (k + (i - j))).integralOp f y ∂π -
          (∫ y, f y ∂π) ^ 2 := by
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    exact cov_lookAheadContrib_fun_eq_integral_of_le hπ hX hf k l hi hij
  · simp only [hij, ↓reduceIte]
    rw [covariance_comm]
    exact cov_lookAheadContrib_fun_eq_integral_of_le hπ hX hf l k hj (le_of_not_ge hij)

end LemmaA1

end Papers.arxiv_2610_04069
