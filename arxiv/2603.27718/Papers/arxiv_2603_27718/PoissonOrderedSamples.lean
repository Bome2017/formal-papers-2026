module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27718.PoissonProcess
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.IrwinHall.PDF
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Inhomogeneous Poisson Process Ordered Samples and Conditional Sum Laws

This module formalizes the ordered-sample pushforward law and the Laplace-transform conditional sum
distribution and cumulative distribution function for the semiparametric inhomogeneous Poisson
process of H. S. Battey and N. Reid, *Induced replication and the assessment of models*
(`arXiv:2603.27718v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».poissonCondSumPDFReal`, `poissonCondSumPDFReal_of_mem`,
  `convolutionPower_truncExpMeasure_eq_withDensity`, `poissonCondSumPDFReal_nonneg`,
  `hasLaw_sum_truncExpMeasure`, `cdf_sum_truncExpMeasure_eq`, `hasLaw_cdf_sum_truncExpMeasure`:
  exact conditional sum density, `m_i`-fold convolution power of `truncExpMeasure`, exact
  alternating-sum CDF on `[0, m_i t₀)`, and `Uniform(0, 1)` probability integral transform.
* `Papers.«arxiv-2603.27718».orderedSimplex`, `mem_orderedSimplex_iff`,
  `map_sort_pi_truncExpMeasure_eq_factorial_restrict`, `map_sort_pi_truncExpMeasure_eq_withDensity`,
  `map_sort_pi_truncExpMeasure_eq_withDensity_conditionalPDF`, `hasLaw_sort_truncExpMeasure`,
  `map_sum_orderedSimplex_eq_withDensity`, `hasLaw_sum_sort_truncExpMeasure`: ordered-sample
  pushforward of `m_i` independent `truncExpMeasure` draws via `Tuple.sort`, matching the
  conditional ordered density of `\eqref{eqConditionalPDF}` and pushing forward to
  `poissonCondSumPDFReal`.

## Source correspondence

* `inducedRepl20261115.tex` Section 2.3 (`examplePoisson`, `eqJointLik`, `eqConditionalPDF`,
  `eqIndivContributins`), lines 216–251.
* `inducedRepl20261115.tex` Appendix A (`secLaplace`), lines 913–950.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

private lemma uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma nullSingletonClass_withDensity_volume (f : ℝ → ℝ≥0∞) :
    NullSingletonClass (volume.withDensity f) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume f (measure_singleton x)⟩

private lemma withDensity_withDensity_eq (μ : Measure ℝ) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity f).withDensity g = μ.withDensity (fun x ↦ f x * g x) := by
  ext A hA; rw [withDensity_apply _ hA, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ hf hg, withDensity_apply _ hA]; rfl

private lemma hasLaw_cdf_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hX : HasLaw X μ P) : HasLaw (fun ω ↦ cdf (P.map X) (X ω)) (uniformMeasure 0 1) P := by
  have hcdf : HasLaw (cdf μ) (uniformMeasure 0 1) μ := ⟨(monotone_cdf μ).measurable.aemeasurable,
    by rw [Measure.cdf_map_eq_volume_restrict μ, uniformMeasure_zero_one_eq_restrict_Icc]⟩
  rw [hX.map_eq]; exact hcdf.fun_comp hX

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨hint, hi⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    exact ⟨(hf a (Finset.mem_insert_self a t)).add hint,
      by rw [integral_add (hf a (Finset.mem_insert_self a t)) hint, hi]⟩

/-! ### Conditional sum density, CDF, and probability integral transform (`secLaplace`) -/

/-- Exact conditional density of `S_i = ∑ j, T_{ij}` supported on `(0, m_i t₀)`. -/
noncomputable def poissonCondSumPDFReal (t₀ β : ℝ) (m_i : ℕ) (s : ℝ) : ℝ :=
  if 0 < s ∧ s < (m_i : ℝ) * t₀ then
    β ^ m_i * Real.exp (β * s) / ((Real.exp (β * t₀) - 1) ^ m_i * Real.Gamma (m_i : ℝ)) *
      ∑ v ∈ Finset.range (⌊s / t₀⌋₊ + 1),
        (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * (s - (v : ℝ) * t₀) ^ (m_i - 1)
  else 0
theorem poissonCondSumPDFReal_def (t₀ β : ℝ) (m_i : ℕ) : poissonCondSumPDFReal t₀ β m_i = fun s ↦
    if 0 < s ∧ s < (m_i : ℝ) * t₀ then
      β ^ m_i * Real.exp (β * s) / ((Real.exp (β * t₀) - 1) ^ m_i * Real.Gamma (m_i : ℝ)) *
        ∑ v ∈ Finset.range (⌊s / t₀⌋₊ + 1),
          (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * (s - (v : ℝ) * t₀) ^ (m_i - 1)
    else 0 := by rfl
@[simp] theorem poissonCondSumPDFReal_apply (t₀ β : ℝ) (m_i : ℕ) (s : ℝ) :
    poissonCondSumPDFReal t₀ β m_i s =
      if 0 < s ∧ s < (m_i : ℝ) * t₀ then
        β ^ m_i * Real.exp (β * s) / ((Real.exp (β * t₀) - 1) ^ m_i * Real.Gamma (m_i : ℝ)) *
          ∑ v ∈ Finset.range (⌊s / t₀⌋₊ + 1),
            (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * (s - (v : ℝ) * t₀) ^ (m_i - 1)
      else 0 := by rfl

/-- Closed-form expression for `poissonCondSumPDFReal` on `(0, m_i t₀)`. -/
theorem poissonCondSumPDFReal_of_mem {t₀ β : ℝ} {m_i : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hsm : s < (m_i : ℝ) * t₀) :
    poissonCondSumPDFReal t₀ β m_i s =
      β ^ m_i * Real.exp (β * s) / ((Real.exp (β * t₀) - 1) ^ m_i * Real.Gamma (m_i : ℝ)) *
        ∑ v ∈ Finset.range (⌊s / t₀⌋₊ + 1),
          (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * (s - (v : ℝ) * t₀) ^ (m_i - 1) := by simp [hs0, hsm]

private lemma withDensity_exp_convolutionPower (μ : Measure ℝ) [SFinite μ]
    (c β : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (c * Real.exp (β * x)))).convolutionPower n =
      (μ.convolutionPower n).withDensity (fun z ↦ ENNReal.ofReal (c ^ n * Real.exp (β * z))) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, Measure.convolutionPower_zero, dirac_withDensity]; simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih]
    let f₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (c ^ k * Real.exp (β * x))
    let f₂ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (c * Real.exp (β * y))
    let g : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c ^ (k + 1) * Real.exp (β * z))
    have hprod : (fun z : ℝ × ℝ ↦ f₁ z.1 * f₂ z.2) = g ∘ fun z : ℝ × ℝ ↦ z.1 + z.2 := by
      ext z; simp only [f₁, f₂, g, Function.comp_apply, pow_succ]
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hc k) (Real.exp_nonneg _)),
        mul_mul_mul_comm, ← Real.exp_add, mul_add]
    have hconv : ((μ.convolutionPower k).withDensity f₁) ∗ (μ.withDensity f₂) =
        (μ.convolutionPower k ∗ μ).withDensity g := by
      change Measure.map (fun z : ℝ × ℝ ↦ z.1 + z.2)
        (((μ.convolutionPower k).withDensity f₁).prod (μ.withDensity f₂)) = _
      rw [prod_withDensity (by fun_prop) (by fun_prop), hprod,
        Measure.map_withDensity_comp measurable_add (by fun_prop)]; rfl
    rw [hconv, ← Measure.convolutionPower_succ]

private lemma truncExpMeasure_eq_tilted_uniform {t₀ β : ℝ} (ht₀ : 0 < t₀) :
    truncExpMeasure t₀ β = (uniformMeasure 0 t₀).withDensity
      (fun t ↦ ENNReal.ofReal ((β * t₀ / (Real.exp (β * t₀) - 1)) * Real.exp (β * t))) := by
  rw [truncExpMeasure_def, uniformMeasure_eq_withDensity,
    withDensity_withDensity_eq volume (measurable_uniformPDF measurableSet_Ioc volume)
      (by fun_prop)]
  refine withDensity_congr_ae ?_
  have h0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  filter_upwards [h0] with t ht0
  rw [uniformPDF_eq_ofReal_uniformPDFReal]
  have hnn : 0 ≤ uniformPDFReal 0 t₀ t := by
    by_cases hm : t ∈ Ioc 0 t₀
    · rw [uniformPDFReal_of_mem hm, sub_zero]; exact inv_nonneg.mpr ht₀.le
    · rw [uniformPDFReal_of_notMem hm]
  rw [← ENNReal.ofReal_mul hnn]; congr 1
  by_cases hm : t ∈ Ioc 0 t₀
  · rw [uniformPDFReal_of_mem hm, sub_zero, truncExpPDFReal_apply,
      ite_eq_left_iff.mpr fun hn ↦ absurd (Ioc_subset_Icc_self hm) hn]; field_simp [ht₀.ne']
  · have hm' : t ∉ Icc 0 t₀ := fun hc ↦ hm ⟨lt_of_le_of_ne hc.1 (Ne.symm ht0), hc.2⟩
    rw [uniformPDFReal_of_notMem hm, zero_mul, truncExpPDFReal_apply,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc hm']

private lemma scaled_tilted_irwinHall_eq_poissonCondSumPDFReal {t₀ β : ℝ} {m_i : ℕ}
    (hm : 1 ≤ m_i) (ht₀ : 0 < t₀) (hβ : β ≠ 0) {s : ℝ} (hs_nem : s ≠ (m_i : ℝ) * t₀) :
    (β * t₀ / (Real.exp (β * t₀) - 1)) ^ m_i * Real.exp (β * s) *
        (t₀⁻¹ * irwinHallPDFReal m_i (s / t₀)) = poissonCondSumPDFReal t₀ β m_i s := by
  have hexp_ne : Real.exp (β * t₀) - 1 ≠ 0 := fun h0 ↦ by
    have := (truncExpKernel_pos ht₀ hβ 0).2; simp [h0] at this
  by_cases hs0 : s ≤ 0
  · rw [irwinHallPDFReal_of_nonpos m_i (div_nonpos_of_nonpos_of_nonneg hs0 ht₀.le), mul_zero,
      mul_zero, poissonCondSumPDFReal_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [h.1]]
  · push Not at hs0
    by_cases hsm : (m_i : ℝ) * t₀ ≤ s
    · have hgt : (m_i : ℝ) < s / t₀ := (lt_div_iff₀ ht₀).mpr (lt_of_le_of_ne hsm hs_nem.symm)
      have hirw : irwinHallPDFReal m_i (s / t₀) = 0 := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · rw [irwinHallPDFReal_one, uniformPDFReal_of_notMem]
          intro hmem; simp only [Nat.cast_one] at hgt; linarith [hmem.2]
        · exact irwinHallPDFReal_of_natCast_le hm2 hgt.le
      rw [hirw, mul_zero, mul_zero, poissonCondSumPDFReal_apply,
        ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]]
    · push Not at hsm; rw [poissonCondSumPDFReal_of_mem hs0 hsm]
      have hd0 : 0 < s / t₀ := div_pos hs0 ht₀
      have hdl : s / t₀ < m_i := (div_lt_iff₀ ht₀).mpr hsm
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [irwinHallPDFReal_one, uniformPDFReal_of_mem ⟨hd0, by simpa using hdl.le⟩,
          Nat.floor_eq_zero.mpr (by simpa using hdl)]
        simp only [Nat.cast_one, Real.Gamma_one, pow_zero, Nat.sub_self, mul_one, sub_zero,
          inv_one]; norm_num; field_simp [ht₀.ne', hexp_ne]
      · rw [irwinHallPDFReal_eq hm2]
        have hfl_lt : ⌊s / t₀⌋₊ < m_i := (Nat.floor_lt hd0.le).mpr hdl
        have hgamma : Real.Gamma (m_i : ℝ) = ((m_i - 1).factorial : ℝ) := by
          have hm_eq : (m_i : ℝ) = ((m_i - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (Nat.sub_add_cancel hm).symm
          rw [hm_eq, Real.Gamma_nat_eq_factorial]
        have hsum : t₀ ^ (m_i - 1) * ∑ v ∈ Finset.range (m_i + 1),
              (-1 : ℝ) ^ v * (m_i.choose v : ℝ) * max (s / t₀ - (v : ℝ)) 0 ^ (m_i - 1) =
            ∑ v ∈ Finset.range (⌊s / t₀⌋₊ + 1),
              (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * (s - (v : ℝ) * t₀) ^ (m_i - 1) := by
          rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.range (⌊s / t₀⌋₊ + 1))
            (s₂ := Finset.range (m_i + 1)) (Finset.range_mono (by omega))]
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv_le :=
              (Nat.le_floor_iff hd0.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv))
            rw [max_eq_left (sub_nonneg.mpr hv_le)]
            have hpow : t₀ ^ (m_i - 1) * (s / t₀ - (v : ℝ)) ^ (m_i - 1) =
                (s - (v : ℝ) * t₀) ^ (m_i - 1) := by rw [← mul_pow]; congr 1; field_simp [ht₀.ne']
            rw [← hpow]; ring
          · intro v _ hvn
            have hvg : ⌊s / t₀⌋₊ < v := by simp only [Finset.mem_range, not_lt] at hvn; omega
            rw [max_eq_right (sub_nonpos.mpr (Nat.lt_of_floor_lt hvg).le), zero_pow (by omega)]
            ring
        have htpow : t₀ ^ m_i * t₀⁻¹ = t₀ ^ (m_i - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_inv_cancel_right₀ ht₀.ne']
        have hfac_ne : ((m_i - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hgamma, ← hsum, ← htpow, div_pow, mul_pow]; field_simp [hexp_ne, hfac_ne]

private lemma beta_t₀_div_exp_sub_one_pos {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    0 < β * t₀ / (Real.exp (β * t₀) - 1) := by
  have hk := (truncExpKernel_pos ht₀ hβ 0).2
  rw [mul_zero, Real.exp_zero, mul_one] at hk; convert mul_pos hk ht₀ using 1; ring

/-- `(truncExpMeasure t₀ β).convolutionPower m_i` has exact density `poissonCondSumPDFReal`. -/
theorem convolutionPower_truncExpMeasure_eq_withDensity {m_i : ℕ} {t₀ β : ℝ}
    (hm : 1 ≤ m_i) (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    (truncExpMeasure t₀ β).convolutionPower m_i =
      volume.withDensity (fun s ↦ ENNReal.ofReal (poissonCondSumPDFReal t₀ β m_i s)) := by
  have hc := beta_t₀_div_exp_sub_one_pos ht₀ hβ
  rw [truncExpMeasure_eq_tilted_uniform ht₀, withDensity_exp_convolutionPower _ _ β hc.le m_i]
  let mulHom : ℝ →+ ℝ := AddMonoidHom.mk' (fun u : ℝ ↦ t₀ * u) (mul_add t₀)
  have hmul_meas : Measurable (⇑mulHom) := by change Measurable (fun u : ℝ ↦ t₀ * u); fun_prop
  have hscale : uniformMeasure 0 t₀ = (uniformMeasure 0 1).map mulHom := by
    simpa [mulHom, sub_zero, zero_add] using
      (map_uniformMeasure_affine (a := 0) (b := t₀) ht₀).symm
  have hconv : (uniformMeasure 0 t₀).convolutionPower m_i =
      volume.withDensity (fun s ↦ ENNReal.ofReal (t₀⁻¹ * irwinHallPDFReal m_i (s / t₀))) := by
    rw [hscale, ← Measure.map_convolutionPower _ mulHom hmul_meas m_i, ← irwinHallMeasure_def,
      irwinHallMeasure_eq_withDensity (by omega)]
    have hfun : (⇑mulHom) = fun u : ℝ ↦ 0 + t₀ * u := by ext u; simp [mulHom]
    rw [hfun, map_affine_withDensity_volume _ ht₀.ne']
    refine withDensity_congr_ae (Eventually.of_forall fun s ↦ ?_)
    rw [affineDensity_apply, abs_of_pos ht₀, sub_zero, irwinHallPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.le)]
  rw [hconv, withDensity_withDensity_eq volume (by fun_prop) (by fun_prop)]
  refine withDensity_congr_ae ?_
  have hae : ({(m_i : ℝ) * t₀}ᶜ : Set ℝ) ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton _
  filter_upwards [hae] with s hs
  rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ht₀.le) (irwinHallPDFReal_nonneg m_i _)),
    mul_comm (t₀⁻¹ * _), scaled_tilted_irwinHall_eq_poissonCondSumPDFReal hm ht₀ hβ hs]

/-- Nonnegativity of `poissonCondSumPDFReal t₀ β m_i` everywhere on `ℝ`. -/
theorem poissonCondSumPDFReal_nonneg {m_i : ℕ} {t₀ β : ℝ} (hm : 1 ≤ m_i) (ht₀ : 0 < t₀)
    (hβ : β ≠ 0) (s : ℝ) : 0 ≤ poissonCondSumPDFReal t₀ β m_i s := by
  by_cases hs : 0 < s ∧ s < (m_i : ℝ) * t₀
  · rw [← scaled_tilted_irwinHall_eq_poissonCondSumPDFReal hm ht₀ hβ hs.2.ne]
    exact mul_nonneg
      (mul_nonneg (pow_nonneg (beta_t₀_div_exp_sub_one_pos ht₀ hβ).le _) (Real.exp_nonneg _))
      (mul_nonneg (inv_nonneg.mpr ht₀.le) (irwinHallPDFReal_nonneg m_i _))
  · simp [poissonCondSumPDFReal_apply, hs]

/-- Sum of `m_i` independent `truncExpMeasure t₀ β` draws has density `poissonCondSumPDFReal`. -/
theorem hasLaw_sum_truncExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m_i : ℕ} {t₀ β : ℝ} (hm : 1 ≤ m_i) (ht₀ : 0 < t₀) (hβ : β ≠ 0) {T : Fin m_i → Ω → ℝ}
    (hIndep : iIndepFun T P) (hLaw : ∀ j, HasLaw (T j) (truncExpMeasure t₀ β) P) :
    HasLaw (fun ω ↦ ∑ j, T j ω)
      (volume.withDensity (fun s ↦ ENNReal.ofReal (poissonCondSumPDFReal t₀ β m_i s))) P := by
  have hsum := hIndep.hasLaw_sum_convolutionPower hLaw
  rw [Fintype.card_fin, convolutionPower_truncExpMeasure_eq_withDensity hm ht₀ hβ] at hsum
  have hfn : (∑ j, T j) = fun ω ↦ ∑ j, T j ω := by ext ω; simp
  rwa [hfn] at hsum

private lemma measurable_poissonCondSumPDFReal {t₀ : ℝ} (ht₀ : 0 < t₀) (β : ℝ) (m_i : ℕ) :
    Measurable (poissonCondSumPDFReal t₀ β m_i) := by
  have hstep : poissonCondSumPDFReal t₀ β m_i = fun s ↦
      if 0 < s ∧ s < (m_i : ℝ) * t₀ then
        β ^ m_i * Real.exp (β * s) / ((Real.exp (β * t₀) - 1) ^ m_i * Real.Gamma (m_i : ℝ)) *
          ∑ v ∈ Finset.range (m_i + 1), if (v : ℝ) * t₀ ≤ s then
            (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * (s - (v : ℝ) * t₀) ^ (m_i - 1) else 0
      else 0 := by
    ext s; rw [poissonCondSumPDFReal_apply]; split_ifs with hs; swap; · rfl
    congr 1
    have hlt := (Nat.floor_lt (div_pos hs.1 ht₀).le).mpr ((div_lt_iff₀ ht₀).mpr hs.2)
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp only [Finset.mem_range, Finset.mem_filter]
    rw [← le_div_iff₀ ht₀, ← Nat.le_floor_iff (div_pos hs.1 ht₀).le]; omega
  rw [hstep]
  refine Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) ?_ measurable_const
  exact Measurable.mul (by fun_prop) (Finset.measurable_sum _ fun v _ ↦
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)

/-- Exact conditional cumulative distribution function of `S_i = ∑ j, T_{ij}` on `[0, m_i t₀)`. -/
theorem cdf_sum_truncExpMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m_i : ℕ} {t₀ β s : ℝ} (hm : 1 ≤ m_i) (ht₀ : 0 < t₀) (hβ : β ≠ 0)
    (hs0 : 0 ≤ s) (hsm : s < (m_i : ℝ) * t₀) {T : Fin m_i → Ω → ℝ}
    (hIndep : iIndepFun T P) (hLaw : ∀ j, HasLaw (T j) (truncExpMeasure t₀ β) P) :
    cdf (P.map (fun ω ↦ ∑ j, T j ω)) s =
      β ^ m_i / ((Real.exp (β * t₀) - 1) ^ m_i * Real.Gamma (m_i : ℝ)) *
        ∑ v ∈ Finset.range (⌊s / t₀⌋₊ + 1),
          (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * Real.exp (β * (v : ℝ) * t₀) *
            ∫ w in (0 : ℝ)..(s - (v : ℝ) * t₀), Real.exp (β * w) * w ^ (m_i - 1) := by
  have hS := hasLaw_sum_truncExpMeasure hm ht₀ hβ hIndep hLaw
  have _ : IsProbabilityMeasure (truncExpMeasure t₀ β) :=
    isProbabilityMeasure_truncExpMeasure ht₀ hβ
  have _ : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (poissonCondSumPDFReal t₀ β m_i x))) := by
    rw [← convolutionPower_truncExpMeasure_eq_withDensity hm ht₀ hβ]; infer_instance
  have hρ_nn := poissonCondSumPDFReal_nonneg hm ht₀ hβ
  have hρ_int : Integrable (poissonCondSumPDFReal t₀ β m_i) volume :=
    integrable_of_eq_withDensity (μ := volume) rfl
      (measurable_poissonCondSumPDFReal ht₀ β m_i).aemeasurable (Eventually.of_forall hρ_nn)
  rw [hS.map_eq, cdf_eq_real,
    measureReal_withDensity_ofReal (Eventually.of_forall fun x ↦ hρ_nn x) measurableSet_Iic
      hρ_int.aemeasurable.restrict]
  have hsplit : ∫ x in Iic s, poissonCondSumPDFReal t₀ β m_i x =
      ∫ x in Ioc 0 s, poissonCondSumPDFReal t₀ β m_i x := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
    congr 1; ext x; simp only [indicator_apply, mem_Iic, mem_Ioc, poissonCondSumPDFReal_apply]
    by_cases hx0 : 0 < x <;> by_cases hxs : x ≤ s <;> simp [hx0, hxs]
  rw [hsplit]
  let c := β ^ m_i / ((Real.exp (β * t₀) - 1) ^ m_i * Real.Gamma (m_i : ℝ))
  let K := ⌊s / t₀⌋₊
  let term : ℕ → ℝ → ℝ := fun v x ↦ (m_i.choose v : ℝ) * (-1 : ℝ) ^ v *
    if (v : ℝ) * t₀ < x then Real.exp (β * x) * (x - (v : ℝ) * t₀) ^ (m_i - 1) else 0
  have hae_eq : poissonCondSumPDFReal t₀ β m_i =ᵐ[volume.restrict (Ioc 0 s)]
      fun x ↦ c * ∑ v ∈ Finset.range (K + 1), term v x := by
    have hfin : (((Finset.range (K + 1)).image (fun v : ℕ ↦ (v : ℝ) * t₀) : Finset ℝ) : Set ℝ)ᶜ ∈
        ae (volume.restrict (Ioc 0 s)) := by
      rw [mem_ae_iff, compl_compl]
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le _ _).trans_eq (Finset.measure_zero _ volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin] with x hx hknot
    rw [poissonCondSumPDFReal_of_mem hx.1 (lt_of_le_of_lt hx.2 hsm)]
    have hfl_le : ⌊x / t₀⌋₊ ≤ K := Nat.floor_mono ((div_le_div_iff_of_pos_right ht₀).mpr hx.2)
    have hsum_eq : Real.exp (β * x) * ∑ v ∈ Finset.range (⌊x / t₀⌋₊ + 1),
          (m_i.choose v : ℝ) * (-1 : ℝ) ^ v * (x - (v : ℝ) * t₀) ^ (m_i - 1) =
        ∑ v ∈ Finset.range (K + 1), term v x := by
      rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.range (⌊x / t₀⌋₊ + 1))
        (s₂ := Finset.range (K + 1)) (Finset.range_mono (by omega))]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv_le := (Nat.le_floor_iff (div_pos hx.1 ht₀).le).mp
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv))
        have hv_ne : x ≠ (v : ℝ) * t₀ := fun heq ↦ hknot (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨v, Finset.range_mono (by omega) hv, heq.symm⟩))
        have hv_lt := lt_of_le_of_ne ((le_div_iff₀ ht₀).mp hv_le) hv_ne.symm
        simp only [term, ite_eq_left_iff.mpr fun hn ↦ absurd hv_lt hn]; ring
      · intro v _ hvn
        have hvg : ⌊x / t₀⌋₊ < v := by simp only [Finset.mem_range, not_lt] at hvn; omega
        have hnl : ¬ (v : ℝ) * t₀ < x := by
          rw [← lt_div_iff₀ ht₀, not_lt]; exact (Nat.lt_of_floor_lt hvg).le
        simp only [term, hnl, ↓reduceIte, mul_zero]
    rw [← hsum_eq]; simp only [c]; ring
  rw [integral_congr_ae hae_eq, integral_const_mul]; congr 1
  have hint_term : ∀ v ∈ Finset.range (K + 1), IntegrableOn (term v) (Ioc 0 s) volume := by
    intro v _
    have hcont : IntegrableOn (fun x : ℝ ↦ ‖(m_i.choose v : ℝ) * (-1 : ℝ) ^ v *
        (Real.exp (β * x) * (x - (v : ℝ) * t₀) ^ (m_i - 1))‖) (Icc 0 s) volume :=
      Continuous.continuousOn (by fun_prop) |>.integrableOn_Icc
    refine Integrable.mono' (hcont.mono_set Ioc_subset_Icc_self)
      (Measurable.mul measurable_const
        (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const)).aestronglyMeasurable ?_
    filter_upwards with x; simp only [term]; split_ifs
    · exact le_refl _
    · rw [mul_zero, norm_zero]; exact norm_nonneg _
  rw [(integral_finset_sum_real _ hint_term).2]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv_le : (v : ℝ) * t₀ ≤ s := (le_div_iff₀ ht₀).mp
    ((Nat.le_floor_iff (div_nonneg hs0 ht₀.le)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)))
  have hv0 : 0 ≤ (v : ℝ) * t₀ := mul_nonneg (Nat.cast_nonneg v) ht₀.le
  have hterm_ind : ∫ x in Ioc 0 s, term v x = (m_i.choose v : ℝ) * (-1 : ℝ) ^ v *
      ∫ x in ((v : ℝ) * t₀)..s, Real.exp (β * x) * (x - (v : ℝ) * t₀) ^ (m_i - 1) := by
    rw [← integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hv_le,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
    congr 1; ext x; simp only [indicator_apply, mem_Ioc, term]
    by_cases hvx : (v : ℝ) * t₀ < x
    · have hx0 : 0 < x := lt_of_le_of_lt hv0 hvx
      by_cases hxs : x ≤ s <;> simp [hvx, hx0, hxs]
    · simp [hvx]
  have hrew : ∫ x in ((v : ℝ) * t₀)..s, Real.exp (β * x) * (x - (v : ℝ) * t₀) ^ (m_i - 1) =
      ∫ x in ((v : ℝ) * t₀)..s, Real.exp (β * (v : ℝ) * t₀) *
        (Real.exp (β * (x - (v : ℝ) * t₀)) * (x - (v : ℝ) * t₀) ^ (m_i - 1)) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsh := intervalIntegral.integral_comp_sub_right
    (f := fun w : ℝ ↦ Real.exp (β * (v : ℝ) * t₀) * (Real.exp (β * w) * w ^ (m_i - 1)))
    (a := (v : ℝ) * t₀) (b := s) ((v : ℝ) * t₀)
  rw [hterm_ind, hrew, hsh, sub_self, intervalIntegral.integral_const_mul]; ring

/-- Probability integral transform of `S_i = ∑ j, T_{ij}` follows `uniformMeasure 0 1`. -/
theorem hasLaw_cdf_sum_truncExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m_i : ℕ} {t₀ β : ℝ} (hm : 1 ≤ m_i) (ht₀ : 0 < t₀) (hβ : β ≠ 0) {T : Fin m_i → Ω → ℝ}
    (hIndep : iIndepFun T P) (hLaw : ∀ j, HasLaw (T j) (truncExpMeasure t₀ β) P) :
    HasLaw (fun ω ↦ cdf (P.map (fun ω' ↦ ∑ j, T j ω')) (∑ j, T j ω)) (uniformMeasure 0 1) P := by
  have hS := hasLaw_sum_truncExpMeasure hm ht₀ hβ hIndep hLaw
  have _ : IsProbabilityMeasure (truncExpMeasure t₀ β) :=
    isProbabilityMeasure_truncExpMeasure ht₀ hβ
  have _ : IsProbabilityMeasure
      (volume.withDensity (fun s ↦ ENNReal.ofReal (poissonCondSumPDFReal t₀ β m_i s))) := by
    rw [← convolutionPower_truncExpMeasure_eq_withDensity hm ht₀ hβ]; infer_instance
  have _ := nullSingletonClass_withDensity_volume
    (fun s ↦ ENNReal.ofReal (poissonCondSumPDFReal t₀ β m_i s))
  exact hasLaw_cdf_uniformMeasure hS

/-! ### Ordered-sample pushforward law (`inducedRepl20261115.tex:239–245`) -/

/-- Ordered simplex `{t : Fin m_i → ℝ | StrictMono t ∧ ∀ j, t j ∈ Icc 0 t₀}`. -/
def orderedSimplex (t₀ : ℝ) (m_i : ℕ) : Set (Fin m_i → ℝ) :=
  {t | StrictMono t ∧ ∀ j, t j ∈ Icc 0 t₀}
theorem orderedSimplex_def (t₀ : ℝ) (m_i : ℕ) :
    orderedSimplex t₀ m_i = {t | StrictMono t ∧ ∀ j, t j ∈ Icc 0 t₀} := by rfl
@[simp] theorem mem_orderedSimplex_iff (t₀ : ℝ) (m_i : ℕ) (t : Fin m_i → ℝ) :
    t ∈ orderedSimplex t₀ m_i ↔ StrictMono t ∧ ∀ j, t j ∈ Icc 0 t₀ := by rfl

/-- Classical decidability for membership in `orderedSimplex t₀ m_i`. -/
noncomputable local instance instDecidableMemOrderedSimplex (t₀ : ℝ) (m_i : ℕ) :
    DecidablePred (· ∈ orderedSimplex t₀ m_i) :=
  Classical.decPred _

/-- `orderedSimplex t₀ m_i` is measurable in `Fin m_i → ℝ`. -/
theorem measurableSet_orderedSimplex (t₀ : ℝ) (m_i : ℕ) :
    MeasurableSet (orderedSimplex t₀ m_i) := by
  have hset : orderedSimplex t₀ m_i =
      {t : Fin m_i → ℝ | StrictMono t} ∩ Set.univ.pi (fun _ ↦ Icc (0 : ℝ) t₀) := by
    ext t
    simp only [orderedSimplex_def]
    exact ⟨fun h ↦ ⟨h.1, fun j _ ↦ h.2 j⟩, fun h ↦ ⟨h.1, fun j ↦ h.2 j (mem_univ j)⟩⟩
  rw [hset]
  exact TauCeti.measurableSet_setOf_strictMono.inter
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

private lemma measurable_sort_tuple (m_i : ℕ) :
    Measurable (fun (x : Fin m_i → ℝ) j ↦ x (Tuple.sort x j)) :=
  measurable_pi_iff.mpr fun j ↦ by
    have heq : (fun x : Fin m_i → ℝ ↦ x (Tuple.sort x j)) = TauCeti.orderStatistic j := by
      ext x; exact (TauCeti.orderStatistic_def j x).symm
    rw [heq]; exact TauCeti.measurable_orderStatistic j

/-- Pushing the `m_i`-fold product `truncExpMeasure t₀ β` forward by `Tuple.sort` multiplies
the product measure restricted to `{t | StrictMono t}` by `m_i!`. -/
theorem map_sort_pi_truncExpMeasure_eq_factorial_restrict {m_i : ℕ} {t₀ β : ℝ}
    (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    let P_pi : Measure (Fin m_i → ℝ) := Measure.pi (fun _ : Fin m_i ↦ truncExpMeasure t₀ β)
    P_pi.map (fun x j ↦ x (Tuple.sort x j)) =
      (m_i.factorial : ℝ≥0∞) • P_pi.restrict {t : Fin m_i → ℝ | StrictMono t} := by
  intro P_pi
  have _ : IsProbabilityMeasure (truncExpMeasure t₀ β) :=
    isProbabilityMeasure_truncExpMeasure ht₀ hβ
  have _ : NullSingletonClass (truncExpMeasure t₀ β) := by
    rw [truncExpMeasure_def]; exact nullSingletonClass_withDensity_volume _
  have hsort : (fun (x : Fin m_i → ℝ) j ↦ x (Tuple.sort x j)) =
      (fun x j ↦ TauCeti.orderStatistic j x) := by
    ext x j; rw [TauCeti.orderStatistic_def]
  rw [hsort, TauCeti.Probability.map_orderStatistics_pi, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]

/-- The sorted `m_i`-fold sample from `truncExpMeasure t₀ β` has Lebesgue density on
`orderedSimplex t₀ m_i` equal to the conditional ordered density of `\eqref{eqConditionalPDF}`. -/
theorem map_sort_pi_truncExpMeasure_eq_withDensity {m_i : ℕ} {t₀ β : ℝ}
    (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    (Measure.pi (fun _ : Fin m_i ↦ truncExpMeasure t₀ β)).map
        (fun x j ↦ x (Tuple.sort x j)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        (if t ∈ orderedSimplex t₀ m_i then
          (m_i.factorial : ℝ) * β ^ m_i * Real.exp (β * ∑ j, t j) /
            (Real.exp (β * t₀) - 1) ^ m_i
        else 0)) := by
  have _ : IsProbabilityMeasure (truncExpMeasure t₀ β) :=
    isProbabilityMeasure_truncExpMeasure ht₀ hβ
  have _ : SigmaFinite (volume.withDensity fun t ↦ ENNReal.ofReal (truncExpPDFReal t₀ β t)) := by
    rw [← truncExpMeasure_def]; infer_instance
  have hpi : (Measure.pi fun _ : Fin m_i ↦ truncExpMeasure t₀ β) =
      volume.withDensity (fun t : Fin m_i → ℝ ↦
        ENNReal.ofReal (∏ j, truncExpPDFReal t₀ β (t j))) := by
    simp_rw [truncExpMeasure_def]
    rw [TauCeti.pi_withDensity (fun _ : Fin m_i ↦ (volume : Measure ℝ))
      (fun _ ↦ (measurable_truncExpPDFReal t₀ β).ennreal_ofReal), ← MeasureTheory.volume_pi]
    congr 1; ext t
    exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ truncExpPDFReal_nonneg ht₀ hβ (t j)).symm
  rw [map_sort_pi_truncExpMeasure_eq_factorial_restrict ht₀ hβ, hpi,
    restrict_withDensity TauCeti.measurableSet_setOf_strictMono,
    ← withDensity_indicator TauCeti.measurableSet_setOf_strictMono,
    ← withDensity_smul' (m_i.factorial : ℝ≥0∞) _ (ENNReal.natCast_ne_top m_i.factorial)]
  congr 1; ext t
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hmono : StrictMono t
  · rw [indicator_of_mem hmono]
    by_cases hmem : ∀ j, t j ∈ Icc 0 t₀
    · have ht_mem : t ∈ orderedSimplex t₀ m_i :=
        (mem_orderedSimplex_iff t₀ m_i t).mpr ⟨hmono, hmem⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd ht_mem hn, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), prod_ordered_truncExpPDFReal_eq ht₀ hβ hmem]
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hmem
      have hnot : t ∉ orderedSimplex t₀ m_i :=
        fun h ↦ hmem ((mem_orderedSimplex_iff t₀ m_i t).mp h).2
      have hprod0 : ∏ j, truncExpPDFReal t₀ β (t j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [truncExpPDFReal_apply, hj₀])
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot, hprod0, ENNReal.ofReal_zero, mul_zero]
  · have hnot : t ∉ orderedSimplex t₀ m_i :=
      fun h ↦ hmono ((mem_orderedSimplex_iff t₀ m_i t).mp h).1
    rw [indicator_of_notMem hmono, ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot,
      ENNReal.ofReal_zero, mul_zero]

/-- Direct identification of the sorted `truncExpMeasure t₀ β` sample law with the nuisance-free
conditional ordered density of `\eqref{eqConditionalPDF}`. -/
theorem map_sort_pi_truncExpMeasure_eq_withDensity_conditionalPDF {m_i : ℕ} (γ : ℝ)
    {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    let Λ : ℝ≥0 :=
      ⟨Real.exp γ * (Real.exp (β * t₀) - 1) / β, (expTrendIntegrated_pos γ ht₀ hβ).2.le⟩
    (Measure.pi (fun _ : Fin m_i ↦ truncExpMeasure t₀ β)).map
        (fun x j ↦ x (Tuple.sort x j)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        (if t ∈ orderedSimplex t₀ m_i then
          ((∏ j, expTrendIntensity γ β (t j)) *
              Real.exp (-∫ u in (0 : ℝ)..t₀, expTrendIntensity γ β u)) /
            ((poissonMeasure Λ) {m_i}).toReal
        else 0)) := by
  intro Λ
  rw [map_sort_pi_truncExpMeasure_eq_withDensity ht₀ hβ]
  congr 1; ext t; split_ifs
  · rw [poissonConditionalOrderedPDF_eq γ ht₀ hβ t]
  · rfl

/-- Sorted order statistics of `m_i` independent `truncExpMeasure t₀ β` draws have the conditional
ordered density on `orderedSimplex t₀ m_i`. -/
theorem hasLaw_sort_truncExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m_i : ℕ} {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β ≠ 0) {T : Fin m_i → Ω → ℝ}
    (hIndep : iIndepFun T P) (hLaw : ∀ j, HasLaw (T j) (truncExpMeasure t₀ β) P) :
    HasLaw (fun ω j ↦ T (Tuple.sort (fun i ↦ T i ω) j) ω)
      (volume.withDensity (fun t ↦ ENNReal.ofReal
        (if t ∈ orderedSimplex t₀ m_i then
          (m_i.factorial : ℝ) * β ^ m_i * Real.exp (β * ∑ j, t j) /
            (Real.exp (β * t₀) - 1) ^ m_i
        else 0))) P := by
  rw [← map_sort_pi_truncExpMeasure_eq_withDensity ht₀ hβ]
  exact (hasLaw_map (measurable_sort_tuple m_i).aemeasurable).comp (hIndep.hasLaw_pi hLaw)

/-- Pushing the ordered-simplex conditional law forward by the coordinate sum yields the
conditional sum law `poissonCondSumPDFReal`. -/
theorem map_sum_orderedSimplex_eq_withDensity {m_i : ℕ} {t₀ β : ℝ}
    (hm : 1 ≤ m_i) (ht₀ : 0 < t₀) (hβ : β ≠ 0) :
    (volume.withDensity (fun t : Fin m_i → ℝ ↦ ENNReal.ofReal
        (if t ∈ orderedSimplex t₀ m_i then
          (m_i.factorial : ℝ) * β ^ m_i * Real.exp (β * ∑ j, t j) /
            (Real.exp (β * t₀) - 1) ^ m_i
        else 0))).map (fun t ↦ ∑ j, t j) =
      volume.withDensity (fun s ↦ ENNReal.ofReal (poissonCondSumPDFReal t₀ β m_i s)) := by
  have _ : IsProbabilityMeasure (truncExpMeasure t₀ β) :=
    isProbabilityMeasure_truncExpMeasure ht₀ hβ
  have hsum_meas : Measurable (fun t : Fin m_i → ℝ ↦ ∑ j, t j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hcomp : (fun x : Fin m_i → ℝ ↦ ∑ j, x (Tuple.sort x j)) = fun x ↦ ∑ j, x j :=
    funext fun x ↦ Equiv.sum_comp (Tuple.sort x) x
  rw [← map_sort_pi_truncExpMeasure_eq_withDensity ht₀ hβ,
    Measure.map_map hsum_meas (measurable_sort_tuple m_i),
    Function.comp_def, hcomp, Measure.map_sum_pi_eq_convolutionPower, Fintype.card_fin,
    convolutionPower_truncExpMeasure_eq_withDensity hm ht₀ hβ]

/-- Summing the sorted `truncExpMeasure t₀ β` order statistics preserves the conditional sum law
`poissonCondSumPDFReal` via `∑ j, x (Tuple.sort x j) = ∑ j, x j`. -/
theorem hasLaw_sum_sort_truncExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m_i : ℕ} {t₀ β : ℝ} (hm : 1 ≤ m_i) (ht₀ : 0 < t₀) (hβ : β ≠ 0) {T : Fin m_i → Ω → ℝ}
    (hIndep : iIndepFun T P) (hLaw : ∀ j, HasLaw (T j) (truncExpMeasure t₀ β) P) :
    HasLaw (fun ω ↦ ∑ j, T (Tuple.sort (fun i ↦ T i ω) j) ω)
      (volume.withDensity (fun s ↦ ENNReal.ofReal (poissonCondSumPDFReal t₀ β m_i s))) P := by
  have heq : (fun ω ↦ ∑ j, T (Tuple.sort (fun i ↦ T i ω) j) ω) = fun ω ↦ ∑ j, T j ω :=
    funext fun ω ↦ Equiv.sum_comp (Tuple.sort (fun i ↦ T i ω)) (fun i ↦ T i ω)
  rw [heq]
  exact hasLaw_sum_truncExpMeasure hm ht₀ hβ hIndep hLaw

end Papers.arxiv_2603_27718
