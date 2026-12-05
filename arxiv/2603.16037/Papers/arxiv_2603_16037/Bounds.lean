module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_16037.Transformations
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Variance, Jensen, and Entropy Lower Bounds for CRIE (Section 4, Part 1)

Formalization of Section 4 bounds (Theorems 5–6, Corollaries 2–5, Propositions 2–5, and
Remarks 5–6) of Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`), including non-vacuous
proper-subinterval forms for Corollary 4 (`Comparisons.lean` covers Props. 6–7, Cor. 6,
Rems. 7–8, and Thm. 7; `HazardComparisons.lean` covers Thm. 8 and Props. 8–9).

## Source correspondence & notes

- Section 4 (`arXiv:2603.16037`, Theorems 5–6, Propositions 2–5, Corollaries 2–5, Remarks 5–6).
- Errata: global decreasing $h_{X,1}(\cdot, \tau_2)$ up to $\tau_2$ is vacuous for continuous
  densities (`Errata.lean`), so Corollary 4 uses proper subintervals `[τ₁, b]` (`b < τ₂`); Remark
  6(i)'s global median claim fails (`lomaxMeasure 1 2`), while the pointwise integrand equivalence
  holds.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

/-! ### Shared probability-integral-transform, integrability, and KL helpers -/

section Helpers

private lemma cond_Ioi_isProb_and_null {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {t : ℝ} (hSt : 0 < survivalFun μ t) :
    IsProbabilityMeasure (ProbabilityTheory.cond μ (Ioi t)) ∧
      NullSingletonClass (ProbabilityTheory.cond μ (Ioi t)) := by
  refine ⟨cond_isProbabilityMeasure (by
    rw [← measureReal_ne_zero_iff, ← survivalFun_eq_measureReal_Ioi]; exact hSt.ne'), ⟨fun x ↦ ?_⟩⟩
  rw [ProbabilityTheory.cond_apply measurableSet_Ioi]
  by_cases hx : t < x
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx), measure_singleton, mul_zero]
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hx), measure_empty, mul_zero]

/-- A measure with a density with respect to Lebesgue measure has `NullSingletonClass`. -/
theorem nullSingletonClass_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) : NullSingletonClass μ :=
  ⟨fun x ↦ by rw [hμ, withDensity_apply _ (measurableSet_singleton x)]; simp⟩

private lemma ae_mem_Ioc_trunc {μ : Measure ℝ} {τ₁ τ₂ : ℝ} :
    ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂), x ∈ Ioc τ₁ τ₂ := by
  rw [ae_iff, show {a : ℝ | a ∉ Ioc τ₁ τ₂} = (Ioc τ₁ τ₂)ᶜ from rfl, truncIntervalMeasure_def,
    ProbabilityTheory.cond_apply measurableSet_Ioc, inter_compl_self, measure_empty, mul_zero]

/-- Conditional measure given `Set.Ioi t` is almost everywhere supported on `Set.Ioi t`. -/
theorem ae_mem_Ioi_cond {μ : Measure ℝ} {t : ℝ} :
    ∀ᵐ x ∂(ProbabilityTheory.cond μ (Ioi t)), t < x := by
  rw [ae_iff, ProbabilityTheory.cond_apply measurableSet_Ioi,
    show Ioi t ∩ {a : ℝ | ¬t < a} = ∅ by ext; simp, measure_empty, mul_zero]

private lemma ae_ne_const_of_hasLaw_uniform01 {ν : Measure ℝ} {U : ℝ → ℝ} (hU : Measurable U)
    (hunif : HasLaw U (uniformMeasure 0 1) ν) (c : ℝ) : ∀ᵐ x ∂ν, U x ≠ c := by
  have h0 : ν (U ⁻¹' {c}) = 0 := by
    rw [← Measure.map_apply hU (measurableSet_singleton c), hunif.map_eq,
      uniformMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton c)]; simp
  exact ae_iff.mpr (by convert h0 using 2; ext; simp)

private lemma ae_mem_Ioo_of_hasLaw_uniform01 {ν : Measure ℝ} {U : ℝ → ℝ} (hU : Measurable U)
    (hunif : HasLaw U (uniformMeasure 0 1) ν) : ∀ᵐ x ∂ν, U x ∈ Ioo 0 1 := by
  have hIoc : ∀ᵐ x ∂ν, U x ∈ Ioc 0 1 := by
    rw [ae_iff, show {a : ℝ | U a ∉ Ioc 0 1} = U ⁻¹' (Ioc (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply hU measurableSet_Ioc.compl, hunif.map_eq]
    exact ae_iff.mp ae_mem_Ioc_uniformMeasure
  exact (hIoc.and (ae_ne_const_of_hasLaw_uniform01 hU hunif 1)).mono fun _ h ↦
    ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩

private lemma map_neg_log_of_hasLaw_uniform01 {ν : Measure ℝ} {U : ℝ → ℝ} (hUm : Measurable U)
    (hunif : HasLaw U (uniformMeasure 0 1) ν) :
    ν.map (fun x ↦ -Real.log (U x)) = expMeasure 1 := by
  have hml : Measurable fun u : ℝ ↦ -Real.log u := Real.measurable_log.neg
  rw [show (fun x ↦ -Real.log (U x)) = (fun u ↦ -Real.log u) ∘ U from rfl,
    ← Measure.map_map hml hUm, hunif.map_eq, map_neg_log_uniformMeasure]

private lemma hasLaw_survivalFun_uniform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : HasLaw (survivalFun ν) (uniformMeasure 0 1) ν := by
  have hc : Measurable (cdf ν) := (monotone_cdf ν).measurable
  have hf : Measurable fun u : ℝ ↦ 1 - u := measurable_const.sub measurable_id
  have := isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure (ν.map (cdf ν)) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hcdf : ν.map (cdf ν) = uniformMeasure 0 1 := by
    refine (Measure.cdf_eq_iff _ _).mp ?_; ext y
    rw [Measure.cdf_map ν (cdf ν) hc.aemeasurable y, cdf_uniformMeasure zero_lt_one y]
    rcases lt_or_ge y 0 with hy0 | hy0
    · rw [show (cdf ν) ⁻¹' Iic y = ∅ by ext x; simp [not_le.mpr (hy0.trans_le (cdf_nonneg ν x))],
        measureReal_empty, ite_eq_left hy0.le]
    · rcases lt_or_ge y 1 with hy1 | hy1
      · rw [measureReal_def, show (cdf ν) ⁻¹' Iic y = {x | cdf ν x ≤ y} from rfl,
          Measure.cdf_sublevel_measure ν y hy1, ENNReal.toReal_ofReal hy0]
        rcases hy0.eq_or_lt with rfl | _ <;> simp [*, not_le.mpr]
      · rw [show (cdf ν) ⁻¹' Iic y = univ by ext x; simp [(cdf_le_one ν x).trans hy1],
          probReal_univ, ite_eq_right (by linarith), ite_eq_left hy1]
  have hflip : (uniformMeasure 0 1).map (fun u : ℝ ↦ 1 - u) = uniformMeasure 0 1 := by
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
      ext t; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simpa only [hpre] using
      ((Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage_emb
        (measurableEmbedding_subLeft 1) (Ioo 0 1)).map_eq
  refine ⟨(measurable_survivalFun ν).aemeasurable, ?_⟩
  rw [show survivalFun ν = (fun u ↦ 1 - u) ∘ cdf ν by ext x; simp [survivalFun_def],
    ← Measure.map_map hf hc, hcdf, hflip]

private lemma hasLaw_cond_Ioi_survival_ratio_uniform {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {t : ℝ} (hSt : 0 < survivalFun μ t) :
    HasLaw (fun x ↦ survivalFun μ x / survivalFun μ t) (uniformMeasure 0 1)
      (ProbabilityTheory.cond μ (Ioi t)) := by
  obtain ⟨_, _⟩ := cond_Ioi_isProb_and_null hSt; let μt := ProbabilityTheory.cond μ (Ioi t)
  have hae : (fun x ↦ survivalFun μ x / survivalFun μ t) =ᵐ[μt] survivalFun μt :=
    (ae_mem_Ioi_cond (μ := μ) (t := t)).mono fun x hx ↦ by
      dsimp; rw [survivalFun_eq_measureReal_Ioi μ, survivalFun_eq_measureReal_Ioi μ,
        survivalFun_eq_measureReal_Ioi μt, measureReal_def, measureReal_def, measureReal_def,
        ProbabilityTheory.cond_apply measurableSet_Ioi μ (Ioi x), ENNReal.toReal_mul,
        ENNReal.toReal_inv, inter_eq_right.mpr (Ioi_subset_Ioi hx.le), inv_mul_eq_div]
  refine ⟨((measurable_survivalFun μ).div_const _).aemeasurable, ?_⟩
  rw [Measure.map_congr hae, (hasLaw_survivalFun_uniform (ν := μt)).map_eq]

/-- `id` belongs to `L²` on `truncIntervalMeasure μ τ₁ τ₂` for `(τ₁, τ₂) ∈ intervalDomain μ`. -/
theorem memLp_id_trunc {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : MemLp (id : ℝ → ℝ) 2 (truncIntervalMeasure μ τ₁ τ₂) := by
  have := isProbabilityMeasure_truncIntervalMeasure h
  refine MemLp.mono' (memLp_const (max |τ₁| |τ₂|)) measurable_id.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioc_trunc] with x hx; rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le τ₁, le_max_left |τ₁| |τ₂|, hx.1],
    by linarith [le_abs_self τ₂, le_max_right |τ₁| |τ₂|, hx.2]⟩

/-- Integrability on `Set.Ioc τ₁ τ₂` of `(survivalFun μ x - survivalFun μ τ₂) /
(survivalFun μ τ₁ - survivalFun μ τ₂)`. -/
theorem integrableOn_ratio_Ioc (μ : Measure ℝ) (τ₁ τ₂ : ℝ) :
    IntegrableOn (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂)) (Ioc τ₁ τ₂) :=
  ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const _

/-- For `x ∈ [τ₁, τ₂]` and `(τ₁, τ₂) ∈ intervalDomain μ`, the normalized survival ratio lies in
`[0, 1]`. -/
theorem ratio_mem_Icc {μ : Measure ℝ} {τ₁ τ₂ x : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hx : x ∈ Icc τ₁ τ₂) :
    0 ≤ (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) ∧
      (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) ≤ 1 :=
  have hD := survivalFun_sub_pos_of_mem_intervalDomain h
  ⟨div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2)) hD.le,
    (div_le_one hD).mpr (sub_le_sub_right (antitone_survivalFun μ hx.1) _)⟩

/-- A measurable bounded nonnegative function on `Set.Ioc a b` is `IntegrableOn`. -/
theorem integrableOn_Ioc_bdd {f : ℝ → ℝ} {a b C : ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hbd : ∀ x ∈ Ioc a b, 0 ≤ f x ∧ f x ≤ C) : IntegrableOn f (Ioc a b) :=
  (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono' hfm
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
      rw [Real.norm_of_nonneg (hbd x hx).1]; exact (hbd x hx).2)

private lemma integrableOn_U_sq_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {t : ℝ} (hSt : 0 < survivalFun μ t) :
    IntegrableOn (fun x ↦ (survivalFun μ x / survivalFun μ t) ^ 2) (Ioi t) := by
  refine ((integrableOn_survivalFun_Ioi hint t).div_const (survivalFun μ t)).mono'
    (((measurable_survivalFun μ).div_const _).pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (div_nonneg (survivalFun_nonneg μ x) hSt.le)
    ((div_le_one hSt).mpr (antitone_survivalFun μ (mem_Ioi.mp hx).le))

private lemma negMulLog_bounds {u : ℝ} (hu0 : 0 ≤ u) :
    u * (1 - u) ≤ Real.negMulLog u ∧ Real.negMulLog u ≤ 1 - u := by
  refine ⟨?_, Real.negMulLog_le_one_sub_self hu0⟩
  rcases hu0.eq_or_lt with rfl | hp; · simp
  · rw [Real.negMulLog_def]; dsimp; nlinarith [Real.log_le_sub_one_of_pos hp]

private lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (div_pos ha hb)) ha.le
  rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at h1
  exact h1

end Helpers

/-! ### Variance and Rao-type upper bounds (Theorems 5–6, Corollaries 2–3) -/

section VarianceAndRaoBounds

/-- Theorem 5 (`ArXiv.tex` eq (28)):
`crie μ τ₁ τ₂ ≤ √(variance id (truncIntervalMeasure μ τ₁ τ₂))`. -/
theorem crie_le_sqrt_variance {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ ≤ √(variance id (truncIntervalMeasure μ τ₁ τ₂)) := by
  have := isProbabilityMeasure_truncIntervalMeasure h
  have hvar := variance_neg_log_survivalFun_sub_truncIntervalMeasure h
  have hZm : Measurable fun x ↦ -Real.log (survivalFun μ x - survivalFun μ τ₂) :=
    Real.measurable_log.neg.comp ((measurable_survivalFun μ).sub_const _)
  have hcov := abs_covariance_le_sqrt_variance_mul (memLp_id_trunc h)
    (memLp_two_of_variance_ne_zero hZm.aestronglyMeasurable (by rw [hvar]; norm_num))
  rw [← crie_eq_covariance h, hvar, Real.sqrt_one, mul_one] at hcov
  exact (le_abs_self _).trans hcov

/-- Corollary 2 (`ArXiv.tex` L733–736):
`dcre μ t ≤ √(variance id (ProbabilityTheory.cond μ (Set.Ioi t)))`. -/
theorem dcre_le_sqrt_variance {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {t : ℝ} (hSt : 0 < survivalFun μ t)
    (hX_memLp : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.cond μ (Set.Ioi t))) :
    dcre μ t ≤ √(variance id (ProbabilityTheory.cond μ (Set.Ioi t))) := by
  let μt := ProbabilityTheory.cond μ (Ioi t); obtain ⟨_, _⟩ := cond_Ioi_isProb_and_null hSt
  let U : ℝ → ℝ := fun x ↦ survivalFun μ x / survivalFun μ t
  have hUm : Measurable U := (measurable_survivalFun μ).div_const _
  have hZm : Measurable fun x ↦ -Real.log (U x) := Real.measurable_log.neg.comp hUm
  have hSm : Measurable fun x ↦ -Real.log (survivalFun μ x) :=
    Real.measurable_log.neg.comp (measurable_survivalFun μ)
  have hunif := hasLaw_cond_Ioi_survival_ratio_uniform hSt
  have hZv : variance (fun x ↦ -Real.log (U x)) μt = 1 := by
    rw [← variance_id_map hZm.aemeasurable, map_neg_log_of_hasLaw_uniform01 hUm hunif,
      variance_id_expMeasure zero_lt_one, one_pow, inv_one]
  have hae : (fun x ↦ -Real.log (survivalFun μ x)) =ᵐ[μt]
      fun x ↦ -Real.log (U x) + (-Real.log (survivalFun μ t)) :=
    (ae_mem_Ioo_of_hasLaw_uniform01 hUm hunif).mono fun x hx ↦ by
      dsimp [U]; rw [Real.log_div ((div_pos_iff_of_pos_right hSt).mp hx.1).ne' hSt.ne']; ring
  have hvar : variance (fun x ↦ -Real.log (survivalFun μ x)) μt = 1 := by
    rw [variance_congr hae, variance_add_const hZm.aestronglyMeasurable, hZv]
  have hcov := abs_covariance_le_sqrt_variance_mul hX_memLp
    (memLp_two_of_variance_ne_zero hSm.aestronglyMeasurable (by rw [hvar]; norm_num))
  rw [← dcre_eq_covariance hSt hX_memLp, hvar, Real.sqrt_one, mul_one] at hcov
  exact (le_abs_self _).trans hcov

private lemma integrable_abs_mul_log_of_memLp {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hX : MemLp (id : ℝ → ℝ) 2 ν) (m : ℝ) :
    Integrable (fun x ↦ |x - m| * Real.log |x - m|) ν := by
  have h2 : Integrable (fun x ↦ (x - m) ^ 2) ν := by
    simpa only [Pi.sub_apply, id_eq] using (hX.sub (memLp_const m)).integrable_sq
  refine ((integrable_const (1 : ℝ)).add h2).mono'
    ((continuous_abs.comp (continuous_id.sub continuous_const)).mul_log).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  set a := |x - m|; rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  by_cases ha1 : a ≤ 1
  · rw [show a * Real.log a = -Real.negMulLog a by rw [Real.negMulLog_def]; dsimp; ring, abs_neg,
      abs_of_nonneg (Real.negMulLog_nonneg (abs_nonneg _) ha1)]
    linarith [Real.negMulLog_le_one_sub_self (abs_nonneg (x - m)), abs_nonneg (x - m),
      sq_nonneg (x - m)]
  · have ha1' : 1 < a := not_le.mp ha1; rw [abs_of_nonneg (Real.mul_log_pos ha1').le]
    nlinarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans ha1'), abs_nonneg (x - m),
      sq_abs (x - m)]

private lemma crie_two_mul_log_core {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {S₀ : ℝ} (hS₀ : 0 < S₀) {S : ℝ → ℝ} (hSm : Measurable S) (hX : MemLp (id : ℝ → ℝ) 2 ν)
    (hunif : HasLaw (fun x ↦ S x / S₀) (uniformMeasure 0 1) ν)
    (hS_ae : ∀ᵐ x ∂ν, 0 < S x ∧ S x ≤ S₀ ∧ S₀ ≤ 1) :
    covariance id (fun x ↦ -Real.log (S x)) ν ≤
      2 * ∫ x, |x - ∫ y, y ∂ν| * Real.log |x - ∫ y, y ∂ν| ∂ν + 4 * Real.exp (-1) / √S₀ := by
  let U : ℝ → ℝ := fun x ↦ S x / S₀; have hUm : Measurable U := hSm.div_const _
  have hZm : Measurable fun x ↦ -Real.log (U x) := Real.measurable_log.neg.comp hUm
  have hW_mem : MemLp (fun x ↦ -Real.log (U x)) 2 ν := by
    simpa using (memLp_map_measure_iff aestronglyMeasurable_id hZm.aemeasurable).mp
      ((map_neg_log_of_hasLaw_uniform01 hUm hunif).symm ▸ memLp_id_expMeasure zero_lt_one)
  have hZ_mem : MemLp (fun x ↦ -Real.log (S x)) 2 ν :=
    (hW_mem.add (memLp_const (-Real.log S₀))).ae_eq (hS_ae.mono fun x ⟨hx, _⟩ ↦ by
      simp only [Pi.add_apply, U]; rw [Real.log_div hx.ne' hS₀.ne']; ring)
  set m : ℝ := ∫ y, y ∂ν; have hXi := hX.integrable one_le_two
  have hXc : MemLp (fun x ↦ id x - m) 2 ν := hX.sub (memLp_const m)
  have hcov :
      covariance id (fun x ↦ -Real.log (S x)) ν = ∫ x, (x - m) * (-Real.log (S x)) ∂ν := by
    have hz : ∫ x, (id x - m) ∂ν = 0 := by rw [integral_sub hXi (integrable_const m)]; simp [m]
    rw [← covariance_sub_const_left hXi m, covariance_eq_sub hXc hZ_mem, hz, zero_mul, sub_zero]
    rfl
  have hpt : ∀ᵐ x ∂ν, (x - m) * (-Real.log (S x)) ≤ 2 * (|x - m| * Real.log |x - m|) +
      2 * Real.exp (-1) * (√S₀)⁻¹ * (U x) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hS_ae] with x ⟨hx, hx_le, hS₀_le⟩
    have hZn : 0 ≤ -Real.log (S x) := neg_nonneg.mpr (Real.log_nonpos hx.le (hx_le.trans hS₀_le))
    have h2 : |x - m| * (-Real.log (S x)) ≤
        2 * (|x - m| * Real.log |x - m|) + 2 * Real.exp (-Real.log (S x) / 2 - 1) := by
      rcases (abs_nonneg (x - m)).eq_or_lt with h0 | ha
      · simp only [← h0, zero_mul, Real.log_zero]; positivity
      · have he := Real.add_one_le_exp (-Real.log (S x) / 2 - 1 - Real.log |x - m|)
        rw [Real.exp_sub, Real.exp_log ha] at he
        have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * |x - m|)
        have : 2 * |x - m| * (Real.exp (-Real.log (S x) / 2 - 1) / |x - m|) =
            2 * Real.exp (-Real.log (S x) / 2 - 1) := by field_simp [ha.ne']
        linarith
    have heq : Real.exp (-Real.log (S x) / 2 - 1) =
        Real.exp (-1) * (√S₀)⁻¹ * (U x) ^ (-(1 / 2 : ℝ)) := by
      rw [show -Real.log (S x) / 2 - 1 = (-1) + (-(1 / 2 : ℝ)) * Real.log S₀ +
          (-(1 / 2 : ℝ)) * Real.log (U x) by dsimp [U]; rw [Real.log_div hx.ne' hS₀.ne']; ring,
        Real.exp_add, Real.exp_add, Real.sqrt_eq_rpow, ← Real.rpow_neg hS₀.le,
        Real.rpow_def_of_pos hS₀, Real.rpow_def_of_pos (div_pos hx hS₀)]; dsimp [U]; ring_nf
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (x - m)) hZn]
  have hrp'' : Integrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (ν.map U) := hunif.map_eq.symm ▸
    integrable_uniformMeasure (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
  have hrp : Integrable (fun x ↦ (U x) ^ (-(1 / 2 : ℝ))) ν :=
    (integrable_map_measure hrp''.aestronglyMeasurable hUm.aemeasurable).mp hrp''
  have hrp_v : ∫ x, (U x) ^ (-(1 / 2 : ℝ)) ∂ν = 2 := by
    rw [← integral_map hUm.aemeasurable hrp''.aestronglyMeasurable, hunif.map_eq,
      integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
      integral_rpow (Or.inl (by norm_num))]; norm_num
  have hli := integrable_abs_mul_log_of_memLp hX m; rw [hcov]
  refine (integral_mono_ae (hXc.integrable_mul hZ_mem) ((hli.const_mul 2).add (hrp.const_mul _))
    hpt).trans_eq ?_
  simp only [Pi.add_apply]; rw [integral_add (hli.const_mul 2) (hrp.const_mul _),
    integral_const_mul, integral_const_mul, hrp_v, div_eq_mul_inv]; ring

/-- Theorem 6 (`ArXiv.tex` eq (31)): `crie μ τ₁ τ₂ ≤ 2 * E[|X - dtMean μ τ₁ τ₂|`
`* log |X - dtMean μ τ₁ τ₂| | τ₁ < X ≤ τ₂] + 4 * exp(-1) / √(S_μ τ₁ - S_μ τ₂)`. -/
theorem crie_le_two_mul_log_add {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ ≤ 2 * ∫ x, |x - dtMean μ τ₁ τ₂| * Real.log |x - dtMean μ τ₁ τ₂|
        ∂(truncIntervalMeasure μ τ₁ τ₂) +
        4 * Real.exp (-1) / √(survivalFun μ τ₁ - survivalFun μ τ₂) := by
  have := isProbabilityMeasure_truncIntervalMeasure h
  have hD := survivalFun_sub_pos_of_mem_intervalDomain h
  have hSm : Measurable fun x ↦ survivalFun μ x - survivalFun μ τ₂ :=
    (measurable_survivalFun μ).sub_const _
  have hunif := hasLaw_trunc_survival_ratio_uniform h
  simpa only [← crie_eq_covariance h, ← dtMean_def] using
    crie_two_mul_log_core hD hSm (memLp_id_trunc h) hunif (by
      filter_upwards [ae_mem_Ioc_trunc,
        ae_mem_Ioo_of_hasLaw_uniform01 (hSm.div_const _) hunif] with x hx hp
      exact ⟨(div_pos_iff_of_pos_right hD).mp hp.1,
        sub_le_sub_right (antitone_survivalFun μ hx.1.le) _,
        by linarith [survivalFun_le_one μ τ₁, survivalFun_nonneg μ τ₂]⟩)

/-- Corollary 3 (`ArXiv.tex` L770–773): dynamic CRE upper bound analogous to Theorem 6. -/
theorem dcre_le_two_mul_log_add {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {t : ℝ} (hSt : 0 < survivalFun μ t)
    (hX_memLp : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.cond μ (Set.Ioi t))) :
    dcre μ t ≤
      2 * ∫ x, |x - ∫ y, y ∂(ProbabilityTheory.cond μ (Set.Ioi t))| *
          Real.log |x - ∫ y, y ∂(ProbabilityTheory.cond μ (Set.Ioi t))|
        ∂(ProbabilityTheory.cond μ (Set.Ioi t)) + 4 * Real.exp (-1) / √(survivalFun μ t) := by
  obtain ⟨_, _⟩ := cond_Ioi_isProb_and_null hSt
  have hunif := hasLaw_cond_Ioi_survival_ratio_uniform hSt
  simpa only [← dcre_eq_covariance hSt hX_memLp] using
    crie_two_mul_log_core hSt (measurable_survivalFun μ) hX_memLp hunif (by
      filter_upwards [ae_mem_Ioi_cond (μ := μ) (t := t),
        ae_mem_Ioo_of_hasLaw_uniform01 ((measurable_survivalFun μ).div_const _) hunif]
        with x htx hp
      exact ⟨(div_pos_iff_of_pos_right hSt).mp hp.1, antitone_survivalFun μ htx.le,
        survivalFun_le_one μ t⟩)

end VarianceAndRaoBounds

/-! ### Jensen and two-sided elementary bounds (Propositions 2–3, Remark 5) -/

section JensenAndLinearBounds

/-- Proposition 2 (`ArXiv.tex` L776–793):
`crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂ * Real.log ((τ₂ - τ₁) / dtMrl μ τ₁ τ₂)`. -/
theorem crie_le_dtMrl_mul_log {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂ * Real.log ((τ₂ - τ₁) / dtMrl μ τ₁ τ₂) := by
  have hlt := lt_of_mem_intervalDomain h; have hlen : 0 < τ₂ - τ₁ := sub_pos.mpr hlt
  have hj := Real.concaveOn_negMulLog.le_map_set_average Real.continuous_negMulLog.continuousOn
    isClosed_Ici (by rw [Real.volume_Ioc]; positivity) measure_Ioc_lt_top.ne
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ (ratio_mem_Icc h ⟨hx.1.le, hx.2⟩).1)
    (integrableOn_ratio_Ioc μ τ₁ τ₂) (integrableOn_crie_integrand h)
  rw [setAverage_eq, setAverage_eq, Real.volume_real_Ioc_of_le hlt.le, smul_eq_mul, smul_eq_mul,
    ← dtMrl_eq_integral_ratio h, ← crie_def] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hlen.le
  simp only [Real.negMulLog_def, inv_mul_eq_div] at hmul
  rw [show -(dtMrl μ τ₁ τ₂ / (τ₂ - τ₁)) * Real.log (dtMrl μ τ₁ τ₂ / (τ₂ - τ₁)) =
      (τ₂ - τ₁)⁻¹ * (dtMrl μ τ₁ τ₂ * Real.log ((τ₂ - τ₁) / dtMrl μ τ₁ τ₂)) by
    rw [neg_mul, neg_mul_eq_mul_neg, ← Real.log_inv (dtMrl μ τ₁ τ₂ / (τ₂ - τ₁)), inv_div]; ring,
    ← mul_assoc, mul_inv_cancel₀ hlen.ne', one_mul, mul_div_cancel₀ _ hlen.ne'] at hmul
  exact hmul

/-- Proposition 3 lower bound (`ArXiv.tex` L798–803):
`∫ x in Set.Ioc τ₁ τ₂, U x * (1 - U x) ≤ crie μ τ₁ τ₂`. -/
theorem integral_ratio_mul_one_sub_le_crie {μ : Measure ℝ} {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    ∫ x in Set.Ioc τ₁ τ₂,
        ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
          (1 - (survivalFun μ x - survivalFun μ τ₂) /
            (survivalFun μ τ₁ - survivalFun μ τ₂)) ≤ crie μ τ₁ τ₂ := by
  let U : ℝ → ℝ :=
    fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
  have hUm : Measurable U := ((measurable_survivalFun μ).sub_const _).div_const _
  have hint : IntegrableOn (fun x ↦ U x * (1 - U x)) (Ioc τ₁ τ₂) :=
    integrableOn_Ioc_bdd (C := 1)
      (hUm.mul (measurable_const.sub hUm)).aestronglyMeasurable fun x hx ↦ by
      obtain ⟨hu0, hu1⟩ := ratio_mem_Icc h ⟨hx.1.le, hx.2⟩
      exact ⟨mul_nonneg hu0 (sub_nonneg.mpr hu1), by nlinarith⟩
  change ∫ x in Ioc τ₁ τ₂, U x * (1 - U x) ≤ _; rw [crie_def]
  exact setIntegral_mono_on hint (integrableOn_crie_integrand h) measurableSet_Ioc fun x hx ↦
    (negMulLog_bounds (ratio_mem_Icc h ⟨hx.1.le, hx.2⟩).1).1

/-- Proposition 3 expanded lower bound (`ArXiv.tex` L801): `(S_μ τ₁ - S_μ τ₂)^(-2)`
`* ∫ x in Ioc τ₁ τ₂, (S_μ x - S_μ τ₂) * (S_μ τ₁ - S_μ x) ≤ crie μ τ₁ τ₂`. -/
theorem integral_survivalFun_sub_mul_sub_div_sq_le_crie {μ : Measure ℝ}
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    (survivalFun μ τ₁ - survivalFun μ τ₂) ^ (-2 : ℤ) *
        ∫ x in Set.Ioc τ₁ τ₂,
          (survivalFun μ x - survivalFun μ τ₂) * (survivalFun μ τ₁ - survivalFun μ x) ≤
      crie μ τ₁ τ₂ := by
  have hD := survivalFun_sub_pos_of_mem_intervalDomain h; rw [← integral_const_mul]
  refine (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_)).trans
    (integral_ratio_mul_one_sub_le_crie h)
  rw [zpow_neg, zpow_two]; field_simp [hD.ne']; ring

/-- Proposition 3 upper bound (`ArXiv.tex` L801): `crie μ τ₁ τ₂ ≤ dtMpl μ τ₁ τ₂`. -/
theorem crie_le_dtMpl {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : crie μ τ₁ τ₂ ≤ dtMpl μ τ₁ τ₂ := by
  have hUi := integrableOn_ratio_Ioc μ τ₁ τ₂
  have hle : crie μ τ₁ τ₂ ≤ ∫ x in Ioc τ₁ τ₂, (1 - (survivalFun μ x - survivalFun μ τ₂) /
      (survivalFun μ τ₁ - survivalFun μ τ₂)) := by
    rw [crie_def]; exact setIntegral_mono_on (integrableOn_crie_integrand h)
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hUi) measurableSet_Ioc fun x hx ↦
      (negMulLog_bounds (ratio_mem_Icc h ⟨hx.1.le, hx.2⟩).1).2
  rw [integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hUi, setIntegral_const,
    smul_eq_mul, Real.volume_real_Ioc_of_le (lt_of_mem_intervalDomain h).le, mul_one,
    ← dtMrl_eq_integral_ratio h] at hle; linarith [dtMrl_add_dtMpl h]

/-- Remark 5(i) (`ArXiv.tex` L807–808):
`∫ x in Set.Ioc τ₁ τ₂, survivalFun (truncIntervalMeasure μ τ₁ τ₂) x`
`* cdf (truncIntervalMeasure μ τ₁ τ₂) x ≤ crie μ τ₁ τ₂`. -/
theorem integral_survivalFun_mul_cdf_truncIntervalMeasure_le_crie {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    ∫ x in Set.Ioc τ₁ τ₂,
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x *
          cdf (truncIntervalMeasure μ τ₁ τ₂) x ≤ crie μ τ₁ τ₂ := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
    rw [show cdf (truncIntervalMeasure μ τ₁ τ₂) x =
        1 - survivalFun (truncIntervalMeasure μ τ₁ τ₂) x by rw [survivalFun_def]; ring,
      survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩]]
  exact integral_ratio_mul_one_sub_le_crie h

/-- Remark 5(ii) (`ArXiv.tex` L810–812): `∫ x in Set.Ioi 0, survivalFun μ x * cdf μ x ≤ cre μ`. -/
theorem integral_survivalFun_mul_cdf_le_cre {μ : Measure ℝ}
    (hcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, survivalFun μ x * cdf μ x ≤ cre μ := by
  have hpt : ∀ x ∈ Ioi (0 : ℝ), survivalFun μ x * cdf μ x ≤ Real.negMulLog (survivalFun μ x) :=
    fun x _ ↦ by
      rw [show cdf μ x = 1 - survivalFun μ x by rw [survivalFun_def]; ring]
      exact (negMulLog_bounds (survivalFun_nonneg μ x)).1
  rw [cre_def]; exact setIntegral_mono_on
    (hcre.mono' ((measurable_survivalFun μ).mul (monotone_cdf μ).measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (survivalFun_nonneg μ x) (cdf_nonneg μ x))]
        exact hpt x hx))
    hcre measurableSet_Ioi hpt

/-- Remark 5(iii) (`ArXiv.tex` L814–816): `meanResidualLife μ t`
`- (survivalFun μ t)^(-2) * ∫ x in Set.Ioi t, (survivalFun μ x)^2 ≤ dcre μ t`. -/
theorem meanResidualLife_sub_inv_sq_mul_integral_sq_le_dcre {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {t : ℝ} (hSt : 0 < survivalFun μ t) (hint : Integrable id μ)
    (hdcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) :
    meanResidualLife μ t - (survivalFun μ t) ^ (-2 : ℤ) *
        ∫ x in Set.Ioi t, (survivalFun μ x) ^ 2 ≤ dcre μ t := by
  let U : ℝ → ℝ := fun x ↦ survivalFun μ x / survivalFun μ t
  have hUi : IntegrableOn U (Ioi t) := (integrableOn_survivalFun_Ioi hint t).div_const _
  have hm := setIntegral_mono_on (hUi.sub (integrableOn_U_sq_Ioi hint hSt)) hdcre
    measurableSet_Ioi fun x _ ↦ by
      dsimp only [Pi.sub_apply]
      nlinarith [(negMulLog_bounds (div_nonneg (survivalFun_nonneg μ x) hSt.le)).1]
  have hsq : ∫ x in Ioi t, (U x) ^ 2 =
      (survivalFun μ t) ^ (-2 : ℤ) * ∫ x in Ioi t, (survivalFun μ x) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      dsimp [U]; rw [zpow_neg, zpow_two]; ring
  change ∫ x in Ioi t, (U x - (U x) ^ 2) ≤ _ at hm
  rw [integral_sub hUi (integrableOn_U_sq_Ioi hint hSt), ← dcre_def,
    show ∫ x in Ioi t, U x = meanResidualLife μ t by rw [meanResidualLife_def, integral_div],
    hsq] at hm
  exact hm

end JensenAndLinearBounds

/-! ### Relevation and DFR lower bounds (Proposition 4, Corollaries 4–5, Remark 6) -/

section RelevationAndDFRLowerBounds

/-- Proposition 4 (`ArXiv.tex` L821–844):
`crie μ τ₁ τ₂ ≥ (∫ x, (S_μ x - S_μ τ₂) * dtMrl μ x τ₂ ∂(truncIntervalMeasure μ τ₁ τ₂))`
`/ (S_μ τ₁ - S_μ τ₂)`. -/
theorem crie_ge_integral_survivalFun_sub_mul_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) (hdom : ∀ x ∈ Set.Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ) :
    (∫ x, (survivalFun μ x - survivalFun μ τ₂) * dtMrl μ x τ₂ ∂(truncIntervalMeasure μ τ₁ τ₂)) /
      (survivalFun μ τ₁ - survivalFun μ τ₂) ≤ crie μ τ₁ τ₂ := by
  set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD := survivalFun_sub_pos_of_mem_intervalDomain h
  have hif := integrable_of_eq_withDensity hμ hfm hfnn
  let U : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / D
  obtain ⟨hri, hce⟩ := crie_eq_integral_relevationSurvival_sub hμ hfm hfnn h hdom
  let K : ℝ → ℝ → ℝ := fun u x ↦ if u < x then (f u / D) * U x else 0
  let ν := volume.restrict (Ioc τ₁ τ₂)
  have hKa : AEStronglyMeasurable (uncurry K) (ν.prod ν) :=
    ((((hif.div_const D).integrableOn.aestronglyMeasurable.comp_fst).mul
      ((((measurable_survivalFun μ).comp measurable_snd).sub_const
        (survivalFun μ τ₂)).div_const D).aestronglyMeasurable).indicator
      (measurableSet_lt measurable_fst measurable_snd)).congr
      (ae_of_all _ fun p ↦ by simp [uncurry, K, U, indicator_apply])
  have hKi : Integrable (uncurry K) (ν.prod ν) := by
    refine ((hif.integrableOn.div_const D).comp_fst (μ := ν) (ν := ν)).mono' hKa ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hfnn),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hfp hp2
    change 0 ≤ f p.1 at hfp; dsimp only [uncurry, K]; split_ifs
    · obtain ⟨hu0, hu1⟩ := ratio_mem_Icc h ⟨hp2.1.le, hp2.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hfp hD.le) hu0)]
      exact mul_le_of_le_one_right (div_nonneg hfp hD.le) hu1
    · rw [norm_zero]; exact div_nonneg hfp hD.le
  have hox : ∫ x in Ioc τ₁ τ₂, (∫ u in Ioc τ₁ τ₂, K u x) ≤ crie μ τ₁ τ₂ := by
    have hUi := integrableOn_ratio_Ioc μ τ₁ τ₂
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, hce, dtMrl_eq_integral_ratio h,
      ← integral_sub hri hUi, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_ae_restrict
      (IntegrableOn.mono_set hKi.integral_prod_right Ioo_subset_Ioc_self)
      ((hri.sub hUi).mono_set Ioo_subset_Ioc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hinter : Ioc τ₁ τ₂ ∩ Iio x = Ioo τ₁ x := by
      ext u; exact ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.1, a.2.le.trans hx.2.le⟩, a.2⟩⟩
    rw [show (fun u ↦ K u x) = (Iio x).indicator (fun u ↦ (f u / D) * U x) by
        ext u; simp [K, indicator_apply], setIntegral_indicator measurableSet_Iio, hinter,
      setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le hx.1.le, mul_comm,
      relevationSurvival_eq_add_integral_gfr f h ⟨hx.1.le, hx.2⟩,
      survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2.le⟩, dtCumHazard_def]
    have hle : ∫ u in τ₁..x, f u / D ≤ ∫ u in τ₁..x, genFailureRate μ f u τ₂ := by
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le]
      refine setIntegral_mono_ae_restrict (hif.integrableOn.div_const D)
        (genFailureRate_inversion_ratio hμ hfm hfnn hx.1.le (hdom x hx)).1.1
        ((ae_restrict_iff' measurableSet_Ioc).mpr (hfnn.mono fun u hfu hu ↦ ?_))
      have hup : 0 < survivalFun μ u - survivalFun μ τ₂ := by
        linarith [antitone_survivalFun μ hu.2,
          survivalFun_sub_pos_of_mem_intervalDomain (hdom x hx)]
      dsimp; rw [genFailureRate_def]
      exact div_le_div_of_nonneg_left hfu hup (sub_le_sub_right (antitone_survivalFun μ hu.1.le) _)
    nlinarith [mul_le_mul_of_nonneg_left hle (ratio_mem_Icc h ⟨hx.1.le, hx.2.le⟩).1]
  have hou : ∫ u in Ioc τ₁ τ₂, (∫ x in Ioc τ₁ τ₂, K u x) =
      (∫ u, (survivalFun μ u - survivalFun μ τ₂) * dtMrl μ u τ₂
        ∂(truncIntervalMeasure μ τ₁ τ₂)) / D := by
    rw [integral_truncIntervalMeasure_eq_density hμ hfm hfnn h, div_div,
      show (survivalFun μ τ₁ - survivalFun μ τ₂) * D = D ^ 2 by dsimp [D]; ring, ← integral_div,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [show (fun x ↦ K u x) = (Ioi u).indicator (fun x ↦ (f u / D) * U x) by
        ext x; simp [K, indicator_apply],
      setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hu.1.le,
      integral_const_mul, show ∫ x in Ioc u τ₂, U x =
        (survivalFun μ u - survivalFun μ τ₂) / D * dtMrl μ u τ₂ by
        rw [dtMrl_eq_integral_ratio (hdom u hu), ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
          have hDu := (survivalFun_sub_pos_of_mem_intervalDomain (hdom u hu)).ne'
          dsimp [U]; field_simp [hD.ne', hDu]]; ring
  rw [MeasureTheory.integral_integral_swap hKi] at hou; linarith

private lemma continuousOn_dtMrl_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ₁ τ₂ : ℝ} (hdom : ∀ x ∈ Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ) :
    ContinuousOn (fun x ↦ dtMrl μ x τ₂) (Ioo τ₁ τ₂) := by
  have hcS := continuous_survivalFun_of_noAtoms μ
  let F : ℝ → ℝ := fun x ↦ ∫ u in τ₁..x, survivalFun μ u
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦
    (intervalIntegral.integral_hasDerivAt_right (hcS.intervalIntegrable τ₁ x)
      (hcS.stronglyMeasurableAtFilter volume (𝓝 x)) hcS.continuousAt).continuousAt
  refine (((continuous_const (y := F τ₂).sub hFc).sub ((continuous_const (y := τ₂).sub
      continuous_id).mul (continuous_const (y := survivalFun μ τ₂)))).continuousOn.div
      (hcS.sub continuous_const).continuousOn fun x hx ↦
        (survivalFun_sub_pos_of_mem_intervalDomain (hdom x hx)).ne').congr fun x hx ↦ ?_
  have := intervalIntegral.integral_add_adjacent_intervals
    (hcS.intervalIntegrable (μ := volume) τ₁ x) (hcS.intervalIntegrable (μ := volume) x τ₂)
  dsimp; rw [dtMrl_eq_integral_survivalFun_sub (hdom x hx),
    ← intervalIntegral.integral_of_le hx.2.le,
    show F τ₂ - F x = ∫ u in x..τ₂, survivalFun μ u by dsimp [F]; linarith]

private lemma crie_ge_integral_sq_of_ae_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ b : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) (hdom : ∀ x ∈ Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ)
    (hτ₁b : τ₁ ≤ b) (hbτ₂ : b ≤ τ₂)
    (hle : ∀ᵐ x, x ∈ Ioo τ₁ b → 1 ≤ genFailureRate μ f x τ₂ * dtMrl μ x τ₂) :
    ∫ x in Ioc τ₁ b,
        ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) ^ 2 ≤
      crie μ τ₁ τ₂ := by
  have := nullSingletonClass_of_eq_withDensity hμ; set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hif := integrable_of_eq_withDensity hμ hfm hfnn
  let G : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ τ₂) * dtMrl μ x τ₂ * f x * (D ^ 2)⁻¹
  have hp4 : ∫ x in Ioc τ₁ τ₂, G x ≤ crie μ τ₁ τ₂ := by
    have h4 := crie_ge_integral_survivalFun_sub_mul_dtMrl hμ hfm hfnn h hdom
    rwa [integral_truncIntervalMeasure_eq_density hμ hfm hfnn h, div_div, ← sq, ← integral_div]
      at h4
  have hG_oo : IntegrableOn G (Ioo τ₁ τ₂) := by
    have hGm : AEStronglyMeasurable G (volume.restrict (Ioo τ₁ τ₂)) :=
      ((((continuous_survivalFun_of_noAtoms μ).sub continuous_const).aestronglyMeasurable.mul
        ((continuousOn_dtMrl_Ioo hdom).aestronglyMeasurable measurableSet_Ioo)).mul
        hif.aestronglyMeasurable.restrict).mul_const _
    refine (hif.integrableOn.const_mul ((τ₂ - τ₁) / D ^ 2)).mono' hGm ?_
    filter_upwards [ae_restrict_of_ae hfnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    change 0 ≤ f x at hfx
    have hdx_le : dtMrl μ x τ₂ ≤ τ₂ - τ₁ := by
      have := isProbabilityMeasure_truncIntervalMeasure (hdom x hx)
      have hmpl : 0 ≤ dtMpl μ x τ₂ := by
        rw [dtMpl_def]
        exact integral_nonneg_of_ae (ae_mem_Ioc_trunc.mono fun y hy ↦ by
          simpa using sub_nonneg.mpr hy.2)
      linarith [dtMrl_add_dtMpl (hdom x hx), hx.1]
    have hSx0 := sub_nonneg.mpr (antitone_survivalFun μ hx.2.le)
    have hSx1 : survivalFun μ x - survivalFun μ τ₂ ≤ 1 := by
      linarith [survivalFun_le_one μ x, survivalFun_nonneg μ τ₂]
    dsimp only [G]; rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hSx0
      (dtMrl_pos (hdom x hx)).le) hfx) (inv_nonneg.mpr (sq_nonneg D)))]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hSx1 hdx_le
      (dtMrl_pos (hdom x hx)).le zero_le_one) hfx) (inv_nonneg.mpr (sq_nonneg D))
    linarith [show 1 * (τ₂ - τ₁) * f x * (D ^ 2)⁻¹ = (τ₂ - τ₁) / D ^ 2 * f x by ring]
  have hGi := hG_oo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hGnn : ∀ᵐ x ∂(volume.restrict (Ioc b τ₂)), 0 ≤ G x := by
    rw [← ae_restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_of_ae hfnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    have hx' := Ioo_subset_Ioo_left hτ₁b hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx'.2.le))
      (dtMrl_pos (hdom x hx')).le) hfx) (inv_nonneg.mpr (sq_nonneg D))
  have hb1 := hGi.mono_set (Ioc_subset_Ioc_right hbτ₂)
  have hU2 : IntegrableOn (fun x ↦ ((survivalFun μ x - survivalFun μ τ₂) / D) ^ 2) (Ioc τ₁ b) :=
    integrableOn_Ioc_bdd (C := 1)
      ((((measurable_survivalFun μ).sub_const _).div_const D).pow_const 2).aestronglyMeasurable
      fun x hx ↦ by
        obtain ⟨hu0, hu1⟩ := ratio_mem_Icc h ⟨hx.1.le, hx.2.trans hbτ₂⟩
        exact ⟨sq_nonneg _, by nlinarith⟩
  have hm : ∫ x in Ioc τ₁ b, ((survivalFun μ x - survivalFun μ τ₂) / D) ^ 2 ≤
      ∫ x in Ioc τ₁ b, G x := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_ae_restrict (hU2.mono_set Ioo_subset_Ioc_self)
      (hb1.mono_set Ioo_subset_Ioc_self) ?_
    filter_upwards [ae_restrict_of_ae hle, ae_restrict_mem measurableSet_Ioo] with x hle_x hx
    have hSx := survivalFun_sub_pos_of_mem_intervalDomain (hdom x ⟨hx.1, hx.2.trans_le hbτ₂⟩)
    have h1 := hle_x hx; rw [genFailureRate_def, div_mul_eq_mul_div, one_le_div hSx] at h1
    dsimp [G]; rw [div_pow, ← div_eq_mul_inv]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
    rw [sq]; nlinarith [mul_le_mul_of_nonneg_left h1 hSx.le]
  rw [← Ioc_union_Ioc_eq_Ioc hτ₁b hbτ₂, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hb1 (hGi.mono_set (Ioc_subset_Ioc_left hτ₁b))] at hp4
  linarith [integral_nonneg_of_ae hGnn]

/-- Corollary 4 (`ArXiv.tex` L847–858), proper-subinterval `1 ≤ h_{X,1} * m_{X,1}` form:
`∫ x in Set.Ioc τ₁ b, ((S_μ x - S_μ τ₂) / (S_μ τ₁ - S_μ τ₂))^2 ≤ crie μ τ₁ τ₂`. -/
theorem crie_ge_integral_sq_of_one_le_genFailureRate_mul_dtMrl {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ b : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) (hdom : ∀ x ∈ Set.Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ)
    (hτ₁b : τ₁ ≤ b) (hbτ₂ : b < τ₂)
    (hle : ∀ x ∈ Set.Ico τ₁ b, 1 ≤ genFailureRate μ f x τ₂ * dtMrl μ x τ₂) :
    ∫ x in Set.Ioc τ₁ b,
        ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) ^ 2 ≤
      crie μ τ₁ τ₂ :=
  crie_ge_integral_sq_of_ae_one_le hμ hfm hfnn h hdom hτ₁b hbτ₂.le
    (ae_of_all _ fun _ hx ↦ hle _ ⟨hx.1.le, hx.2⟩)

/-- Corollary 4 (`ArXiv.tex` L847–858), proper-subinterval monotone-`dtMrl` form: if
`x ↦ dtMrl μ x τ₂` is increasing on `[τ₁, b]` (`b < τ₂`), then
`∫ x in Set.Ioc τ₁ b, ((S_μ x - S_μ τ₂) / (S_μ τ₁ - S_μ τ₂))^2 ≤ crie μ τ₁ τ₂`. -/
theorem crie_ge_integral_sq_of_monotoneOn_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ b : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) (hdom : ∀ x ∈ Set.Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ)
    (hτ₁b : τ₁ ≤ b) (hbτ₂ : b < τ₂)
    (hmono : MonotoneOn (fun x ↦ dtMrl μ x τ₂) (Set.Icc τ₁ b)) :
    ∫ x in Set.Ioc τ₁ b,
        ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) ^ 2 ≤
      crie μ τ₁ τ₂ := by
  have := nullSingletonClass_of_eq_withDensity hμ
  refine crie_ge_integral_sq_of_ae_one_le hμ hfm hfnn h hdom hτ₁b hbτ₂.le ?_
  filter_upwards [ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn] with x hx_d hx_oo
  have hdx := hasDerivAt_dtMrl_left (hdom x ⟨hx_oo.1, hx_oo.2.trans hbτ₂⟩)
    (Measure.continuous_cdf_of_noAtoms μ).continuousAt hx_d
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ δ⁻¹ • (dtMrl μ (x + δ) τ₂ - dtMrl μ x τ₂) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.mpr hx_oo.2)] with δ hδ hδ_lt
    rw [smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp hδ).le) (sub_nonneg.mpr
      (hmono ⟨hx_oo.1.le, hx_oo.2.le⟩ ⟨by linarith [mem_Ioi.mp hδ, hx_oo.1], by linarith [hδ_lt.2]⟩
        (by linarith [mem_Ioi.mp hδ])))
  linarith [ge_of_tendsto hdx.tendsto_slope_zero_right hs]

private lemma lintegral_negMulLog_eq_lintegral_mrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {t : ℝ} (hSt : 0 < survivalFun μ t) (hint : Integrable id μ) :
    ∫⁻ x, ENNReal.ofReal (meanResidualLife μ x) ∂(ProbabilityTheory.cond μ (Ioi t)) =
      ∫⁻ u in Ioi t, ENNReal.ofReal (Real.negMulLog (survivalFun μ u / survivalFun μ t)) := by
  let μt := ProbabilityTheory.cond μ (Ioi t); obtain ⟨_, _⟩ := cond_Ioi_isProb_and_null hSt
  have hunif := hasLaw_cond_Ioi_survival_ratio_uniform hSt
  let U : ℝ → ℝ := fun x ↦ survivalFun μ x / survivalFun μ t
  have hUm : Measurable U := (measurable_survivalFun μ).div_const _
  have hUe : Measurable fun u ↦ ENNReal.ofReal (U u) :=
    ENNReal.continuous_ofReal.measurable.comp hUm
  have hUi : IntegrableOn U (Ioi t) := (integrableOn_survivalFun_Ioi hint t).div_const _
  let ν := volume.restrict (Ioi t)
  let F : ℝ → ℝ → ℝ≥0∞ :=
    fun x u ↦ if x < u then ENNReal.ofReal (U u) * (ENNReal.ofReal (U x))⁻¹ else 0
  have hFm : Measurable (uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((ENNReal.continuous_ofReal.measurable.comp (hUm.comp measurable_snd)).mul
        (ENNReal.continuous_ofReal.measurable.comp (hUm.comp measurable_fst)).inv)
      measurable_const
  have hlhs : ∫⁻ x, ENNReal.ofReal (meanResidualLife μ x) ∂μt = ∫⁻ x, (∫⁻ u, F x u ∂ν) ∂μt := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioi_cond (μ := μ) (t := t), ae_mem_Ioo_of_hasLaw_uniform01 hUm hunif]
      with x htx hUx
    have hx_sub := Ioi_subset_Ioi htx.le
    have hIoi_l : ENNReal.ofReal (∫ u in Ioi x, U u) = ∫⁻ u in Ioi x, ENNReal.ofReal (U u) :=
      ofReal_integral_eq_lintegral_ofReal (hUi.mono_set hx_sub)
        (ae_of_all _ fun u ↦ div_nonneg (survivalFun_nonneg μ u) hSt.le)
    have hmrl : meanResidualLife μ x = (∫ u in Ioi x, U u) * (U x)⁻¹ := by
      rw [meanResidualLife_def, ← integral_div, ← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [U]; field_simp [hSt.ne']
    rw [hmrl, ENNReal.ofReal_mul' (inv_nonneg.mpr hUx.1.le), ENNReal.ofReal_inv_of_pos hUx.1,
      hIoi_l, show (fun u ↦ F x u) = (Ioi x).indicator (fun u ↦ ENNReal.ofReal (U u) *
        (ENNReal.ofReal (U x))⁻¹) by ext; simp [F, indicator_apply],
      setLIntegral_indicator measurableSet_Ioi, inter_eq_left.mpr hx_sub,
      ← lintegral_mul_const _ hUe]
  have hrhs : ∫⁻ u, (∫⁻ x, F x u ∂μt) ∂ν =
      ∫⁻ u in Ioi t, ENNReal.ofReal (Real.negMulLog (U u)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hUu0 : 0 ≤ U u := div_nonneg (survivalFun_nonneg μ u) hSt.le
    have hUu1 : U u ≤ 1 := (div_le_one hSt).mpr (antitone_survivalFun μ (mem_Ioi.mp hu).le)
    rcases hUu0.eq_or_lt with h0 | hUu_pos; · simp [F, ← h0]
    · let g : ℝ → ℝ≥0∞ := fun v ↦ if U u < v then (ENNReal.ofReal v)⁻¹ else 0
      have hgm : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_id)
        ENNReal.continuous_ofReal.measurable.inv measurable_const
      have hcx : (fun x ↦ F x u) =ᵐ[μt] fun x ↦ ENNReal.ofReal (U u) * g (U x) := by
        filter_upwards [ae_ne_const_of_hasLaw_uniform01 hUm hunif (U u)] with x hxne
        dsimp [F, g]; by_cases hxu : x < u
        · rw [ite_eq_left hxu, ite_eq_left (lt_of_le_of_ne
            (div_le_div_of_nonneg_right (antitone_survivalFun μ hxu.le) hSt.le) hxne.symm)]
        · rw [ite_eq_right hxu, ite_eq_right (not_lt.mpr (div_le_div_of_nonneg_right
            (antitone_survivalFun μ (not_lt.mp hxu)) hSt.le)), mul_zero]
      have hinv : ∫⁻ v, g v ∂(uniformMeasure 0 1) = ENNReal.ofReal (-Real.log (U u)) := by
        rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
          setLIntegral_congr Ioo_ae_eq_Ioc.symm]
        have hcv : EqOn g ((Ioo (U u) 1).indicator (fun v ↦ ENNReal.ofReal v⁻¹)) (Ioo 0 1) :=
          fun v hv ↦ by
            dsimp [g]; by_cases hvt : U u < v
            · rw [ite_eq_left hvt, indicator_of_mem (s := Ioo (U u) 1) ⟨hvt, hv.2⟩,
                ENNReal.ofReal_inv_of_pos hv.1]
            · rw [ite_eq_right hvt, indicator_of_notMem (s := Ioo (U u) 1) fun m ↦ hvt m.1]
        rw [setLIntegral_congr_fun measurableSet_Ioo hcv, setLIntegral_indicator measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo_left hUu_pos.le), setLIntegral_congr Ioo_ae_eq_Ioc]
        have hi : IntervalIntegrable (fun v : ℝ ↦ v⁻¹) volume (U u) 1 :=
          ContinuousOn.intervalIntegrable (continuousOn_inv₀.mono fun v hv ↦ by
            rw [uIcc_of_le hUu1] at hv; exact (hUu_pos.trans_le hv.1).ne')
        have hval : ∫ v in Ioc (U u) 1, v⁻¹ = -Real.log (U u) := by
          rw [← intervalIntegral.integral_of_le hUu1, integral_inv_of_pos hUu_pos zero_lt_one,
            one_div, Real.log_inv]
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hi.1 (ae_restrict_of_forall_mem
          measurableSet_Ioc fun _ hv ↦ inv_nonneg.mpr (hUu_pos.le.trans hv.1.le))]
      have hgmU : Measurable fun x ↦ g (U x) := hgm.comp hUm
      have hmap : ∫⁻ a, g (U a) ∂μt = ∫⁻ v, g v ∂(μt.map U) := (lintegral_map hgm hUm).symm
      rw [lintegral_congr_ae hcx, lintegral_const_mul _ hgmU, hmap, hunif.map_eq, hinv,
        ← ENNReal.ofReal_mul hUu0, Real.negMulLog_def]; dsimp; congr 1; ring
  rw [hlhs, MeasureTheory.lintegral_lintegral_swap hFm.aemeasurable, hrhs]

/-- Expectation representation of dynamic CRE: `dcre μ t = E[m_μ(X) | X > t]`. -/
theorem dcre_eq_integral_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {t : ℝ} (hSt : 0 < survivalFun μ t) (hint : Integrable id μ)
    (hdcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Ioi t)) :
    Integrable (meanResidualLife μ) (ProbabilityTheory.cond μ (Ioi t)) ∧
      dcre μ t = ∫ x, meanResidualLife μ x ∂(ProbabilityTheory.cond μ (Ioi t)) := by
  let μt := ProbabilityTheory.cond μ (Ioi t)
  have hlint := lintegral_negMulLog_eq_lintegral_mrl hSt hint
  have hmm : Measurable (meanResidualLife μ) := by
    rw [show meanResidualLife μ = fun x ↦ (∫ u in Ioi x, survivalFun μ u) / survivalFun μ x
      from funext (meanResidualLife_def μ)]
    exact (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_integral_survivalFun_Ioi hint x).continuousAt).measurable.div
      (measurable_survivalFun μ)
  have hm_nn : 0 ≤ᵐ[μt] meanResidualLife μ := ae_of_all _ fun x ↦ by
    rw [meanResidualLife_def]; exact div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      survivalFun_nonneg μ _) (survivalFun_nonneg μ x)
  have hneg_nn : 0 ≤ᵐ[volume.restrict (Ioi t)]
      fun u ↦ Real.negMulLog (survivalFun μ u / survivalFun μ t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ Real.negMulLog_nonneg
      (div_nonneg (survivalFun_nonneg μ u) hSt.le)
      ((div_le_one hSt).mpr (antitone_survivalFun μ (mem_Ioi.mp hu).le))
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmm.aestronglyMeasurable hm_nn).mp (hlint ▸
      (lintegral_ofReal_ne_top_iff_integrable hdcre.aestronglyMeasurable hneg_nn).mpr hdcre),
    by rw [dcre_def, integral_eq_lintegral_of_nonneg_ae hneg_nn hdcre.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hm_nn hmm.aestronglyMeasurable, hlint]⟩

/-- Remark 4(ii) intermediate identity (`ArXiv.tex` L647): for `0 < survivalFun μ t`,
$$\int_0^\infty (\overline{F}_{X_{(t)}} \# \overline{F}_{X_{(t)}})(x)\,dx =
m_X(t) + \mathbb{E}[m_X(X) \mid X > t].$$ -/
theorem integral_untruncRelevationSurvival_residual_eq_mrl_add_integral_mrl
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {t : ℝ}
    (hSt : 0 < survivalFun μ t) (hint : Integrable id μ)
    (hdcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) :
    let ν := ProbabilityTheory.thresholdExcessMeasure μ t
    let g := fun x ↦ if 0 < x then f (x + t) / survivalFun μ t else 0
    (∫ x in Set.Ioi (0 : ℝ), untruncRelevationSurvival ν g x) =
      meanResidualLife μ t + ∫ x, meanResidualLife μ x ∂(ProbabilityTheory.cond μ (Set.Ioi t)) := by
  have _ := nullSingletonClass_of_eq_withDensity hμ
  have h1 := (dcre_eq_integral_relevationSurvival_sub_residual hμ hfm hfnn hSt hint hdcre).2
  have h2 := (dcre_eq_integral_meanResidualLife hSt hint hdcre).2
  dsimp only at h1 ⊢
  linarith

/-- Sharp `IsIMRL` bound underlying Corollary 5: `meanResidualLife μ t ≤ dcre μ t`. -/
theorem dcre_ge_meanResidualLife_of_isIMRL {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsIMRL μ] {t : ℝ} (ht : 0 ≤ t)
    (hsupp : ∀ x ≥ t, 0 < survivalFun μ x) (hint : Integrable id μ)
    (hdcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) : meanResidualLife μ t ≤ dcre μ t := by
  obtain ⟨hint_m, hdcre_eq⟩ := dcre_eq_integral_meanResidualLife (hsupp t le_rfl) hint hdcre
  obtain ⟨_, _⟩ := cond_Ioi_isProb_and_null (hsupp t le_rfl)
  rw [hdcre_eq, show meanResidualLife μ t =
    ∫ _, meanResidualLife μ t ∂(ProbabilityTheory.cond μ (Ioi t)) by simp]
  exact integral_mono_ae (integrable_const _) hint_m ((ae_mem_Ioi_cond (μ := μ) (t := t)).mono
    fun x htx ↦ meanResidualLife_le_of_isIMRL μ ht htx.le (hsupp x htx.le))

/-- Corollary 5 (`ArXiv.tex` L863–868), dynamic CRE form:
`∫ x in Set.Ioi t, (survivalFun μ x / survivalFun μ t) ^ 2 ≤ dcre μ t`. -/
theorem dcre_ge_integral_sq_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsDFR μ] (hint : Integrable id μ) (hS0 : 0 < survivalFun μ 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hdcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x / survivalFun μ t))
      (Set.Ioi t)) :
    ∫ x in Set.Ioi t, (survivalFun μ x / survivalFun μ t) ^ 2 ≤ dcre μ t := by
  have := isIMRL_of_isDFR hint hS0; have hsupp := survivalFun_pos_of_isDFR hS0
  have hsq_le : ∫ x in Ioi t, (survivalFun μ x / survivalFun μ t) ^ 2 ≤ meanResidualLife μ t := by
    rw [meanResidualLife_def, ← integral_div]
    refine setIntegral_mono_on (integrableOn_U_sq_Ioi hint (hsupp t))
      ((integrableOn_survivalFun_Ioi hint t).div_const _) measurableSet_Ioi fun x hx ↦ ?_
    rw [sq]; exact mul_le_of_le_one_right (div_nonneg (survivalFun_nonneg μ x) (hsupp t).le)
      ((div_le_one (hsupp t)).mpr (antitone_survivalFun μ (mem_Ioi.mp hx).le))
  exact hsq_le.trans (dcre_ge_meanResidualLife_of_isIMRL ht (fun x _ ↦ hsupp x) hint hdcre)

/-- Corollary 5 (`ArXiv.tex` L867), cumulative residual entropy form:
`∫ x in Set.Ioi 0, (survivalFun μ x) ^ 2 ≤ cre μ`. -/
theorem cre_ge_integral_sq_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsDFR μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, (survivalFun μ x) ^ 2 ≤ cre μ := by
  have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  simpa only [hS0, div_one, dcre_zero_eq_cre hS0] using dcre_ge_integral_sq_of_isDFR hint
    (by linarith) le_rfl (by simpa only [hS0, div_one] using hcre)

/-- Cumulative residual extropy (CRJ, Remark 6(ii), `ArXiv.tex` L875):
$\mathrm{CRJ}(X) = -\frac{1}{2} \int_0^\infty (\overline{F}_X(x))^2\,dx$. -/
noncomputable def crj (μ : Measure ℝ) : ℝ := -(1 / 2) * ∫ x in Set.Ioi 0, (survivalFun μ x) ^ 2

/-- Definitional expansion of `crj`. -/
theorem crj_def (μ : Measure ℝ) :
    crj μ = -(1 / 2) * ∫ x in Set.Ioi 0, (survivalFun μ x) ^ 2 := by rfl

/-- Remark 6(ii) (`ArXiv.tex` L877): `-2 * crj μ ≤ cre μ`. -/
theorem cre_ge_neg_two_mul_crj {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsDFR μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hcre : IntegrableOn (fun x ↦ Real.negMulLog (survivalFun μ x)) (Set.Ioi 0)) :
    -2 * crj μ ≤ cre μ := by
  rw [crj_def, show -2 * (-(1 / 2) * ∫ x in Ioi 0, (survivalFun μ x) ^ 2) =
      ∫ x in Ioi 0, (survivalFun μ x) ^ 2 by ring]
  exact cre_ge_integral_sq_of_isDFR h0 hint hcre

/-- Remark 6(i) pointwise integrand equivalence (`ArXiv.tex` L872): where `0 < survivalFun μ x`,
`(survivalFun μ x)^2 ≥ survivalFun μ x * cdf μ x ↔ cdf μ x ≤ 1 / 2`. Note that the paper's
global claim comparing the constant integrals $L_C$ and $L_R$ at $x \le (\ge) x_m$ is false
(see `erratum_remark6_global_comparison` in `Errata.lean` and `README.md`
`## Formalization Notes`). -/
theorem survivalFun_sq_ge_survivalFun_mul_cdf_iff {μ : Measure ℝ} {x : ℝ}
    (hx : 0 < survivalFun μ x) :
    survivalFun μ x * cdf μ x ≤ (survivalFun μ x) ^ 2 ↔ cdf μ x ≤ 1 / 2 := by
  rw [sq, mul_le_mul_iff_right₀ hx, survivalFun_def]; constructor <;> intro h <;> linarith

/-- Remark 6(i), reverse pointwise integrand equivalence (`ArXiv.tex` L872): where
`0 < survivalFun μ x`, `(survivalFun μ x)^2 ≤ survivalFun μ x * cdf μ x ↔ 1 / 2 ≤ cdf μ x`.
See `erratum_remark6_global_comparison` (`Errata.lean`) for why the global $L_C$ vs $L_R$ claim
fails. -/
theorem survivalFun_sq_le_survivalFun_mul_cdf_iff {μ : Measure ℝ} {x : ℝ}
    (hx : 0 < survivalFun μ x) :
    (survivalFun μ x) ^ 2 ≤ survivalFun μ x * cdf μ x ↔ 1 / 2 ≤ cdf μ x := by
  rw [sq, mul_le_mul_iff_right₀ hx, survivalFun_def]; constructor <;> intro h <;> linarith

end RelevationAndDFRLowerBounds

/-! ### Entropy lower bound (Proposition 5) -/

section EntropyLowerBound

/-- Doubly truncated differential entropy $S(X; \tau_1, \tau_2)$ (`ArXiv.tex` eq (4)). -/
noncomputable def intervalEntropy (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ : ℝ) : ℝ :=
  ∫ x in Set.Ioc τ₁ τ₂, Real.negMulLog (f x / (survivalFun μ τ₁ - survivalFun μ τ₂))

/-- Definitional expansion of `intervalEntropy`. -/
theorem intervalEntropy_def (μ : Measure ℝ) (f : ℝ → ℝ) (τ₁ τ₂ : ℝ) :
    intervalEntropy μ f τ₁ τ₂ =
      ∫ x in Set.Ioc τ₁ τ₂, Real.negMulLog (f x / (survivalFun μ τ₁ - survivalFun μ τ₂)) := by
  rfl

/-- Universal constant $C = \exp(\int_0^1 \ln(u |\ln u|)\,du)$ from Prop 5 (`ArXiv.tex` eq (32)).
-/
noncomputable def crieLowerConst : ℝ :=
  Real.exp (∫ u in Set.Ioc (0 : ℝ) 1, Real.log (u * |Real.log u|))

/-- Definitional expansion of `crieLowerConst`. -/
theorem crieLowerConst_def :
    crieLowerConst = Real.exp (∫ u in Set.Ioc (0 : ℝ) 1, Real.log (u * |Real.log u|)) := by rfl

/-- Positivity of `crieLowerConst`. -/
theorem crieLowerConst_pos : 0 < crieLowerConst := Real.exp_pos _

/-- For an atomless probability law `μ` and `(τ₁, τ₂) ∈ intervalDomain μ`, `0 < crie μ τ₁ τ₂`. -/
theorem crie_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) : 0 < crie μ τ₁ τ₂ := by
  have hD := survivalFun_sub_pos_of_mem_intervalDomain h
  let U : ℝ → ℝ := fun x ↦
    (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)
  have hcU : Continuous U :=
    ((continuous_survivalFun_of_noAtoms μ).sub continuous_const).div_const _
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Ioo'
    (lt_of_mem_intervalDomain h).le hcU.continuousOn
    (by rw [show U τ₂ = 0 by simp [U], show U τ₁ = 1 from div_self hD.ne']
        constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo (U τ₂) (U τ₁))
  have hφc : 0 < Real.negMulLog (U c) := by
    rw [hc_eq, Real.negMulLog_def]; dsimp; rw [one_div, Real.log_inv]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  rw [crie_def]; refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem
    measurableSet_Ioc fun x hx ↦ Real.negMulLog_nonneg (ratio_mem_Icc h ⟨hx.1.le, hx.2⟩).1
      (ratio_mem_Icc h ⟨hx.1.le, hx.2⟩).2) (integrableOn_crie_integrand h)).mpr ?_
  exact ((isOpen_Ioo.inter (isOpen_Ioi.preimage (Real.continuous_negMulLog.comp hcU))).measure_pos
    volume ⟨c, hc_mem, hφc⟩).trans_le
    (measure_mono fun x hx ↦ ⟨(mem_Ioi.mp hx.2).ne', Ioo_subset_Ioc_self hx.1⟩)

/-- Proposition 5 lower bound (`ArXiv.tex` eq (32)):
`crieLowerConst * Real.exp (intervalEntropy μ f τ₁ τ₂) ≤ crie μ τ₁ τ₂`. -/
theorem crieLowerConst_mul_exp_intervalEntropy_le_crie {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hint_S : IntegrableOn (fun x ↦
        Real.negMulLog (f x / (survivalFun μ τ₁ - survivalFun μ τ₂))) (Set.Ioc τ₁ τ₂)) :
    crieLowerConst * Real.exp (intervalEntropy μ f τ₁ τ₂) ≤ crie μ τ₁ τ₂ := by
  have := nullSingletonClass_of_eq_withDensity hμ; set D := survivalFun μ τ₁ - survivalFun μ τ₂
  have hD := survivalFun_sub_pos_of_mem_intervalDomain h; have hH := crie_pos h
  have hif := integrable_of_eq_withDensity hμ hfm hfnn
  let U : ℝ → ℝ := fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / D
  let p : ℝ → ℝ := fun x ↦ f x / D; let q : ℝ → ℝ := fun x ↦ Real.negMulLog (U x) / crie μ τ₁ τ₂
  let g : ℝ → ℝ := fun u ↦ Real.log (u * |Real.log u|); let ρ : ℝ → ℝ := (Ioc τ₁ τ₂).indicator p
  have hUm : Measurable U := ((measurable_survivalFun μ).sub_const _).div_const D
  have hgm : Measurable g := Real.measurable_log.comp
    (measurable_id.mul (continuous_abs.measurable.comp Real.measurable_log))
  have hρm : AEMeasurable ρ := (hfm.div_const D).indicator measurableSet_Ioc
  have hρnn : 0 ≤ᵐ[volume] ρ :=
    hfnn.mono fun x hx ↦ indicator_nonneg (fun _ _ ↦ div_nonneg hx hD.le) x
  have hμIoc : μ (Ioc τ₁ τ₂) = ENNReal.ofReal D := by
    rw [← measure_cdf μ, StieltjesFunction.measure_Ioc]; congr 1; simp [D, survivalFun_def]
  have htrunc_eq :
      truncIntervalMeasure μ τ₁ τ₂ = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by
    ext s hs; rw [truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc, hμIoc,
      hμ, withDensity_apply _ (measurableSet_Ioc.inter hs), withDensity_apply _ hs,
      ← ENNReal.ofReal_inv_of_pos hD, ← lintegral_indicator hs,
      ← lintegral_indicator (measurableSet_Ioc.inter hs),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_; by_cases h1 : x ∈ Ioc τ₁ τ₂ <;> by_cases h2 : x ∈ s <;>
      simp [ρ, p, D, h1, h2, div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr hD.le), mul_comm]
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) 1) := by
    have hlog1 := intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)
    have hbd : IntegrableOn (fun u : ℝ ↦ -Real.log u - Real.log (1 - u)) (Ioo 0 1) :=
      (hlog1.1.neg.sub (by simpa using (hlog1.comp_sub_left 1).2)).mono_set Ioo_subset_Ioc_self
    refine IntegrableOn.congr_set_ae (hbd.mono' hgm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)) Ioo_ae_eq_Ioc.symm
    have hm : u * |Real.log u| = Real.negMulLog u := by
      rw [abs_of_neg (Real.log_neg hu.1 hu.2), Real.negMulLog_def]; dsimp; ring
    have hpos1 : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
    have hle0 : g u ≤ 0 := (Real.log_le_log (hpos1.trans_le (hm ▸ (negMulLog_bounds hu.1.le).1))
      (hm ▸ ((negMulLog_bounds hu.1.le).2.trans (by linarith [hu.1])))).trans_eq Real.log_one
    have hge : Real.log u + Real.log (1 - u) ≤ g u := by
      rw [← Real.log_mul hu.1.ne' (sub_pos.mpr hu.2).ne']
      exact Real.log_le_log hpos1 (hm ▸ (negMulLog_bounds hu.1.le).1)
    rw [Real.norm_eq_abs, abs_of_nonpos hle0]; linarith
  have hunif := hasLaw_trunc_survival_ratio_uniform h
  have hgu_int : Integrable (fun x ↦ g (U x)) (truncIntervalMeasure μ τ₁ τ₂) :=
    (integrable_map_measure hgm.aestronglyMeasurable hUm.aemeasurable).mp
      (hunif.map_eq.symm ▸ integrable_uniformMeasure hg_int)
  have hp_g_int : IntegrableOn (fun x ↦ p x * g (U x)) (Ioc τ₁ τ₂) := by
    refine (integrable_indicator_iff measurableSet_Ioc).mp ?_
    convert (integrable_withDensity_ofReal_iff hρm hρnn).mp (htrunc_eq ▸ hgu_int) using 1
    ext x; by_cases hx : x ∈ Ioc τ₁ τ₂ <;> simp [ρ, hx, smul_eq_mul]
  have hp_g_eq : ∫ x in Ioc τ₁ τ₂, p x * g (U x) = ∫ u in Ioc (0 : ℝ) 1, g u := by
    have h1 : ∫ x in Ioc τ₁ τ₂, p x * g (U x) = ∫ x, g (U x) ∂(truncIntervalMeasure μ τ₁ τ₂) := by
      rw [htrunc_eq, integral_withDensity_ofReal hρm hρnn, ← integral_indicator measurableSet_Ioc]
      congr 1; ext x; by_cases hx : x ∈ Ioc τ₁ τ₂ <;> simp [ρ, hx]
    rw [h1, ← integral_map hUm.aemeasurable hgm.aestronglyMeasurable, hunif.map_eq,
      integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one]
  have hU_oo : ∀ᵐ x ∂(volume.restrict (Ioc τ₁ τ₂)), U x ∉ Ioo 0 1 → p x = 0 := by
    have h0 := ae_iff.mp (ae_mem_Ioo_of_hasLaw_uniform01 hUm hunif)
    rw [htrunc_eq, show {x | U x ∉ Ioo 0 1} = (U ⁻¹' Ioo 0 1)ᶜ from rfl,
      withDensity_apply _ (measurableSet_Ioo.preimage hUm).compl] at h0
    have h0' : ∫⁻ a in (U ⁻¹' Ioo 0 1)ᶜ, (ENNReal.ofReal ∘ ρ) a = 0 := h0
    rw [setLIntegral_eq_zero_iff' (measurableSet_Ioo.preimage hUm).compl
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hρm.restrict)] at h0'
    filter_upwards [ae_restrict_of_ae hfnn, ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae h0'] with x hfx hx h0x hx_out
    have hρ0 := h0x hx_out
    simp only [ρ, indicator_of_mem hx, comp_apply, ENNReal.ofReal_eq_zero] at hρ0
    exact le_antisymm hρ0 (div_nonneg hfx hD.le)
  have hp_int : IntegrableOn p (Ioc τ₁ τ₂) := (hif.div_const D).integrableOn
  have hpt : ∀ᵐ x ∂(volume.restrict (Ioc τ₁ τ₂)),
      p x - q x ≤ -Real.negMulLog (p x) - p x * g (U x) + p x * Real.log (crie μ τ₁ τ₂) := by
    filter_upwards [ae_restrict_of_ae hfnn, ae_restrict_mem measurableSet_Ioc, hU_oo]
      with x hfx hx hU_out
    obtain ⟨hu0, hu1⟩ := ratio_mem_Icc h ⟨hx.1.le, hx.2⟩
    have hpx0 : 0 ≤ p x := div_nonneg hfx hD.le
    have hqx0 : 0 ≤ q x := div_nonneg (Real.negMulLog_nonneg hu0 hu1) hH.le
    rcases hpx0.eq_or_lt with h0 | hpx_pos; · simp [← h0, hqx0]
    · have hU_mem : U x ∈ Ioo 0 1 := by_contra fun hn ↦ hpx_pos.ne' (hU_out hn)
      have hneg_pos : 0 < Real.negMulLog (U x) := by
        rw [Real.negMulLog_def]; dsimp
        nlinarith [hU_mem.1, neg_pos.mpr (Real.log_neg hU_mem.1 hU_mem.2)]
      have hkl := sub_le_mul_log_div hpx_pos (div_pos hneg_pos hH)
      have hlogq : Real.log (q x) = g (U x) - Real.log (crie μ τ₁ τ₂) := by
        dsimp [q, g]; rw [Real.log_div hneg_pos.ne' hH.ne', Real.negMulLog_def]; dsimp
        rw [abs_of_neg (Real.log_neg hU_mem.1 hU_mem.2)]; congr 2; ring
      rw [Real.log_div hpx_pos.ne' (div_pos hneg_pos hH).ne', hlogq, mul_sub] at hkl
      rw [Real.negMulLog_def]; dsimp; linarith
  have hq_int : IntegrableOn q (Ioc τ₁ τ₂) := (integrableOn_crie_integrand h).div_const _
  change IntegrableOn (fun x ↦ Real.negMulLog (p x)) (Ioc τ₁ τ₂) at hint_S
  have hm := setIntegral_mono_ae_restrict (hp_int.sub hq_int)
    ((hint_S.neg.sub hp_g_int).add (hp_int.mul_const _)) hpt
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hm
  have hp1 : ∫ x in Ioc τ₁ τ₂, p x = 1 := by
    have := isProbabilityMeasure_truncIntervalMeasure h
    have hi := integral_truncIntervalMeasure_eq_density (φ := fun _ ↦ (1 : ℝ)) hμ hfm hfnn h
    simp only [integral_const, probReal_univ, one_smul, one_mul] at hi
    rw [show p = fun x ↦ f x / D from rfl, integral_div, ← hi]
  have hq1 : ∫ x in Ioc τ₁ τ₂, q x = 1 := by
    dsimp [q]; rw [integral_div, ← crie_def, div_self hH.ne']
  rw [integral_sub hp_int hq_int, hp1, hq1, sub_self,
    integral_add (f := fun x ↦ -Real.negMulLog (p x) - p x * g (U x))
      (g := fun x ↦ p x * Real.log (crie μ τ₁ τ₂)) (hint_S.neg.sub hp_g_int) (hp_int.mul_const _),
    integral_sub (f := fun x ↦ -Real.negMulLog (p x)) (g := fun x ↦ p x * g (U x))
      hint_S.neg hp_g_int, integral_neg (f := fun x ↦ Real.negMulLog (p x)),
    integral_mul_const (f := p) (Real.log (crie μ τ₁ τ₂)), hp1, one_mul, hp_g_eq,
    ← intervalEntropy_def] at hm
  simpa only [crieLowerConst_def, Real.exp_add, Real.exp_log hH] using Real.exp_le_exp.mpr
    (by linarith :
      (∫ u in Ioc (0 : ℝ) 1, g u) + intervalEntropy μ f τ₁ τ₂ ≤ Real.log (crie μ τ₁ τ₂))

end EntropyLowerBound

end Papers.arxiv_2603_16037
