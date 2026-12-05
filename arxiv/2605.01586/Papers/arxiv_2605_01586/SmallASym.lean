module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Devroye, Joe R. Hill, "The Pearson IV
   distribution: Random variate generation and applications", arXiv:2605.01586,
   https://arxiv.org/abs/2605.01586. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2605_01586.Basic
public import Papers.arxiv_2605_01586.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Small-`a` Symmetrization, Folded Density, and Kernel Reconstruction (§9)

Formalizes the symmetrized density `g(x)`, folded density `η(z)` on `(0, π / 2)`, Markov kernel
reconstruction of `pearsonIVLaw a s` (`reconstruct_pearsonIVLaw`), and general rejection / quantile
density lemmas for Section 9 of Luc Devroye and Joe R. Hill (`arXiv:2605.01586`), under standard
Lean axioms.
-/

public section

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2605_01586

open MeasureTheory ProbabilityTheory Real Set Filter

/-! ### 3. Symmetrization, Folded Density, and Algorithm 5 (§9, `main.tex:984-1096`) -/

section Section9

/-- Symmetrized Pearson IV density `g(x) = (f(x) + f(-x)) / 2` on `ℝ` (`main.tex:990`). -/
def symmetrizedDensity (a s x : ℝ) : ℝ :=
  (pearsonIVDensity a s x + pearsonIVDensity a s (-x)) / 2

/-- Definitional unfolding of `symmetrizedDensity`. -/
theorem symmetrizedDensity_def (a s x : ℝ) :
    symmetrizedDensity a s x = (pearsonIVDensity a s x + pearsonIVDensity a s (-x)) / 2 := by
  rw [symmetrizedDensity]

/-- Average representation of `symmetrizedDensity` (`main.tex:990`). -/
theorem symmetrizedDensity_eq_average (a s x : ℝ) :
    symmetrizedDensity a s x = (pearsonIVDensity a s x + pearsonIVDensity a s (-x)) / 2 :=
  symmetrizedDensity_def a s x

/-- Closed-form hyperbolic cosine representation of `symmetrizedDensity` for `1 / 2 < a`
(`main.tex:990`). -/
theorem symmetrizedDensity_eq {a : ℝ} (ha : 1 / 2 < a) (s x : ℝ) :
    symmetrizedDensity a s x =
      pearsonIVGamma a s * Real.cosh (s * Real.arctan x) / (1 + x ^ 2) ^ a := by
  rw [symmetrizedDensity_def, pearsonIVDensity_of_gt ha s x, pearsonIVDensity_of_gt ha s (-x),
    Real.arctan_neg, mul_neg, neg_sq, Real.cosh_eq]; ring

/-- Symmetrized arctan-mapped density `(h(y) + h(-y)) / 2` (`main.tex:995`). -/
def symmetrizedArctanDensity (a s y : ℝ) : ℝ :=
  (arctanPearsonIVPDFReal a s y + arctanPearsonIVPDFReal a s (-y)) / 2

/-- Definitional unfolding of `symmetrizedArctanDensity`. -/
theorem symmetrizedArctanDensity_def (a s y : ℝ) :
    symmetrizedArctanDensity a s y =
      (arctanPearsonIVPDFReal a s y + arctanPearsonIVPDFReal a s (-y)) / 2 := by
  rw [symmetrizedArctanDensity]

/-- Average representation of `symmetrizedArctanDensity` (`main.tex:995`). -/
theorem symmetrizedArctanDensity_eq_average (a s y : ℝ) :
    symmetrizedArctanDensity a s y =
      (arctanPearsonIVPDFReal a s y + arctanPearsonIVPDFReal a s (-y)) / 2 :=
  symmetrizedArctanDensity_def a s y

/-- Probability measure on `(0, π / 2)` with density `smallASymPDFReal a s` (`main.tex:1000`). -/
def smallASymMeasure (a s : ℝ) : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (smallASymPDFReal a s z))

/-- Definitional unfolding of `smallASymMeasure`. -/
theorem smallASymMeasure_def (a s : ℝ) :
    smallASymMeasure a s =
      volume.withDensity (fun z ↦ ENNReal.ofReal (smallASymPDFReal a s z)) := by
  rw [smallASymMeasure]

private lemma smallASymPDFReal_eq_two_mul_symArctan {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 (Real.pi / 2)) :
    smallASymPDFReal a s z = 2 * symmetrizedArctanDensity a s (Real.pi / 2 - z) := by
  have hy : |Real.pi / 2 - z| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨by linarith [hz.2, Real.pi_pos], by linarith [hz.1]⟩
  rw [smallASymPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hz⟩ h,
    symmetrizedArctanDensity_def]
  change _ = 2 * ((ProbabilityTheory.pearsonIVArctanPDFReal a s (Real.pi / 2 - z) +
    ProbabilityTheory.pearsonIVArctanPDFReal a s (-(Real.pi / 2 - z))) / 2)
  rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha s hy,
    ProbabilityTheory.pearsonIVArctanPDFReal_of_mem ha s (by rwa [abs_neg]),
    mul_neg, Real.cos_neg, Real.cos_pi_div_two_sub, Real.cosh_eq]
  have hsin : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
  rw [← Real.rpow_natCast (Real.sin z) 2, ← Real.rpow_mul hsin.le]; norm_num; ring

private lemma integrable_symmetrizedArctanDensity (a s : ℝ) :
    Integrable (symmetrizedArctanDensity a s) := by
  have h1 := ProbabilityTheory.integrable_pearsonIVArctanPDFReal a s
  exact ((h1.add h1.comp_neg).div_const 2).congr
    (ae_of_all _ fun y ↦ (symmetrizedArctanDensity_def a s y).symm)

/-- Nonnegativity of `smallASymPDFReal` (`main.tex:1000`). -/
theorem smallASymPDFReal_nonneg (a s z : ℝ) : 0 ≤ smallASymPDFReal a s z := by
  rw [smallASymPDFReal_def]; split_ifs with h
  · have hsin : 0 < Real.sin z :=
      Real.sin_pos_of_pos_of_lt_pi h.2.1 (by linarith [h.2.2, Real.pi_pos])
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (ProbabilityTheory.pearsonIVConst_nonneg a s)) (Real.cosh_pos _).le)
      (Real.rpow_nonneg hsin.le _)
  · exact le_rfl

/-- Measurability of `smallASymPDFReal` (`main.tex:1000`). -/
theorem measurable_smallASymPDFReal (a s : ℝ) : Measurable (smallASymPDFReal a s) := by
  by_cases ha : 1 / 2 < a
  · have heq : smallASymPDFReal a s = (Set.Ioo 0 (Real.pi / 2)).indicator (fun z ↦
        2 * pearsonIVGamma a s * Real.cosh (s * (Real.pi / 2 - z)) *
          Real.sin z ^ (2 * (a - 1))) := funext fun z ↦ by
      rw [smallASymPDFReal_def]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
      · rw [Set.indicator_of_mem hz, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hz⟩ h]
      · rw [Set.indicator_of_notMem hz, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz]
    rw [heq]; refine Measurable.indicator ?_ measurableSet_Ioo; fun_prop
  · have hzero : smallASymPDFReal a s = fun _ ↦ 0 := funext fun z ↦ by
      rw [smallASymPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha]
    rw [hzero]; exact measurable_const

/-- Integrability of `smallASymPDFReal` over `ℝ` (`main.tex:1000`). -/
theorem integrable_smallASymPDFReal (a s : ℝ) : Integrable (smallASymPDFReal a s) := by
  by_cases ha : 1 / 2 < a
  · have heq : smallASymPDFReal a s = (Set.Ioo 0 (Real.pi / 2)).indicator
        (fun z ↦ 2 * symmetrizedArctanDensity a s (Real.pi / 2 - z)) := funext fun z ↦ by
      by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
      · rw [Set.indicator_of_mem hz, smallASymPDFReal_eq_two_mul_symArctan ha s hz]
      · rw [Set.indicator_of_notMem hz, smallASymPDFReal_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz]
    rw [heq]
    exact (((integrable_symmetrizedArctanDensity a s).comp_sub_left
      (Real.pi / 2)).const_mul 2).indicator measurableSet_Ioo
  · have hzero : smallASymPDFReal a s = 0 := funext fun z ↦ by
      rw [smallASymPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha]; rfl
    rw [hzero]; exact integrable_zero _ _ _

/-- Normalization `∫ z, smallASymPDFReal a s z = 1` for `1 / 2 < a` (`main.tex:1000`). -/
theorem integral_smallASymPDFReal_eq_one {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    ∫ z, smallASymPDFReal a s z = 1 := by
  have heq : smallASymPDFReal a s = (Set.Ioo 0 (Real.pi / 2)).indicator
      (fun z ↦ 2 * symmetrizedArctanDensity a s (Real.pi / 2 - z)) := funext fun z ↦ by
    by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz, smallASymPDFReal_eq_two_mul_symArctan ha s hz]
    · rw [Set.indicator_of_notMem hz, smallASymPDFReal_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz]
  have hsym_int := integrable_symmetrizedArctanDensity a s
  have hsym_even : ∀ y, symmetrizedArctanDensity a s (-y) = symmetrizedArctanDensity a s y :=
    fun y ↦ by rw [symmetrizedArctanDensity_def, symmetrizedArctanDensity_def, neg_neg, add_comm]
  have hsym_tot : ∫ y, symmetrizedArctanDensity a s y = 1 := by
    have h1 := ProbabilityTheory.integrable_pearsonIVArctanPDFReal a s
    have hi1 := ProbabilityTheory.integral_pearsonIVArctanPDFReal ha s
    calc ∫ y, symmetrizedArctanDensity a s y
        = ∫ y, (ProbabilityTheory.pearsonIVArctanPDFReal a s y +
            ProbabilityTheory.pearsonIVArctanPDFReal a s (-y)) / 2 :=
          integral_congr_ae (ae_of_all _ fun y ↦ symmetrizedArctanDensity_def a s y)
      _ = ((∫ y, ProbabilityTheory.pearsonIVArctanPDFReal a s y) +
            ∫ y, ProbabilityTheory.pearsonIVArctanPDFReal a s (-y)) / 2 := by
          rw [integral_div, integral_add h1 h1.comp_neg]
      _ = (1 + 1) / 2 := by
          rw [MeasureTheory.integral_neg_eq_self
            (ProbabilityTheory.pearsonIVArctanPDFReal a s) volume, hi1]
      _ = 1 := by norm_num
  have hsym_supp : ∫ y, symmetrizedArctanDensity a s y =
      ∫ y in (-Real.pi / 2)..(Real.pi / 2), symmetrizedArctanDensity a s y := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show volume {y : ℝ | ¬ y ≠ -Real.pi / 2} = 0 by simp)] with y hy
    by_cases hym : y ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2)
    · rw [Set.indicator_of_mem hym]
    · rw [Set.indicator_of_notMem hym]
      have hnot : ¬ |y| ≤ Real.pi / 2 := fun habs ↦
        hym ⟨lt_of_le_of_ne (by linarith [(abs_le.mp habs).1]) (Ne.symm hy), (abs_le.mp habs).2⟩
      rw [symmetrizedArctanDensity_def]
      change (ProbabilityTheory.pearsonIVArctanPDFReal a s y +
        ProbabilityTheory.pearsonIVArctanPDFReal a s (-y)) / 2 = 0
      rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hnot h.2),
        ProbabilityTheory.pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hnot (abs_neg y ▸ h.2))]
      norm_num
  have hsplit : ∫ y in (-Real.pi / 2)..(Real.pi / 2), symmetrizedArctanDensity a s y =
      2 * ∫ y in (0 : ℝ)..(Real.pi / 2), symmetrizedArctanDensity a s y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) hsym_int.intervalIntegrable
      hsym_int.intervalIntegrable]
    have h := intervalIntegral.integral_comp_neg (f := symmetrizedArctanDensity a s)
      (a := -Real.pi / 2) (b := 0)
    simp only [neg_zero, show -(-Real.pi / 2) = Real.pi / 2 by ring, hsym_even] at h
    linarith
  rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (symmetrizedArctanDensity a s) (Real.pi / 2),
    sub_self, sub_zero, ← hsplit, ← hsym_supp, hsym_tot]

/-- `smallASymMeasure a s` is a probability measure for `1 / 2 < a` (`main.tex:1000`). -/
theorem isProbabilityMeasure_smallASymMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    IsProbabilityMeasure (smallASymMeasure a s) :=
  ⟨by rw [smallASymMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_smallASymPDFReal a s)
      (ae_of_all _ (smallASymPDFReal_nonneg a s)),
    integral_smallASymPDFReal_eq_one ha s, ENNReal.ofReal_one]⟩

/-- Monotonicity of `η(z)` on `(0, π / 2)` for `1 / 2 < a ≤ 1` and `0 ≤ s` (`main.tex:1005`). -/
theorem antitoneOn_smallASymPDFReal {a : ℝ} (ha : 1 / 2 < a) (ha1 : a ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    AntitoneOn (smallASymPDFReal a s) (Set.Ioo 0 (Real.pi / 2)) := by
  intro z₁ hz₁ z₂ hz₂ hle
  rw [smallASymPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hz₂⟩ h,
    smallASymPDFReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hz₁⟩ h]
  have hsin1 : 0 < Real.sin z₁ :=
    Real.sin_pos_of_pos_of_lt_pi hz₁.1 (by linarith [hz₁.2, Real.pi_pos])
  have hsin_le : Real.sin z₁ ≤ Real.sin z₂ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hz₁.1, Real.pi_pos]) hz₂.2.le hle
  have hrpow := Real.rpow_le_rpow_of_nonpos hsin1 hsin_le (by linarith : 2 * (a - 1) ≤ 0)
  have hcosh : Real.cosh (s * (Real.pi / 2 - z₂)) ≤ Real.cosh (s * (Real.pi / 2 - z₁)) := by
    have h1 : 0 ≤ s * (Real.pi / 2 - z₂) := mul_nonneg hs (by linarith [hz₂.2])
    have h2 : s * (Real.pi / 2 - z₂) ≤ s * (Real.pi / 2 - z₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hs
    exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2)
  have h2γ : 0 ≤ 2 * pearsonIVGamma a s :=
    mul_nonneg zero_le_two (ProbabilityTheory.pearsonIVConst_nonneg a s)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hcosh h2γ) hrpow
    (Real.rpow_nonneg (hsin1.le.trans hsin_le) _) (mul_nonneg h2γ (Real.cosh_pos _).le)

private lemma measurable_tan : Measurable Real.tan :=
  (show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos) ▸
    Real.continuous_sin.measurable.div Real.continuous_cos.measurable

private lemma measurable_smul_dirac {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : ℝ ↦ f z • Measure.dirac (g z)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heq : (fun z : ℝ ↦ (f z • Measure.dirac (g z)) A) = fun z ↦ f z * A.indicator 1 (g z) :=
    funext fun z ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  rw [heq]; exact hf.mul ((measurable_const.indicator hA).comp hg)

/-- Random-sign tangent reconstruction kernel (`main.tex:1044, 1090-1091`). -/
def symSignArctanKernel : Kernel ℝ ℝ :=
  Kernel.mk (fun z ↦
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.tan (Real.pi / 2 - z)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-Real.tan (Real.pi / 2 - z)))
    (by
      have hg : Measurable (fun z : ℝ ↦ Real.tan (Real.pi / 2 - z)) :=
        measurable_tan.comp (measurable_const.sub measurable_id)
      exact (measurable_smul_dirac measurable_const hg).add
        (measurable_smul_dirac measurable_const hg.neg))

/-- Pointwise evaluation of `symSignArctanKernel`. -/
theorem symSignArctanKernel_apply (z : ℝ) :
    symSignArctanKernel z =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.tan (Real.pi / 2 - z)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-Real.tan (Real.pi / 2 - z)) := by
  rw [symSignArctanKernel]; rfl

instance : IsMarkovKernel symSignArctanKernel := by
  refine ⟨fun z ↦ ⟨?_⟩⟩
  rw [symSignArctanKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]; exact ENNReal.add_halves 1

/-- Skewness sign-flipping kernel `x ↦ p(x) δ_x + p(-x) δ_{-x}` (`main.tex:1049-1055, 1092`). -/
def skewFlipKernel (s : ℝ) : Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦
      ENNReal.ofReal (Real.exp (s * Real.arctan x) /
        (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x))) • Measure.dirac x +
      ENNReal.ofReal (Real.exp (-s * Real.arctan x) /
        (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x))) • Measure.dirac (-x))
    (by
      have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * Real.arctan x) /
          (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x)))) := by fun_prop
      have hm2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-s * Real.arctan x) /
          (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x)))) := by fun_prop
      exact (measurable_smul_dirac hm1 measurable_id).add
        (measurable_smul_dirac hm2 measurable_neg))

/-- Pointwise evaluation of `skewFlipKernel`. -/
theorem skewFlipKernel_apply (s x : ℝ) :
    skewFlipKernel s x =
      ENNReal.ofReal (Real.exp (s * Real.arctan x) /
        (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x))) • Measure.dirac x +
      ENNReal.ofReal (Real.exp (-s * Real.arctan x) /
        (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x))) • Measure.dirac (-x) := by
  rw [skewFlipKernel]; rfl

instance (s : ℝ) : IsMarkovKernel (skewFlipKernel s) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [skewFlipKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ .univ, Measure.dirac_apply' _ .univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
    div_self (by positivity), ENNReal.ofReal_one]

private lemma map_tan_arctanPearsonIVMeasure' {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (arctanPearsonIVMeasure a s).map Real.tan = pearsonIVLaw a s := by
  rw [← map_arctan_pearsonIVLaw ha s,
    Measure.map_map measurable_tan Real.continuous_arctan.measurable,
    show Real.tan ∘ Real.arctan = id from funext Real.tan_arctan, Measure.map_id]

private lemma symSignArctanKernel_comp_smallASymMeasure {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    symSignArctanKernel ∘ₘ smallASymMeasure a s =
      volume.withDensity (fun x ↦ ENNReal.ofReal (symmetrizedDensity a s x)) := by
  ext A hA
  rw [Measure.bind_apply hA symSignArctanKernel.measurable.aemeasurable, smallASymMeasure_def,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_smallASymPDFReal a s).ennreal_ofReal
      (symSignArctanKernel.measurable_coe hA)]
  set B : Set ℝ := Real.tan ⁻¹' A
  have hB : MeasurableSet B := measurable_tan hA
  have hmeas_sym : Measurable (fun y ↦ ENNReal.ofReal (symmetrizedArctanDensity a s y)) := by
    have h1 := ProbabilityTheory.measurable_pearsonIVArctanPDFReal a s
    simp_rw [symmetrizedArctanDensity_def]
    exact ((h1.add (h1.comp measurable_neg)).div_const 2).ennreal_ofReal
  have hhalf_e : ENNReal.ofReal (2 : ℝ)⁻¹ = (1 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, one_div]
  have hterm : ∀ z, ENNReal.ofReal (smallASymPDFReal a s z) * symSignArctanKernel z A =
      (Set.Ioo 0 (Real.pi / 2)).indicator
        (fun z ↦ ENNReal.ofReal (symmetrizedArctanDensity a s (Real.pi / 2 - z)) *
          B.indicator 1 (Real.pi / 2 - z)) z +
      (Set.Ioo 0 (Real.pi / 2)).indicator
        (fun z ↦ ENNReal.ofReal (symmetrizedArctanDensity a s (z - Real.pi / 2)) *
          B.indicator 1 (z - Real.pi / 2)) z := fun z ↦ by
    by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        smallASymPDFReal_eq_two_mul_symArctan ha s hz, symSignArctanKernel_apply,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
      have h2half : ENNReal.ofReal (2 * symmetrizedArctanDensity a s (Real.pi / 2 - z)) *
          (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (symmetrizedArctanDensity a s (Real.pi / 2 - z)) := by
        rw [ENNReal.ofReal_mul zero_le_two, mul_comm (ENNReal.ofReal 2), mul_assoc,
          show (ENNReal.ofReal 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
            rw [ENNReal.ofReal_ofNat, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)],
          mul_one]
      have heven : symmetrizedArctanDensity a s (z - Real.pi / 2) =
          symmetrizedArctanDensity a s (Real.pi / 2 - z) := by
        rw [show z - Real.pi / 2 = -(Real.pi / 2 - z) by ring,
          symmetrizedArctanDensity_def, symmetrizedArctanDensity_def, neg_neg, add_comm]
      have hB2 : A.indicator (1 : ℝ → ℝ≥0∞) (-Real.tan (Real.pi / 2 - z)) =
          B.indicator (1 : ℝ → ℝ≥0∞) (z - Real.pi / 2) := by
        rw [← Real.tan_neg, show -(Real.pi / 2 - z) = z - Real.pi / 2 by ring]; rfl
      rw [mul_add, ← mul_assoc, ← mul_assoc, h2half, heven, hB2]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, add_zero, smallASymPDFReal_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz, ENNReal.ofReal_zero, zero_mul]
  simp_rw [Pi.mul_apply]
  rw [lintegral_congr hterm, lintegral_add_left]
  · have hI1 : ∫⁻ z, (Set.Ioo 0 (Real.pi / 2)).indicator
        (fun z ↦ ENNReal.ofReal (symmetrizedArctanDensity a s (Real.pi / 2 - z)) *
          B.indicator 1 (Real.pi / 2 - z)) z =
        ∫⁻ y in Set.Ioo 0 (Real.pi / 2),
          ENNReal.ofReal (symmetrizedArctanDensity a s y) * B.indicator 1 y := by
      rw [← lintegral_indicator measurableSet_Ioo,
        ← lintegral_sub_left_eq_self (fun y ↦ (Set.Ioo 0 (Real.pi / 2)).indicator
          (fun w ↦ ENNReal.ofReal (symmetrizedArctanDensity a s w) * B.indicator 1 w) y)
        (Real.pi / 2)]
      refine lintegral_congr fun z ↦ ?_
      have hm : Real.pi / 2 - z ∈ Set.Ioo 0 (Real.pi / 2) ↔ z ∈ Set.Ioo 0 (Real.pi / 2) := by
        simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hm.mpr hz)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hm.mp hz)]
    have hI2 : ∫⁻ z, (Set.Ioo 0 (Real.pi / 2)).indicator
        (fun z ↦ ENNReal.ofReal (symmetrizedArctanDensity a s (z - Real.pi / 2)) *
          B.indicator 1 (z - Real.pi / 2)) z =
        ∫⁻ y in Set.Ioo (-Real.pi / 2) 0,
          ENNReal.ofReal (symmetrizedArctanDensity a s y) * B.indicator 1 y := by
      rw [← lintegral_indicator measurableSet_Ioo,
        ← lintegral_add_right_eq_self (fun y ↦ (Set.Ioo (-Real.pi / 2) 0).indicator
          (fun w ↦ ENNReal.ofReal (symmetrizedArctanDensity a s w) * B.indicator 1 w) y)
        (-(Real.pi / 2))]
      refine lintegral_congr fun z ↦ ?_
      have hm : z + -(Real.pi / 2) ∈ Set.Ioo (-Real.pi / 2) 0 ↔ z ∈ Set.Ioo 0 (Real.pi / 2) := by
        simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hm.mpr hz), ← sub_eq_add_neg]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hm.mp hz)]
    rw [hI1, hI2, add_comm, ← lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr
      fun y h1 h2 ↦ by linarith [h1.2, h2.1])]
    have hfull : ∫⁻ y in Set.Ioo (-Real.pi / 2) 0 ∪ Set.Ioo 0 (Real.pi / 2),
        ENNReal.ofReal (symmetrizedArctanDensity a s y) * B.indicator 1 y =
        ∫⁻ y, ENNReal.ofReal (symmetrizedArctanDensity a s y) * B.indicator 1 y := by
      rw [← lintegral_indicator (measurableSet_Ioo.union measurableSet_Ioo)]
      refine lintegral_congr_ae ?_
      have hnull : ∀ᵐ y : ℝ ∂volume, y ∉ ({-Real.pi / 2, (0 : ℝ), Real.pi / 2} : Set ℝ) :=
        ae_iff.mpr <| measure_mono_null (fun _ h ↦ not_not.mp h) <|
          ({-Real.pi / 2, (0 : ℝ), Real.pi / 2} : Set ℝ).toFinite.measure_zero volume
      filter_upwards [hnull] with y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
      by_cases hym : y ∈ Set.Ioo (-Real.pi / 2) 0 ∪ Set.Ioo 0 (Real.pi / 2)
      · rw [Set.indicator_of_mem hym]
      · rw [Set.indicator_of_notMem hym]
        have hnot : ¬ |y| ≤ Real.pi / 2 := fun habs ↦ by
          rcases abs_le.mp habs with ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hy.2.1 with hlt | hgt
          · exact hym (Or.inl ⟨lt_of_le_of_ne (by linarith) (Ne.symm hy.1), hlt⟩)
          · exact hym (Or.inr ⟨hgt, lt_of_le_of_ne h2 hy.2.2⟩)
        rw [symmetrizedArctanDensity_def]
        change 0 = ENNReal.ofReal ((ProbabilityTheory.pearsonIVArctanPDFReal a s y +
          ProbabilityTheory.pearsonIVArctanPDFReal a s (-y)) / 2) * _
        rw [ProbabilityTheory.pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hnot h.2),
          ProbabilityTheory.pearsonIVArctanPDFReal_of_notMem s (fun h ↦ hnot (abs_neg y ▸ h.2))]
        simp
    rw [hfull]
    have hsplit_s : ∀ y, ENNReal.ofReal (symmetrizedArctanDensity a s y) =
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (arctanPearsonIVPDFReal a s y) +
          (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (arctanPearsonIVPDFReal a (-s) y) := fun y ↦ by
      rw [symmetrizedArctanDensity_def, div_eq_inv_mul]
      have hneg_s : arctanPearsonIVPDFReal a s (-y) = arctanPearsonIVPDFReal a (-s) y := by
        change ProbabilityTheory.pearsonIVArctanPDFReal a s (-y) =
          ProbabilityTheory.pearsonIVArctanPDFReal a (-s) y
        rw [ProbabilityTheory.pearsonIVArctanPDFReal_def,
          ProbabilityTheory.pearsonIVArctanPDFReal_def]
        simp only [abs_neg, ProbabilityTheory.pearsonIVConst_neg, mul_neg, neg_mul, Real.cos_neg]
      rw [hneg_s, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (ProbabilityTheory.pearsonIVArctanPDFReal_nonneg _ _ _)
          (ProbabilityTheory.pearsonIVArctanPDFReal_nonneg _ _ _), hhalf_e, mul_add]
    have hms1 : Measurable (fun y ↦ (1 / 2 : ℝ≥0∞) *
        ENNReal.ofReal (arctanPearsonIVPDFReal a s y) * B.indicator 1 y) :=
      ((ProbabilityTheory.measurable_pearsonIVArctanPDFReal a s).ennreal_ofReal.const_mul _).mul
        (measurable_const.indicator hB)
    calc ∫⁻ y, ENNReal.ofReal (symmetrizedArctanDensity a s y) * B.indicator 1 y
        = (1 / 2 : ℝ≥0∞) * arctanPearsonIVMeasure a s B +
          (1 / 2 : ℝ≥0∞) * arctanPearsonIVMeasure a (-s) B := by
          rw [lintegral_congr fun y ↦ by rw [hsplit_s, add_mul], lintegral_add_left hms1]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [show (fun y ↦ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (arctanPearsonIVPDFReal a s y) *
                B.indicator 1 y) = fun y ↦ (1 / 2 : ℝ≥0∞) *
                  B.indicator (fun y ↦ ENNReal.ofReal (arctanPearsonIVPDFReal a s y)) y from
                funext fun y ↦ by by_cases hy : y ∈ B <;> simp [hy],
              lintegral_const_mul _
                ((ProbabilityTheory.measurable_pearsonIVArctanPDFReal a
                  s).ennreal_ofReal.indicator hB),
              lintegral_indicator hB]
            congr 1; change _ = (ProbabilityTheory.pearsonIVArctanMeasure a s) B
            rw [ProbabilityTheory.pearsonIVArctanMeasure_def, withDensity_apply _ hB]
            exact setLIntegral_congr_fun hB fun y _ ↦
              (ProbabilityTheory.pearsonIVArctanPDF_apply a s y).symm
          · rw [show (fun y ↦ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (arctanPearsonIVPDFReal a (-s) y) *
                B.indicator 1 y) = fun y ↦ (1 / 2 : ℝ≥0∞) *
                  B.indicator (fun y ↦ ENNReal.ofReal (arctanPearsonIVPDFReal a (-s) y)) y from
                funext fun y ↦ by by_cases hy : y ∈ B <;> simp [hy],
              lintegral_const_mul _
                ((ProbabilityTheory.measurable_pearsonIVArctanPDFReal a
                  (-s)).ennreal_ofReal.indicator hB),
              lintegral_indicator hB]
            congr 1; change _ = (ProbabilityTheory.pearsonIVArctanMeasure a (-s)) B
            rw [ProbabilityTheory.pearsonIVArctanMeasure_def, withDensity_apply _ hB]
            exact setLIntegral_congr_fun hB fun y _ ↦
              (ProbabilityTheory.pearsonIVArctanPDF_apply a (-s) y).symm
      _ = (1 / 2 : ℝ≥0∞) * pearsonIVLaw a s A + (1 / 2 : ℝ≥0∞) * pearsonIVLaw a (-s) A := by
          rw [← map_tan_arctanPearsonIVMeasure' ha s, ← map_tan_arctanPearsonIVMeasure' ha (-s),
            Measure.map_apply measurable_tan hA, Measure.map_apply measurable_tan hA]
      _ = (volume.withDensity fun x ↦ ENNReal.ofReal (symmetrizedDensity a s x)) A := by
          rw [withDensity_apply _ hA]
          have hlaw : ∀ t, pearsonIVLaw a t A =
              ∫⁻ x in A, ENNReal.ofReal (pearsonIVDensity a t x) := fun t ↦ by
            change ProbabilityTheory.pearsonIVMeasure a t A = _
            rw [ProbabilityTheory.pearsonIVMeasure_def, withDensity_apply _ hA]
            exact setLIntegral_congr_fun hA fun x _ ↦ ProbabilityTheory.pearsonIVPDF_apply a t x
          rw [hlaw s, hlaw (-s),
            ← lintegral_const_mul _
              (ProbabilityTheory.measurable_pearsonIVPDFReal a s).ennreal_ofReal,
            ← lintegral_const_mul _
              (ProbabilityTheory.measurable_pearsonIVPDFReal a (-s)).ennreal_ofReal,
            ← lintegral_add_left
              ((ProbabilityTheory.measurable_pearsonIVPDFReal a s).ennreal_ofReal.const_mul _)]
          refine setLIntegral_congr_fun hA fun x _ ↦ ?_
          have hneg_x : pearsonIVDensity a (-s) x = pearsonIVDensity a s (-x) := by
            change ProbabilityTheory.pearsonIVPDFReal a (-s) x =
              ProbabilityTheory.pearsonIVPDFReal a s (-x)
            rw [ProbabilityTheory.pearsonIVPDFReal_def, ProbabilityTheory.pearsonIVPDFReal_def]
            simp only [ProbabilityTheory.pearsonIVConst_neg, Real.arctan_neg, mul_neg, neg_mul,
              neg_sq]
          rw [symmetrizedDensity_def, div_eq_inv_mul, ← hneg_x, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (ProbabilityTheory.pearsonIVPDFReal_nonneg _ _ _)
              (ProbabilityTheory.pearsonIVPDFReal_nonneg _ _ _), hhalf_e, mul_add]
  · exact ((hmeas_sym.comp (measurable_const.sub measurable_id)).mul
      ((measurable_const.indicator hB).comp (measurable_const.sub measurable_id))).indicator
      measurableSet_Ioo

/-- Exact kernel reconstruction of `pearsonIVLaw a s` from `smallASymMeasure a s`
(`main.tex:1043-1055, 1090-1094`). -/
theorem reconstruct_pearsonIVLaw {a : ℝ} (ha : 1 / 2 < a) (s : ℝ) :
    (skewFlipKernel s ∘ₘ (symSignArctanKernel ∘ₘ smallASymMeasure a s)) = pearsonIVLaw a s := by
  rw [symSignArctanKernel_comp_smallASymMeasure ha s]
  ext A hA
  have hmeas_g : Measurable (fun x ↦ ENNReal.ofReal (symmetrizedDensity a s x)) := by
    have h1 := ProbabilityTheory.measurable_pearsonIVPDFReal a s
    simp_rw [symmetrizedDensity_def]
    exact ((h1.add (h1.comp measurable_neg)).div_const 2).ennreal_ofReal
  rw [Measure.bind_apply hA (skewFlipKernel s).measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul volume hmeas_g ((skewFlipKernel s).measurable_coe hA)]
  have hsplit : ∀ x, ENNReal.ofReal (symmetrizedDensity a s x) * skewFlipKernel s x A =
      ENNReal.ofReal (pearsonIVDensity a s x / 2) * A.indicator 1 x +
        ENNReal.ofReal (pearsonIVDensity a s (-x) / 2) * A.indicator 1 (-x) := fun x ↦ by
    rw [skewFlipKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
    have hg_nn : 0 ≤ symmetrizedDensity a s x := by
      rw [symmetrizedDensity_def]
      exact div_nonneg (add_nonneg (ProbabilityTheory.pearsonIVPDFReal_nonneg _ _ _)
        (ProbabilityTheory.pearsonIVPDFReal_nonneg _ _ _)) zero_le_two
    have hden_pos : 0 < Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x) := by
      positivity
    have h1 : symmetrizedDensity a s x * (Real.exp (s * Real.arctan x) /
        (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x))) =
        pearsonIVDensity a s x / 2 := by
      rw [symmetrizedDensity_eq ha s x, pearsonIVDensity_of_gt ha s x, Real.cosh_eq]
      field_simp [hden_pos.ne']
    have h2 : symmetrizedDensity a s x * (Real.exp (-s * Real.arctan x) /
        (Real.exp (s * Real.arctan x) + Real.exp (-s * Real.arctan x))) =
        pearsonIVDensity a s (-x) / 2 := by
      rw [symmetrizedDensity_eq ha s x, pearsonIVDensity_of_gt ha s (-x),
        Real.arctan_neg, mul_neg, neg_sq, Real.cosh_eq]
      field_simp [hden_pos.ne']
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hg_nn, ← ENNReal.ofReal_mul hg_nn,
      h1, h2]
  have hm_f : Measurable (fun x ↦ ENNReal.ofReal (pearsonIVDensity a s x / 2) * A.indicator 1 x) :=
    (((ProbabilityTheory.measurable_pearsonIVPDFReal a s).div_const 2).ennreal_ofReal).mul
      (measurable_const.indicator hA)
  calc ∫⁻ x, ENNReal.ofReal (symmetrizedDensity a s x) * skewFlipKernel s x A
      = (∫⁻ x, ENNReal.ofReal (pearsonIVDensity a s x / 2) * A.indicator 1 x) +
        ∫⁻ x, ENNReal.ofReal (pearsonIVDensity a s (-x) / 2) * A.indicator 1 (-x) := by
        rw [lintegral_congr hsplit, lintegral_add_left hm_f]
    _ = (∫⁻ x, ENNReal.ofReal (pearsonIVDensity a s x / 2) * A.indicator 1 x) +
        ∫⁻ x, ENNReal.ofReal (pearsonIVDensity a s x / 2) * A.indicator 1 x := by
        congr 1
        exact lintegral_neg_eq_self (fun x ↦ ENNReal.ofReal (pearsonIVDensity a s x / 2) *
          A.indicator 1 x)
    _ = ∫⁻ x, ENNReal.ofReal (pearsonIVDensity a s x) * A.indicator 1 x := by
        rw [← lintegral_add_left hm_f]
        refine lintegral_congr fun x ↦ ?_
        rw [← add_mul, ← ENNReal.ofReal_add (div_nonneg
          (ProbabilityTheory.pearsonIVPDFReal_nonneg _ _ _) zero_le_two)
          (div_nonneg (ProbabilityTheory.pearsonIVPDFReal_nonneg _ _ _) zero_le_two), add_halves]
    _ = pearsonIVLaw a s A := by
        rw [show (fun x ↦ ENNReal.ofReal (pearsonIVDensity a s x) * A.indicator 1 x) =
            A.indicator (fun x ↦ ENNReal.ofReal (pearsonIVDensity a s x)) from
          funext fun x ↦ by by_cases hx : x ∈ A <;> simp [hx], lintegral_indicator hA]
        change _ = ProbabilityTheory.pearsonIVMeasure a s A
        rw [ProbabilityTheory.pearsonIVMeasure_def, withDensity_apply _ hA]
        exact setLIntegral_congr_fun hA fun x _ ↦ (ProbabilityTheory.pearsonIVPDF_apply a s x).symm

/-! #### Rejection helpers and Algorithm 5 counterexamples/repairs -/

/-- Acceptance-law and acceptance-probability calculation for rejection sampling from a
`withDensity` proposal measure (`main.tex:1023, 1067, 1083, 1088`). -/
theorem smallA_rejection_of_withDensity {p q D : ℝ → ℝ} {M c : ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_meas : Measurable p) (hq_nn : ∀ x, 0 ≤ q x)
    (hq_meas : Measurable q) (hq_int : Integrable q) (hq_one : ∫ x, q x = 1)
    (hD_meas : Measurable D) (hD_nn : ∀ x, 0 ≤ D x) (hM_pos : 0 < M)
    (hEnv : ∀ x, D x ≤ M) (hc_pos : 0 < c) (hprod : ∀ᵐ x ∂volume, p x * D x = c * q x)
    [IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))] :
    let ν := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
    rejectionAcceptedLaw ν D M = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) ∧
      rejectionAcceptProb ν D M = c / M := by
  intro ν
  have hAE : IsAERejectionEnvelope ν D M :=
    ⟨hM_pos, ae_of_all _ fun x ↦ (abs_of_nonneg (hD_nn x)).symm ▸ hEnv x⟩
  have hL : ∀ {A : Set ℝ}, MeasurableSet A → ∫⁻ x in A, ENNReal.ofReal |D x| ∂ν =
      ENNReal.ofReal c * ∫⁻ x in A, ENNReal.ofReal (q x) := fun {A} hA ↦ by
    have hInd : Measurable (A.indicator fun x ↦ ENNReal.ofReal |D x|) :=
      (continuous_abs.measurable.comp hD_meas).ennreal_ofReal.indicator hA
    dsimp only [ν]
    rw [← lintegral_indicator hA, ← lintegral_indicator hA,
      lintegral_withDensity_eq_lintegral_mul volume hp_meas.ennreal_ofReal hInd,
      ← lintegral_const_mul _ (hq_meas.ennreal_ofReal.indicator hA)]
    refine lintegral_congr_ae ?_; filter_upwards [hprod] with x hx
    by_cases hxA : x ∈ A
    · simp only [Pi.mul_apply, Set.indicator_of_mem hxA, abs_of_nonneg (hD_nn x),
        ← ENNReal.ofReal_mul (hp_nn x), hx, ENNReal.ofReal_mul hc_pos.le]
    · simp only [Pi.mul_apply, Set.indicator_of_notMem hxA, mul_zero]
  have hL_univ : ∫⁻ x, ENNReal.ofReal |D x| ∂ν = ENNReal.ofReal c := by
    simpa only [Measure.restrict_univ, hq_one, ENNReal.ofReal_one, mul_one,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn)] using hL .univ
  refine ⟨?_, ?_⟩
  · rw [rejectionAcceptedLaw_eq_rejectionTargetMeasure hD_meas hAE]; ext A hA
    rw [rejectionTargetMeasure_apply ν D hA, hL_univ, hL hA, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top,
      one_mul, withDensity_apply _ hA]
  · rw [rejectionAcceptProb_eq hD_meas hAE,
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _) hc_pos.le).mp
        ((ofReal_integral_eq_lintegral_ofReal
          (integrable_abs_of_isAERejectionEnvelope hD_meas hAE)
          (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hL_univ), div_eq_inv_mul]

/-- Pushforward density of `v ↦ v ^ (1 / (2 * a - 1)) * (π / 2)` under `Uniform(0, 1)` for
`1 / 2 < a` (`main.tex:1061`). -/
theorem uniform_rpow_map_eq_withDensity {a : ℝ} (ha : 1 / 2 < a) :
    (TauCeti.Probability.uniformMeasure 0 1).map
        (fun v : ℝ ↦ v ^ (1 / (2 * a - 1)) * (Real.pi / 2)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        ((Set.Ioo 0 (Real.pi / 2)).indicator
          (fun z ↦ (2 * a - 1) / (Real.pi / 2) ^ (2 * a - 1) * z ^ (2 * a - 2)) z)) := by
  have h2a : 0 < 2 * a - 1 := by linarith
  set φ : ℝ → ℝ := fun v ↦ v ^ (1 / (2 * a - 1)) * (Real.pi / 2)
  have hφ_meas : Measurable φ := by fun_prop
  set p : ℝ → ℝ := (Set.Ioo 0 (Real.pi / 2)).indicator
    (fun z ↦ (2 * a - 1) / (Real.pi / 2) ^ (2 * a - 1) * z ^ (2 * a - 2))
  have hp_nn : ∀ z, 0 ≤ p z := fun z ↦ by
    dsimp [p]; by_cases hz : z ∈ Set.Ioo 0 (Real.pi / 2)
    · rw [Set.indicator_of_mem hz]; have hz0 : 0 ≤ z := hz.1.le; positivity
    · rw [Set.indicator_of_notMem hz]
  have hp_int_Iic : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 →
      ∫ z in (0 : ℝ)..t, (2 * a - 1) / (Real.pi / 2) ^ (2 * a - 1) * z ^ (2 * a - 2) =
        (t / (Real.pi / 2)) ^ (2 * a - 1) := fun t ht0 _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show 2 * a - 2 + 1 = 2 * a - 1 by ring, Real.zero_rpow h2a.ne', sub_zero,
      Real.div_rpow ht0 (by positivity)]; field_simp [h2a.ne']
  have hi_Ioo : IntegrableOn
      (fun z : ℝ ↦ (2 * a - 1) / (Real.pi / 2) ^ (2 * a - 1) * z ^ (2 * a - 2))
      (Set.Ioo 0 (Real.pi / 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)).mono_set
      Set.Ioo_subset_Ioc_self
  have hint_p : Integrable p := hi_Ioo.integrable_indicator measurableSet_Ioo
  have hwith_prob : IsProbabilityMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) :=
    ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all _ hp_nn),
      integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity),
      hp_int_Iic (Real.pi / 2) (by positivity) le_rfl, div_self (by positivity),
      Real.one_rpow, ENNReal.ofReal_one]⟩
  have hmap_prob : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map φ) :=
    ⟨by rw [Measure.map_apply hφ_meas .univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hφ_meas measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint_p.integrableOn (ae_of_all _ hp_nn),
    setIntegral_indicator measurableSet_Ioo, TauCeti.Probability.uniformMeasure_apply,
    sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hemp1 : (φ ⁻¹' Set.Iic t) ∩ Set.Ioc 0 1 = ∅ := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hv hv0 _
      have hφ_pos : 0 < φ v := mul_pos (Real.rpow_pos_of_pos hv0 _) (by positivity)
      linarith
    have hemp2 : Set.Iic t ∩ Set.Ioo 0 (Real.pi / 2) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2 _; linarith
    rw [hemp1, hemp2, measure_empty, setIntegral_empty, ENNReal.ofReal_zero]
  · rcases le_or_gt (Real.pi / 2) t with htpi | htpi
    · have hsub1 : (φ ⁻¹' Set.Iic t) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
        refine Set.inter_eq_right.mpr fun v hv ↦ ?_
        have h1 : v ^ (1 / (2 * a - 1)) ≤ 1 := Real.rpow_le_one hv.1.le hv.2 (by positivity)
        change v ^ (1 / (2 * a - 1)) * (Real.pi / 2) ≤ t; nlinarith [Real.pi_pos]
      have hsub2 : Set.Iic t ∩ Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 (Real.pi / 2) :=
        Set.inter_eq_right.mpr fun z hz ↦ hz.2.le.trans htpi
      rw [hsub1, hsub2, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by positivity),
        hp_int_Iic (Real.pi / 2) (by positivity) le_rfl, div_self (by positivity),
        Real.one_rpow, ENNReal.ofReal_one]
    · set u := (t / (Real.pi / 2)) ^ (2 * a - 1)
      have hu1 : u < 1 := Real.rpow_lt_one (div_pos ht0 (by positivity)).le
        ((div_lt_one (by positivity)).mpr htpi) h2a
      have hset1 : (φ ⁻¹' Set.Iic t) ∩ Set.Ioc 0 1 = Set.Ioc 0 u := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro ⟨hv, hv0, _⟩; refine ⟨hv0, ?_⟩
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hv0.le _)
            ((le_div_iff₀ (by positivity)).mpr hv) h2a.le
          rwa [← Real.rpow_mul hv0.le, one_div_mul_cancel h2a.ne', Real.rpow_one] at hpow
        · rintro ⟨hv0, hvu⟩; refine ⟨?_, hv0, hvu.trans hu1.le⟩
          change v ^ (1 / (2 * a - 1)) * (Real.pi / 2) ≤ t
          rw [← le_div_iff₀ (by positivity)]
          have hpow := Real.rpow_le_rpow hv0.le hvu (show 0 ≤ 1 / (2 * a - 1) by positivity)
          rwa [← Real.rpow_mul (div_pos ht0 (by positivity)).le, mul_one_div_cancel h2a.ne',
            Real.rpow_one] at hpow
      have hset2 : Set.Iic t ∩ Set.Ioo 0 (Real.pi / 2) = Set.Ioc 0 t := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt htpi⟩⟩
      rw [hset1, hset2, Real.volume_Ioc, sub_zero, ← intervalIntegral.integral_of_le ht0.le,
        hp_int_Iic t ht0.le htpi.le]


end Section9

end Papers.arxiv_2605_01586
