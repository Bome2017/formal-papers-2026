module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "On the Constant and Extremal
   Function for Weighted Hardy Inequality in $L_p$", arXiv:2606.09067,
   https://arxiv.org/abs/2606.09067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09067.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling Invariance and Kernel Integral Reductions for Weighted Hardy Inequalities

Formalization of the change-of-variables scaling reduction, Hölder/Tonelli upper-bound kernel
reduction, Remark 2.1 classical Hardy bound, and Tonelli lower-bound kernel reduction from
Sections 2 and 4 of Ivan Gadjev, *On the Constant and Extremal Function for Weighted Hardy
Inequality in $L_p$* (`arXiv:2606.09067`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_09067.isAdmissibleHardy_scaled_iff`,
  `Papers.arxiv_2606_09067.hardyLHS_scaled`,
  `Papers.arxiv_2606_09067.hardyRHS_scaled`,
  `Papers.arxiv_2606_09067.hardyBestConst_eq_one_div`: scaling invariance reducing
  $d(a, b, p, \epsilon)$ to $d(1, b/a, p, \epsilon)$.
- `Papers.arxiv_2606_09067.upperKernelStar`, `Papers.arxiv_2606_09067.upperKernel`: the
  auxiliary integral kernels $M^*(g, t)$ and $M(g, t)$.
- `Papers.arxiv_2606_09067.hardyLHS_le_of_upperKernel_bound`,
  `Papers.arxiv_2606_09067.hardyBestConst_le_of_upperKernel_bound`: Hölder + Tonelli upper
  bound $d(1, b, p, \epsilon) \le \sup_{1 < t < b} M(g, t)$.
- `Papers.arxiv_2606_09067.upperKernel_rpow_le_beta_rpow`,
  `Papers.arxiv_2606_09067.hardyBestConst_nonneg`,
  `Papers.arxiv_2606_09067.hardyBestConst_le_beta_rpow`,
  `Papers.arxiv_2606_09067.hardyLHS_le_hardyBestConst`: Remark 2.1 specialization
  $g(x) = x^{-(1+\epsilon)/(pq)}$ yielding $d(a, b, p, \epsilon) \le \beta^p$ and basic
  properties of $d(a, b, p, \epsilon)$.
- `Papers.arxiv_2606_09067.hardyLHS_ge_of_lowerKernel_bound`,
  `Papers.arxiv_2606_09067.hardyBestConst_ge_of_lowerKernel_bound`: Tonelli lower-bound kernel
  reduction $d(1, b, p, \epsilon) \ge \inf_{1 < t < b} M(t)$.

## Source correspondence

- Section 2, line 293: `isAdmissibleHardy_scaled_iff`, `hardyLHS_scaled`, `hardyRHS_scaled`,
  `hardyBestConst_eq_one_div`.
- Section 2, lines 295–318: `upperKernelStar`, `upperKernel`,
  `hardyLHS_le_of_upperKernel_bound`, `hardyBestConst_le_of_upperKernel_bound`.
- Section 2, Remark 2.1 (lines 327–344): `upperKernel_rpow_le_beta_rpow`,
  `hardyBestConst_nonneg`, `hardyBestConst_le_beta_rpow`, `hardyLHS_le_hardyBestConst`.
- Section 4, lines 487–499: `hardyLHS_ge_of_lowerKernel_bound`,
  `hardyBestConst_ge_of_lowerKernel_bound`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_09067

open MeasureTheory Set Real
open scoped ENNReal

public section

/-! ### Scaling invariance (`(a, b)` to `(1, b / a)`) -/

private lemma mul_integral_comp_mul_left_Ioo {a c d : ℝ} (ha : 0 ≤ a) (hcd : c ≤ d) (g : ℝ → ℝ) :
    a * ∫ y in Ioo c d, g (a * y) = ∫ x in Ioo (a * c) (a * d), g x := by
  have hacd : a * c ≤ a * d := mul_le_mul_of_nonneg_left hcd ha
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.mul_integral_comp_mul_left, intervalIntegral.integral_of_le hacd,
    integral_Ioc_eq_integral_Ioo]

private lemma mem_Ioo_one_div_iff {a b y : ℝ} (ha : 0 < a) :
    y ∈ Ioo 1 (b / a) ↔ a * y ∈ Ioo a b := by
  simp only [mem_Ioo]
  constructor
  · rintro ⟨hy1, hyb⟩
    exact ⟨by nlinarith, (lt_div_iff₀' ha).mp hyb⟩
  · rintro ⟨hay1, hayb⟩
    exact ⟨by nlinarith, (lt_div_iff₀' ha).mpr hayb⟩

private lemma aestronglyMeasurable_Ioo_comp_mul_left_iff {a c d : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    AEStronglyMeasurable g (volume.restrict (Ioo (a * c) (a * d))) ↔
      AEStronglyMeasurable (fun y => g (a * y)) (volume.restrict (Ioo c d)) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 a ha.ne')).toMeasurableEquiv
  have he : ∀ y : ℝ, e y = a * y := fun _ => rfl
  have hpre : e ⁻¹' Ioo (a * c) (a * d) = Ioo c d := by
    ext y
    simp only [mem_preimage, he, mem_Ioo]
    exact ⟨fun h => ⟨(mul_lt_mul_iff_right₀ ha).mp h.1, (mul_lt_mul_iff_right₀ ha).mp h.2⟩,
      fun h => ⟨(mul_lt_mul_iff_right₀ ha).mpr h.1, (mul_lt_mul_iff_right₀ ha).mpr h.2⟩⟩
  rw [← aestronglyMeasurable_indicator_iff measurableSet_Ioo,
    ← aestronglyMeasurable_indicator_iff measurableSet_Ioo]
  have hind : ((Ioo (a * c) (a * d)).indicator g ∘ e) =
      (Ioo c d).indicator (fun y => g (a * y)) := by
    ext y
    by_cases hy : y ∈ Ioo c d
    · have hey : e y ∈ Ioo (a * c) (a * d) := by rwa [← mem_preimage, hpre]
      rw [Function.comp_apply, indicator_of_mem hey, indicator_of_mem hy, he]
    · have hey : e y ∉ Ioo (a * c) (a * d) := by rwa [← mem_preimage, hpre]
      rw [Function.comp_apply, indicator_of_notMem hey, indicator_of_notMem hy]
  rw [← hind, ← e.measurableEmbedding.aestronglyMeasurable_map_iff]
  have hcoe : (⇑e) = fun x : ℝ => a * x := rfl
  have hmap : Measure.map (fun x : ℝ => a * x) (volume : Measure ℝ) =
      ENNReal.ofReal |(a ^ Module.finrank ℝ ℝ)⁻¹| • (volume : Measure ℝ) := by
    simpa [smul_eq_mul] using Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne'
  rw [hcoe, hmap]
  set r : ℝ≥0∞ := ENNReal.ofReal |(a ^ Module.finrank ℝ ℝ)⁻¹|
  have hr0 : r ≠ 0 := by
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    simp [ha.ne']
  exact ⟨fun h => h.smul_measure r, fun h => by
    simpa [smul_smul, ENNReal.inv_mul_cancel hr0 ENNReal.ofReal_ne_top] using h.smul_measure r⁻¹⟩

private lemma integrableOn_Ioo_comp_mul_left_iff {a c d : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    IntegrableOn g (Ioo (a * c) (a * d)) ↔ IntegrableOn (fun y => g (a * y)) (Ioo c d) := by
  rw [← integrable_indicator_iff measurableSet_Ioo,
    ← integrable_indicator_iff measurableSet_Ioo, ← integrable_comp_mul_left_iff _ ha.ne']
  have hind : (fun y => (Ioo (a * c) (a * d)).indicator g (a * y)) =
      (Ioo c d).indicator (fun y => g (a * y)) := by
    ext y
    by_cases hy : y ∈ Ioo c d
    · have hay : a * y ∈ Ioo (a * c) (a * d) :=
        ⟨(mul_lt_mul_iff_right₀ ha).mpr hy.1, (mul_lt_mul_iff_right₀ ha).mpr hy.2⟩
      rw [indicator_of_mem hay, indicator_of_mem hy]
    · have hay : a * y ∉ Ioo (a * c) (a * d) := fun h =>
        hy ⟨(mul_lt_mul_iff_right₀ ha).mp h.1, (mul_lt_mul_iff_right₀ ha).mp h.2⟩
      rw [indicator_of_notMem hay, indicator_of_notMem hy]
  rw [hind]

/-- Admissibility on `(a, b)` is equivalent to admissibility of `y ↦ f (a * y)` on `(1, b / a)`. -/
theorem isAdmissibleHardy_scaled_iff {a b p ε : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    IsAdmissibleHardy a b p ε f ↔ IsAdmissibleHardy 1 (b / a) p ε (fun y => f (a * y)) := by
  rw [isAdmissibleHardy_iff, isAdmissibleHardy_iff]
  have ha1 : a * 1 = a := mul_one a
  have haba : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  refine and_congr ?_ (and_congr ?_ ?_)
  · conv_lhs => rw [← ha1, ← haba]
    exact aestronglyMeasurable_Ioo_comp_mul_left_iff ha f
  · constructor
    · intro h y hy
      exact h (a * y) ((mem_Ioo_one_div_iff ha).mp hy)
    · intro h x hx
      have hx' : x / a ∈ Ioo 1 (b / a) := by
        rw [mem_Ioo_one_div_iff ha, mul_div_cancel₀ x ha.ne']
        exact hx
      simpa [mul_div_cancel₀ x ha.ne'] using h (x / a) hx'
  · conv_lhs => rw [← ha1, ← haba]
    rw [integrableOn_Ioo_comp_mul_left_iff ha]
    dsimp only [IntegrableOn]
    have haε : IsUnit (a ^ ε) := (Real.rpow_pos_of_pos ha ε).ne'.isUnit
    conv_rhs => rw [← integrable_const_mul_iff haε]
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 ≤ y := le_trans zero_le_one hy.1.le
    rw [Real.mul_rpow ha.le hy0]
    ring

/-- Left-hand side scaling identity:
`hardyLHS a b p ε f = a ^ (ε + 1) * hardyLHS 1 (b / a) p ε (fun y => f (a * y))`. -/
theorem hardyLHS_scaled {a b p ε : ℝ} (ha : 0 < a) (hab : a < b) (f : ℝ → ℝ) :
    hardyLHS a b p ε f = a ^ (ε + 1) * hardyLHS 1 (b / a) p ε (fun y => f (a * y)) := by
  rw [hardyLHS_def, hardyLHS_def]
  have hba : 1 ≤ b / a := ((one_lt_div ha).mpr hab).le
  have ha1 : a * 1 = a := mul_one a
  have haba : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  have hscale := mul_integral_comp_mul_left_Ioo ha.le hba
    (fun x => (hardyAvg a x f) ^ p * x ^ ε)
  rw [ha1, haba] at hscale
  calc ∫ x in Ioo a b, hardyAvg a x f ^ p * x ^ ε
      = a * ∫ y in Ioo 1 (b / a), hardyAvg a (a * y) f ^ p * (a * y) ^ ε := hscale.symm
    _ = ∫ y in Ioo 1 (b / a), a * (hardyAvg a (a * y) f ^ p * (a * y) ^ ε) :=
        (integral_const_mul a _).symm
    _ = ∫ y in Ioo 1 (b / a), a ^ (ε + 1) * ((hardyAvg 1 y (fun u => f (a * u))) ^ p * y ^ ε) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        have hy1 : 1 ≤ y := hy.1.le
        have hy0 : 0 ≤ y := le_trans zero_le_one hy1
        have havg : hardyAvg a (a * y) f = hardyAvg 1 y (fun u => f (a * u)) := by
          rw [hardyAvg_def, hardyAvg_def]
          have hint := mul_integral_comp_mul_left_Ioo ha.le hy1 f
          rw [ha1] at hint
          rw [← hint]
          field_simp [ha.ne']
        rw [havg, Real.mul_rpow ha.le hy0, Real.rpow_add ha ε 1, Real.rpow_one]
        ring
    _ = a ^ (ε + 1) * ∫ y in Ioo 1 (b / a), (hardyAvg 1 y (fun u => f (a * u))) ^ p * y ^ ε :=
        integral_const_mul _ _

/-- Right-hand side scaling identity:
`hardyRHS a b p ε f = a ^ (ε + 1) * hardyRHS 1 (b / a) p ε (fun y => f (a * y))`. -/
theorem hardyRHS_scaled {a b p ε : ℝ} (ha : 0 < a) (hab : a < b) (f : ℝ → ℝ) :
    hardyRHS a b p ε f = a ^ (ε + 1) * hardyRHS 1 (b / a) p ε (fun y => f (a * y)) := by
  rw [hardyRHS_def, hardyRHS_def]
  have hba : 1 ≤ b / a := ((one_lt_div ha).mpr hab).le
  have ha1 : a * 1 = a := mul_one a
  have haba : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
  have hscale := mul_integral_comp_mul_left_Ioo ha.le hba (fun x => f x ^ p * x ^ ε)
  rw [ha1, haba] at hscale
  calc ∫ x in Ioo a b, f x ^ p * x ^ ε
      = a * ∫ y in Ioo 1 (b / a), f (a * y) ^ p * (a * y) ^ ε := hscale.symm
    _ = ∫ y in Ioo 1 (b / a), a * (f (a * y) ^ p * (a * y) ^ ε) :=
        (integral_const_mul a _).symm
    _ = ∫ y in Ioo 1 (b / a), a ^ (ε + 1) * (f (a * y) ^ p * y ^ ε) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        have hy0 : 0 ≤ y := le_trans zero_le_one hy.1.le
        rw [Real.mul_rpow ha.le hy0, Real.rpow_add ha ε 1, Real.rpow_one]
        ring
    _ = a ^ (ε + 1) * ∫ y in Ioo 1 (b / a), f (a * y) ^ p * y ^ ε :=
        integral_const_mul _ _

/-- Scaling invariance of the sharp Hardy constant (Section 2, line 293):
$d(a, b, p, \epsilon) = d(1, b / a, p, \epsilon)$. -/
theorem hardyBestConst_eq_one_div {a b p ε : ℝ} (ha : 0 < a) (hab : a < b) :
    hardyBestConst a b p ε = hardyBestConst 1 (b / a) p ε := by
  rw [hardyBestConst_def, hardyBestConst_def]
  congr 1
  ext C
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  have haε : 0 < a ^ (ε + 1) := Real.rpow_pos_of_pos ha (ε + 1)
  constructor
  · intro h g hg
    let f : ℝ → ℝ := fun x => g (x / a)
    have hfg : (fun y => f (a * y)) = g := by
      ext y
      simp [f, mul_div_cancel_left₀ y ha.ne']
    have hf : IsAdmissibleHardy a b p ε f := by
      rw [isAdmissibleHardy_scaled_iff ha f, hfg]
      exact hg
    have hineq := h f hf
    rw [hardyLHS_scaled ha hab f, hardyRHS_scaled ha hab f, hfg] at hineq
    have hmul : a ^ (ε + 1) * hardyLHS 1 (b / a) p ε g ≤
        a ^ (ε + 1) * (C * hardyRHS 1 (b / a) p ε g) := by linarith
    exact le_of_mul_le_mul_left hmul haε
  · intro h f hf
    have hg : IsAdmissibleHardy 1 (b / a) p ε (fun y => f (a * y)) :=
      (isAdmissibleHardy_scaled_iff ha f).mp hf
    have hineq := h (fun y => f (a * y)) hg
    rw [hardyLHS_scaled ha hab f, hardyRHS_scaled ha hab f]
    have hmul : a ^ (ε + 1) * hardyLHS 1 (b / a) p ε (fun y => f (a * y)) ≤
        a ^ (ε + 1) * (C * hardyRHS 1 (b / a) p ε (fun y => f (a * y))) :=
      mul_le_mul_of_nonneg_left hineq haε.le
    linarith

/-! ### Tonelli exchange on the triangle `{(x, t) ∈ (1, b)² : t < x}` -/

private lemma lintegral_mul_setIntegral_Ioo_swap {b : ℝ} {Φ Ψ : ℝ → ℝ}
    (hΦ_meas : AEMeasurable Φ (volume.restrict (Ioo 1 b)))
    (hΦ_nonneg : ∀ x ∈ Ioo 1 b, 0 ≤ Φ x)
    (hΨ_meas : AEMeasurable Ψ (volume.restrict (Ioo 1 b)))
    (hΨ_nonneg : ∀ t ∈ Ioo 1 b, 0 ≤ Ψ t)
    (hΨ_int : ∀ x ∈ Ioo 1 b, IntegrableOn Ψ (Ioo 1 x))
    (hΦ_int : ∀ t ∈ Ioo 1 b, IntegrableOn Φ (Ioo t b)) :
    (∫⁻ x in Ioo 1 b, ENNReal.ofReal (Φ x * ∫ t in Ioo 1 x, Ψ t)) =
      ∫⁻ t in Ioo 1 b, ENNReal.ofReal ((∫ x in Ioo t b, Φ x) * Ψ t) := by
  let μ : Measure ℝ := volume.restrict (Ioo 1 b)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := isOpen_lt continuous_snd continuous_fst |>.measurableSet
  let F : ℝ → ℝ → ℝ≥0∞ := fun x t =>
    S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal (Φ p.1) * ENNReal.ofReal (Ψ p.2)) (x, t)
  have hF_meas : AEMeasurable (Function.uncurry F) (μ.prod μ) := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Φ p.1)) (μ.prod μ) :=
      hΦ_meas.ennreal_ofReal.comp_fst
    have h2 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Ψ p.2)) (μ.prod μ) :=
      hΨ_meas.ennreal_ofReal.comp_snd
    exact (h1.mul h2).indicator hS
  have h_lhs : (∫⁻ x, ∫⁻ t, F x t ∂μ ∂μ) =
      ∫⁻ x in Ioo 1 b, ENNReal.ofReal (Φ x * ∫ t in Ioo 1 x, Ψ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hinner : (∫⁻ t, F x t ∂μ) =
        ∫⁻ t in Ioo 1 x, ENNReal.ofReal (Φ x) * ENNReal.ofReal (Ψ t) := by
      have hae : (fun t => F x t) =ᵐ[μ]
          (Ioo 1 x).indicator (fun t => ENNReal.ofReal (Φ x) * ENNReal.ofReal (Ψ t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases htx : t < x
        · have hmem : t ∈ Ioo 1 x := ⟨ht.1, htx⟩
          have hSmem : (x, t) ∈ S := htx
          simp [F, hmem, hSmem]
        · have hmem : t ∉ Ioo 1 x := fun h => htx h.2
          have hSmem : (x, t) ∉ S := htx
          simp [F, hmem, hSmem]
      rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
      simp only [μ, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hx.2.le)]
    rw [hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hΨ_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 x)] Ψ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        hΨ_nonneg t (Ioo_subset_Ioo le_rfl hx.2.le ht)
    rw [← ofReal_integral_eq_lintegral_ofReal (hΨ_int x hx) hΨ_ae,
      ← ENNReal.ofReal_mul (hΦ_nonneg x hx)]
  have h_rhs : (∫⁻ t, ∫⁻ x, F x t ∂μ ∂μ) =
      ∫⁻ t in Ioo 1 b, ENNReal.ofReal ((∫ x in Ioo t b, Φ x) * Ψ t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hinner : (∫⁻ x, F x t ∂μ) =
        ∫⁻ x in Ioo t b, ENNReal.ofReal (Φ x) * ENNReal.ofReal (Ψ t) := by
      have hae : (fun x => F x t) =ᵐ[μ]
          (Ioo t b).indicator (fun x => ENNReal.ofReal (Φ x) * ENNReal.ofReal (Ψ t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        by_cases htx : t < x
        · have hmem : x ∈ Ioo t b := ⟨htx, hx.2⟩
          have hSmem : (x, t) ∈ S := htx
          simp [F, hmem, hSmem]
        · have hmem : x ∉ Ioo t b := fun h => htx h.1
          have hSmem : (x, t) ∉ S := htx
          simp [F, hmem, hSmem]
      rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
      simp only [μ, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo ht.1.le le_rfl)]
    rw [hinner, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hΦ_ae : 0 ≤ᵐ[volume.restrict (Ioo t b)] Φ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
        hΦ_nonneg x (Ioo_subset_Ioo ht.1.le le_rfl hx)
    rw [← ofReal_integral_eq_lintegral_ofReal (hΦ_int t ht) hΦ_ae,
      ← ENNReal.ofReal_mul (integral_nonneg_of_ae hΦ_ae)]
  rw [← h_lhs, ← h_rhs]
  exact lintegral_lintegral_swap hF_meas

/-! ### Admissibility consequences on `(1, b)` -/

private lemma aemeasurable_setIntegral_Ioo {b : ℝ} {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Ioo 1 b))
    (hh_nonneg : ∀ x ∈ Ioo 1 b, 0 ≤ h x) :
    AEMeasurable (fun x => ∫ u in Ioo 1 x, h u) (volume.restrict (Ioo 1 b)) := by
  let H : ℝ → ℝ := fun x => ∫ u in Ioo 1 (min (max x 1) b), h u
  have hH_mono : Monotone H := by
    intro x y hxy
    have hsub : Ioo 1 (min (max x 1) b) ⊆ Ioo 1 (min (max y 1) b) :=
      Ioo_subset_Ioo le_rfl (min_le_min_right b (max_le_max_right 1 hxy))
    have hsub_b : Ioo 1 (min (max y 1) b) ⊆ Ioo 1 b :=
      Ioo_subset_Ioo le_rfl (min_le_right _ _)
    refine setIntegral_mono_set (hh_int.mono_set hsub_b) ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hh_nonneg u (hsub_b hu)
  refine hH_mono.measurable.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hclamp : min (max x 1) b = x := by
    rw [max_eq_left hx.1.le, min_eq_left hx.2.le]
  simp [H, hclamp]

private lemma integrableOn_rpow_of_isAdmissibleHardy {b p ε : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hf : IsAdmissibleHardy 1 b p ε f) :
    IntegrableOn (fun x => f x ^ p) (Ioo 1 b) := by
  let c : ℝ := max 1 (b ^ (-ε))
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmeas : AEStronglyMeasurable (fun x => f x ^ p) (volume.restrict (Ioo 1 b)) :=
    (hf.1.aemeasurable.pow_const p).aestronglyMeasurable
  refine (hf.2.2.const_mul c).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx1 : 1 ≤ x := hx.1.le
  have hxb : x ≤ b := hx.2.le
  have hfx : 0 ≤ f x := hf.2.1 x hx
  have hfp : 0 ≤ f x ^ p := Real.rpow_nonneg hfx p
  have h1_le : 1 ≤ c * x ^ ε := by
    by_cases hε : 0 ≤ ε
    · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ c * x ^ ε := mul_le_mul (le_max_left _ _) (Real.one_le_rpow hx1 hε) zero_le_one hc.le
    · push Not at hε
      have hxb' : b ^ ε ≤ x ^ ε := Real.rpow_le_rpow_of_nonpos (by linarith) hxb hε.le
      have hb_inv : b ^ (-ε) * b ^ ε = 1 := by
        rw [← Real.rpow_add (by linarith : 0 < b), neg_add_cancel, Real.rpow_zero]
      calc (1 : ℝ) = b ^ (-ε) * b ^ ε := hb_inv.symm
        _ ≤ c * x ^ ε :=
          mul_le_mul (le_max_right _ _) hxb' (Real.rpow_pos_of_pos (by linarith) ε).le hc.le
  rw [Real.norm_of_nonneg hfp]
  calc f x ^ p = f x ^ p * 1 := (mul_one _).symm
    _ ≤ f x ^ p * (c * x ^ ε) := mul_le_mul_of_nonneg_left h1_le hfp
    _ = c * (f x ^ p * x ^ ε) := by ring

private lemma integrableOn_of_isAdmissibleHardy {b p ε : ℝ} (hb : 1 < b) (hp : 1 < p) {f : ℝ → ℝ}
    (hf : IsAdmissibleHardy 1 b p ε f) :
    IntegrableOn f (Ioo 1 b) := by
  have hfin : Fact (volume (Ioo 1 b) < ⊤) := ⟨by simp⟩
  have hfp := integrableOn_rpow_of_isAdmissibleHardy hb hf
  have hnorm : Integrable (fun x => ‖f x‖ ^ p) (volume.restrict (Ioo 1 b)) := by
    refine hfp.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (hf.2.1 x hx)]
  have h1 : Integrable (fun x => ‖f x‖ ^ (1 : ℝ)) (volume.restrict (Ioo 1 b)) :=
    integrable_norm_rpow_of_le hf.1 zero_le_one (by linarith) hp.le hnorm
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (hf.2.1 x hx), Real.rpow_one]

private lemma integrableOn_hardyLHS_of_isAdmissibleHardy {b p ε : ℝ} (hb : 1 < b) (hp : 1 < p)
    {f : ℝ → ℝ} (hf : IsAdmissibleHardy 1 b p ε f) :
    IntegrableOn (fun x => (hardyAvg 1 x f) ^ p * x ^ ε) (Ioo 1 b) := by
  have hf_int := integrableOn_of_isAdmissibleHardy hb hp hf
  have hH_meas := aemeasurable_setIntegral_Ioo hf_int hf.2.1
  have hmeas : AEStronglyMeasurable (fun x => (hardyAvg 1 x f) ^ p * x ^ ε)
      (volume.restrict (Ioo 1 b)) := by
    have h1 : AEMeasurable (fun x : ℝ => ((1 / x) * ∫ u in Ioo 1 x, f u) ^ p * x ^ ε)
        (volume.restrict (Ioo 1 b)) :=
      (((measurable_const.div measurable_id).aemeasurable.mul hH_meas).pow_const p).mul
        (measurable_id.aemeasurable.pow_const ε)
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards with x
    rw [hardyAvg_def]
  let I₀ : ℝ := ∫ u in Ioo 1 b, f u
  have hI₀_nonneg : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioo fun u hu => hf.2.1 u hu
  let C : ℝ := I₀ ^ p * max 1 (b ^ ε)
  refine IntegrableOn.of_bound (by simp) hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx_pos : 0 < x := by linarith [hx.1]
  have havg_nonneg : 0 ≤ hardyAvg 1 x f := by
    rw [hardyAvg_def]
    refine mul_nonneg (by positivity) ?_
    exact setIntegral_nonneg measurableSet_Ioo fun u hu =>
      hf.2.1 u (Ioo_subset_Ioo le_rfl hx.2.le hu)
  have havg_le : hardyAvg 1 x f ≤ I₀ := by
    rw [hardyAvg_def]
    have hsub : Ioo 1 x ⊆ Ioo 1 b := Ioo_subset_Ioo le_rfl hx.2.le
    have hint_le : (∫ u in Ioo 1 x, f u) ≤ I₀ := by
      refine setIntegral_mono_set hf_int ?_ (Filter.Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hf.2.1 u hu
    have h1x : 1 / x ≤ 1 := (div_le_one hx_pos).mpr hx.1.le
    calc (1 / x) * ∫ u in Ioo 1 x, f u ≤ 1 * I₀ :=
          mul_le_mul h1x hint_le
            (setIntegral_nonneg measurableSet_Ioo fun u hu => hf.2.1 u (hsub hu)) zero_le_one
      _ = I₀ := one_mul I₀
  have hxε_le : x ^ ε ≤ max 1 (b ^ ε) := by
    by_cases hε : 0 ≤ ε
    · exact le_trans (Real.rpow_le_rpow hx_pos.le hx.2.le hε) (le_max_right _ _)
    · push Not at hε
      exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hx.1.le hε.le) (le_max_left _ _)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg havg_nonneg p)
    (Real.rpow_pos_of_pos hx_pos ε).le)]
  exact mul_le_mul (Real.rpow_le_rpow havg_nonneg havg_le (by linarith)) hxε_le
    (Real.rpow_pos_of_pos hx_pos ε).le (Real.rpow_nonneg hI₀_nonneg p)

private lemma hardyBestConst_set_nonempty {b p ε : ℝ} (hb : 1 < b) (hp : 1 < p) :
    {C : ℝ | 0 ≤ C ∧ ∀ f : ℝ → ℝ, IsAdmissibleHardy 1 b p ε f →
      hardyLHS 1 b p ε f ≤ C * hardyRHS 1 b p ε f}.Nonempty := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let c₁ : ℝ := max 1 (b ^ (-ε))
  let c₂ : ℝ := max 1 (b ^ ε)
  let C₀ : ℝ := (b - 1) ^ p * c₂ * c₁
  have hC₀_nonneg : 0 ≤ C₀ := by
    have : 0 ≤ c₁ := le_trans zero_le_one (le_max_left _ _)
    have : 0 ≤ c₂ := le_trans zero_le_one (le_max_left _ _)
    have : 0 ≤ (b - 1) ^ p := Real.rpow_nonneg (by linarith) p
    positivity
  refine ⟨C₀, hC₀_nonneg, fun f hf => ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioo 1 b)
  have hf_int : IntegrableOn f (Ioo 1 b) := integrableOn_of_isAdmissibleHardy hb hp hf
  have hfp_int : IntegrableOn (fun x => f x ^ p) (Ioo 1 b) :=
    integrableOn_rpow_of_isAdmissibleHardy hb hf
  have hmem_f : MemLp f (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hf.1 (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
    refine hfp_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (hf.2.1 x hx)]
  have hmem_one : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_const
      (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpq.symm.nonneg]
    simp only [norm_one, Real.one_rpow]
    exact integrableOn_const (hs := by simp)
  have hholder : (∫ u in Ioo 1 b, f u) ≤
      (∫ u in Ioo 1 b, f u ^ p) ^ (1 / p) * (∫ _ in Ioo 1 b, (1 : ℝ) ^ q) ^ (1 / q) := by
    simpa only [mul_one] using integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_restrict_of_forall_mem measurableSet_Ioo hf.2.1)
      (Filter.Eventually.of_forall fun _ => zero_le_one) hmem_f hmem_one
  have hone_int : (∫ _ in Ioo 1 b, (1 : ℝ) ^ q) = b - 1 := by
    simp [hb.le]
  have hI_nonneg : 0 ≤ ∫ u in Ioo 1 b, f u :=
    setIntegral_nonneg measurableSet_Ioo fun u hu => hf.2.1 u hu
  have hfp_nonneg : 0 ≤ ∫ u in Ioo 1 b, f u ^ p :=
    setIntegral_nonneg measurableSet_Ioo fun u hu => Real.rpow_nonneg (hf.2.1 u hu) p
  have hIp : (∫ u in Ioo 1 b, f u) ^ p ≤ (b - 1) ^ (p - 1) * ∫ u in Ioo 1 b, f u ^ p := by
    rw [hone_int] at hholder
    calc (∫ u in Ioo 1 b, f u) ^ p
        ≤ ((∫ u in Ioo 1 b, f u ^ p) ^ (1 / p) * (b - 1) ^ (1 / q)) ^ p :=
          Real.rpow_le_rpow hI_nonneg hholder (by linarith)
      _ = ((∫ u in Ioo 1 b, f u ^ p) ^ (1 / p)) ^ p * ((b - 1) ^ (1 / q)) ^ p :=
          Real.mul_rpow (Real.rpow_nonneg hfp_nonneg _) (Real.rpow_nonneg (by linarith) _)
      _ = (b - 1) ^ (p - 1) * ∫ u in Ioo 1 b, f u ^ p := by
          rw [← Real.rpow_mul hfp_nonneg, ← Real.rpow_mul (by linarith),
            one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
          have hqp : (1 / q) * p = p - 1 := by
            dsimp [q]
            field_simp [(by linarith : p - 1 ≠ 0), (by linarith : p ≠ 0)]
          rw [hqp, mul_comm]
  have hfp_le_RHS : (∫ u in Ioo 1 b, f u ^ p) ≤ c₁ * hardyRHS 1 b p ε f := by
    rw [hardyRHS_def, ← integral_const_mul]
    refine setIntegral_mono_on hfp_int (hf.2.2.const_mul c₁) measurableSet_Ioo fun u hu => ?_
    have hfu : 0 ≤ f u ^ p := Real.rpow_nonneg (hf.2.1 u hu) p
    have h1_le : 1 ≤ c₁ * u ^ ε := by
      by_cases hε : 0 ≤ ε
      · calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ c₁ * u ^ ε := mul_le_mul (le_max_left _ _) (Real.one_le_rpow hu.1.le hε)
              zero_le_one (le_trans zero_le_one (le_max_left _ _))
      · push Not at hε
        have hub : b ^ ε ≤ u ^ ε := Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2.le hε.le
        have hb_inv : b ^ (-ε) * b ^ ε = 1 := by
          rw [← Real.rpow_add (by linarith [hb] : 0 < b), neg_add_cancel, Real.rpow_zero]
        calc (1 : ℝ) = b ^ (-ε) * b ^ ε := hb_inv.symm
          _ ≤ c₁ * u ^ ε := mul_le_mul (le_max_right _ _) hub
              (Real.rpow_pos_of_pos (by linarith [hu.1]) ε).le
              (le_trans zero_le_one (le_max_left _ _))
    calc f u ^ p = f u ^ p * 1 := (mul_one _).symm
      _ ≤ f u ^ p * (c₁ * u ^ ε) := mul_le_mul_of_nonneg_left h1_le hfu
      _ = c₁ * (f u ^ p * u ^ ε) := by ring
  rw [hardyLHS_def]
  have hconst_int : ∫ _ in Ioo 1 b, ((∫ u in Ioo 1 b, f u) ^ p * c₂) =
      (b - 1) * ((∫ u in Ioo 1 b, f u) ^ p * c₂) := by
    simp [hb.le]
  calc ∫ x in Ioo 1 b, (hardyAvg 1 x f) ^ p * x ^ ε
      ≤ ∫ _ in Ioo 1 b, ((∫ u in Ioo 1 b, f u) ^ p * c₂) := by
        refine setIntegral_mono_on (integrableOn_hardyLHS_of_isAdmissibleHardy hb hp hf)
          (integrableOn_const (hs := by simp)) measurableSet_Ioo fun x hx => ?_
        have hx_pos : 0 < x := by linarith [hx.1]
        have havg_nonneg : 0 ≤ hardyAvg 1 x f := by
          rw [hardyAvg_def]
          exact mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Ioo fun u hu =>
              hf.2.1 u (Ioo_subset_Ioo le_rfl hx.2.le hu))
        have havg_le : hardyAvg 1 x f ≤ ∫ u in Ioo 1 b, f u := by
          rw [hardyAvg_def]
          have hsub : Ioo 1 x ⊆ Ioo 1 b := Ioo_subset_Ioo le_rfl hx.2.le
          have hint_le := setIntegral_mono_set hf_int
            (ae_restrict_of_forall_mem measurableSet_Ioo hf.2.1)
            (Filter.Eventually.of_forall hsub)
          calc (1 / x) * ∫ u in Ioo 1 x, f u
              ≤ 1 * ∫ u in Ioo 1 b, f u :=
                mul_le_mul ((div_le_one hx_pos).mpr hx.1.le) hint_le
                  (setIntegral_nonneg measurableSet_Ioo fun u hu => hf.2.1 u (hsub hu)) zero_le_one
            _ = ∫ u in Ioo 1 b, f u := one_mul _
        have hxε_le : x ^ ε ≤ c₂ := by
          by_cases hε : 0 ≤ ε
          · exact le_trans (Real.rpow_le_rpow hx_pos.le hx.2.le hε) (le_max_right _ _)
          · push Not at hε
            exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hx.1.le hε.le) (le_max_left _ _)
        exact mul_le_mul (Real.rpow_le_rpow havg_nonneg havg_le (by linarith)) hxε_le
          (Real.rpow_pos_of_pos hx_pos ε).le (Real.rpow_nonneg hI_nonneg p)
    _ = (b - 1) * ((∫ u in Ioo 1 b, f u) ^ p * c₂) := hconst_int
    _ ≤ (b - 1) * (((b - 1) ^ (p - 1) * (c₁ * hardyRHS 1 b p ε f)) * c₂) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (le_max_left _ _))
        exact hIp.trans (mul_le_mul_of_nonneg_left hfp_le_RHS (Real.rpow_nonneg (by linarith) _))
    _ = C₀ * hardyRHS 1 b p ε f := by
        have hbp : (b - 1) * (b - 1) ^ (p - 1) = (b - 1) ^ p := by
          calc (b - 1) * (b - 1) ^ (p - 1)
              = (b - 1) ^ (1 : ℝ) * (b - 1) ^ (p - 1) := by rw [Real.rpow_one]
            _ = (b - 1) ^ (1 + (p - 1)) := (Real.rpow_add (by linarith : 0 < b - 1) _ _).symm
            _ = (b - 1) ^ p := by ring_nf
        dsimp [C₀]
        calc (b - 1) * (((b - 1) ^ (p - 1) * (c₁ * hardyRHS 1 b p ε f)) * c₂)
            = ((b - 1) * (b - 1) ^ (p - 1)) * c₂ * c₁ * hardyRHS 1 b p ε f := by ring
          _ = (b - 1) ^ p * c₂ * c₁ * hardyRHS 1 b p ε f := by rw [hbp]

/-! ### Upper-bound kernel reduction via Hölder + Tonelli (lines 295–318) -/

/-- Auxiliary kernel integral
$M^*(g, t) = \int_t^b \left(\int_1^x g(u)^{p/(p-1)}\,du\right)^{p-1} x^{\epsilon - p}\,dx$. -/
noncomputable def upperKernelStar (b p ε : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioo t b, (∫ u in Ioo 1 x, g u ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p)

theorem upperKernelStar_def (b p ε : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    upperKernelStar b p ε g t =
      ∫ x in Ioo t b, (∫ u in Ioo 1 x, g u ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p) := by
  unfold upperKernelStar
  rfl

/-- Normalized upper-bound kernel
$M(g, t) = g(t)^{-p} t^{-\epsilon} M^*(g, t)$. -/
noncomputable def upperKernel (b p ε : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (g t ^ p * t ^ ε)⁻¹ * upperKernelStar b p ε g t

theorem upperKernel_def (b p ε : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    upperKernel b p ε g t = (g t ^ p * t ^ ε)⁻¹ * upperKernelStar b p ε g t := by
  unfold upperKernel
  rfl

/-- Upper-bound kernel reduction via Hölder's inequality and Tonelli's theorem
(Section 2, lines 295–318): if $g > 0$ is continuous on $[1, b]$ and $M(g, t) \le K$ for all
$t \in (1, b)$, then $(x^{-1}\int_1^x f(t)\,dt)^p x^\epsilon$ is integrable on $(1, b)$ and
$\int_1^b (x^{-1}\int_1^x f(t)\,dt)^p x^\epsilon\,dx \le K \int_1^b f(x)^p x^\epsilon\,dx$. -/
theorem hardyLHS_le_of_upperKernel_bound {b p ε K : ℝ} (hb : 1 < b) (hp : 1 < p)
    (hK : 0 ≤ K) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 1 b))
    (hg_pos : ∀ x ∈ Icc 1 b, 0 < g x)
    (hM : ∀ t ∈ Ioo 1 b, upperKernel b p ε g t ≤ K)
    {f : ℝ → ℝ} (hf : IsAdmissibleHardy 1 b p ε f) :
    IntegrableOn (fun x => (hardyAvg 1 x f) ^ p * x ^ ε) (Ioo 1 b) ∧
      hardyLHS 1 b p ε f ≤ K * hardyRHS 1 b p ε f := by
  have hLHS_int := integrableOn_hardyLHS_of_isAdmissibleHardy hb hp hf
  refine ⟨hLHS_int, ?_⟩
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hqp : q.HolderConjugate p := hpq.symm
  have hIcc_ne : (Icc 1 b).Nonempty := ⟨1, left_mem_Icc.mpr hb.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont
  let m : ℝ := g t₀
  have hm_pos : 0 < m := hg_pos t₀ ht₀_mem
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 1 b)) :=
    (hg_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self
  have hgq_Icc_int : IntegrableOn (fun u => g u ^ q) (Icc 1 b) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact hg_cont.rpow_const fun u hu => Or.inl (hg_pos u hu).ne'
  have hgq_int : IntegrableOn (fun u => g u ^ q) (Ioo 1 b) :=
    hgq_Icc_int.mono_set Ioo_subset_Icc_self
  let Ψ : ℝ → ℝ := fun t => f t ^ p / g t ^ p
  have hΨ_meas : AEStronglyMeasurable Ψ (volume.restrict (Ioo 1 b)) :=
    ((hf.1.aemeasurable.pow_const p).div (hg_meas.aemeasurable.pow_const p)).aestronglyMeasurable
  have hΨ_int_b : IntegrableOn Ψ (Ioo 1 b) := by
    refine ((integrableOn_rpow_of_isAdmissibleHardy hb hf).const_mul (m ^ p)⁻¹).mono' hΨ_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hgt_pos : 0 < g t := hg_pos t (Ioo_subset_Icc_self ht)
    have hmt : m ^ p ≤ g t ^ p :=
      Real.rpow_le_rpow hm_pos.le (ht₀_min (Ioo_subset_Icc_self ht)) (by linarith)
    have hΨ_nonneg : 0 ≤ Ψ t :=
      div_nonneg (Real.rpow_nonneg (hf.2.1 t ht) p) (Real.rpow_pos_of_pos hgt_pos p).le
    rw [Real.norm_of_nonneg hΨ_nonneg]
    dsimp [Ψ]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.rpow_pos_of_pos hm_pos p) hmt)
      (Real.rpow_nonneg (hf.2.1 t ht) p)
  let Φ : ℝ → ℝ := fun x => (∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * x ^ (ε - p)
  have hpointwise : ∀ x ∈ Ioo 1 b,
      (hardyAvg 1 x f) ^ p * x ^ ε ≤ Φ x * ∫ t in Ioo 1 x, Ψ t := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_sub_Icc : Icc 1 x ⊆ Icc 1 b := Icc_subset_Icc le_rfl hx.2.le
    have hx_sub_Ioo : Ioo 1 x ⊆ Ioo 1 b := Ioo_subset_Ioo le_rfl hx.2.le
    let μx : Measure ℝ := volume.restrict (Ioo 1 x)
    have hmem_g : MemLp g (ENNReal.ofReal q) μx := by
      rw [← integrable_norm_rpow_iff (hg_meas.mono_set hx_sub_Ioo)
        (ENNReal.ofReal_pos.mpr hqp.pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hqp.nonneg]
      refine (hgq_int.mono_set hx_sub_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (hg_pos u (hx_sub_Icc (Ioo_subset_Icc_self hu))).le]
    have hmem_fg : MemLp (fun t => f t / g t) (ENNReal.ofReal p) μx := by
      have hfg_meas : AEStronglyMeasurable (fun t => f t / g t) μx :=
        ((hf.1.mono_set hx_sub_Ioo).aemeasurable.div
          (hg_meas.mono_set hx_sub_Ioo).aemeasurable).aestronglyMeasurable
      rw [← integrable_norm_rpow_iff hfg_meas
        (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hpq.nonneg]
      refine (hΨ_int_b.mono_set hx_sub_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hft := hf.2.1 t (hx_sub_Ioo ht)
      have hgt := (hg_pos t (hx_sub_Icc (Ioo_subset_Icc_self ht))).le
      rw [Real.norm_of_nonneg (div_nonneg hft hgt), Real.div_rpow hft hgt p]
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hqp
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
        (hg_pos u (hx_sub_Icc (Ioo_subset_Icc_self hu))).le)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        div_nonneg (hf.2.1 t (hx_sub_Ioo ht))
          (hg_pos t (hx_sub_Icc (Ioo_subset_Icc_self ht))).le)
      hmem_g hmem_fg
    have heq_f : (∫ t in Ioo 1 x, f t) = ∫ t in Ioo 1 x, g t * (f t / g t) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hgt_ne := (hg_pos t (hx_sub_Icc (Ioo_subset_Icc_self ht))).ne'
      exact (mul_div_cancel₀ (f t) hgt_ne).symm
    have heq_Ψ : (∫ t in Ioo 1 x, (f t / g t) ^ p) = ∫ t in Ioo 1 x, Ψ t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      exact Real.div_rpow (hf.2.1 t (hx_sub_Ioo ht))
        (hg_pos t (hx_sub_Icc (Ioo_subset_Icc_self ht))).le p
    rw [← heq_f, heq_Ψ] at hholder
    have hf_int_nonneg : 0 ≤ ∫ t in Ioo 1 x, f t :=
      setIntegral_nonneg measurableSet_Ioo fun t ht => hf.2.1 t (hx_sub_Ioo ht)
    have hgq_nonneg : 0 ≤ ∫ u in Ioo 1 x, g u ^ q :=
      setIntegral_nonneg measurableSet_Ioo fun u hu =>
        Real.rpow_nonneg (hg_pos u (hx_sub_Icc (Ioo_subset_Icc_self hu))).le q
    have hΨ_int_nonneg : 0 ≤ ∫ t in Ioo 1 x, Ψ t :=
      setIntegral_nonneg measurableSet_Ioo fun t ht =>
        div_nonneg (Real.rpow_nonneg (hf.2.1 t (hx_sub_Ioo ht)) p)
          (Real.rpow_pos_of_pos (hg_pos t (hx_sub_Icc (Ioo_subset_Icc_self ht))) p).le
    have havg_bound : hardyAvg 1 x f ≤
        (1 / x) * ((∫ u in Ioo 1 x, g u ^ q) ^ (1 / q) * (∫ t in Ioo 1 x, Ψ t) ^ (1 / p)) := by
      rw [hardyAvg_def]
      exact mul_le_mul_of_nonneg_left hholder (by positivity)
    have havg_nonneg : 0 ≤ hardyAvg 1 x f := by
      rw [hardyAvg_def]
      exact mul_nonneg (by positivity) hf_int_nonneg
    have havg_p : (hardyAvg 1 x f) ^ p ≤
        x ^ (-p) * ((∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * ∫ t in Ioo 1 x, Ψ t) := by
      calc (hardyAvg 1 x f) ^ p
          ≤ ((1 / x) * ((∫ u in Ioo 1 x, g u ^ q) ^ (1 / q) *
              (∫ t in Ioo 1 x, Ψ t) ^ (1 / p))) ^ p :=
            Real.rpow_le_rpow havg_nonneg havg_bound (by linarith)
        _ = (1 / x) ^ p * ((∫ u in Ioo 1 x, g u ^ q) ^ (1 / q) *
              (∫ t in Ioo 1 x, Ψ t) ^ (1 / p)) ^ p :=
            Real.mul_rpow (by positivity)
              (mul_nonneg (Real.rpow_nonneg hgq_nonneg _) (Real.rpow_nonneg hΨ_int_nonneg _))
        _ = (1 / x) ^ p * (((∫ u in Ioo 1 x, g u ^ q) ^ (1 / q)) ^ p *
              ((∫ t in Ioo 1 x, Ψ t) ^ (1 / p)) ^ p) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hgq_nonneg _) (Real.rpow_nonneg hΨ_int_nonneg _)]
        _ = x ^ (-p) * ((∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * ∫ t in Ioo 1 x, Ψ t) := by
            rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
              ← Real.rpow_mul hgq_nonneg, ← Real.rpow_mul hΨ_int_nonneg,
              one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
            have hqp_eq : (1 / q) * p = p - 1 := by
              dsimp [q]
              field_simp [(by linarith : p - 1 ≠ 0), (by linarith : p ≠ 0)]
            rw [hqp_eq]
    calc (hardyAvg 1 x f) ^ p * x ^ ε
        ≤ (x ^ (-p) * ((∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * ∫ t in Ioo 1 x, Ψ t)) * x ^ ε :=
          mul_le_mul_of_nonneg_right havg_p (Real.rpow_pos_of_pos hx_pos ε).le
      _ = Φ x * ∫ t in Ioo 1 x, Ψ t := by
          dsimp [Φ]
          have hxp : x ^ (-p) * x ^ ε = x ^ (ε - p) := by
            rw [← Real.rpow_add hx_pos, neg_add_eq_sub]
          calc (x ^ (-p) * ((∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * ∫ t in Ioo 1 x, Ψ t)) * x ^ ε
              = ((∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * (x ^ (-p) * x ^ ε)) *
                  ∫ t in Ioo 1 x, Ψ t := by ring
            _ = ((∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * x ^ (ε - p)) * ∫ t in Ioo 1 x, Ψ t := by
                rw [hxp]
  have hΦ_meas : AEMeasurable Φ (volume.restrict (Ioo 1 b)) := by
    have h1 := aemeasurable_setIntegral_Ioo hgq_int fun u hu =>
      Real.rpow_nonneg (hg_pos u (Ioo_subset_Icc_self hu)).le q
    exact (h1.pow_const (p - 1)).mul (measurable_id.aemeasurable.pow_const (ε - p))
  have hΦ_nonneg : ∀ x ∈ Ioo 1 b, 0 ≤ Φ x := by
    intro x hx
    refine mul_nonneg (Real.rpow_nonneg ?_ (p - 1))
      (Real.rpow_pos_of_pos (by linarith [hx.1]) _).le
    exact setIntegral_nonneg measurableSet_Ioo fun u hu =>
      Real.rpow_nonneg (hg_pos u (Ioo_subset_Icc_self (Ioo_subset_Ioo le_rfl hx.2.le hu))).le q
  have hΨ_nonneg : ∀ t ∈ Ioo 1 b, 0 ≤ Ψ t := fun t ht =>
    div_nonneg (Real.rpow_nonneg (hf.2.1 t ht) p)
      (Real.rpow_pos_of_pos (hg_pos t (Ioo_subset_Icc_self ht)) p).le
  have hΦ_int : ∀ t ∈ Ioo 1 b, IntegrableOn Φ (Ioo t b) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    let CΦ : ℝ := (∫ u in Ioo 1 b, g u ^ q) ^ (p - 1) * max (t ^ (ε - p)) (b ^ (ε - p))
    refine IntegrableOn.of_bound (by simp)
      (hΦ_meas.mono_set (Ioo_subset_Ioo ht.1.le le_rfl)).aestronglyMeasurable CΦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_mem : x ∈ Ioo 1 b := ⟨lt_trans ht.1 hx.1, hx.2⟩
    rw [Real.norm_of_nonneg (hΦ_nonneg x hx_mem)]
    have hint_le : (∫ u in Ioo 1 x, g u ^ q) ≤ ∫ u in Ioo 1 b, g u ^ q := by
      refine setIntegral_mono_set hgq_int ?_
        (Filter.Eventually.of_forall (Ioo_subset_Ioo le_rfl hx.2.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact Real.rpow_nonneg (hg_pos u (Ioo_subset_Icc_self hu)).le q
    have hint_nonneg : 0 ≤ ∫ u in Ioo 1 x, g u ^ q :=
      setIntegral_nonneg measurableSet_Ioo fun u hu =>
        Real.rpow_nonneg (hg_pos u (Ioo_subset_Icc_self (Ioo_subset_Ioo le_rfl hx.2.le hu))).le q
    have hxεp_le : x ^ (ε - p) ≤ max (t ^ (ε - p)) (b ^ (ε - p)) := by
      by_cases hεp : 0 ≤ ε - p
      · exact le_trans (Real.rpow_le_rpow hx_pos.le hx.2.le hεp) (le_max_right _ _)
      · push Not at hεp
        exact le_trans (Real.rpow_le_rpow_of_nonpos ht_pos hx.1.le hεp.le) (le_max_left _ _)
    exact mul_le_mul (Real.rpow_le_rpow hint_nonneg hint_le (by linarith)) hxεp_le
      (Real.rpow_pos_of_pos hx_pos _).le
      (Real.rpow_nonneg (hint_nonneg.trans hint_le) (p - 1))
  have hLHS_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 b)] fun x => (hardyAvg 1 x f) ^ p * x ^ ε := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    refine mul_nonneg (Real.rpow_nonneg ?_ p) (Real.rpow_pos_of_pos hx_pos ε).le
    rw [hardyAvg_def]
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun u hu =>
        hf.2.1 u (Ioo_subset_Ioo le_rfl hx.2.le hu))
  have hKRHS_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 b)] fun t => K * (f t ^ p * t ^ ε) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg hK (mul_nonneg (Real.rpow_nonneg (hf.2.1 t ht) p)
      (Real.rpow_pos_of_pos (by linarith [ht.1]) ε).le)
  have h1 : ENNReal.ofReal (hardyLHS 1 b p ε f) ≤
      ∫⁻ x in Ioo 1 b, ENNReal.ofReal (Φ x * ∫ t in Ioo 1 x, Ψ t) := by
    rw [hardyLHS_def, ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_ae]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    exact ENNReal.ofReal_le_ofReal (hpointwise x hx)
  have h2 := lintegral_mul_setIntegral_Ioo_swap hΦ_meas hΦ_nonneg hΨ_meas.aemeasurable hΨ_nonneg
    (fun x hx => hΨ_int_b.mono_set (Ioo_subset_Ioo le_rfl hx.2.le)) hΦ_int
  have h3 : (∫⁻ t in Ioo 1 b, ENNReal.ofReal ((∫ x in Ioo t b, Φ x) * Ψ t)) ≤
      ENNReal.ofReal (K * hardyRHS 1 b p ε f) := by
    rw [hardyRHS_def, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hf.2.2.const_mul K) hKRHS_ae]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hgt_pos : 0 < g t := hg_pos t (Ioo_subset_Icc_self ht)
    have hwt_pos : 0 < g t ^ p * t ^ ε :=
      mul_pos (Real.rpow_pos_of_pos hgt_pos p) (Real.rpow_pos_of_pos (by linarith [ht.1]) ε)
    have hstar : (∫ x in Ioo t b, Φ x) ≤ K * (g t ^ p * t ^ ε) := by
      have hM_eq : upperKernel b p ε g t = (g t ^ p * t ^ ε)⁻¹ * ∫ x in Ioo t b, Φ x := by
        rw [upperKernel_def, upperKernelStar_def]
      have hMt := hM t ht
      rw [hM_eq] at hMt
      calc ∫ x in Ioo t b, Φ x
          = (g t ^ p * t ^ ε) * ((g t ^ p * t ^ ε)⁻¹ * ∫ x in Ioo t b, Φ x) :=
            (mul_inv_cancel_left₀ hwt_pos.ne' _).symm
        _ ≤ (g t ^ p * t ^ ε) * K := mul_le_mul_of_nonneg_left hMt hwt_pos.le
        _ = K * (g t ^ p * t ^ ε) := mul_comm _ _
    calc (∫ x in Ioo t b, Φ x) * Ψ t
        ≤ (K * (g t ^ p * t ^ ε)) * (f t ^ p / g t ^ p) :=
          mul_le_mul_of_nonneg_right hstar (hΨ_nonneg t ht)
      _ = K * (f t ^ p * t ^ ε) := by
          have hgp_ne : g t ^ p ≠ 0 := (Real.rpow_pos_of_pos hgt_pos p).ne'
          field_simp [hgp_ne]
  have hKRHS_nonneg : 0 ≤ K * hardyRHS 1 b p ε f := by
    rw [hardyRHS_def]
    exact mul_nonneg hK (setIntegral_nonneg measurableSet_Ioo fun t ht =>
      mul_nonneg (Real.rpow_nonneg (hf.2.1 t ht) p)
        (Real.rpow_pos_of_pos (by linarith [ht.1]) ε).le)
  exact (ENNReal.ofReal_le_ofReal_iff hKRHS_nonneg).mp (h1.trans (h2.le.trans h3))

/-- Upper bound for the sharp Hardy constant on `(1, b)` from any continuous positive test
weight `g` (Section 2, line 317): $d(1, b, p, \epsilon) \le \sup_{1 < t < b} M(g, t)$. -/
theorem hardyBestConst_le_of_upperKernel_bound {b p ε K : ℝ} (hb : 1 < b) (hp : 1 < p)
    (hK : 0 ≤ K) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 1 b))
    (hg_pos : ∀ x ∈ Icc 1 b, 0 < g x)
    (hM : ∀ t ∈ Ioo 1 b, upperKernel b p ε g t ≤ K) :
    hardyBestConst 1 b p ε ≤ K := by
  rw [hardyBestConst_def]
  refine csInf_le ⟨0, fun C hC => hC.1⟩ ?_
  exact ⟨hK, fun f hf => (hardyLHS_le_of_upperKernel_bound hb hp hK hg_cont hg_pos hM hf).2⟩

/-! ### Remark 2.1 (`g(x) = x^{-(1+ε)/(pq)}`) and properties of `hardyBestConst` -/

/-- Remark 2.1 kernel bound (lines 327–343): for $g(x) = x^{-(1+\epsilon)/(pq)}$ and
$\epsilon < p - 1$, $M(g, t) \le \beta^p$ for all $t \in (1, b)$. -/
theorem upperKernel_rpow_le_beta_rpow {b p ε t : ℝ} (hb : 1 < b) (hp : 1 < p)
    (hε : ε < p - 1) (ht : t ∈ Ioo 1 b) :
    upperKernel b p ε (fun x => x ^ (-(1 + ε) / (p * (p / (p - 1))))) t ≤
      betaParam p ε ^ p := by
  let q : ℝ := p / (p - 1)
  let g : ℝ → ℝ := fun x => x ^ (-(1 + ε) / (p * q))
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hq_pos : 0 < q := div_pos hp_pos hp1_pos
  have hβ_pos : 0 < betaParam p ε := betaParam_pos hp hε
  have hinv_β : (betaParam p ε)⁻¹ = (p - 1 - ε) / p := by
    rw [betaParam_def, inv_div]
  have hinner_val : ∀ x ∈ Ioo 1 b,
      (∫ u in Ioo 1 x, g u ^ q) = betaParam p ε * (x ^ ((p - 1 - ε) / p) - 1) := by
    intro x hx
    have heq : Set.EqOn (fun u => g u ^ q) (fun u => u ^ (-(1 + ε) / p)) (Ioo 1 x) := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      dsimp [g]
      rw [← Real.rpow_mul hu_pos.le]
      congr 1
      field_simp [hp_pos.ne', hq_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le]
    have hexp1 : -(1 + ε) / p + 1 = (p - 1 - ε) / p := by
      field_simp [hp_pos.ne']
      ring
    have hexp : -1 < -(1 + ε) / p := by
      have hpos : 0 < (p - 1 - ε) / p := div_pos (by linarith) hp_pos
      linarith
    rw [integral_rpow (Or.inl hexp), Real.one_rpow, hexp1, ← hinv_β, div_inv_eq_mul, mul_comm]
  let r : ℝ := -(p - 1 - ε) / p - 1
  have hr1 : r + 1 = -(p - 1 - ε) / p := by ring
  have hr1_neg : r + 1 < 0 := by
    rw [hr1]
    exact div_neg_of_neg_of_pos (by linarith) hp_pos
  have hstar_bound : upperKernelStar b p ε g t ≤ betaParam p ε ^ p * t ^ (r + 1) := by
    rw [upperKernelStar_def]
    have hpt_le : Set.EqOn (fun x => (∫ u in Ioo 1 x, g u ^ q) ^ (p - 1) * x ^ (ε - p))
        (fun x => (betaParam p ε * (x ^ ((p - 1 - ε) / p) - 1)) ^ (p - 1) * x ^ (ε - p))
        (Ioo t b) := by
      intro x hx
      dsimp only
      rw [hinner_val x ⟨lt_trans ht.1 hx.1, hx.2⟩]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt_le]
    have hdom_int : IntegrableOn (fun x => betaParam p ε ^ (p - 1) * x ^ r) (Ioo t b) := by
      refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
      refine ContinuousOn.integrableOn_Icc ?_
      refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (by linarith [ht.1, hx.1] : x ≠ 0)
    have hmono : (∫ x in Ioo t b,
          (betaParam p ε * (x ^ ((p - 1 - ε) / p) - 1)) ^ (p - 1) * x ^ (ε - p)) ≤
        ∫ x in Ioo t b, betaParam p ε ^ (p - 1) * x ^ r := by
      have hlhs_int : IntegrableOn
          (fun x => (betaParam p ε * (x ^ ((p - 1 - ε) / p) - 1)) ^ (p - 1) * x ^ (ε - p))
          (Ioo t b) := by
        refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
        refine ContinuousOn.integrableOn_Icc ?_
        refine ContinuousOn.mul ?_ (ContinuousOn.rpow_const continuousOn_id fun x hx =>
          Or.inl (by linarith [ht.1, hx.1] : x ≠ 0))
        refine ContinuousOn.rpow_const ?_ fun x hx => ?_
        · exact ContinuousOn.mul continuousOn_const
            ((ContinuousOn.rpow_const continuousOn_id fun x hx =>
              Or.inl (by linarith [ht.1, hx.1] : x ≠ 0)).sub continuousOn_const)
        · left
          have hx1 : 1 < x := lt_of_lt_of_le ht.1 hx.1
          have hpow1 : 1 < x ^ ((p - 1 - ε) / p) :=
            Real.one_lt_rpow hx1 (div_pos (by linarith) hp_pos)
          exact (mul_pos hβ_pos (sub_pos.mpr hpow1)).ne'
      refine setIntegral_mono_on hlhs_int hdom_int measurableSet_Ioo fun x hx => ?_
      have hx1 : 1 < x := lt_trans ht.1 hx.1
      have hx_pos : 0 < x := by linarith
      have hsub_nonneg : 0 ≤ x ^ ((p - 1 - ε) / p) - 1 :=
        sub_nonneg.mpr (Real.one_le_rpow hx1.le (div_nonneg (by linarith) hp_pos.le))
      have hsub_le : x ^ ((p - 1 - ε) / p) - 1 ≤ x ^ ((p - 1 - ε) / p) := sub_le_self _ zero_le_one
      have hbase_le : (betaParam p ε * (x ^ ((p - 1 - ε) / p) - 1)) ^ (p - 1) ≤
          betaParam p ε ^ (p - 1) * x ^ (((p - 1 - ε) / p) * (p - 1)) := by
        calc (betaParam p ε * (x ^ ((p - 1 - ε) / p) - 1)) ^ (p - 1)
            ≤ (betaParam p ε * x ^ ((p - 1 - ε) / p)) ^ (p - 1) :=
              Real.rpow_le_rpow (mul_nonneg hβ_pos.le hsub_nonneg)
                (mul_le_mul_of_nonneg_left hsub_le hβ_pos.le) hp1_pos.le
          _ = betaParam p ε ^ (p - 1) * (x ^ ((p - 1 - ε) / p)) ^ (p - 1) :=
              Real.mul_rpow hβ_pos.le (Real.rpow_pos_of_pos hx_pos _).le
          _ = betaParam p ε ^ (p - 1) * x ^ (((p - 1 - ε) / p) * (p - 1)) := by
              rw [← Real.rpow_mul hx_pos.le]
      have hexp_eq : ((p - 1 - ε) / p) * (p - 1) + (ε - p) = r := by
        dsimp [r]
        field_simp [hp_pos.ne']
        ring
      calc (betaParam p ε * (x ^ ((p - 1 - ε) / p) - 1)) ^ (p - 1) * x ^ (ε - p)
          ≤ (betaParam p ε ^ (p - 1) * x ^ (((p - 1 - ε) / p) * (p - 1))) * x ^ (ε - p) :=
            mul_le_mul_of_nonneg_right hbase_le (Real.rpow_pos_of_pos hx_pos _).le
        _ = betaParam p ε ^ (p - 1) * (x ^ (((p - 1 - ε) / p) * (p - 1)) * x ^ (ε - p)) := by ring
        _ = betaParam p ε ^ (p - 1) * x ^ r := by
            rw [← Real.rpow_add hx_pos, hexp_eq]
    have h0_not_mem : (0 : ℝ) ∉ Set.uIcc t b := by
      rw [Set.uIcc_of_le ht.2.le]
      intro h0
      linarith [h0.1, ht.1]
    have hr_ne : r ≠ -1 := by linarith
    have heval : (∫ x in Ioo t b, betaParam p ε ^ (p - 1) * x ^ r) =
        betaParam p ε ^ p * (t ^ (r + 1) - b ^ (r + 1)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.2.le,
        integral_rpow (Or.inr ⟨hr_ne, h0_not_mem⟩)]
      have hr1_eq : r + 1 = -(betaParam p ε)⁻¹ := by
        rw [hr1, hinv_β]
        ring
      rw [hr1_eq]
      have hβp : betaParam p ε ^ (p - 1) * betaParam p ε = betaParam p ε ^ p := by
        calc betaParam p ε ^ (p - 1) * betaParam p ε
            = betaParam p ε ^ (p - 1) * betaParam p ε ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = betaParam p ε ^ ((p - 1) + 1) := (Real.rpow_add hβ_pos _ _).symm
          _ = betaParam p ε ^ p := by ring_nf
      calc betaParam p ε ^ (p - 1) * ((b ^ (-(betaParam p ε)⁻¹) - t ^ (-(betaParam p ε)⁻¹)) /
              (-(betaParam p ε)⁻¹))
          = (betaParam p ε ^ (p - 1) * betaParam p ε) *
              (t ^ (-(betaParam p ε)⁻¹) - b ^ (-(betaParam p ε)⁻¹)) := by
            field_simp [hβ_pos.ne']
            ring
        _ = betaParam p ε ^ p * (t ^ (-(betaParam p ε)⁻¹) - b ^ (-(betaParam p ε)⁻¹)) := by
            rw [hβp]
    refine hmono.trans ?_
    rw [heval]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hβ_pos.le p)
    have hb_rpow_pos : 0 < b ^ (r + 1) := Real.rpow_pos_of_pos (by linarith [hb]) _
    linarith
  have ht_pos : 0 < t := by linarith [ht.1]
  have hwt_eq : g t ^ p * t ^ ε = t ^ (r + 1) := by
    dsimp [g]
    rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
    congr 1
    dsimp [r, q]
    field_simp [hp_pos.ne', hp1_pos.ne']
    ring
  rw [upperKernel_def, hwt_eq]
  have htr_pos : 0 < t ^ (r + 1) := Real.rpow_pos_of_pos ht_pos _
  calc (t ^ (r + 1))⁻¹ * upperKernelStar b p ε g t
      ≤ (t ^ (r + 1))⁻¹ * (betaParam p ε ^ p * t ^ (r + 1)) :=
        mul_le_mul_of_nonneg_left hstar_bound (inv_nonneg.mpr htr_pos.le)
    _ = ((t ^ (r + 1))⁻¹ * t ^ (r + 1)) * betaParam p ε ^ p := by ring
    _ = betaParam p ε ^ p := by rw [inv_mul_cancel₀ htr_pos.ne', one_mul]

/-- The sharp Hardy constant `hardyBestConst a b p ε` is always nonnegative. -/
theorem hardyBestConst_nonneg (a b p ε : ℝ) : 0 ≤ hardyBestConst a b p ε := by
  rw [hardyBestConst_def]
  exact Real.sInf_nonneg fun _ hC => hC.1

/-- Classical weighted Hardy upper bound (Remark 2.1, line 342):
$d(a, b, p, \epsilon) \le \beta^p = \left(\frac{p}{p - 1 - \epsilon}\right)^p$ for
$0 < a < b$, $1 < p$, and $\epsilon < p - 1$. -/
theorem hardyBestConst_le_beta_rpow {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) :
    hardyBestConst a b p ε ≤ betaParam p ε ^ p := by
  rw [hardyBestConst_eq_one_div ha hab]
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  let g : ℝ → ℝ := fun x => x ^ (-(1 + ε) / (p * (p / (p - 1))))
  have hg_cont : ContinuousOn g (Icc 1 (b / a)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1] : x ≠ 0)
  have hg_pos : ∀ x ∈ Icc 1 (b / a), 0 < g x := fun x hx =>
    Real.rpow_pos_of_pos (by linarith [hx.1]) _
  have hβ_nonneg : 0 ≤ betaParam p ε ^ p := Real.rpow_nonneg (betaParam_pos hp hε).le p
  exact hardyBestConst_le_of_upperKernel_bound hba hp hβ_nonneg hg_cont hg_pos
    fun t ht => upperKernel_rpow_le_beta_rpow hba hp hε ht

/-- The weighted Hardy inequality holds with the sharp constant `hardyBestConst a b p ε` for
every admissible function `f` when `0 < a < b`, `1 < p`, and `ε < p - 1`. -/
theorem hardyLHS_le_hardyBestConst {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) {f : ℝ → ℝ} (hf : IsAdmissibleHardy a b p ε f) :
    hardyLHS a b p ε f ≤ hardyBestConst a b p ε * hardyRHS a b p ε f := by
  rw [hardyBestConst_def]
  set S : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ g : ℝ → ℝ, IsAdmissibleHardy a b p ε g →
    hardyLHS a b p ε g ≤ C * hardyRHS a b p ε g}
  have hS_ne : S.Nonempty := by
    refine ⟨betaParam p ε ^ p, Real.rpow_nonneg (betaParam_pos hp hε).le p, fun g hg => ?_⟩
    have hba : 1 < b / a := (one_lt_div ha).mpr hab
    let g₀ : ℝ → ℝ := fun x => x ^ (-(1 + ε) / (p * (p / (p - 1))))
    have hg₀_cont : ContinuousOn g₀ (Icc 1 (b / a)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1] : x ≠ 0)
    have hg₀_pos : ∀ x ∈ Icc 1 (b / a), 0 < g₀ x := fun x hx =>
      Real.rpow_pos_of_pos (by linarith [hx.1]) _
    have hβ_nonneg : 0 ≤ betaParam p ε ^ p := Real.rpow_nonneg (betaParam_pos hp hε).le p
    have h1 := (hardyLHS_le_of_upperKernel_bound hba hp hβ_nonneg hg₀_cont hg₀_pos
      (fun t ht => upperKernel_rpow_le_beta_rpow hba hp hε ht)
      ((isAdmissibleHardy_scaled_iff ha g).mp hg)).2
    rw [hardyLHS_scaled ha hab g, hardyRHS_scaled ha hab g]
    have haε : 0 ≤ a ^ (ε + 1) := (Real.rpow_pos_of_pos ha (ε + 1)).le
    calc a ^ (ε + 1) * hardyLHS 1 (b / a) p ε (fun y => g (a * y))
        ≤ a ^ (ε + 1) * (betaParam p ε ^ p * hardyRHS 1 (b / a) p ε (fun y => g (a * y))) :=
          mul_le_mul_of_nonneg_left h1 haε
      _ = betaParam p ε ^ p * (a ^ (ε + 1) * hardyRHS 1 (b / a) p ε (fun y => g (a * y))) := by
          ring
  have hRHS_nonneg : 0 ≤ hardyRHS a b p ε f := by
    rw [hardyRHS_def]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx => ?_
    exact mul_nonneg (Real.rpow_nonneg (hf.2.1 x hx) p)
      (Real.rpow_pos_of_pos (lt_trans ha hx.1) ε).le
  rcases eq_or_lt_of_le hRHS_nonneg with hRHS0 | hRHS_pos
  · obtain ⟨C₀, hC₀⟩ := hS_ne
    have h0 := hC₀.2 f hf
    rw [← hRHS0, mul_zero] at h0 ⊢
    exact h0
  · have hdiv : hardyLHS a b p ε f / hardyRHS a b p ε f ≤ sInf S := by
      refine le_csInf hS_ne fun C hC => ?_
      exact (div_le_iff₀ hRHS_pos).mpr (hC.2 f hf)
    exact (div_le_iff₀ hRHS_pos).mp hdiv

/-! ### Lower-bound kernel reduction via Tonelli (lines 487–499) -/

/-- Lower-bound kernel reduction via Tonelli's theorem (Section 4, lines 487–499):
if `f` is admissible on `(1, b)` and
$K t^\epsilon f(t)^{p-1} \le \int_t^b (\int_1^x f(u)\,du)^{p-1} x^{\epsilon - p}\,dx$
for all $t \in (1, b)$, then
$K \int_1^b f(x)^p x^\epsilon\,dx \le \int_1^b (x^{-1}\int_1^x f(t)\,dt)^p x^\epsilon\,dx$. -/
theorem hardyLHS_ge_of_lowerKernel_bound {b p ε K : ℝ} (hb : 1 < b) (hp : 1 < p)
    (hK : 0 ≤ K) {f : ℝ → ℝ} (hf : IsAdmissibleHardy 1 b p ε f)
    (hM : ∀ t ∈ Ioo 1 b,
      K * (t ^ ε * f t ^ (p - 1)) ≤
        ∫ x in Ioo t b, (∫ u in Ioo 1 x, f u) ^ (p - 1) * x ^ (ε - p)) :
    K * hardyRHS 1 b p ε f ≤ hardyLHS 1 b p ε f := by
  have hf_int := integrableOn_of_isAdmissibleHardy hb hp hf
  have hLHS_int := integrableOn_hardyLHS_of_isAdmissibleHardy hb hp hf
  let Φ : ℝ → ℝ := fun x => (∫ u in Ioo 1 x, f u) ^ (p - 1) * x ^ (ε - p)
  have hΦ_meas : AEMeasurable Φ (volume.restrict (Ioo 1 b)) := by
    have h1 := aemeasurable_setIntegral_Ioo hf_int hf.2.1
    exact (h1.pow_const (p - 1)).mul (measurable_id.aemeasurable.pow_const (ε - p))
  have hΦ_nonneg : ∀ x ∈ Ioo 1 b, 0 ≤ Φ x := by
    intro x hx
    refine mul_nonneg (Real.rpow_nonneg ?_ (p - 1))
      (Real.rpow_pos_of_pos (by linarith [hx.1]) _).le
    exact setIntegral_nonneg measurableSet_Ioo fun u hu =>
      hf.2.1 u (Ioo_subset_Ioo le_rfl hx.2.le hu)
  have hΦ_int : ∀ t ∈ Ioo 1 b, IntegrableOn Φ (Ioo t b) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    let I₀ : ℝ := ∫ u in Ioo 1 b, f u
    have hI₀_nonneg : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo fun u hu => hf.2.1 u hu
    let CΦ : ℝ := I₀ ^ (p - 1) * max (t ^ (ε - p)) (b ^ (ε - p))
    refine IntegrableOn.of_bound (by simp)
      (hΦ_meas.mono_set (Ioo_subset_Ioo ht.1.le le_rfl)).aestronglyMeasurable CΦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_mem : x ∈ Ioo 1 b := ⟨lt_trans ht.1 hx.1, hx.2⟩
    rw [Real.norm_of_nonneg (hΦ_nonneg x hx_mem)]
    have hint_le : (∫ u in Ioo 1 x, f u) ≤ I₀ := by
      refine setIntegral_mono_set hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioo hf.2.1)
        (Filter.Eventually.of_forall (Ioo_subset_Ioo le_rfl hx.2.le))
    have hint_nonneg : 0 ≤ ∫ u in Ioo 1 x, f u :=
      setIntegral_nonneg measurableSet_Ioo fun u hu =>
        hf.2.1 u (Ioo_subset_Ioo le_rfl hx.2.le hu)
    have hxεp_le : x ^ (ε - p) ≤ max (t ^ (ε - p)) (b ^ (ε - p)) := by
      by_cases hεp : 0 ≤ ε - p
      · exact le_trans (Real.rpow_le_rpow hx_pos.le hx.2.le hεp) (le_max_right _ _)
      · push Not at hεp
        exact le_trans (Real.rpow_le_rpow_of_nonpos ht_pos hx.1.le hεp.le) (le_max_left _ _)
    exact mul_le_mul (Real.rpow_le_rpow hint_nonneg hint_le (by linarith)) hxεp_le
      (Real.rpow_pos_of_pos hx_pos _).le (Real.rpow_nonneg hI₀_nonneg (p - 1))
  have hLHS_eq : ∀ x ∈ Ioo 1 b,
      (hardyAvg 1 x f) ^ p * x ^ ε = Φ x * ∫ t in Ioo 1 x, f t := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    set A : ℝ := ∫ u in Ioo 1 x, f u
    have hA_nonneg : 0 ≤ A :=
      setIntegral_nonneg measurableSet_Ioo fun u hu =>
        hf.2.1 u (Ioo_subset_Ioo le_rfl hx.2.le hu)
    have hAp : A ^ p = A ^ (p - 1) * A := by
      have hp_eq : p = (p - 1) + 1 := by ring
      conv_lhs => rw [hp_eq]
      rw [Real.rpow_add' hA_nonneg (by linarith : (p - 1) + 1 ≠ 0), Real.rpow_one]
    have hxp : (1 / x) ^ p * x ^ ε = x ^ (ε - p) := by
      rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
        ← Real.rpow_add hx_pos, neg_add_eq_sub]
    rw [hardyAvg_def, Real.mul_rpow (by positivity) hA_nonneg]
    dsimp [Φ]
    calc ((1 / x) ^ p * A ^ p) * x ^ ε
        = ((1 / x) ^ p * (A ^ (p - 1) * A)) * x ^ ε := by rw [hAp]
      _ = (A ^ (p - 1) * ((1 / x) ^ p * x ^ ε)) * A := by ring
      _ = (A ^ (p - 1) * x ^ (ε - p)) * A := by rw [hxp]
  have hLHS_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 b)] fun x => (hardyAvg 1 x f) ^ p * x ^ ε := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [hLHS_eq x hx]
    exact mul_nonneg (hΦ_nonneg x hx)
      (setIntegral_nonneg measurableSet_Ioo fun t ht =>
        hf.2.1 t (Ioo_subset_Ioo le_rfl hx.2.le ht))
  have hKRHS_ae : 0 ≤ᵐ[volume.restrict (Ioo 1 b)] fun t => K * (f t ^ p * t ^ ε) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg hK (mul_nonneg (Real.rpow_nonneg (hf.2.1 t ht) p)
      (Real.rpow_pos_of_pos (by linarith [ht.1]) ε).le)
  have h1 : ENNReal.ofReal (K * hardyRHS 1 b p ε f) ≤
      ∫⁻ t in Ioo 1 b, ENNReal.ofReal ((∫ x in Ioo t b, Φ x) * f t) := by
    rw [hardyRHS_def, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hf.2.2.const_mul K) hKRHS_ae]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hft := hf.2.1 t ht
    have hfp : f t ^ p = f t ^ (p - 1) * f t := by
      have hp_eq : p = (p - 1) + 1 := by ring
      conv_lhs => rw [hp_eq]
      rw [Real.rpow_add' hft (by linarith : (p - 1) + 1 ≠ 0), Real.rpow_one]
    calc K * (f t ^ p * t ^ ε)
        = (K * (t ^ ε * f t ^ (p - 1))) * f t := by rw [hfp]; ring
      _ ≤ (∫ x in Ioo t b, Φ x) * f t :=
          mul_le_mul_of_nonneg_right (hM t ht) hft
  have h2 := lintegral_mul_setIntegral_Ioo_swap hΦ_meas hΦ_nonneg hf.1.aemeasurable hf.2.1
    (fun x hx => hf_int.mono_set (Ioo_subset_Ioo le_rfl hx.2.le)) hΦ_int
  have h3 : (∫⁻ x in Ioo 1 b, ENNReal.ofReal (Φ x * ∫ t in Ioo 1 x, f t)) =
      ENNReal.ofReal (hardyLHS 1 b p ε f) := by
    rw [hardyLHS_def, ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_ae]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [hLHS_eq x hx]
  refine (ENNReal.ofReal_le_ofReal_iff ?_).mp (h1.trans (h2.symm.le.trans h3.le))
  rw [hardyLHS_def]
  exact integral_nonneg_of_ae hLHS_ae

/-- Lower bound for the sharp Hardy constant on `(1, b)` from an admissible test function `f`
with positive weighted $L^p$ integral (Section 4, line 498):
$K \le d(1, b, p, \epsilon)$. -/
theorem hardyBestConst_ge_of_lowerKernel_bound {b p ε K : ℝ} (hb : 1 < b) (hp : 1 < p)
    (hK : 0 ≤ K) {f : ℝ → ℝ} (hf : IsAdmissibleHardy 1 b p ε f)
    (hRHS : 0 < hardyRHS 1 b p ε f)
    (hM : ∀ t ∈ Ioo 1 b,
      K * (t ^ ε * f t ^ (p - 1)) ≤
        ∫ x in Ioo t b, (∫ u in Ioo 1 x, f u) ^ (p - 1) * x ^ (ε - p)) :
    K ≤ hardyBestConst 1 b p ε := by
  have hge := hardyLHS_ge_of_lowerKernel_bound hb hp hK hf hM
  rw [hardyBestConst_def]
  refine le_csInf (hardyBestConst_set_nonempty hb hp) fun C hC => ?_
  have hle := hC.2 f hf
  exact le_of_mul_le_mul_right (hge.trans hle) hRHS

end

end Papers.arxiv_2606_09067
