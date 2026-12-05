module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.Defs
public import PaperLib.Analysis.Prestarlike.StieltjesClass
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Section 4: Hausdorff–Stieltjes Class and Analytic Closure Lemmas

This module formalizes Section 4 of Jiangtao Li's paper *The derived set of multiple star
polylogarithms* (`arXiv:2609.03653`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `InStieltjesT`: the normalized Hausdorff–Stieltjes class $\mathfrak{T}$ of holomorphic functions
  on $\Lambda = \mathbb{C} \setminus [1, +\infty)$ represented by Borel probability measures on
  $[0, 1]$, bridged directly to `Complex.InUnitStieltjesClass`.
* Origin-atom extraction (`tendsto_unitStieltjesTransform_neg_atTop`,
  `tendsto_neg_atTop_of_eqOn_unitStieltjesTransform`, `measureReal_zero_eq_of_tendsto_neg_atTop`,
  `inStieltjesT_sub_atom_of_tendsto_neg_atTop`) and imaginary-axis growth
  (`tendsto_div_I_mul_atTop_of_inStieltjesT`).
* Analytic closure under locally uniform convergence on $\Lambda$
  (`inStieltjesT_of_tendstoLocallyUniformlyOn`, `inStieltjesT_closure_locallyUniform_slitOne`)
  and under convergence of Hausdorff moments
  (`tendstoLocallyUniformlyOn_unitStieltjesTransform_of_tendsto_moments`,
  `tendstoLocallyUniformlyOn_iteratedDeriv_unitStieltjesTransform_of_tendsto_moments`).
* Lemma `Stieltjescriterion` (`stieltjesCriterion`), Lemma `quotientlemma` (`quotientLemma`,
  `quotient_den_ne_zero`, `pick_quotient_im_formula`), Lemma `involution` (`involutionJ`,
  `involution`), and concrete non-vacuity and boundary witnesses.

## Source correspondence

Corresponds to Section 4 (equations `\eqref{Tclass}`–`\eqref{Jdef}`, Lemma `Stieltjescriterion`,
Lemma `quotientlemma`, and Lemma `involution`) of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval ENNReal NNReal Polynomial

namespace Papers.arxiv_2609_03653

/-! ### Helper Kernel Bounds on `slitOne` -/

section Helpers

private lemma one_notMem_slitOne : (1 : ℂ) ∉ slitOne := by
  rw [mem_slitOne_iff]
  simp

private lemma zero_mem_slitOne : (0 : ℂ) ∈ slitOne :=
  mem_slitOne_iff.mpr (Or.inr (by simp))

private lemma ne_one_of_mem_slitOne {z : ℂ} (hz : z ∈ slitOne) : z ≠ 1 :=
  fun h ↦ one_notMem_slitOne (h ▸ hz)

private lemma one_sub_ne_zero_of_mem_slitOne {z : ℂ} (hz : z ∈ slitOne) : 1 - z ≠ 0 :=
  sub_ne_zero.mpr (ne_one_of_mem_slitOne hz).symm

private lemma one_sub_mul_ne_zero_slitOne {z : ℂ} (hz : z ∈ slitOne) (t : unitInterval) :
    1 - z * (t : ℝ) ≠ 0 := by
  intro h0
  have hzt : z * (t : ℝ) = 1 := (sub_eq_zero.mp h0).symm
  have ht0 : (t : ℝ) ≠ 0 := by
    intro ht
    rw [ht, Complex.ofReal_zero, mul_zero] at hzt
    exact zero_ne_one hzt
  have hz_eq : z = (((t : ℝ)⁻¹ : ℝ) : ℂ) := by
    have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    calc z = (z * (t : ℝ)) * ((t : ℝ) : ℂ)⁻¹ := by rw [mul_inv_cancel_right₀ htc]
      _ = 1 * ((t : ℝ) : ℂ)⁻¹ := by rw [hzt]
      _ = (((t : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [mem_slitOne_iff, hz_eq, Complex.ofReal_im, Complex.ofReal_re] at hz
  rcases hz with him | hre
  · exact him rfl
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have h1 : (1 : ℝ) ≤ (t : ℝ)⁻¹ := (one_le_inv₀ ht_pos).mpr t.2.2
    linarith

private lemma one_sub_ofReal_mul_ne_zero_slitOne {z : ℂ} (hz : z ∈ slitOne) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 1 - (t : ℂ) * z ≠ 0 := by
  have h := one_sub_mul_ne_zero_slitOne hz ⟨t, ht0, ht1⟩
  simpa [mul_comm] using h

private lemma exists_pos_lower_bound_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ slitOne) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ t : unitInterval, c ≤ ‖1 - z * (t : ℝ)‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, by simp⟩
  · have hprod : IsCompact (K ×ˢ (Set.univ : Set unitInterval)) := hK.prod isCompact_univ
    have hne : (K ×ˢ (Set.univ : Set unitInterval)).Nonempty := hKne.prod Set.univ_nonempty
    have hcont : Continuous (fun p : ℂ × unitInterval ↦ ‖1 - p.1 * (p.2 : ℝ)‖) := by fun_prop
    obtain ⟨p₀, hp₀, hmin⟩ := hprod.exists_isMinOn hne hcont.continuousOn
    refine ⟨‖1 - p₀.1 * (p₀.2 : ℝ)‖, ?_, fun z hz t ↦ ?_⟩
    · exact norm_pos_iff.mpr (one_sub_mul_ne_zero_slitOne (hK_sub hp₀.1) p₀.2)
    · exact hmin (Set.mk_mem_prod hz (mem_univ t))

private lemma exists_pos_lower_bound_Icc {z : ℂ} (hz : z ∈ slitOne) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ ‖1 - (t : ℂ) * z‖ := by
  obtain ⟨c, hc, hbound⟩ :=
    exists_pos_lower_bound_on_compact isCompact_singleton (Set.singleton_subset_iff.mpr hz)
  refine ⟨c, hc, fun t ht ↦ ?_⟩
  simpa [mul_comm] using hbound z rfl ⟨t, ht⟩

private lemma integrable_inv_one_sub_unitInterval (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    {z : ℂ} (hz : z ∈ slitOne) :
    Integrable (fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹) ρ := by
  have hcont : Continuous (fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹) :=
    Continuous.inv₀ (by fun_prop) (one_sub_mul_ne_zero_slitOne hz)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma im_inv_one_sub_mul (z : ℂ) (t : ℝ) :
    ((1 - (t : ℂ) * z)⁻¹).im = t * z.im / Complex.normSq (1 - (t : ℂ) * z) := by
  rw [Complex.inv_im, neg_div]
  have him : (1 - (t : ℂ) * z).im = -t * z.im := by
    simp [Complex.sub_im, Complex.mul_im]
  rw [him, neg_mul, neg_div, neg_neg]

end Helpers

/-! ### 1. The Normalized Hausdorff–Stieltjes Class `InStieltjesT` -/

section StieltjesClassDef

/-- The normalized Hausdorff–Stieltjes class $\mathfrak{T}$ of holomorphic functions on
$\Lambda = \{z \in \mathbb{C} \mid \mathrm{Im}\, z \neq 0 \lor \mathrm{Re}\, z < 1\}$ admitting
the representation $h(z) = \int_{[0, 1]} (1 - t z)^{-1}\, d\mu(t)$ for a Borel probability
measure $\mu$ on $[0, 1]$ (equation `\eqref{Tclass}` in Section 4). -/
def InStieltjesT (h : ℂ → ℂ) : Prop :=
  Complex.InUnitStieltjesClass h

theorem inStieltjesT_def : InStieltjesT = Complex.InUnitStieltjesClass := by
  ext h
  rw [InStieltjesT]

theorem inStieltjesT_iff_inUnitStieltjesClass {h : ℂ → ℂ} :
    InStieltjesT h ↔ Complex.InUnitStieltjesClass h := by
  rw [inStieltjesT_def]

@[simp, grind =]
theorem inStieltjesT_iff {h : ℂ → ℂ} :
    InStieltjesT h ↔
      ∃ ρ : Measure unitInterval, IsProbabilityMeasure ρ ∧
        Set.EqOn h (Complex.unitStieltjesTransform ρ) slitOne := by
  rw [inStieltjesT_iff_inUnitStieltjesClass, Complex.inUnitStieltjesClass_iff, slitOne_def]

theorem InStieltjesT.congr {f g : ℂ → ℂ} (hf : InStieltjesT f) (hEq : Set.EqOn g f slitOne) :
    InStieltjesT g := by
  rw [inStieltjesT_iff_inUnitStieltjesClass] at hf ⊢
  rw [slitOne_def] at hEq
  exact hf.congr hEq

theorem inStieltjesT_unitStieltjesTransform (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
    InStieltjesT (Complex.unitStieltjesTransform ρ) :=
  inStieltjesT_iff.mpr ⟨ρ, inferInstance, Set.eqOn_refl _ _⟩

theorem inStieltjesT_unitStieltjesTransform_iff (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
    InStieltjesT (Complex.unitStieltjesTransform ρ) ↔ IsProbabilityMeasure ρ := by
  rw [inStieltjesT_iff_inUnitStieltjesClass,
    Complex.inUnitStieltjesClass_unitStieltjesTransform_iff]

theorem InStieltjesT.differentiableOn {h : ℂ → ℂ} (hh : InStieltjesT h) :
    DifferentiableOn ℂ h slitOne := by
  rw [inStieltjesT_iff_inUnitStieltjesClass] at hh
  rw [slitOne_def]
  exact hh.differentiableOn

theorem InStieltjesT.analyticOnNhd {h : ℂ → ℂ} (hh : InStieltjesT h) :
    AnalyticOnNhd ℂ h slitOne :=
  hh.differentiableOn.analyticOnNhd isOpen_slitOne

theorem InStieltjesT.apply_zero {h : ℂ → ℂ} (hh : InStieltjesT h) : h 0 = 1 :=
  (inStieltjesT_iff_inUnitStieltjesClass.mp hh).apply_zero

theorem InStieltjesT.im_nonneg {h : ℂ → ℂ} (hh : InStieltjesT h) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (h z).im :=
  (inStieltjesT_iff_inUnitStieltjesClass.mp hh).im_nonneg hz

theorem InStieltjesT.im_eq_zero_and_re_nonneg_of_lt_one {h : ℂ → ℂ} (hh : InStieltjesT h)
    {x : ℝ} (hx : x < 1) : (h x).im = 0 ∧ 0 ≤ (h x).re :=
  (inStieltjesT_iff_inUnitStieltjesClass.mp hh).im_eq_zero_and_re_nonneg_of_lt_one hx

/-- Every function in `InStieltjesT` has strictly positive real part throughout the left
half-plane $\mathcal{D} = \{z \in \mathbb{C} \mid \mathrm{Re}\, z < 1\}$. -/
theorem InStieltjesT.re_pos_of_mem_halfPlaneD {h : ℂ → ℂ} (hh : InStieltjesT h) {z : ℂ}
    (hz : z ∈ halfPlaneD) : 0 < (h z).re := by
  obtain ⟨ρ, hprob, hEq⟩ := inStieltjesT_iff.mp hh
  have hz_re : z.re < 1 := mem_halfPlaneD_iff.mp hz
  have hz_slit : z ∈ slitOne := halfPlaneD_subset_slitOne hz
  rw [hEq hz_slit, Complex.unitStieltjesTransform_apply]
  have hint := integrable_inv_one_sub_unitInterval ρ hz_slit
  have hre_int :
      (∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂ρ).re =
        ∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).re ∂ρ :=
    (integral_re hint).symm
  rw [hre_int]
  let m : ℝ := min 1 (1 - z.re)
  have hm : 0 < m := lt_min zero_lt_one (sub_pos.mpr hz_re)
  let c : ℝ := m / (1 + ‖z‖) ^ 2
  have hc : 0 < c := by positivity
  have hbound : ∀ t : unitInterval, c ≤ ((1 - z * (t : ℝ))⁻¹).re := by
    intro t
    have hre_sub : (1 - z * (t : ℝ)).re = 1 - z.re * (t : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re]
    have h1 : m ≤ (1 - z * (t : ℝ)).re := by
      rw [hre_sub]
      rcases le_or_gt z.re 0 with hz0 | hz0
      · exact (min_le_left _ _).trans (by nlinarith [t.2.1])
      · exact (min_le_right _ _).trans (by nlinarith [t.2.2])
    have h2 : ‖1 - z * (t : ℝ)‖ ≤ 1 + ‖z‖ := by
      calc ‖1 - z * (t : ℝ)‖
          ≤ ‖(1 : ℂ)‖ + ‖z * (t : ℝ)‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ * (t : ℝ) := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
        _ ≤ 1 + ‖z‖ * 1 := by gcongr; exact t.2.2
        _ = 1 + ‖z‖ := by rw [mul_one]
    have hns : Complex.normSq (1 - z * (t : ℝ)) ≤ (1 + ‖z‖) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [Complex.inv_re]
    exact div_le_div₀ (hm.le.trans h1) h1
      (Complex.normSq_pos.mpr (one_sub_mul_ne_zero_slitOne hz_slit t)) hns
  calc 0 < c := hc
    _ = ∫ _ : unitInterval, c ∂ρ := by simp [probReal_univ]
    _ ≤ ∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).re ∂ρ :=
        integral_mono (integrable_const _) hint.re hbound

/-- Every function in `InStieltjesT` takes strictly positive real values on $(-\infty, 1)$. -/
theorem InStieltjesT.re_pos_of_lt_one {h : ℂ → ℂ} (hh : InStieltjesT h) {x : ℝ} (hx : x < 1) :
    0 < (h x).re :=
  hh.re_pos_of_mem_halfPlaneD (mem_halfPlaneD_iff.mpr (by simpa using hx))

/-- Every function in `InStieltjesT` is nonzero on $(-\infty, 1)$. -/
theorem InStieltjesT.ne_zero_of_lt_one {h : ℂ → ℂ} (hh : InStieltjesT h) {x : ℝ} (hx : x < 1) :
    h x ≠ 0 := by
  intro h0
  have hpos := hh.re_pos_of_lt_one hx
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma im_pos_unitStieltjesTransform_of_measureReal_zero_lt_one
    {ρ : Measure unitInterval} [IsProbabilityMeasure ρ]
    (hρ : ρ.real {(0 : unitInterval)} < 1) {z : ℂ} (hz : 0 < z.im) :
    0 < (Complex.unitStieltjesTransform ρ z).im := by
  have hz_slit : z ∈ slitOne := mem_slitOne_iff.mpr (Or.inl hz.ne')
  rw [Complex.unitStieltjesTransform_apply]
  have hint := integrable_inv_one_sub_unitInterval ρ hz_slit
  have him_int :
      (∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂ρ).im =
        ∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).im ∂ρ :=
    (integral_im hint).symm
  rw [him_int]
  let g : unitInterval → ℝ := fun t ↦ (t : ℝ) * z.im / Complex.normSq (1 - z * (t : ℝ))
  have hg_eq : (fun t : unitInterval ↦ ((1 - z * (t : ℝ))⁻¹).im) = g := by
    ext t
    simp [g, mul_comm]
  rw [hg_eq]
  have hg_nn : 0 ≤ g := fun t ↦
    div_nonneg (mul_nonneg t.2.1 hz.le) (Complex.normSq_nonneg _)
  have hg_int : Integrable g ρ := by
    rw [← hg_eq]
    exact hint.im
  refine lt_of_le_of_ne (integral_nonneg hg_nn) fun h0 ↦ ?_
  have hae : g =ᵐ[ρ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp h0.symm
  have hsupp : {(0 : unitInterval)}ᶜ ⊆ {t : unitInterval | g t ≠ 0} := by
    intro t ht
    rw [mem_compl_singleton_iff] at ht
    rw [mem_ofPred_eq]
    have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Subtype.coe_ne_coe.mpr ht).symm
    have hns_pos : 0 < Complex.normSq (1 - z * (t : ℝ)) :=
      Complex.normSq_pos.mpr (one_sub_mul_ne_zero_slitOne hz_slit t)
    exact (div_pos (mul_pos ht_pos hz) hns_pos).ne'
  have hcompl_zero : ρ {(0 : unitInterval)}ᶜ = 0 :=
    measure_mono_null hsupp (ae_iff.mp hae)
  have huniv : ρ Set.univ = ρ {(0 : unitInterval)} + ρ {(0 : unitInterval)}ᶜ :=
    (measure_add_measure_compl (measurableSet_singleton (0 : unitInterval))).symm
  rw [hcompl_zero, add_zero] at huniv
  have hreal1 : ρ.real {(0 : unitInterval)} = 1 := by
    rw [measureReal_def, ← huniv, measure_univ, ENNReal.toReal_one]
  linarith

/-- Every function in `InStieltjesT` is zero-free throughout the cut plane $\Lambda$. -/
theorem InStieltjesT.ne_zero_of_mem_slitOne {h : ℂ → ℂ} (hh : InStieltjesT h) {z : ℂ}
    (hz : z ∈ slitOne) : h z ≠ 0 := by
  rcases eq_or_ne z.im 0 with hzim | hzim
  · have hz_re : z.re < 1 := by
      rcases mem_slitOne_iff.mp hz with h | h
      · exact absurd hzim h
      · exact h
    have hz_eq : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hzim]
    rw [hz_eq]
    exact hh.ne_zero_of_lt_one hz_re
  · obtain ⟨ρ, hprob, hEq⟩ := inStieltjesT_iff.mp hh
    rcases lt_or_eq_of_le (measureReal_le_one (μ := ρ) (s := {(0 : unitInterval)})) with
      hlt | heq1
    · rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
      · have hz_conj : starRingEnd ℂ z ∈ slitOne := by
          rw [mem_slitOne_iff]
          exact Or.inl (by simp [hneg.ne])
        have him_neg : (h z).im < 0 := by
          rw [hEq hz, Complex.unitStieltjesTransform_apply]
          have hint := integrable_inv_one_sub_unitInterval ρ hz
          have him_int :
              (∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂ρ).im =
                ∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).im ∂ρ :=
            (integral_im hint).symm
          rw [him_int]
          have hpos_int :
              0 < ∫ t : unitInterval,
                (t : ℝ) * (-z.im) / Complex.normSq (1 - z * (t : ℝ)) ∂ρ := by
            have h1 := im_pos_unitStieltjesTransform_of_measureReal_zero_lt_one hlt
              (z := starRingEnd ℂ z) (by simp [hneg])
            have him_int' :
                (Complex.unitStieltjesTransform ρ (starRingEnd ℂ z)).im =
                  ∫ t : unitInterval, ((1 - starRingEnd ℂ z * (t : ℝ))⁻¹).im ∂ρ := by
              rw [Complex.unitStieltjesTransform_apply]
              exact (integral_im (integrable_inv_one_sub_unitInterval ρ hz_conj)).symm
            rw [him_int'] at h1
            refine h1.trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
            dsimp only
            have h1t : 1 - starRingEnd ℂ z * (t : ℝ) =
                1 - ((t : ℝ) : ℂ) * starRingEnd ℂ z := by ring
            have hconj_eq : 1 - ((t : ℝ) : ℂ) * starRingEnd ℂ z =
                starRingEnd ℂ (1 - z * (t : ℝ)) := by simp [mul_comm]
            rw [h1t, im_inv_one_sub_mul, hconj_eq, Complex.normSq_conj]
            simp
          have hneg_eq : (∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).im ∂ρ) =
              -∫ t : unitInterval, (t : ℝ) * (-z.im) / Complex.normSq (1 - z * (t : ℝ)) ∂ρ := by
            rw [← integral_neg]
            refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
            dsimp only
            have h := im_inv_one_sub_mul z (t : ℝ)
            rw [mul_comm ((t : ℝ) : ℂ) z] at h
            rw [h]
            ring
          linarith
        intro h0
        rw [h0, Complex.zero_im] at him_neg
        exact lt_irrefl 0 him_neg
      · exact absurd hzero hzim
      · have him_pos : 0 < (h z).im := by
          rw [hEq hz]
          exact im_pos_unitStieltjesTransform_of_measureReal_zero_lt_one hlt hpos
        intro h0
        rw [h0, Complex.zero_im] at him_pos
        exact lt_irrefl 0 him_pos
    · have h0_one : ρ {(0 : unitInterval)} = 1 := by
        rw [measureReal_def] at heq1
        exact (ENNReal.toReal_eq_one_iff _).mp heq1
      have huniv : ρ Set.univ = ρ {(0 : unitInterval)} + ρ {(0 : unitInterval)}ᶜ :=
        (measure_add_measure_compl (measurableSet_singleton (0 : unitInterval))).symm
      rw [measure_univ, h0_one] at huniv
      have hcompl_zero : ρ {(0 : unitInterval)}ᶜ = 0 := by
        have hlt_top : ρ {(0 : unitInterval)}ᶜ < ⊤ := measure_lt_top ρ _
        have hr : (ρ {(0 : unitInterval)}ᶜ).toReal = 0 := by
          have := congrArg ENNReal.toReal huniv
          simp only [ENNReal.toReal_one, ENNReal.toReal_add ENNReal.one_ne_top hlt_top.ne] at this
          linarith
        exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right hlt_top.ne
      have hae_one : (fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹) =ᵐ[ρ] fun _ ↦ (1 : ℂ) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun t ht ↦ ?_) hcompl_zero
        rw [mem_compl_singleton_iff]
        intro ht0
        apply ht
        simp [ht0]
      have hz_one : h z = 1 := by
        rw [hEq hz, Complex.unitStieltjesTransform_apply, integral_congr_ae hae_one]
        simp [probReal_univ]
      rw [hz_one]
      exact one_ne_zero

theorem inStieltjesT_const_one : InStieltjesT (fun _ : ℂ ↦ 1) :=
  inStieltjesT_iff_inUnitStieltjesClass.mpr Complex.inUnitStieltjesClass_const_one

theorem inStieltjesT_inv_one_sub : InStieltjesT (fun z : ℂ ↦ (1 - z)⁻¹) :=
  inStieltjesT_iff_inUnitStieltjesClass.mpr Complex.inUnitStieltjesClass_inv_one_sub

/-- Any nonnegative integrable density `w` on `(0, 1)` with total integral `1` is represented by
a Borel probability measure `ρ` on `unitInterval`. -/
theorem exists_probMeasure_of_density_Ioo {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) 1) volume)
    (hw_one : (∫ t in Set.Ioo (0 : ℝ) 1, w t) = 1) :
    ∃ ρ : Measure unitInterval, IsProbabilityMeasure ρ ∧
      ∀ z ∈ slitOne,
        Complex.unitStieltjesTransform ρ z =
          ∫ t in Set.Ioo (0 : ℝ) 1, (w t : ℂ) / (1 - (t : ℂ) * z) := by
  let w₀ : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1) w
  have hw₀_nn : ∀ t : ℝ, 0 ≤ w₀ t := fun t ↦ Set.indicator_nonneg hw_nonneg t
  have hw₀_int : Integrable w₀ volume := hw_int.integrable_indicator measurableSet_Ioo
  have hw₀_one : ∫ t : ℝ, w₀ t = 1 := by
    rw [integral_indicator measurableSet_Ioo, hw_one]
  let μ : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (w₀ t))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw₀_int (ae_of_all _ hw₀_nn), hw₀_one,
      ENNReal.ofReal_one]⟩
  have hμ_supp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have hzero : Set.EqOn (fun t ↦ ENNReal.ofReal (w₀ t)) (fun _ ↦ 0) (Set.Icc (0 : ℝ) 1)ᶜ := by
      intro t ht
      have hnot_ioo : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht (Set.Ioo_subset_Icc_self h)
      simp [w₀, hnot_ioo]
    rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero, lintegral_zero]
  let ρ : Measure unitInterval := μ.comap (Subtype.val : unitInterval → ℝ)
  have hmap : ρ.map (Subtype.val : unitInterval → ℝ) = μ := by
    rw [map_comap_subtype_coe measurableSet_Icc]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ_supp)
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe]
    have hu : μ Set.univ = μ (Set.Icc 0 1) + μ (Set.Icc 0 1)ᶜ :=
      (measure_add_measure_compl measurableSet_Icc).symm
    rw [hμ_supp, add_zero] at hu
    rw [← hu, measure_univ]⟩
  refine ⟨ρ, hρ_prob, fun z hz ↦ ?_⟩
  rw [Complex.unitStieltjesTransform_apply]
  have hmap_int :
      (∫ x : unitInterval, (1 - z * (x : ℝ))⁻¹ ∂ρ) = ∫ t : ℝ, (1 - (t : ℂ) * z)⁻¹ ∂μ := by
    rw [← hmap]
    have hcoe : (fun x : unitInterval ↦ (1 - z * (x : ℝ))⁻¹) =
        fun x : unitInterval ↦ (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹) (x : ℝ) := by
      ext x
      simp [mul_comm]
    rw [hcoe, unitInterval.measurableEmbedding_coe.integral_map]
  rw [hmap_int]
  have hae_nn : AEMeasurable (fun t : ℝ ↦ Real.toNNReal (w₀ t)) volume :=
    continuous_real_toNNReal.measurable.comp_aemeasurable hw₀_int.1.aemeasurable
  have hwith' : μ = volume.withDensity (fun t : ℝ ↦ (Real.toNNReal (w₀ t) : ℝ≥0∞)) := by
    refine withDensity_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [ENNReal.ofReal]
  rw [hwith', integral_withDensity_eq_integral_smul₀ hae_nn,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only [w₀]
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
  · simp [ht, NNReal.smul_def, Real.coe_toNNReal _ (hw_nonneg t ht), Complex.real_smul,
      div_eq_mul_inv]
  · simp [ht]

/-- The Stieltjes transform of any nonnegative integrable density `w` on `(0, 1)` with total
integral `1` belongs to `InStieltjesT`. -/
theorem inStieltjesT_of_density_Ioo {w : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    (hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) 1) volume)
    (hw_one : (∫ t in Set.Ioo (0 : ℝ) 1, w t) = 1) :
    InStieltjesT (fun z ↦ ∫ t in Set.Ioo (0 : ℝ) 1, (w t : ℂ) / (1 - (t : ℂ) * z)) := by
  obtain ⟨ρ, hprob, hEq⟩ := exists_probMeasure_of_density_Ioo hw_nonneg hw_int hw_one
  exact inStieltjesT_iff.mpr ⟨ρ, hprob, fun z hz ↦ (hEq z hz).symm⟩

end StieltjesClassDef

/-! ### 2. Atom at Zero, Imaginary-Axis Growth, and Atom Subtraction -/

section AtomAndGrowth

/-- Equation `\eqref{atomzero}`: as $x \to +\infty$, the Stieltjes transform of a finite Borel
measure $\rho$ on $[0, 1]$ evaluated at $-x$ converges to the atom mass $\rho(\{0\})$. -/
theorem tendsto_unitStieltjesTransform_neg_atTop (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
    Tendsto (fun x : ℝ ↦ Complex.unitStieltjesTransform ρ (-x)) atTop
      (𝓝 (ρ.real {(0 : unitInterval)} : ℂ)) := by
  let F : ℝ → unitInterval → ℂ := fun x t ↦ (1 - (-x : ℂ) * (t : ℝ))⁻¹
  let g : unitInterval → ℂ := Set.indicator {(0 : unitInterval)} (fun _ ↦ (1 : ℂ))
  have hF_meas : ∀ᶠ x : ℝ in atTop, AEStronglyMeasurable (F x) ρ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hne : ∀ t : unitInterval, 1 - (-x : ℂ) * (t : ℝ) ≠ 0 := fun t h0 ↦ by
      have hre : 1 ≤ (1 - (-x : ℂ) * (t : ℝ)).re := by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, sub_zero]
        nlinarith [t.2.1]
      rw [h0, Complex.zero_re] at hre
      linarith
    exact (Continuous.inv₀ (by fun_prop) hne).aestronglyMeasurable
  have h_bound : ∀ᶠ x : ℝ in atTop, ∀ᵐ t ∂ρ, ‖F x t‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    refine ae_of_all _ fun t ↦ ?_
    have hre : 1 ≤ (1 - (-x : ℂ) * (t : ℝ)).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, sub_zero]
      nlinarith [t.2.1]
    have hnorm : 1 ≤ ‖1 - (-x : ℂ) * (t : ℝ)‖ :=
      hre.trans (Complex.re_le_norm _)
    simpa [F, norm_inv] using inv_anti₀ zero_lt_one hnorm
  have h_lim : ∀ᵐ t ∂ρ, Tendsto (fun x : ℝ ↦ F x t) atTop (𝓝 (g t)) := by
    refine ae_of_all _ fun t ↦ ?_
    by_cases ht : t = 0
    · subst ht
      have hconst : (fun x : ℝ ↦ F x 0) = fun _ ↦ (1 : ℂ) := by
        ext x
        simp [F]
      rw [hconst]
      simp [g]
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Subtype.coe_ne_coe.mpr ht).symm
      have hg0 : g t = 0 := Set.indicator_of_notMem (by simpa using ht) _
      rw [hg0]
      have hreal : Tendsto (fun x : ℝ ↦ (1 + x * (t : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_id.atTop_mul_const ht_pos))
      have hcast : (fun x : ℝ ↦ F x t) = fun x : ℝ ↦ (((1 + x * (t : ℝ))⁻¹ : ℝ) : ℂ) := by
        ext x
        simp only [F, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_mul]
        ring_nf
      rw [hcast]
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ : unitInterval ↦ (1 : ℝ))
    hF_meas h_bound (integrable_const (1 : ℝ)) h_lim
  have hg_int : ∫ t : unitInterval, g t ∂ρ = (ρ.real {(0 : unitInterval)} : ℂ) := by
    dsimp only [g]
    rw [integral_indicator (measurableSet_singleton (0 : unitInterval))]
    simp [Complex.real_smul, measureReal_def]
  simpa [F, Complex.unitStieltjesTransform_apply, hg_int] using hdom

/-- If `h` agrees on `slitOne` with `Complex.unitStieltjesTransform ρ`, then `h (-x)` converges
to `ρ.real {0}` as `x → +∞`. -/
theorem tendsto_neg_atTop_of_eqOn_unitStieltjesTransform {h : ℂ → ℂ} {ρ : Measure unitInterval}
    [IsFiniteMeasure ρ] (hEq : Set.EqOn h (Complex.unitStieltjesTransform ρ) slitOne) :
    Tendsto (fun x : ℝ ↦ h (-x)) atTop (𝓝 (ρ.real {(0 : unitInterval)} : ℂ)) := by
  refine (tendsto_unitStieltjesTransform_neg_atTop ρ).congr' ?_
  filter_upwards [eventually_gt_atTop (-1 : ℝ)] with x hx
  have hmem : ((-x : ℝ) : ℂ) ∈ slitOne :=
    mem_slitOne_iff.mpr (Or.inr (by simp; linarith))
  simpa [Complex.ofReal_neg] using (hEq hmem).symm

/-- Every `h ∈ InStieltjesT` admits a representing probability measure `ρ` on `unitInterval`
whose origin atom mass `ρ.real {0}` equals `lim_{x → +∞} h (-x)`. -/
theorem exists_probMeasure_tendsto_neg_atTop_of_inStieltjesT {h : ℂ → ℂ} (hh : InStieltjesT h) :
    ∃ ρ : Measure unitInterval, IsProbabilityMeasure ρ ∧
      Set.EqOn h (Complex.unitStieltjesTransform ρ) slitOne ∧
      Tendsto (fun x : ℝ ↦ h (-x)) atTop (𝓝 (ρ.real {(0 : unitInterval)} : ℂ)) := by
  obtain ⟨ρ, hprob, hEq⟩ := inStieltjesT_iff.mp hh
  exact ⟨ρ, hprob, hEq, tendsto_neg_atTop_of_eqOn_unitStieltjesTransform hEq⟩

/-- Uniqueness identification of the atom at `0` from the limit along the negative real ray. -/
theorem measureReal_zero_eq_of_tendsto_neg_atTop {h : ℂ → ℂ} {ρ : Measure unitInterval}
    [IsFiniteMeasure ρ] (hEq : Set.EqOn h (Complex.unitStieltjesTransform ρ) slitOne) {c : ℂ}
    (hc : Tendsto (fun x : ℝ ↦ h (-x)) atTop (𝓝 c)) :
    (ρ.real {(0 : unitInterval)} : ℂ) = c :=
  tendsto_nhds_unique (tendsto_neg_atTop_of_eqOn_unitStieltjesTransform hEq) hc

/-- Every function in `InStieltjesT` is bounded by `1` in norm on the closed left half-plane
`{z : ℂ | z.re ≤ 0}`. -/
theorem norm_le_one_of_inStieltjesT_of_re_le_zero {h : ℂ → ℂ} (hh : InStieltjesT h) {z : ℂ}
    (hz : z.re ≤ 0) : ‖h z‖ ≤ 1 := by
  obtain ⟨ρ, hprob, hEq⟩ := inStieltjesT_iff.mp hh
  have hz_slit : z ∈ slitOne := mem_slitOne_iff.mpr (Or.inr (by linarith))
  rw [hEq hz_slit, Complex.unitStieltjesTransform_apply]
  have hbound : ∀ t : unitInterval, ‖(1 - z * (t : ℝ))⁻¹‖ ≤ 1 := by
    intro t
    have hre : 1 ≤ (1 - z * (t : ℝ)).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [t.2.1]
    have hnorm : 1 ≤ ‖1 - z * (t : ℝ)‖ := hre.trans (Complex.re_le_norm _)
    simpa [norm_inv] using inv_anti₀ zero_lt_one hnorm
  calc ‖∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂ρ‖
      ≤ ∫ t : unitInterval, ‖(1 - z * (t : ℝ))⁻¹‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : unitInterval, (1 : ℝ) ∂ρ :=
        integral_mono (integrable_inv_one_sub_unitInterval ρ hz_slit).norm (integrable_const _)
          hbound
    _ = 1 := by simp [probReal_univ]

/-- Equation `\eqref{growthcriterion}`: every `h ∈ InStieltjesT` satisfies
`h (y * I) / (y * I) → 0` as `y → +∞`. -/
theorem tendsto_div_I_mul_atTop_of_inStieltjesT {h : ℂ → ℂ} (hh : InStieltjesT h) :
    Tendsto (fun y : ℝ ↦ h ((y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hnorm_le : ‖h ((y : ℂ) * Complex.I)‖ ≤ 1 :=
    norm_le_one_of_inStieltjesT_of_re_le_zero hh (by simp)
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg hy.le, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hnorm_le hy.le

/-- Extracting an atom of mass `c < 1` at `0` from `h ∈ InStieltjesT` yields a probability
measure `ν` on `unitInterval` with `ν {0} = 0` such that `h z = c + (1 - c) * T(ν)(z)` on
`slitOne`. -/
theorem exists_probMeasure_no_atom_zero_of_tendsto_neg_atTop {h : ℂ → ℂ} (hh : InStieltjesT h)
    {c : ℝ} (hc1 : c < 1) (hlim : Tendsto (fun x : ℝ ↦ h (-x)) atTop (𝓝 (c : ℂ))) :
    ∃ ν : Measure unitInterval, IsProbabilityMeasure ν ∧ ν {(0 : unitInterval)} = 0 ∧
      ∀ z ∈ slitOne,
        h z = (c : ℂ) + ((1 - c : ℝ) : ℂ) * Complex.unitStieltjesTransform ν z := by
  obtain ⟨ρ, hprob, hEq, hlim_ρ⟩ := exists_probMeasure_tendsto_neg_atTop_of_inStieltjesT hh
  have hc_eq : ρ.real {(0 : unitInterval)} = c :=
    Complex.ofReal_inj.mp (tendsto_nhds_unique hlim_ρ hlim)
  have hc0 : 0 ≤ c := hc_eq ▸ measureReal_nonneg
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  let s₀ : Set unitInterval := {(0 : unitInterval)}
  have hs₀ : MeasurableSet s₀ := measurableSet_singleton (0 : unitInterval)
  have huniv : ρ Set.univ = ρ s₀ + ρ s₀ᶜ := (measure_add_measure_compl hs₀).symm
  have hs₀_lt : ρ s₀ < ⊤ := measure_lt_top ρ s₀
  have hs₀c_lt : ρ s₀ᶜ < ⊤ := measure_lt_top ρ s₀ᶜ
  have hcompl_real : ρ.real s₀ᶜ = 1 - c := by
    have hr := congrArg ENNReal.toReal huniv
    rw [measure_univ, ENNReal.toReal_one, ENNReal.toReal_add hs₀_lt.ne hs₀c_lt.ne] at hr
    change 1 = ρ.real s₀ + ρ.real s₀ᶜ at hr
    linarith
  have hcompl_meas : ρ s₀ᶜ = ENNReal.ofReal (1 - c) := by
    rw [← hcompl_real, measureReal_def, ENNReal.ofReal_toReal hs₀c_lt.ne]
  let ν : Measure unitInterval := ENNReal.ofReal (1 - c)⁻¹ • ρ.restrict s₀ᶜ
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      hcompl_meas, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1c_pos.le),
      inv_mul_cancel₀ h1c_pos.ne', ENNReal.ofReal_one]⟩
  have hν_zero : ν s₀ = 0 := by
    simp [ν, s₀]
  refine ⟨ν, hν_prob, hν_zero, fun z hz ↦ ?_⟩
  have hdecomp : ρ = ρ s₀ • Measure.dirac (0 : unitInterval) + ρ.restrict s₀ᶜ := by
    ext A hA
    rw [add_apply, smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    by_cases h0 : (0 : unitInterval) ∈ A
    · have hunion : (A ∩ s₀ᶜ) ∪ s₀ = A := by
        ext x
        simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_singleton_iff, s₀]
        constructor
        · rintro (⟨hxA, _⟩ | rfl)
          · exact hxA
          · exact h0
        · intro hxA
          by_cases hx0 : x = 0
          · exact Or.inr hx0
          · exact Or.inl ⟨hxA, hx0⟩
      have hdisj : Disjoint (A ∩ s₀ᶜ) s₀ := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        exact hx1.2 hx2
      rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem h0, Pi.one_apply, mul_one, add_comm,
        ← measure_union hdisj hs₀, hunion]
    · have hdisj : Disjoint A s₀ := Set.disjoint_singleton_right.mpr h0
      have hinter : A ∩ s₀ᶜ = A := by
        rw [← Set.sdiff_eq, sdiff_eq_left.mpr hdisj]
      simp [Measure.dirac_apply' _ hA, h0, hinter]
  have hint_z := integrable_inv_one_sub_unitInterval ρ hz
  have hint_dirac : Integrable (fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹)
      (ρ s₀ • Measure.dirac (0 : unitInterval)) :=
    (integrable_dirac (by simp)).smul_measure hs₀_lt.ne
  have hint_rest : Integrable (fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹) (ρ.restrict s₀ᶜ) :=
    hint_z.restrict
  rw [hEq hz, Complex.unitStieltjesTransform_apply]
  conv_lhs => rw [hdecomp]
  rw [integral_add_measure hint_dirac hint_rest, integral_smul_measure, integral_dirac]
  have hdirac_term : (ρ s₀).toReal • (1 - z * ((0 : unitInterval) : ℝ))⁻¹ = (c : ℂ) := by
    rw [← measureReal_def, hc_eq]
    simp [Complex.real_smul]
  rw [hdirac_term]
  congr 1
  simp only [ν, Complex.unitStieltjesTransform_apply, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr h1c_pos.le), Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h1c_pos.ne', Complex.ofReal_one, one_mul]

/-- Subtracting an origin atom of mass `c < 1` and rescaling by `(1 - c)⁻¹` preserves
membership in `InStieltjesT`. -/
theorem inStieltjesT_sub_atom_of_tendsto_neg_atTop {h : ℂ → ℂ} (hh : InStieltjesT h)
    {c : ℝ} (hc1 : c < 1) (hlim : Tendsto (fun x : ℝ ↦ h (-x)) atTop (𝓝 (c : ℂ))) :
    InStieltjesT (fun z ↦ (((1 - c)⁻¹ : ℝ) : ℂ) * (h z - (c : ℂ))) := by
  obtain ⟨ν, hν_prob, _, hEq⟩ := exists_probMeasure_no_atom_zero_of_tendsto_neg_atTop hh hc1 hlim
  have h1c_ne : (1 - c : ℝ) ≠ 0 := (sub_pos.mpr hc1).ne'
  refine (inStieltjesT_unitStieltjesTransform ν).congr fun z hz ↦ ?_
  rw [hEq z hz]
  simp only [add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h1c_ne, Complex.ofReal_one, one_mul]

end AtomAndGrowth

/-! ### 3. Locally Uniform and Moment-Convergence Closure on `slitOne` -/

section ClosureTheorems

/-- `InStieltjesT` is closed under locally uniform convergence on `slitOne` along any nontrivial
filter. -/
theorem inStieltjesT_of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {hseq : ι → ℂ → ℂ} {h : ℂ → ℂ} (hh : ∀ᶠ i in l, InStieltjesT (hseq i))
    (hlim : TendstoLocallyUniformlyOn hseq h l slitOne) :
    InStieltjesT h := by
  rw [inStieltjesT_iff_inUnitStieltjesClass, Complex.inUnitStieltjesClass_iff_pick, ← slitOne_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hlim.differentiableOn (hh.mono fun _ hi ↦ hi.differentiableOn) isOpen_slitOne
  · have ht := hlim.tendsto_at zero_mem_slitOne
    have ht1 : Tendsto (fun i ↦ hseq i 0) l (𝓝 1) :=
      tendsto_const_nhds.congr' (hh.mono fun _ hi ↦ hi.apply_zero.symm)
    exact tendsto_nhds_unique ht ht1
  · intro z hz
    have hz_slit : z ∈ slitOne := mem_slitOne_iff.mpr (Or.inl hz.ne')
    have ht := (Complex.continuous_im.tendsto (h z)).comp (hlim.tendsto_at hz_slit)
    exact ge_of_tendsto ht (hh.mono fun _ hi ↦ hi.im_nonneg hz)
  · intro x hx
    have hx_slit : (x : ℂ) ∈ slitOne := mem_slitOne_iff.mpr (Or.inr (by simpa using hx))
    have htx := hlim.tendsto_at hx_slit
    have him := (Complex.continuous_im.tendsto (h x)).comp htx
    have him0 : Tendsto (fun i ↦ (hseq i x).im) l (𝓝 0) :=
      tendsto_const_nhds.congr'
        (hh.mono fun _ hi ↦ (hi.im_eq_zero_and_re_nonneg_of_lt_one hx).1.symm)
    have hre := (Complex.continuous_re.tendsto (h x)).comp htx
    refine ⟨tendsto_nhds_unique him him0, ?_⟩
    exact ge_of_tendsto hre
      (hh.mono fun _ hi ↦ (hi.im_eq_zero_and_re_nonneg_of_lt_one hx).2)

/-- Sequence specialization of locally uniform closure for `InStieltjesT` on `slitOne`. -/
theorem inStieltjesT_closure_locallyUniform_slitOne (hseq : ℕ → ℂ → ℂ) {h : ℂ → ℂ}
    (hh : ∀ n, InStieltjesT (hseq n))
    (hlim : TendstoLocallyUniformlyOn hseq h atTop slitOne) :
    InStieltjesT h :=
  inStieltjesT_of_tendstoLocallyUniformlyOn (Eventually.of_forall hh) hlim

/-- If a filter of probability measures on `unitInterval` converges in every Hausdorff moment
to a probability measure `ρ`, then their Stieltjes transforms converge locally uniformly on
`slitOne`. -/
theorem tendstoLocallyUniformlyOn_unitStieltjesTransform_of_tendsto_moments
    {ι : Type*} {l : Filter ι} {ρseq : ι → Measure unitInterval}
    [∀ i, IsProbabilityMeasure (ρseq i)] {ρ : Measure unitInterval} [IsProbabilityMeasure ρ]
    (hmom : ∀ m : ℕ, Tendsto (fun i ↦ ∫ t : unitInterval, (t : ℝ) ^ m ∂(ρseq i)) l
      (𝓝 (∫ t : unitInterval, (t : ℝ) ^ m ∂ρ))) :
    TendstoLocallyUniformlyOn (fun i ↦ Complex.unitStieltjesTransform (ρseq i))
      (Complex.unitStieltjesTransform ρ) l slitOne := by
  let μseq : ι → ProbabilityMeasure ℝ := fun i ↦
    ⟨(ρseq i).map Subtype.val,
      (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
        inferInstance⟩
  let μ : ProbabilityMeasure ℝ :=
    ⟨ρ.map Subtype.val,
      (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
        inferInstance⟩
  have hμK : (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    change (ρ.map (Subtype.val : unitInterval → ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
      ext x; simp
    simp [hpre]
  have hμs : ∀ m : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ m) (μseq i : Measure ℝ) :=
    fun m ↦ Eventually.of_forall fun i ↦ by
      change Integrable (fun x : ℝ ↦ x ^ m) ((ρseq i).map Subtype.val)
      refine (integrable_map_measure (continuous_pow m).aestronglyMeasurable
        measurable_subtype_coe.aemeasurable).mpr ?_
      exact ((continuous_pow m).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hmom_map : ∀ m : ℕ,
      Tendsto (fun i ↦ ∫ x : ℝ, x ^ m ∂(μseq i : Measure ℝ)) l
        (𝓝 (∫ x : ℝ, x ^ m ∂(μ : Measure ℝ))) := by
    intro m
    have hρ_map :
        ∫ t : unitInterval, (t : ℝ) ^ m ∂ρ = ∫ x : ℝ, x ^ m ∂(μ : Measure ℝ) := by
      change _ = ∫ x : ℝ, x ^ m ∂(ρ.map Subtype.val)
      rw [unitInterval.measurableEmbedding_coe.integral_map]
    rw [← hρ_map]
    refine (hmom m).congr fun i ↦ ?_
    change ∫ t : unitInterval, (t : ℝ) ^ m ∂(ρseq i) =
      ∫ x : ℝ, x ^ m ∂((ρseq i).map Subtype.val)
    rw [unitInterval.measurableEmbedding_coe.integral_map]
  have hweak : Tendsto μseq l (𝓝 μ) :=
    MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow
      isCompact_Icc hμK hμs hmom_map
  have hpoint : ∀ z ∈ slitOne,
      Tendsto (fun i ↦ Complex.unitStieltjesTransform (ρseq i) z) l
        (𝓝 (Complex.unitStieltjesTransform ρ z)) := by
    intro z hz
    obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_Icc hz
    let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
    have hp_cont : Continuous p := continuous_projIcc
    let κ : ℝ → ℂ := fun t ↦ (1 - ((p t : ℝ) : ℂ) * z)⁻¹
    have hκ_cont : Continuous κ := Continuous.inv₀ (by fun_prop) fun t ↦
      one_sub_ofReal_mul_ne_zero_slitOne hz (p t).2.1 (p t).2.2
    have hκ_norm : ∀ t : ℝ, ‖κ t‖ ≤ c⁻¹ := fun t ↦ by
      simpa [κ, norm_inv] using inv_anti₀ hc (hbound (p t : ℝ) (p t).2)
    let mkBCF (g : ℂ → ℝ) (hg_c : Continuous g) (hg_b : ∀ w, |g w| ≤ ‖w‖) :
        BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun t ↦ g (κ t), hg_c.comp hκ_cont⟩ (2 * c⁻¹) fun x y ↦ by
          rw [Real.dist_eq]
          calc |g (κ x) - g (κ y)| ≤ |g (κ x)| + |g (κ y)| := abs_sub _ _
            _ ≤ ‖κ x‖ + ‖κ y‖ := add_le_add (hg_b _) (hg_b _)
            _ ≤ c⁻¹ + c⁻¹ := add_le_add (hκ_norm x) (hκ_norm y)
            _ = 2 * c⁻¹ := by ring
    let fRe := mkBCF Complex.re Complex.continuous_re Complex.abs_re_le_norm
    let fIm := mkBCF Complex.im Complex.continuous_im Complex.abs_im_le_norm
    have h_eval_re (ν : Measure unitInterval) [IsFiniteMeasure ν] :
        (Complex.unitStieltjesTransform ν z).re = ∫ x : ℝ, fRe x ∂(ν.map Subtype.val) := by
      rw [Complex.unitStieltjesTransform_apply]
      have hre_int :
          (∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂ν).re =
            ∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).re ∂ν :=
        (integral_re (integrable_inv_one_sub_unitInterval ν hz)).symm
      rw [hre_int, unitInterval.measurableEmbedding_coe.integral_map]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [fRe, mkBCF, κ, p, Set.projIcc_val, mul_comm]
    have h_eval_im (ν : Measure unitInterval) [IsFiniteMeasure ν] :
        (Complex.unitStieltjesTransform ν z).im = ∫ x : ℝ, fIm x ∂(ν.map Subtype.val) := by
      rw [Complex.unitStieltjesTransform_apply]
      have him_int :
          (∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂ν).im =
            ∫ t : unitInterval, ((1 - z * (t : ℝ))⁻¹).im ∂ν :=
        (integral_im (integrable_inv_one_sub_unitInterval ν hz)).symm
      rw [him_int, unitInterval.measurableEmbedding_coe.integral_map]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [fIm, mkBCF, κ, p, Set.projIcc_val, mul_comm]
    have ht_all :=
      MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
    have ht_re :
        Tendsto (fun i ↦ (Complex.unitStieltjesTransform (ρseq i) z).re) l
          (𝓝 (Complex.unitStieltjesTransform ρ z).re) := by
      have h0 := ht_all fRe
      change Tendsto (fun i ↦ ∫ x : ℝ, fRe x ∂((ρseq i).map Subtype.val)) l
        (𝓝 (∫ x : ℝ, fRe x ∂(ρ.map Subtype.val))) at h0
      simpa only [h_eval_re] using h0
    have ht_im :
        Tendsto (fun i ↦ (Complex.unitStieltjesTransform (ρseq i) z).im) l
          (𝓝 (Complex.unitStieltjesTransform ρ z).im) := by
      have h0 := ht_all fIm
      change Tendsto (fun i ↦ ∫ x : ℝ, fIm x ∂((ρseq i).map Subtype.val)) l
        (𝓝 (∫ x : ℝ, fIm x ∂(ρ.map Subtype.val))) at h0
      simpa only [h_eval_im] using h0
    simpa [Complex.re_add_im] using ht_re.ofReal.add (ht_im.ofReal.mul_const Complex.I)
  have hb :
      TauCeti.IsLocallyBoundedOn (fun i ↦ Complex.unitStieltjesTransform (ρseq i)) slitOne := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK_sub hK
    obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_on_compact hK hK_sub
    refine ⟨c⁻¹, fun i z hz ↦ ?_⟩
    rw [Complex.unitStieltjesTransform_apply]
    calc ‖∫ t : unitInterval, (1 - z * (t : ℝ))⁻¹ ∂(ρseq i)‖
        ≤ ∫ t : unitInterval, ‖(1 - z * (t : ℝ))⁻¹‖ ∂(ρseq i) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : unitInterval, c⁻¹ ∂(ρseq i) :=
          integral_mono (integrable_inv_one_sub_unitInterval (ρseq i) (hK_sub hz)).norm
            (integrable_const _) fun t ↦ by
              simpa [norm_inv] using inv_anti₀ hc (hbound z hz t)
      _ = c⁻¹ := by simp [probReal_univ]
  exact TauCeti.tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto isOpen_slitOne
    (fun i ↦ by rw [slitOne_def]; exact Complex.differentiableOn_unitStieltjesTransform _)
    hb hpoint

private lemma differentiableOn_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

/-- Locally uniform convergence of holomorphic functions on an open set `U ⊆ ℂ` implies locally
uniform convergence of all iterated complex derivatives on `U`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_of_tendstoLocallyUniformlyOn
    {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hlim : TendstoLocallyUniformlyOn F f l U) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i z ↦ iteratedDeriv n (F i) z) (iteratedDeriv n f) l U := by
  induction n with
  | zero => simpa using hlim
  | succ n ih =>
    have hdiff_n : ∀ᶠ i in l, DifferentiableOn ℂ (fun z ↦ iteratedDeriv n (F i) z) U :=
      hF.mono fun _ hi ↦ differentiableOn_iteratedDeriv hU hi n
    have hsucc := ih.deriv hdiff_n hU
    have hfun : (deriv ∘ fun i z ↦ iteratedDeriv n (F i) z) =
        fun i z ↦ iteratedDeriv (n + 1) (F i) z := by
      ext i z
      exact (congrFun (iteratedDeriv_succ (n := n) (f := F i)) z).symm
    rw [hfun, ← iteratedDeriv_succ] at hsucc
    exact hsucc

/-- Convergence of all Hausdorff moments of probability measures on `unitInterval` implies locally
uniform convergence of every `n`-th derivative of their Stieltjes transforms on `slitOne`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_unitStieltjesTransform_of_tendsto_moments
    {ι : Type*} {l : Filter ι} {ρseq : ι → Measure unitInterval}
    [∀ i, IsProbabilityMeasure (ρseq i)] {ρ : Measure unitInterval} [IsProbabilityMeasure ρ]
    (hmom : ∀ m : ℕ, Tendsto (fun i ↦ ∫ t : unitInterval, (t : ℝ) ^ m ∂(ρseq i)) l
      (𝓝 (∫ t : unitInterval, (t : ℝ) ^ m ∂ρ))) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun i z ↦ iteratedDeriv n (Complex.unitStieltjesTransform (ρseq i)) z)
      (iteratedDeriv n (Complex.unitStieltjesTransform ρ)) l slitOne :=
  tendstoLocallyUniformlyOn_iteratedDeriv_of_tendstoLocallyUniformlyOn isOpen_slitOne
    (Eventually.of_forall fun i ↦ by
      rw [slitOne_def]
      exact Complex.differentiableOn_unitStieltjesTransform (ρseq i))
    (tendstoLocallyUniformlyOn_unitStieltjesTransform_of_tendsto_moments hmom) n

/-- If a family in `InStieltjesT` converges to `h ∈ InStieltjesT` in every Taylor coefficient at
`0`, then every `n`-th derivative converges locally uniformly on `slitOne`. -/
theorem tendstoLocallyUniformlyOn_of_inStieltjesT_of_tendsto_moments
    {ι : Type*} {l : Filter ι} {hseq : ι → ℂ → ℂ} {h : ℂ → ℂ}
    (hhseq : ∀ i, InStieltjesT (hseq i)) (hh : InStieltjesT h)
    (hmom : ∀ m : ℕ, Tendsto (fun i ↦ iteratedDeriv m (hseq i) 0 / (m.factorial : ℂ)) l
      (𝓝 (iteratedDeriv m h 0 / (m.factorial : ℂ)))) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i z ↦ iteratedDeriv n (hseq i) z) (iteratedDeriv n h) l
      slitOne := by
  let ρseq : ι → Measure unitInterval := fun i ↦
    Classical.choose (inStieltjesT_iff.mp (hhseq i))
  have hρseq_spec (i : ι) : IsProbabilityMeasure (ρseq i) ∧
      Set.EqOn (hseq i) (Complex.unitStieltjesTransform (ρseq i)) slitOne :=
    Classical.choose_spec (inStieltjesT_iff.mp (hhseq i))
  let ρ : Measure unitInterval := Classical.choose (inStieltjesT_iff.mp hh)
  have hρ_spec : IsProbabilityMeasure ρ ∧
      Set.EqOn h (Complex.unitStieltjesTransform ρ) slitOne :=
    Classical.choose_spec (inStieltjesT_iff.mp hh)
  have hmom_re : ∀ m : ℕ,
      Tendsto (fun i ↦ ∫ t : unitInterval, (t : ℝ) ^ m ∂(ρseq i)) l
        (𝓝 (∫ t : unitInterval, (t : ℝ) ^ m ∂ρ)) := by
    intro m
    have h_rhs :
        (iteratedDeriv m h 0 / (m.factorial : ℂ)).re = ∫ t : unitInterval, (t : ℝ) ^ m ∂ρ := by
      have _ : IsProbabilityMeasure ρ := hρ_spec.1
      have hev : h =ᶠ[𝓝 0] Complex.unitStieltjesTransform ρ :=
        Filter.eventually_of_mem (isOpen_slitOne.mem_nhds zero_mem_slitOne) hρ_spec.2
      rw [(hev.iteratedDeriv m).eq_of_nhds,
        Complex.iteratedDeriv_unitStieltjesTransform_zero_div_factorial ρ m, Complex.ofReal_re]
    rw [← h_rhs]
    refine ((Complex.continuous_re.tendsto _).comp (hmom m)).congr fun i ↦ ?_
    have _ : IsProbabilityMeasure (ρseq i) := (hρseq_spec i).1
    have hev : hseq i =ᶠ[𝓝 0] Complex.unitStieltjesTransform (ρseq i) :=
      Filter.eventually_of_mem (isOpen_slitOne.mem_nhds zero_mem_slitOne) (hρseq_spec i).2
    dsimp only [Function.comp_def]
    rw [(hev.iteratedDeriv m).eq_of_nhds,
      Complex.iteratedDeriv_unitStieltjesTransform_zero_div_factorial (ρseq i) m,
      Complex.ofReal_re]
  have ht_tr :=
    @tendstoLocallyUniformlyOn_iteratedDeriv_unitStieltjesTransform_of_tendsto_moments
      ι l ρseq (fun i ↦ (hρseq_spec i).1) ρ hρ_spec.1 hmom_re n
  refine (ht_tr.congr fun i z hz ↦ ?_).congr_right fun z hz ↦ ?_
  · have hev : Complex.unitStieltjesTransform (ρseq i) =ᶠ[𝓝 z] hseq i :=
      Filter.eventually_of_mem (isOpen_slitOne.mem_nhds hz) (hρseq_spec i).2.symm
    exact (hev.iteratedDeriv n).eq_of_nhds
  · have hev : Complex.unitStieltjesTransform ρ =ᶠ[𝓝 z] h :=
      Filter.eventually_of_mem (isOpen_slitOne.mem_nhds hz) hρ_spec.2.symm
    exact (hev.iteratedDeriv n).eq_of_nhds

/-- Order-zero case of `tendstoLocallyUniformlyOn_of_inStieltjesT_of_tendsto_moments`. -/
theorem tendstoLocallyUniformlyOn_inStieltjesT_of_tendsto_moments
    {ι : Type*} {l : Filter ι} {hseq : ι → ℂ → ℂ} {h : ℂ → ℂ}
    (hhseq : ∀ i, InStieltjesT (hseq i)) (hh : InStieltjesT h)
    (hmom : ∀ m : ℕ, Tendsto (fun i ↦ iteratedDeriv m (hseq i) 0 / (m.factorial : ℂ)) l
      (𝓝 (iteratedDeriv m h 0 / (m.factorial : ℂ)))) :
    TendstoLocallyUniformlyOn hseq h l slitOne := by
  simpa using tendstoLocallyUniformlyOn_of_inStieltjesT_of_tendsto_moments hhseq hh hmom 0

end ClosureTheorems

/-! ### 4. Stieltjes Criterion (`Lemma Stieltjescriterion`) -/

section StieltjesCriterion

/-- **Stieltjes Criterion** (generalizing Lemma `\ref{Stieltjescriterion}`): a holomorphic
function `h` on $\Lambda$ with `h 0 = 1`, `0 ≤ (h z).im` on the open upper half-plane, and
nonnegative real values on $(-\infty, 1)$ belongs to `InStieltjesT`. Note that the imaginary-axis
growth condition `\eqref{growthcriterion}` (`h (iy) / (iy) → 0`) is redundant here and follows
automatically from membership in `InStieltjesT` via `tendsto_div_I_mul_atTop_of_inStieltjesT`. -/
theorem stieltjesCriterion {h : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ h slitOne) (h0 : h 0 = 1)
    (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im)
    (hreal : ∀ x : ℝ, x < 1 → (h x).im = 0 ∧ 0 ≤ (h x).re) :
    InStieltjesT h := by
  rw [inStieltjesT_iff_inUnitStieltjesClass, Complex.inUnitStieltjesClass_iff_pick, ← slitOne_def]
  exact ⟨hdiff, h0, him, hreal⟩

/-- Strict real-positivity variant of `stieltjesCriterion` matching the hypothesis `(h x).re > 0`
for `x < 1` in Lemma `\ref{Stieltjescriterion}`. -/
theorem stieltjesCriterion_pos {h : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ h slitOne) (h0 : h 0 = 1)
    (him : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im)
    (hreal : ∀ x : ℝ, x < 1 → (h x).im = 0 ∧ 0 < (h x).re) :
    InStieltjesT h :=
  stieltjesCriterion hdiff h0 him fun x hx ↦ ⟨(hreal x hx).1, (hreal x hx).2.le⟩

end StieltjesCriterion

/-! ### 5. Quotient Closure (`Lemma quotientlemma`) -/

section QuotientLemma

/-- Every `g ∈ InStieltjesT` is nonzero throughout `slitOne`. -/
theorem quotient_den_ne_zero {g : ℂ → ℂ} (hg : InStieltjesT g) {z : ℂ} (hz : z ∈ slitOne) :
    g z ≠ 0 :=
  hg.ne_zero_of_mem_slitOne hz

/-- Imaginary-axis asymptotic `\eqref{psiintegrable}`: if `t ↦ ψ t / t` is integrable on `(0, 1)`,
then `((y : ℂ) * I) * ∫ t in (0, 1), ψ t / (1 - t * (y * I)) → -∫ t in (0, 1), ψ t / t` as
`y → +∞`. -/
theorem tendsto_mul_I_integral_density_atTop {ψ : ℝ → ℝ}
    (hψ_int : IntegrableOn (fun t ↦ ψ t / t) (Set.Ioo (0 : ℝ) 1) volume) :
    Tendsto
      (fun y : ℝ ↦
        ((y : ℂ) * Complex.I) *
          ∫ t in Set.Ioo (0 : ℝ) 1, (ψ t : ℂ) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I)))
      atTop (𝓝 (-((∫ t in Set.Ioo (0 : ℝ) 1, ψ t / t : ℝ) : ℂ))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℂ := fun y t ↦
    ((y : ℂ) * Complex.I) * ((ψ t : ℂ) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I)))
  have h_ne (y t : ℝ) : 1 - (t : ℂ) * ((y : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre : (1 - (t : ℂ) * ((y : ℂ) * Complex.I)).re = 1 := by simp
    rw [h0, Complex.zero_re] at hre
    exact one_ne_zero hre.symm
  have hF_pt (y t : ℝ) (ht0 : t ≠ 0) :
      F y t = ((ψ t / t : ℝ) : ℂ) *
        (((t : ℂ) * ((y : ℂ) * Complex.I)) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I))) := by
    have htc : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    dsimp only [F]; push_cast; field_simp [htc, h_ne y t]
  have hF_eq (y : ℝ) :
      F y =ᵐ[μ] fun t ↦
        ((ψ t / t : ℝ) : ℂ) *
          (((t : ℂ) * ((y : ℂ) * Complex.I)) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hF_pt y t ht.1.ne'
  have hF_meas : ∀ᶠ y : ℝ in atTop, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y ↦ by
      have hcont : Continuous (fun t : ℝ ↦
          ((t : ℂ) * ((y : ℂ) * Complex.I)) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I))) :=
        Continuous.div (by fun_prop) (by fun_prop) (h_ne y)
      exact (hψ_int.ofReal.aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
        (hF_eq y).symm
  have h_bound : ∀ᶠ y : ℝ in atTop, ∀ᵐ t ∂μ, ‖F y t‖ ≤ ‖ψ t / t‖ :=
    Eventually.of_forall fun y ↦ by
      filter_upwards [hF_eq y] with t hFt
      rw [hFt, norm_mul, Complex.norm_real]
      have hk_le :
          ‖((t : ℂ) * ((y : ℂ) * Complex.I)) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I))‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.mpr (h_ne y t))]
        have hsq : ‖(t : ℂ) * ((y : ℂ) * Complex.I)‖ ^ 2 ≤
            ‖1 - (t : ℂ) * ((y : ℂ) * Complex.I)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          have h1 : Complex.normSq ((t : ℂ) * ((y : ℂ) * Complex.I)) = (t * y) ^ 2 := by
            simp [Complex.normSq_apply]; ring
          have h2 : Complex.normSq (1 - (t : ℂ) * ((y : ℂ) * Complex.I)) = 1 + (t * y) ^ 2 := by
            simp [Complex.normSq_apply]; ring
          linarith
        nlinarith [norm_nonneg ((t : ℂ) * ((y : ℂ) * Complex.I)),
          norm_nonneg (1 - (t : ℂ) * ((y : ℂ) * Complex.I))]
      simpa using mul_le_mul_of_nonneg_left hk_le (norm_nonneg (ψ t / t))
  have h_lim : ∀ᵐ t ∂μ, Tendsto (fun y : ℝ ↦ F y t) atTop (𝓝 (-((ψ t / t : ℝ) : ℂ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hkern :
        Tendsto (fun y : ℝ ↦
            ((t : ℂ) * ((y : ℂ) * Complex.I)) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I)))
          atTop (𝓝 (-1 : ℂ)) := by
      have hid (y : ℝ) :
          ((t : ℂ) * ((y : ℂ) * Complex.I)) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I)) =
            (-1 : ℂ) + (1 - (t : ℂ) * ((y : ℂ) * Complex.I))⁻¹ := by
        calc ((t : ℂ) * ((y : ℂ) * Complex.I)) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I))
            = (-(1 - (t : ℂ) * ((y : ℂ) * Complex.I)) + 1) /
                (1 - (t : ℂ) * ((y : ℂ) * Complex.I)) := by ring
          _ = (-1 : ℂ) + (1 - (t : ℂ) * ((y : ℂ) * Complex.I))⁻¹ := by
                rw [add_div, neg_div, div_self (h_ne y t), one_div]
      simp_rw [hid]
      have hinv :
          Tendsto (fun y : ℝ ↦ (1 - (t : ℂ) * ((y : ℂ) * Complex.I))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_
          (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop ht.1))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_inv]
        have him : t * y ≤ ‖1 - (t : ℂ) * ((y : ℂ) * Complex.I)‖ := by
          have h1 : |(1 - (t : ℂ) * ((y : ℂ) * Complex.I)).im| = t * y := by
            simp [Complex.sub_im, Complex.mul_im, abs_of_pos ht.1, abs_of_pos hy]
          exact h1 ▸ Complex.abs_im_le_norm _
        exact inv_anti₀ (mul_pos ht.1 hy) him
      simpa using tendsto_const_nhds.add hinv
    simp_rw [fun y ↦ hF_pt y t ht.1.ne']
    simpa using tendsto_const_nhds.mul hkern
  have hdom := tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ ‖ψ t / t‖)
    hF_meas h_bound hψ_int.norm h_lim
  have hlim_val :
      (∫ t : ℝ, -((ψ t / t : ℝ) : ℂ) ∂μ) = -((∫ t in Set.Ioo (0 : ℝ) 1, ψ t / t : ℝ) : ℂ) := by
    rw [integral_neg, integral_complex_ofReal]
  have hF_int (y : ℝ) :
      ((y : ℂ) * Complex.I) *
          (∫ t in Set.Ioo (0 : ℝ) 1, (ψ t : ℂ) / (1 - (t : ℂ) * ((y : ℂ) * Complex.I))) =
        ∫ t : ℝ, F y t ∂μ := by
    rw [← integral_const_mul]
  simpa only [hF_int, hlim_val] using hdom

/-- Equation `\eqref{pickquotient}`: imaginary-part identity for the quotient of two Stieltjes
transforms with densities `φ, ψ` on `(0, 1)` and optional origin atom `c`. -/
theorem pick_quotient_im_formula {f g : ℂ → ℂ} {φ ψ : ℝ → ℝ} {c : ℝ} {z : ℂ}
    (hz : z ∈ slitOne)
    (hf_eq : f z = ∫ t in Set.Ioo (0 : ℝ) 1, (φ t : ℂ) / (1 - (t : ℂ) * z))
    (hg_eq : g z = (c : ℂ) + ∫ t in Set.Ioo (0 : ℝ) 1, (ψ t : ℂ) / (1 - (t : ℂ) * z))
    (hφ_int : IntegrableOn φ (Set.Ioo (0 : ℝ) 1) volume)
    (hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume) :
    ‖g z‖ ^ 2 * (f z / g z).im =
      ((z.im / 2) * ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
        (t - s) * (φ t * ψ s - φ s * ψ t) /
          (Complex.normSq (1 - (s : ℂ) * z) * Complex.normSq (1 - (t : ℂ) * z))) +
      z.im * c * ∫ t in Set.Ioo (0 : ℝ) 1,
        t * φ t / Complex.normSq (1 - (t : ℂ) * z) := by
  have hnorm_div : ‖g z‖ ^ 2 * (f z / g z).im = (f z * starRingEnd ℂ (g z)).im := by
    by_cases hg0 : g z = 0
    · simp [hg0]
    · have hns_ne : Complex.normSq (g z) ≠ 0 := (Complex.normSq_pos.mpr hg0).ne'
      rw [← Complex.normSq_eq_norm_sq, Complex.div_im, mul_sub,
        mul_div_cancel₀ _ hns_ne, mul_div_cancel₀ _ hns_ne]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hnorm_div]
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_lower_bound_Icc hz
  let K : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) * z)⁻¹
  have hK_contOn : ContinuousOn K (Set.Ioo (0 : ℝ) 1) := ContinuousOn.inv₀ (by fun_prop)
    fun t ht ↦ one_sub_ofReal_mul_ne_zero_slitOne hz ht.1.le ht.2.le
  have hK_meas : AEStronglyMeasurable K μ := hK_contOn.aestronglyMeasurable measurableSet_Ioo
  have hK_bound : ∀ᵐ t ∂μ, ‖K t‖ ≤ δ⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa [K, norm_inv] using inv_anti₀ hδ (hbound t (Set.Ioo_subset_Icc_self ht))
  have hφK_int : Integrable (fun t : ℝ ↦ (φ t : ℂ) * K t) μ := by
    simpa [mul_comm] using hφ_int.ofReal.bdd_mul hK_meas hK_bound
  have hψK_int : Integrable (fun s : ℝ ↦ (ψ s : ℂ) * starRingEnd ℂ (K s)) μ := by
    have hK'_cont : ContinuousOn (fun s ↦ starRingEnd ℂ (K s)) (Set.Ioo (0 : ℝ) 1) :=
      Complex.continuous_conj.comp_continuousOn hK_contOn
    have hK'_bound : ∀ᵐ s ∂μ, ‖starRingEnd ℂ (K s)‖ ≤ δ⁻¹ := by
      filter_upwards [hK_bound] with s hs; simpa using hs
    simpa [mul_comm] using
      hψ_int.ofReal.bdd_mul (hK'_cont.aestronglyMeasurable measurableSet_Ioo) hK'_bound
  have hf_rew : f z = ∫ t : ℝ, (φ t : ℂ) * K t ∂μ := by
    rw [hf_eq]; simp [K, div_eq_mul_inv, μ]
  have hg_conj :
      starRingEnd ℂ (g z) = (c : ℂ) + ∫ s : ℝ, (ψ s : ℂ) * starRingEnd ℂ (K s) ∂μ := by
    rw [hg_eq, map_add, Complex.conj_ofReal, ← integral_conj]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [K, div_eq_mul_inv])
  rw [hf_rew, hg_conj, mul_add, Complex.add_im]
  have h_c_term :
      ((∫ t : ℝ, (φ t : ℂ) * K t ∂μ) * (c : ℂ)).im =
        z.im * c * ∫ t in Set.Ioo (0 : ℝ) 1, t * φ t / Complex.normSq (1 - (t : ℂ) * z) := by
    have hmul_c : ((∫ t : ℝ, (φ t : ℂ) * K t ∂μ) * (c : ℂ)).im =
        c * (∫ t : ℝ, (φ t : ℂ) * K t ∂μ).im := by simp [Complex.mul_im]; ring
    have him_int : (∫ t : ℝ, (φ t : ℂ) * K t ∂μ).im = ∫ t : ℝ, ((φ t : ℂ) * K t).im ∂μ :=
      (integral_im hφK_int).symm
    rw [hmul_c, him_int]
    have him_pt (t : ℝ) :
        ((φ t : ℂ) * K t).im = z.im * (t * φ t / Complex.normSq (1 - (t : ℂ) * z)) := by
      have hKt : ((φ t : ℂ) * K t).im = φ t * (K t).im := by simp [Complex.mul_im]
      rw [hKt, show (K t).im = t * z.im / Complex.normSq (1 - (t : ℂ) * z) from
        im_inv_one_sub_mul z t]
      ring
    simp_rw [him_pt, integral_const_mul]; ring
  have h_double_term :
      ((∫ t : ℝ, (φ t : ℂ) * K t ∂μ) * ∫ s : ℝ, (ψ s : ℂ) * starRingEnd ℂ (K s) ∂μ).im =
        (z.im / 2) * ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
          (t - s) * (φ t * ψ s - φ s * ψ t) /
            (Complex.normSq (1 - (s : ℂ) * z) * Complex.normSq (1 - (t : ℂ) * z)) := by
    let F₁ : ℝ → ℂ := fun t ↦ (φ t : ℂ) * K t
    let F₂ : ℝ → ℂ := fun s ↦ (ψ s : ℂ) * starRingEnd ℂ (K s)
    let G : ℝ → ℝ → ℝ := fun t s ↦ (F₁ t * F₂ s).im
    have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ F₁ p.1 * F₂ p.2) (μ.prod μ) :=
      hφK_int.mul_prod hψK_int
    have hG_int : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2) (μ.prod μ) := h_prod_int.im
    have hG_swap_int : Integrable (fun p : ℝ × ℝ ↦ G p.2 p.1) (μ.prod μ) :=
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable hG_int
    have hI_swap :
        ∫ p : ℝ × ℝ, G p.2 p.1 ∂(μ.prod μ) = ∫ p : ℝ × ℝ, G p.1 p.2 ∂(μ.prod μ) :=
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
        (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
        (fun p : ℝ × ℝ ↦ G p.1 p.2)
    have h_two :
        2 * ∫ p : ℝ × ℝ, G p.1 p.2 ∂(μ.prod μ) =
          ∫ s : ℝ, ∫ t : ℝ, (G t s + G s t) ∂μ ∂μ := by
      calc 2 * ∫ p : ℝ × ℝ, G p.1 p.2 ∂(μ.prod μ)
          = ∫ p : ℝ × ℝ, G p.1 p.2 ∂(μ.prod μ) +
              ∫ p : ℝ × ℝ, G p.2 p.1 ∂(μ.prod μ) := by rw [hI_swap]; ring
        _ = ∫ p : ℝ × ℝ, (G p.1 p.2 + G p.2 p.1) ∂(μ.prod μ) :=
            (integral_add hG_int hG_swap_int).symm
        _ = ∫ s : ℝ, ∫ t : ℝ, (G t s + G s t) ∂μ ∂μ :=
            integral_prod_symm (fun p : ℝ × ℝ ↦ G p.1 p.2 + G p.2 p.1) (hG_int.add hG_swap_int)
    have hG_pt (t s : ℝ) :
        G t s = φ t * ψ s * (t - s) * z.im /
          (Complex.normSq (1 - (s : ℂ) * z) * Complex.normSq (1 - (t : ℂ) * z)) := by
      dsimp only [G, F₁, F₂, K]
      have hinv_t : (1 - (t : ℂ) * z)⁻¹ =
          starRingEnd ℂ (1 - (t : ℂ) * z) / (Complex.normSq (1 - (t : ℂ) * z) : ℂ) := by
        rw [Complex.inv_def, Complex.ofReal_inv, div_eq_mul_inv]
      have hinv_s : starRingEnd ℂ ((1 - (s : ℂ) * z)⁻¹) =
          (1 - (s : ℂ) * z) / (Complex.normSq (1 - (s : ℂ) * z) : ℂ) := by
        rw [Complex.inv_def, map_mul, Complex.conj_conj, Complex.conj_ofReal,
          Complex.ofReal_inv, div_eq_mul_inv]
      have hmul :
          ((φ t : ℂ) * (1 - (t : ℂ) * z)⁻¹) *
              ((ψ s : ℂ) * starRingEnd ℂ ((1 - (s : ℂ) * z)⁻¹)) =
            (((φ t * ψ s : ℝ) : ℂ) *
                (starRingEnd ℂ (1 - (t : ℂ) * z) * (1 - (s : ℂ) * z))) /
              ((Complex.normSq (1 - (s : ℂ) * z) *
                Complex.normSq (1 - (t : ℂ) * z) : ℝ) : ℂ) := by
        rw [hinv_t, hinv_s]; push_cast; ring
      rw [hmul, Complex.div_ofReal_im]
      have hnum :
          (((φ t * ψ s : ℝ) : ℂ) *
              (starRingEnd ℂ (1 - (t : ℂ) * z) * (1 - (s : ℂ) * z))).im =
            φ t * ψ s * (t - s) * z.im := by
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      rw [hnum]
    have hG_sum (t s : ℝ) :
        G t s + G s t = z.im *
          ((t - s) * (φ t * ψ s - φ s * ψ t) /
            (Complex.normSq (1 - (s : ℂ) * z) * Complex.normSq (1 - (t : ℂ) * z))) := by
      rw [hG_pt t s, hG_pt s t]; ring
    have h_iter_pull :
        (∫ s : ℝ, ∫ t : ℝ, (G t s + G s t) ∂μ ∂μ) =
          z.im * ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
            (t - s) * (φ t * ψ s - φ s * ψ t) /
              (Complex.normSq (1 - (s : ℂ) * z) * Complex.normSq (1 - (t : ℂ) * z)) := by
      simp_rw [hG_sum, integral_const_mul]; rfl
    have h_prod_im :
        ((∫ t : ℝ, F₁ t ∂μ) * (∫ s : ℝ, F₂ s ∂μ)).im =
          ∫ p : ℝ × ℝ, G p.1 p.2 ∂(μ.prod μ) := by
      rw [← integral_prod_mul F₁ F₂]
      exact (integral_im h_prod_int).symm
    have h_half : ∫ p : ℝ × ℝ, G p.1 p.2 ∂(μ.prod μ) =
        (∫ s : ℝ, ∫ t : ℝ, (G t s + G s t) ∂μ ∂μ) / 2 := by
      rw [← h_two]; ring
    rw [h_prod_im, h_half, h_iter_pull]; ring
  rw [h_c_term, h_double_term, add_comm]

/-- **Quotient Lemma** (`Lemma \ref{quotientlemma}`): if `f, g ∈ InStieltjesT` are represented on
`slitOne` by positive integrable densities `φ, ψ` on `(0, 1)` (with optional nonnegative origin
atom `c ≥ 0` in `g`) such that `φ / ψ` is nondecreasing on `(0, 1)`, then `f / g ∈ InStieltjesT`.
-/
theorem quotientLemma {f g : ℂ → ℂ} {φ ψ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : InStieltjesT f) (hg : InStieltjesT g)
    (hf_eq : ∀ z ∈ slitOne, f z = ∫ t in Set.Ioo (0 : ℝ) 1, (φ t : ℂ) / (1 - (t : ℂ) * z))
    (hg_eq : ∀ z ∈ slitOne,
      g z = (c : ℂ) + ∫ t in Set.Ioo (0 : ℝ) 1, (ψ t : ℂ) / (1 - (t : ℂ) * z))
    (hφ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < φ t)
    (hψ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ψ t)
    (hφ_int : IntegrableOn φ (Set.Ioo (0 : ℝ) 1) volume)
    (hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume)
    (hmono : MonotoneOn (fun t ↦ φ t / ψ t) (Set.Ioo (0 : ℝ) 1)) :
    InStieltjesT (fun z ↦ f z / g z) := by
  refine stieltjesCriterion ?_ ?_ ?_ ?_
  · intro z hz
    exact ((hf.differentiableOn z hz).div (hg.differentiableOn z hz)
      (quotient_den_ne_zero hg hz))
  · simp [hf.apply_zero, hg.apply_zero]
  · intro z hz
    have hz_slit : z ∈ slitOne := mem_slitOne_iff.mpr (Or.inl hz.ne')
    have hnorm_pos : 0 < ‖g z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (quotient_den_ne_zero hg hz_slit))
    have hform :=
      pick_quotient_im_formula hz_slit (hf_eq z hz_slit) (hg_eq z hz_slit) hφ_int hψ_int
    have h_term1 :
        0 ≤ (z.im / 2) * ∫ s in Set.Ioo (0 : ℝ) 1, ∫ t in Set.Ioo (0 : ℝ) 1,
          (t - s) * (φ t * ψ s - φ s * ψ t) /
            (Complex.normSq (1 - (s : ℂ) * z) * Complex.normSq (1 - (t : ℂ) * z)) := by
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        setIntegral_nonneg measurableSet_Ioo fun t ht ↦
          div_nonneg ?_ (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
      rcases le_or_gt s t with hst | hts
      · exact mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr
          ((div_le_div_iff₀ (hψ_pos s hs) (hψ_pos t ht)).mp (hmono hs ht hst)))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hts.le) (sub_nonpos.mpr
          ((div_le_div_iff₀ (hψ_pos t ht) (hψ_pos s hs)).mp (hmono ht hs hts.le)))
    have h_term2 :
        0 ≤ z.im * c * ∫ t in Set.Ioo (0 : ℝ) 1,
          t * φ t / Complex.normSq (1 - (t : ℂ) * z) := by
      refine mul_nonneg (mul_nonneg hz.le hc) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_)
      exact div_nonneg (mul_nonneg ht.1.le (hφ_pos t ht).le) (Complex.normSq_nonneg _)
    have h_prod_nn : 0 ≤ ‖g z‖ ^ 2 * (f z / g z).im := hform ▸ add_nonneg h_term1 h_term2
    exact (mul_nonneg_iff_of_pos_left hnorm_pos).mp h_prod_nn
  · intro x hx
    have hf_r := hf.im_eq_zero_and_re_nonneg_of_lt_one hx
    have hg_r := hg.im_eq_zero_and_re_nonneg_of_lt_one hx
    have hf_c : f x = ((f x).re : ℂ) := Complex.ext rfl hf_r.1
    have hg_c : g x = ((g x).re : ℂ) := Complex.ext rfl hg_r.1
    rw [hf_c, hg_c, ← Complex.ofReal_div]
    exact ⟨rfl, div_nonneg hf_r.2 hg_r.2⟩

end QuotientLemma

/-! ### 6. The Involution $\mathcal{J}$ (`Lemma involution`) -/

section Involution

/-- The involution $\mathcal{J}$ on $\mathfrak{T}$, defined by
$(\mathcal{J} h)(z) = \frac{1}{(1 - z) h(z)}$ (equation `\eqref{Jdef}` in Section 4). -/
noncomputable def involutionJ (h : ℂ → ℂ) (z : ℂ) : ℂ := ((1 - z) * h z)⁻¹

theorem involutionJ_def (h : ℂ → ℂ) :
    involutionJ h = fun z ↦ ((1 - z) * h z)⁻¹ := by
  ext z
  rw [involutionJ]

@[simp, grind =]
theorem involutionJ_apply (h : ℂ → ℂ) (z : ℂ) :
    involutionJ h z = ((1 - z) * h z)⁻¹ := by
  rw [involutionJ_def]

/-- Imaginary-part sign of `(1 - z) / (1 - t * z)` on the open upper half-plane (TeX Section 4,
proof of Lemma `involution`). -/
theorem im_one_sub_div_one_sub_mul_nonpos {z : ℂ} (hz : 0 < z.im) (t : unitInterval) :
    ((1 - z) / (1 - z * (t : ℝ))).im ≤ 0 := by
  rw [Complex.div_im]
  have him :
      (1 - z).im * (1 - z * (t : ℝ)).re - (1 - z).re * (1 - z * (t : ℝ)).im =
        -((1 - (t : ℝ)) * z.im) := by
    simp [Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.mul_im]; ring
  rw [← sub_div, him, neg_div, neg_nonpos]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) hz.le) (Complex.normSq_nonneg _)

/-- Lower bound `1 ≤ Re ((1 - i y) / (1 - i t y))` along the imaginary axis (TeX Section 4,
proof of Lemma `involution`). -/
theorem one_le_re_one_sub_mul_I_div (y : ℝ) (t : unitInterval) :
    1 ≤ ((1 - (y : ℂ) * Complex.I) / (1 - ((y : ℂ) * Complex.I) * (t : ℝ))).re := by
  have hne : 1 - ((y : ℂ) * Complex.I) * (t : ℝ) ≠ 0 := by
    intro h0
    have hre : (1 - ((y : ℂ) * Complex.I) * (t : ℝ)).re = 1 := by simp
    rw [h0, Complex.zero_re] at hre
    exact one_ne_zero hre.symm
  rw [Complex.div_re, ← add_div, le_div_iff₀ (Complex.normSq_pos.mpr hne), one_mul]
  have h1 :
      (1 - (y : ℂ) * Complex.I).re * (1 - ((y : ℂ) * Complex.I) * (t : ℝ)).re +
          (1 - (y : ℂ) * Complex.I).im * (1 - ((y : ℂ) * Complex.I) * (t : ℝ)).im =
        1 + (t : ℝ) * y ^ 2 := by simp; ring
  have h2 :
      Complex.normSq (1 - ((y : ℂ) * Complex.I) * (t : ℝ)) = 1 + (t : ℝ) ^ 2 * y ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [h1, h2]
  have htsq : (t : ℝ) ^ 2 ≤ (t : ℝ) := by nlinarith [t.2.1, t.2.2]
  nlinarith [sq_nonneg y]

/-- **Involution Lemma** (`Lemma \ref{involution}`): if `h ∈ InStieltjesT`, then
`involutionJ h ∈ InStieltjesT`. -/
theorem involution {h : ℂ → ℂ} (hh : InStieltjesT h) :
    InStieltjesT (involutionJ h) := by
  refine stieltjesCriterion ?_ ?_ ?_ ?_
  · intro z hz
    have hmul : DifferentiableWithinAt ℂ (fun w ↦ (1 - w) * h w) slitOne z :=
      ((differentiableWithinAt_const (1 : ℂ)).sub differentiableWithinAt_id).mul
        (hh.differentiableOn z hz)
    have hne : (1 - z) * h z ≠ 0 :=
      mul_ne_zero (one_sub_ne_zero_of_mem_slitOne hz) (hh.ne_zero_of_mem_slitOne hz)
    exact (hmul.inv hne).congr (fun w _ ↦ involutionJ_apply h w) (involutionJ_apply h z)
  · simp [involutionJ_apply, hh.apply_zero]
  · intro z hz
    have hz_slit : z ∈ slitOne := mem_slitOne_iff.mpr (Or.inl hz.ne')
    obtain ⟨ρ, _, hEq⟩ := inStieltjesT_iff.mp hh
    let w : ℂ := (1 - z) * h z
    have hw_eq : w = ∫ t : unitInterval, (1 - z) / (1 - z * (t : ℝ)) ∂ρ := by
      dsimp only [w]
      rw [hEq hz_slit, Complex.unitStieltjesTransform_apply, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [div_eq_mul_inv])
    have hw_hint : Integrable (fun t : unitInterval ↦ (1 - z) / (1 - z * (t : ℝ))) ρ := by
      simpa [div_eq_mul_inv] using
        (integrable_inv_one_sub_unitInterval ρ hz_slit).const_mul (1 - z)
    have hw_im : w.im ≤ 0 := by
      rw [hw_eq]
      have him_int :
          (∫ t : unitInterval, (1 - z) / (1 - z * (t : ℝ)) ∂ρ).im =
            ∫ t : unitInterval, ((1 - z) / (1 - z * (t : ℝ))).im ∂ρ :=
        (integral_im hw_hint).symm
      rw [him_int]
      exact integral_nonpos fun t ↦ im_one_sub_div_one_sub_mul_nonpos hz t
    rw [involutionJ_apply]
    change 0 ≤ (w⁻¹).im
    rw [Complex.inv_im, neg_div, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg hw_im (Complex.normSq_nonneg _)
  · intro x hx
    have hx_r := hh.im_eq_zero_and_re_nonneg_of_lt_one hx
    have hx_pos := hh.re_pos_of_lt_one hx
    have h_eq : h x = ((h x).re : ℂ) := Complex.ext rfl hx_r.1
    rw [involutionJ_apply, h_eq]
    have hprod : (1 - (x : ℂ)) * ((h x).re : ℂ) = (((1 - x) * (h x).re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, ← Complex.ofReal_inv]
    exact ⟨rfl, inv_nonneg.mpr (mul_nonneg (sub_pos.mpr hx).le hx_pos.le)⟩

end Involution

/-! ### 7. Concrete Non-Vacuity and Quotient/Involution Witnesses -/

section Witnesses

/-- Applying `involutionJ` to the constant-one member `1 ∈ InStieltjesT` produces `(1 - z)⁻¹`. -/
theorem involutionJ_const_one (z : ℂ) :
    involutionJ (fun _ : ℂ ↦ 1) z = (1 - z)⁻¹ := by
  simp [involutionJ_apply]

/-- Non-vacuity witness for `involution`: `involutionJ (fun _ ↦ 1) ∈ InStieltjesT`. -/
theorem inStieltjesT_involutionJ_const_one :
    InStieltjesT (involutionJ (fun _ : ℂ ↦ 1)) :=
  involution inStieltjesT_const_one

/-- Applying `involutionJ` to `(1 - z)⁻¹ ∈ InStieltjesT` produces another member of
`InStieltjesT`. -/
theorem inStieltjesT_involutionJ_inv_one_sub :
    InStieltjesT (involutionJ (fun z : ℂ ↦ (1 - z)⁻¹)) :=
  involution inStieltjesT_inv_one_sub

/-- Concrete quotient witness (`quotientLemma`): with `φ(t) = 2 * t` and `ψ(t) = 1` (`c = 0`), the
ratio `f(z) / g(z)` belongs to `InStieltjesT`. -/
theorem inStieltjesT_quotient_example :
    InStieltjesT
      (fun z ↦
        (∫ t in Set.Ioo (0 : ℝ) 1, ((2 * t : ℝ) : ℂ) / (1 - (t : ℂ) * z)) /
          (∫ t in Set.Ioo (0 : ℝ) 1, (1 : ℂ) / (1 - (t : ℂ) * z))) := by
  let φ : ℝ → ℝ := fun t ↦ 2 * t
  let ψ : ℝ → ℝ := fun _ ↦ 1
  have hφ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < φ t := fun t ht ↦ by dsimp only [φ]; linarith [ht.1]
  have hψ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ψ t := fun _ _ ↦ zero_lt_one
  have hφ_int : IntegrableOn φ (Set.Ioo (0 : ℝ) 1) volume :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hφ_one : (∫ t in Set.Ioo (0 : ℝ) 1, φ t) = 1 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    dsimp only [φ]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hψ_one : (∫ t in Set.Ioo (0 : ℝ) 1, ψ t) = 1 := by simp [ψ]
  have hf : InStieltjesT (fun z ↦ ∫ t in Set.Ioo (0 : ℝ) 1, (φ t : ℂ) / (1 - (t : ℂ) * z)) :=
    inStieltjesT_of_density_Ioo (fun t ht ↦ (hφ_pos t ht).le) hφ_int hφ_one
  have hg : InStieltjesT (fun z ↦ ∫ t in Set.Ioo (0 : ℝ) 1, (ψ t : ℂ) / (1 - (t : ℂ) * z)) :=
    inStieltjesT_of_density_Ioo (fun t ht ↦ (hψ_pos t ht).le) hψ_int hψ_one
  have hmono : MonotoneOn (fun t ↦ φ t / ψ t) (Set.Ioo (0 : ℝ) 1) := by
    intro a _ b _ hab
    simpa [φ, ψ] using mul_le_mul_of_nonneg_left hab zero_le_two
  exact quotientLemma (c := 0) le_rfl hf hg (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [ψ])
    hφ_pos hψ_pos hφ_int hψ_int hmono

end Witnesses

end Papers.arxiv_2609_03653

end
