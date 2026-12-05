module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.Postulates

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import PaperLib.Analysis.QuasiArithmeticMean.Interval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Entropy Admissibility and Differential Criterion

This module formalizes `NaturalGHDomain` closure lemmas (`BoundedRnDerivIn`, effective support,
measurable pushforward, and disjoint sums), the Entropy Admissibility Theorem (`thm:ent-admit`),
the differential admissibility criterion (`cor:differential-admissibility`), and the admissibility
and structural identifications of Shannon, Rényi, and Tsallis entropies from Sections 2.2, 3.2,
and 5 of Daniel Lazarev, *"A Structural Characterization of Entropy Functionals"*
(`arXiv:2608.13917v1`).

## Main declarations

* Natural integrability domain closure and harmonic-mean identities:
  `Papers.arxiv_2608_13917.boundedRnDerivIn_naturalGHDomain`,
  `Papers.arxiv_2608_13917.naturalGHDomain_effective`,
  `Papers.arxiv_2608_13917.naturalGHDomain_map`,
  `Papers.arxiv_2608_13917.naturalGHDomain_disjointSum`,
  `Papers.arxiv_2608_13917.invWeightedRef_real_univ`,
  `Papers.arxiv_2608_13917.powerMean_neg_one_normRnDeriv_le`,
  `Papers.arxiv_2608_13917.genGHEntropy_self`,
  `Papers.arxiv_2608_13917.genGHEntropy_smul_self`.
* Entropy Admissibility Theorem (`thm:ent-admit`):
  `Papers.arxiv_2608_13917.strictConvex_or_concave_inv_of_twoPoint_dom`,
  `Papers.arxiv_2608_13917.entAdmit_part_a`, `Papers.arxiv_2608_13917.entAdmit_part_b`,
  `Papers.arxiv_2608_13917.thm_ent_admit`.
* Differential admissibility criterion (`cor:differential-admissibility`):
  `Papers.arxiv_2608_13917.differential_admissibility_criterion`,
  `Papers.arxiv_2608_13917.cor_differential_admissibility`,
  `Papers.arxiv_2608_13917.cor_differential_admissibility_contDiff`.
* Shannon, Rényi, and Tsallis identifications and admissibility:
  `Papers.arxiv_2608_13917.shannonEntropy_eq_genGEntropy_log`,
  `Papers.arxiv_2608_13917.renyiEntropy_eq_genGEntropy`,
  `Papers.arxiv_2608_13917.renyiEntropy_zero_eq_genGEntropy`,
  `Papers.arxiv_2608_13917.tsallisEntropy_eq_genGHEntropy`,
  `Papers.arxiv_2608_13917.tsallisEntropy_postulate4Q`,
  `Papers.arxiv_2608_13917.shannonEntropy_postulateA`,
  `Papers.arxiv_2608_13917.renyiEntropy_postulateA_of_ne_one`,
  `Papers.arxiv_2608_13917.renyiEntropy_postulateA`,
  `Papers.arxiv_2608_13917.tsallisEntropy_postulateA`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`):

* Section 2.2 (`thm:ent-admit`, `ex:tsallis`, `Postulate 4_q`):
  `boundedRnDerivIn_naturalGHDomain`, `entAdmit_part_a`, `entAdmit_part_b`, `thm_ent_admit`,
  `tsallisEntropy_eq_genGHEntropy`, `tsallisEntropy_postulate4Q`, `tsallisEntropy_postulateA`.
* Section 3.2 (`cor:differential-admissibility`):
  `differential_admissibility_criterion`, `cor_differential_admissibility`,
  `cor_differential_admissibility_contDiff`.
* Section 5 (`Proof of thm:ent-admit`, harmonic-mean identity, Shannon and Rényi admissibility):
  `invWeightedRef_real_univ`, `powerMean_neg_one_normRnDeriv_le`,
  `shannonEntropy_eq_genGEntropy_log`, `renyiEntropy_eq_genGEntropy`,
  `shannonEntropy_postulateA`, `renyiEntropy_postulateA`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

/-! ### 1. Natural Integrability Domain Closure and Harmonic-Mean Identity -/

/-- Any continuous generator `g` on `(0, ∞)` has `NaturalGHDomain g` containing all bounded-density
pairs (`BoundedRnDerivIn (NaturalGHDomain g)`). -/
theorem boundedRnDerivIn_naturalGHDomain {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0)) :
    BoundedRnDerivIn.{u} (NaturalGHDomain.{u} g) := by
  rw [boundedRnDerivIn_def]
  intro a b ha hab X _ μ ν _ _ _ _ hμν h_ae
  rw [naturalGHDomain_def]
  let r' : X → ℝ := fun x ↦ if 0 < normRnDeriv μ ν x then normRnDeriv μ ν x else 1
  have hr'_meas : Measurable r' :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_normRnDeriv μ ν))
      (measurable_normRnDeriv μ ν) measurable_const
  have hr'_pos : ∀ x, 0 < r' x := fun x ↦ by
    dsimp only [r']; split_ifs with hx <;> [exact hx; exact one_pos]
  have hr'_ae : r' =ᵐ[μ] normRnDeriv μ ν := (ae_normRnDeriv_pos hμν).mono fun x hx ↦ by
    dsimp only [r']; exact ite_eq_left_iff.mpr fun h0 ↦ absurd hx h0
  let r'_sub : X → Set.Ioi (0 : ℝ) := fun x ↦ ⟨r' x, hr'_pos x⟩
  have hr'_sub_meas : Measurable r'_sub := hr'_meas.subtype_mk
  have hg_sub : Continuous ((Set.Ioi (0 : ℝ)).domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp hg_cont
  have hmeas_comp : Measurable (fun x ↦ g (r' x)) := hg_sub.measurable.comp hr'_sub_meas
  have haes : AEStronglyMeasurable (fun x ↦ g (normRnDeriv μ ν x)) μ :=
    hmeas_comp.aestronglyMeasurable.congr (hr'_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ha hx.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont.mono hsub)
  refine Integrable.of_bound haes C (h_ae.mono fun x hx ↦ hC (normRnDeriv μ ν x) hx)

/-- `NaturalGHDomain g` is closed under restriction to `effectiveSupport μ ν`. -/
theorem naturalGHDomain_effective {g : ℝ → ℝ} {X : Type u} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hd : NaturalGHDomain.{u} g μ ν) :
    NaturalGHDomain.{u} g (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) := by
  rw [naturalGHDomain_def] at hd ⊢
  have hmap := map_subtype_val_effectiveMeasure μ ν hμν
  exact ((integrable_map_measure (by rw [hmap]; exact hd.aestronglyMeasurable)
    measurable_subtype_coe.aemeasurable).mp (by rw [hmap]; exact hd)).congr
    ((normRnDeriv_effective μ ν hμν).mono fun y hy ↦ by
      change g (normRnDeriv μ ν y.1) = g (normRnDeriv (effectiveMeasure μ ν)
        (effectiveRefMeasure μ ν) y); rw [hy])

/-- `NaturalGHDomain g` is closed under measurable equivalences. -/
theorem naturalGHDomain_map {g : ℝ → ℝ} {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hd : NaturalGHDomain.{u} g μ ν) :
    NaturalGHDomain.{u} g (μ.map T) (ν.map T) := by
  rw [naturalGHDomain_def] at hd ⊢
  have h_ae : (fun y ↦ g (normRnDeriv (μ.map T) (ν.map T) y)) =ᵐ[μ.map T]
      fun y ↦ g (normRnDeriv μ ν (T.symm y)) := by
    have h_ae1 : ∀ᵐ x ∂μ, g (normRnDeriv (μ.map T) (ν.map T) (T x)) =
        g (normRnDeriv μ ν (T.symm (T x))) :=
      (ae_iff.mpr (hμν (normRnDeriv_map T μ ν))).mono fun x hx ↦ by
        rw [T.symm_apply_apply, hx]
    exact (T.measurableEmbedding.ae_map_iff (p := fun y ↦
      g (normRnDeriv (μ.map T) (ν.map T) y) = g (normRnDeriv μ ν (T.symm y)))).mpr h_ae1
  have h_int1 : Integrable (fun y ↦ g (normRnDeriv μ ν (T.symm y))) (μ.map T) :=
    T.measurableEmbedding.integrable_map_iff.mpr
      (by simpa only [Function.comp_def, T.symm_apply_apply] using hd)
  exact h_int1.congr h_ae.symm

/-- `NaturalGHDomain g` is closed under `disjointSum` and `disjointSumRef`. -/
theorem naturalGHDomain_disjointSum {g : ℝ → ℝ} {X Y : Type u} [MeasurableSpace X]
    [MeasurableSpace Y] (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂)
    (hd₁ : NaturalGHDomain.{u} g μ₁ ν₁) (hd₂ : NaturalGHDomain.{u} g μ₂ ν₂) :
    NaturalGHDomain.{u} g (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) := by
  rw [naturalGHDomain_def] at hd₁ hd₂ ⊢
  let F : X ⊕ Y → ℝ := fun z ↦
    g (normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) z)
  have hemb₁ : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩
  have hemb₂ : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩
  have hae₁ : (fun x ↦ F (Sum.inl x)) =ᵐ[μ₁] fun x ↦ g (normRnDeriv μ₁ ν₁ x) :=
    (ae_iff.mpr (h₁ (normRnDeriv_disjointSum_inl μ₁ ν₁ μ₂ ν₂))).mono fun _ h ↦ by
      dsimp only [F]; rw [h]
  have hae₂ : (fun y ↦ F (Sum.inr y)) =ᵐ[μ₂] fun y ↦ g (normRnDeriv μ₂ ν₂ y) :=
    (ae_iff.mpr (h₂ (normRnDeriv_disjointSum_inr μ₁ ν₁ μ₂ ν₂))).mono fun _ h ↦ by
      dsimp only [F]; rw [h]
  have h_int₁ : Integrable F (μ₁.map Sum.inl) :=
    hemb₁.integrable_map_iff.mpr (hd₁.congr hae₁.symm)
  have h_int₂ : Integrable F (μ₂.map Sum.inr) :=
    hemb₂.integrable_map_iff.mpr (hd₂.congr hae₂.symm)
  exact (congrArg (fun m ↦ Integrable F m) (disjointSum_def μ₁ μ₂).symm).mp
    (h_int₁.add_measure h_int₂)

private lemma measureReal_univ_pos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)

private lemma effectiveSupport_real_pos {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    0 < ν.real (effectiveSupport μ ν) := by
  have h_ae : ∀ᵐ x ∂μ, x ∈ effectiveSupport μ ν := by
    filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx0 hxtop
    rw [effectiveSupport_def]
    exact ENNReal.toReal_pos hx0.ne' hxtop.ne
  have h_compl : μ (effectiveSupport μ ν)ᶜ = 0 := ae_iff.mp h_ae
  have hμ_ne : μ (effectiveSupport μ ν) ≠ 0 := fun h0 ↦ by
    have h_univ := measure_add_measure_compl (μ := μ) (measurableSet_effectiveSupport μ ν)
    rw [h0, h_compl, add_zero] at h_univ
    exact NeZero.ne (μ Set.univ) h_univ.symm
  exact ENNReal.toReal_pos (fun h0 ↦ hμ_ne (hμν h0)) (measure_ne_top ν _)

/-- Total mass of `invWeightedRef μ f` equals `(powerMean μ (-1) f)⁻¹`. -/
theorem invWeightedRef_real_univ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {f : X → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x)
    (hf_inv : Integrable (fun x ↦ (f x)⁻¹) μ) :
    (invWeightedRef μ f).real Set.univ = (powerMean μ (-1) f)⁻¹ := by
  have hm_pos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  have heq : (fun x ↦ (μ.real Set.univ * f x)⁻¹) = fun x ↦ (μ.real Set.univ)⁻¹ * (f x)⁻¹ :=
    funext fun _ ↦ mul_inv _ _
  have hint : Integrable (fun x ↦ (μ.real Set.univ * f x)⁻¹) μ := by
    rw [heq]; exact hf_inv.const_mul _
  have hnn : 0 ≤ᵐ[μ] fun x ↦ (μ.real Set.univ * f x)⁻¹ :=
    hf_pos.mono fun _ hx ↦ (inv_pos.mpr (mul_pos hm_pos hx)).le
  rw [measureReal_def, invWeightedRef_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), heq, integral_const_mul,
    powerMean_harmonic_eq, inv_inv]

private lemma adm_powerMean_neg_one_normRnDeriv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    powerMean μ (-1) (normRnDeriv μ ν) = (ν.real (effectiveSupport μ ν))⁻¹ := by
  have hm_ne : μ.real Set.univ ≠ 0 := (measureReal_univ_pos μ).ne'
  have h_int_eq : ∫ x, (normRnDeriv μ ν x)⁻¹ ∂μ =
      ∫ x, (effectiveSupport μ ν).indicator (fun _ ↦ μ.real Set.univ) x ∂ν := by
    calc ∫ x, (normRnDeriv μ ν x)⁻¹ ∂μ
        = ∫ x, (normRnDeriv μ ν x)⁻¹ ∂(ν.withDensity (μ.rnDeriv ν)) := by
          rw [Measure.withDensity_rnDeriv_eq μ ν hμν]
      _ = ∫ x, (μ.rnDeriv ν x).toReal • (normRnDeriv μ ν x)⁻¹ ∂ν :=
          integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
            (Measure.rnDeriv_lt_top μ ν) _
      _ = ∫ x, (effectiveSupport μ ν).indicator (fun _ ↦ μ.real Set.univ) x ∂ν := by
          congr 1; ext x; rw [smul_eq_mul, normRnDeriv_def, effectiveSupport_def]
          by_cases hx : 0 < (μ.rnDeriv ν x).toReal
          · rw [Set.indicator_of_mem hx]; field_simp [hx.ne']
          · have hx0 : (μ.rnDeriv ν x).toReal = 0 :=
              le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
            rw [Set.indicator_of_notMem hx, hx0, zero_mul]
  rw [powerMean_harmonic_eq, h_int_eq, integral_indicator (measurableSet_effectiveSupport μ ν),
    setIntegral_const, smul_eq_mul]
  congr 1; field_simp [hm_ne]

/-- Lower bound `(ν.real Set.univ)⁻¹ ≤ powerMean μ (-1) (normRnDeriv μ ν)` for `μ ≪ ν`. -/
theorem powerMean_neg_one_normRnDeriv_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    (ν.real Set.univ)⁻¹ ≤ powerMean μ (-1) (normRnDeriv μ ν) := by
  rw [adm_powerMean_neg_one_normRnDeriv hμν]
  exact inv_anti₀ (effectiveSupport_real_pos hμν) (measureReal_mono (Set.subset_univ _))

/-- Self-reference evaluation of `genGHEntropy`: `genGHEntropy g h ν ν = h (ν.real Set.univ)⁻¹`. -/
theorem genGHEntropy_self {g h : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [NeZero ν] [IsFiniteMeasure ν] :
    genGHEntropy g h ν ν = h (ν.real Set.univ)⁻¹ := by
  rw [genGHEntropy_def, quasiArithmeticMean_congr_ae (normRnDeriv_self ν),
    quasiArithmeticMean_const hg_mono (inv_pos.mpr (measureReal_univ_pos ν))]

/-- Proportional-measure evaluation of `genGHEntropy`: for `c > 0`,
`genGHEntropy g h (ENNReal.ofReal c • ν) ν = h (ν.real Set.univ)⁻¹`. -/
theorem genGHEntropy_smul_self {g h : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [NeZero ν] [IsFiniteMeasure ν]
    {c : ℝ} (hc : 0 < c) :
    genGHEntropy g h (ENNReal.ofReal c • ν) ν = h (ν.real Set.univ)⁻¹ := by
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hne : NeZero (ENNReal.ofReal c • ν) := ⟨fun hz ↦ by
    have h0 : (ENNReal.ofReal c • ν) Set.univ = 0 := by rw [hz]; rfl
    rw [smul_apply, smul_eq_mul] at h0
    exact mul_ne_zero hc_ne (NeZero.ne (ν Set.univ)) h0⟩
  have hfin : IsFiniteMeasure (ENNReal.ofReal c • ν) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [genGHEntropy_def, quasiArithmeticMean_congr_ae (normRnDeriv_smul_self_ae ν hc),
    quasiArithmeticMean_const hg_mono (inv_pos.mpr (measureReal_univ_pos ν))]

/-! ### 2. Entropy Admissibility Theorem (`thm:ent-admit`) -/

private lemma eq_smul_of_normRnDeriv_ae_const {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hconst : ∃ c₀ : ℝ, 0 < c₀ ∧ normRnDeriv μ ν =ᵐ[μ] fun _ ↦ c₀)
    (heq_pm : powerMean μ (-1) (normRnDeriv μ ν) = (ν.real Set.univ)⁻¹) :
    ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν := by
  rw [adm_powerMean_neg_one_normRnDeriv hμν] at heq_pm
  have heff : ν.real (effectiveSupport μ ν) = ν.real Set.univ := inv_injective heq_pm
  have hcompl_real : ν.real (effectiveSupport μ ν)ᶜ = 0 := by
    have h_add := measure_add_measure_compl (μ := ν) (measurableSet_effectiveSupport μ ν)
    have h_real : ν.real (effectiveSupport μ ν) + ν.real (effectiveSupport μ ν)ᶜ =
        ν.real Set.univ := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _), h_add]
    linarith
  have hcompl : ν (effectiveSupport μ ν)ᶜ = 0 :=
    (ENNReal.toReal_eq_zero_iff (ν (effectiveSupport μ ν)ᶜ)).mp hcompl_real |>.resolve_right
      (measure_ne_top ν _)
  have hpos_ν : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal :=
    (ae_iff.mpr hcompl).mono fun _ hx ↦ by rwa [effectiveSupport_def] at hx
  have hinv_ref : invWeightedRef μ (normRnDeriv μ ν) = ν := invWeightedRef_normRnDeriv hμν hpos_ν
  rcases hconst with ⟨c₀, hc₀, h_ae⟩
  set r : ℝ := (μ.real Set.univ * c₀)⁻¹
  set c : ℝ := μ.real Set.univ * c₀
  have hc_pos : 0 < c := mul_pos (measureReal_univ_pos μ) hc₀
  have hν_eq : ν = ENNReal.ofReal r • μ := by
    calc ν = invWeightedRef μ (normRnDeriv μ ν) := hinv_ref.symm
      _ = μ.withDensity (fun x ↦ ENNReal.ofReal (μ.real Set.univ * normRnDeriv μ ν x)⁻¹) :=
          invWeightedRef_def _ _
      _ = μ.withDensity (fun _ ↦ ENNReal.ofReal r) :=
          withDensity_congr_ae (h_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
      _ = ENNReal.ofReal r • μ := withDensity_const (ENNReal.ofReal r)
  refine ⟨c, hc_pos, ?_⟩
  rw [hν_eq, smul_smul, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one, one_smul]

private lemma twoPointWeightedMeasure_integrable {a b : ℝ}
    (φ : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ) (hφ : Measurable φ) :
    Integrable φ (twoPointWeightedMeasure.{u} a b) := by
  have hfin : IsFiniteMeasure (twoPointWeightedMeasure.{u} a b) :=
    instIsFiniteMeasureTwoPointWeightedMeasure a b
  refine Integrable.of_bound hφ.aestronglyMeasurable
    (max ‖φ (Sum.inl PUnit.unit)‖ ‖φ (Sum.inr PUnit.unit)‖) (Eventually.of_forall fun x ↦ ?_)
  rcases x with ⟨⟩ | ⟨⟩
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma twoPointWeightedMeasure_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ) (hφ : Measurable φ) :
    ∫ x, φ x ∂(twoPointWeightedMeasure.{u} a b) =
      a * φ (Sum.inl PUnit.unit) + b * φ (Sum.inr PUnit.unit) := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal a •
      (Measure.dirac (Sum.inl PUnit.unit) : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have h2 : IsFiniteMeasure (ENNReal.ofReal b •
      (Measure.dirac (Sum.inr PUnit.unit) : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hi1 : Integrable φ (ENNReal.ofReal a •
      (Measure.dirac (Sum.inl PUnit.unit) : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) := by
    refine Integrable.of_bound hφ.aestronglyMeasurable
      (max ‖φ (Sum.inl PUnit.unit)‖ ‖φ (Sum.inr PUnit.unit)‖) (Eventually.of_forall fun x ↦ ?_)
    rcases x with ⟨⟩ | ⟨⟩ <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hi2 : Integrable φ (ENNReal.ofReal b •
      (Measure.dirac (Sum.inr PUnit.unit) : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) := by
    refine Integrable.of_bound hφ.aestronglyMeasurable
      (max ‖φ (Sum.inl PUnit.unit)‖ ‖φ (Sum.inr PUnit.unit)‖) (Eventually.of_forall fun x ↦ ?_)
    rcases x with ⟨⟩ | ⟨⟩ <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [twoPointWeightedMeasure_def, integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure,
    integral_dirac' φ _ hφ.stronglyMeasurable, integral_dirac' φ _ hφ.stronglyMeasurable,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private lemma twoPointWeightedMeasure_not_ae_const {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ}
    (hne : f (Sum.inl PUnit.unit) ≠ f (Sum.inr PUnit.unit)) :
    ¬ ∃ c : ℝ, 0 < c ∧ f =ᵐ[twoPointWeightedMeasure.{u} t (1 - t)] fun _ ↦ c := by
  rintro ⟨c, _, hfc⟩
  rw [EventuallyEq, ae_iff] at hfc
  have hm_inl : MeasurableSet ({Sum.inl (PUnit.unit : PUnit.{u + 1})} :
      Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) := by
    have hs : ({Sum.inl (PUnit.unit : PUnit.{u + 1})} :
        Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) = Sum.inl '' Set.univ := by
      ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp
    rw [hs]; exact MeasurableSet.univ.inl_image
  have hm_inr : MeasurableSet ({Sum.inr (PUnit.unit : PUnit.{u + 1})} :
      Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) := by
    have hs : ({Sum.inr (PUnit.unit : PUnit.{u + 1})} :
        Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) = Sum.inr '' Set.univ := by
      ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp
    rw [hs]; exact MeasurableSet.univ.inr_image
  have h_inl : f (Sum.inl PUnit.unit) = c := by
    by_contra h
    have hle : ENNReal.ofReal t ≤ twoPointWeightedMeasure.{u} t (1 - t) {x | ¬ f x = c} := by
      calc ENNReal.ofReal t
          ≤ twoPointWeightedMeasure.{u} t (1 - t) {Sum.inl PUnit.unit} := by
            rw [twoPointWeightedMeasure_def, add_apply, smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ hm_inl, Set.indicator_of_mem (Set.mem_singleton _),
              Pi.one_apply, mul_one]
            exact le_self_add
        _ ≤ twoPointWeightedMeasure.{u} t (1 - t) {x | ¬ f x = c} :=
            measure_mono (Set.singleton_subset_iff.mpr h)
    rw [hfc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have h_inr : f (Sum.inr PUnit.unit) = c := by
    by_contra h
    have hle : ENNReal.ofReal (1 - t) ≤
        twoPointWeightedMeasure.{u} t (1 - t) {x | ¬ f x = c} := by
      calc ENNReal.ofReal (1 - t)
          ≤ twoPointWeightedMeasure.{u} t (1 - t) {Sum.inr PUnit.unit} := by
            rw [twoPointWeightedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
              smul_eq_mul, Measure.dirac_apply' (Sum.inr PUnit.unit) hm_inr,
              Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
            exact le_add_self
        _ ≤ twoPointWeightedMeasure.{u} t (1 - t) {x | ¬ f x = c} :=
            measure_mono (Set.singleton_subset_iff.mpr h)
    rw [hfc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  exact hne (h_inl.trans h_inr.symm)

private lemma entAdmit_part_b_bridge {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    {f : X → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hf_inv : Integrable (fun x ↦ (f x)⁻¹) μ)
    (hgf_int : Integrable (fun x ↦ g (f x)) μ) :
    let u : X → ℝ := fun x ↦ (f x)⁻¹
    (∀ᵐ x ∂μ, u x ∈ Set.Ioi (0 : ℝ)) ∧
      Integrable (fun x ↦ g (u x)⁻¹) μ ∧
      0 < powerMean μ (-1) f ∧ 0 < quasiArithmeticMean g f μ ∧
      g (powerMean μ (-1) f) = g (⨍ x, u x ∂μ)⁻¹ ∧
      g (quasiArithmeticMean g f μ) = ⨍ x, g (u x)⁻¹ ∂μ ∧
      (u =ᵐ[μ] Function.const X (⨍ x, u x ∂μ) ↔ ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun _ ↦ c) := by
  intro u
  have hu_mem : ∀ᵐ x ∂μ, u x ∈ Set.Ioi (0 : ℝ) := hf_pos.mono fun _ hx ↦ inv_pos.mpr hx
  have hgu_ae : (fun x ↦ g (u x)⁻¹) =ᵐ[μ] fun x ↦ g (f x) :=
    hf_pos.mono fun x _ ↦ by dsimp only [u]; rw [inv_inv]
  have hm_pos : (⨍ x, u x ∂μ) ∈ Set.Ioi (0 : ℝ) :=
    PaperLib.Convex.average_mem_real (convex_Ioi 0) hu_mem hf_inv
  have hpm_eq : powerMean μ (-1) f = (⨍ x, u x ∂μ)⁻¹ := by
    rw [powerMean_harmonic_eq, average_eq, smul_eq_mul]
  have hg_qam : g (quasiArithmeticMean g f μ) = ⨍ x, g (u x)⁻¹ ∂μ := by
    rw [quasiArithmeticMean_def,
      Real.apply_invOnSet_of_mem_image
        (integral_div_measure_mem_image (convex_Ioi 0) hg_cont hf_pos hgf_int),
      average_congr hgu_ae, average_eq, smul_eq_mul]
  refine ⟨hu_mem, hgf_int.congr hgu_ae.symm, hpm_eq ▸ inv_pos.mpr hm_pos,
    quasiArithmeticMean_pos hg_cont hf_pos hgf_int, congrArg g hpm_eq, hg_qam,
    ⟨fun hu_const ↦ ⟨(⨍ x, u x ∂μ)⁻¹, inv_pos.mpr hm_pos, ?_⟩, ?_⟩⟩
  · filter_upwards [hu_const] with x hx
    change (f x)⁻¹ = ⨍ y, u y ∂μ at hx; rw [← hx, inv_inv]
  · rintro ⟨c, _, hfc⟩
    have hu_c : u =ᵐ[μ] fun _ ↦ c⁻¹ := hfc.mono fun _ hx ↦ by simp [u, hx]
    have hm_c : ⨍ x, u x ∂μ = c⁻¹ := by rw [average_congr hu_c, average_const]
    exact hu_c.mono fun x hx ↦ by simp [Function.const, hm_c, hx]

private lemma entAdmit_twoPoint_eval {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1) :
    let μ := twoPointWeightedMeasure.{u} t (1 - t)
    let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ a⁻¹) (fun _ ↦ b⁻¹)
    NeZero μ ∧ IsFiniteMeasure μ ∧ Measurable f ∧ (∀ᵐ x ∂μ, 0 < f x) ∧
      Integrable (fun x ↦ (f x)⁻¹) μ ∧ Integrable (fun x ↦ g (f x)) μ ∧
      0 < powerMean μ (-1) f ∧ 0 < quasiArithmeticMean g f μ ∧
      g (powerMean μ (-1) f) = g (t * a + (1 - t) * b)⁻¹ ∧
      g (quasiArithmeticMean g f μ) = t * g a⁻¹ + (1 - t) * g b⁻¹ := by
  intro μ f
  have hμ_ne : NeZero μ := twoPointWeightedMeasure_neZero (Or.inl ht0)
  have hμ_fin : IsFiniteMeasure μ := instIsFiniteMeasureTwoPointWeightedMeasure t (1 - t)
  have hf_meas : Measurable f := Measurable.sumElim measurable_const measurable_const
  have hgf_eq : (fun x ↦ g (f x)) = Sum.elim (fun _ ↦ g a⁻¹) (fun _ ↦ g b⁻¹) := by
    ext x; rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have hgf_meas : Measurable (fun x ↦ g (f x)) := by
    rw [hgf_eq]; exact Measurable.sumElim measurable_const measurable_const
  have hf_inv_int : Integrable (fun x ↦ (f x)⁻¹) μ :=
    twoPointWeightedMeasure_integrable _ hf_meas.inv
  have hgf_int : Integrable (fun x ↦ g (f x)) μ :=
    twoPointWeightedMeasure_integrable _ hgf_meas
  have hf_pos : ∀ᵐ x ∂μ, 0 < f x := Eventually.of_forall fun x ↦ by
    rcases x with _ | _ <;> exact inv_pos.mpr ‹_›
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [twoPointWeightedMeasure_real_univ ht0.le (sub_nonneg.mpr ht1.le), add_sub_cancel]
  have hpm_eq : powerMean μ (-1) f = (t * a + (1 - t) * b)⁻¹ := by
    rw [powerMean_harmonic_eq, hμ_univ, inv_one, one_mul,
      twoPointWeightedMeasure_integral ht0.le (sub_nonneg.mpr ht1.le) (fun x ↦ (f x)⁻¹)
        hf_meas.inv]
    simp [f]
  have hg_qam : g (quasiArithmeticMean g f μ) = t * g a⁻¹ + (1 - t) * g b⁻¹ := by
    rw [quasiArithmeticMean_def,
      Real.apply_invOnSet_of_mem_image
        (integral_div_measure_mem_image (convex_Ioi 0) hg_cont hf_pos hgf_int),
      hμ_univ, inv_one, one_mul,
      twoPointWeightedMeasure_integral ht0.le (sub_nonneg.mpr ht1.le) _ hgf_meas]
    simp [f]
  exact ⟨hμ_ne, hμ_fin, hf_meas, hf_pos, hf_inv_int, hgf_int,
    hpm_eq ▸ inv_pos.mpr (by positivity),
    quasiArithmeticMean_pos hg_cont hf_pos hgf_int, congrArg g hpm_eq, hg_qam⟩

/-- Two-point harmonic-mean domination on `twoPointWeightedMeasure` implies strict convexity
(when `g` is strictly increasing) or strict concavity (when `g` is strictly decreasing) of
`t ↦ g t⁻¹` on `(0, ∞)`. -/
theorem strictConvex_or_concave_inv_of_twoPoint_dom (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (h_twoPoint : ∀ {a b t : ℝ}, 0 < a → 0 < b → a ≠ b → 0 < t → t < 1 →
      let μ := twoPointWeightedMeasure.{u} t (1 - t)
      let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ a⁻¹) (fun _ ↦ b⁻¹)
      powerMean μ (-1) f < quasiArithmeticMean g f μ) :
    @ite Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _)
      (StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))
      (StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹)) := by
  by_cases hg_inc : StrictMonoOn g (Set.Ioi 0)
  · rw [(@ite_eq_left_iff Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) _ _).mpr
      fun h ↦ absurd hg_inc h]
    refine ⟨convex_Ioi 0, fun a ha b hb hab t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
    obtain rfl : t₂ = 1 - t₁ := by linarith
    have ht₁_lt : t₁ < 1 := by linarith
    obtain ⟨_, _, _, _, _, _, hpm_pos, hqam_pos, hg_pm, hg_qam⟩ :=
      entAdmit_twoPoint_eval.{u} hg_cont ha hb ht₁ ht₁_lt
    have h_lt := hg_inc hpm_pos hqam_pos (h_twoPoint ha hb hab ht₁ ht₁_lt)
    rw [hg_pm, hg_qam] at h_lt
    simpa only [smul_eq_mul] using h_lt
  · have hg_dec : StrictAntiOn g (Set.Ioi 0) := hg_mono.resolve_left hg_inc
    rw [(@ite_eq_right_iff Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) _ _).mpr
      fun h ↦ absurd h hg_inc]
    refine ⟨convex_Ioi 0, fun a ha b hb hab t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
    obtain rfl : t₂ = 1 - t₁ := by linarith
    have ht₁_lt : t₁ < 1 := by linarith
    obtain ⟨_, _, _, _, _, _, hpm_pos, hqam_pos, hg_pm, hg_qam⟩ :=
      entAdmit_twoPoint_eval.{u} hg_cont ha hb ht₁ ht₁_lt
    have h_lt := hg_dec hpm_pos hqam_pos (h_twoPoint ha hb hab ht₁ ht₁_lt)
    rw [hg_pm, hg_qam] at h_lt
    simpa only [smul_eq_mul] using h_lt

/-- Part (b) of the Entropy Admissibility Theorem (`thm:ent-admit`): universal harmonic-mean
domination in universe `u` holds if and only if `t ↦ g t⁻¹` is strictly convex on `(0, ∞)` (when
`g` is strictly increasing) or strictly concave on `(0, ∞)` (when `g` is strictly decreasing). -/
theorem entAdmit_part_b (g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    (∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
        (f : X → ℝ), Measurable f → (∀ᵐ x ∂μ, 0 < f x) →
        Integrable (fun x ↦ (f x)⁻¹) μ → Integrable (fun x ↦ g (f x)) μ →
        powerMean μ (-1) f ≤ quasiArithmeticMean g f μ ∧
          (quasiArithmeticMean g f μ = powerMean μ (-1) f ↔
            ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun _ ↦ c)) ↔
      @ite Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _)
        (StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))
        (StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹)) := by
  refine ⟨fun h_all ↦ strictConvex_or_concave_inv_of_twoPoint_dom g hg_cont hg_mono
      fun {a b t} ha hb hab ht0 ht1 ↦ ?_, fun h_conv X _ μ _ _ f _ hf_pos hf_inv hgf_int ↦ ?_⟩
  · obtain ⟨_, _, hf_meas, hf_pos, hf_inv, hgf_int, _, _, _, _⟩ :=
      entAdmit_twoPoint_eval.{u} hg_cont ha hb ht0 ht1
    obtain ⟨h_le, h_eq_iff⟩ := h_all _ _ hf_meas hf_pos hf_inv hgf_int
    have h_ne : quasiArithmeticMean g
          (Sum.elim (fun _ : PUnit.{u + 1} ↦ a⁻¹) (fun _ : PUnit.{u + 1} ↦ b⁻¹))
          (twoPointWeightedMeasure.{u} t (1 - t)) ≠
        powerMean (twoPointWeightedMeasure.{u} t (1 - t)) (-1)
          (Sum.elim (fun _ : PUnit.{u + 1} ↦ a⁻¹) (fun _ : PUnit.{u + 1} ↦ b⁻¹)) :=
      mt h_eq_iff.mp (twoPointWeightedMeasure_not_ae_const.{u} ht0 ht1 (inv_injective.ne hab))
    exact lt_of_le_of_ne h_le h_ne.symm
  · obtain ⟨hu_mem, hgu_int, hpm_pos, hqam_pos, hg_pm, hg_qam, hu_const⟩ :=
      entAdmit_part_b_bridge μ hg_cont hf_pos hf_inv hgf_int
    by_cases hg_inc : StrictMonoOn g (Set.Ioi 0)
    · rw [(@ite_eq_left_iff Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) _ _).mpr
        fun h ↦ absurd hg_inc h] at h_conv
      have h_jen := PaperLib.ConvexOn.map_average_le_real h_conv.convexOn hu_mem hf_inv hgu_int
      have h_eq := PaperLib.StrictConvexOn.map_average_eq_iff_real h_conv hu_mem hf_inv hgu_int
      rw [← hg_pm, ← hg_qam] at h_jen h_eq
      refine ⟨(hg_inc.le_iff_le hpm_pos hqam_pos).mp h_jen, ?_⟩
      rw [← hg_inc.injOn.eq_iff hqam_pos hpm_pos, h_eq, hu_const]
    · have hg_dec : StrictAntiOn g (Set.Ioi 0) := hg_mono.resolve_left hg_inc
      rw [(@ite_eq_right_iff Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) _ _).mpr
        fun h ↦ absurd h hg_inc] at h_conv
      have h_jen := PaperLib.ConcaveOn.le_map_average_real h_conv.concaveOn hu_mem hf_inv hgu_int
      have h_eq := PaperLib.StrictConcaveOn.map_average_eq_iff_real h_conv hu_mem hf_inv hgu_int
      rw [← hg_pm, ← hg_qam] at h_jen h_eq
      refine ⟨(hg_dec.le_iff_ge hqam_pos hpm_pos).mp h_jen, ?_⟩
      rw [← hg_dec.injOn.eq_iff hqam_pos hpm_pos, h_eq, hu_const]

/-- Part (a) of the Entropy Admissibility Theorem (`thm:ent-admit`): `genGHEntropy g h` satisfies
Postulate A on `NaturalGHDomain g` in universe `u` if and only if `M_g(f, μ) ≥ M⁻¹_μ(f)` holds
universally in universe `u` with equality iff `f` is `μ`-a.e. constant. -/
theorem entAdmit_part_a (g h : ℝ → ℝ) (hh_anti : StrictAntiOn h (Set.Ioi 0))
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    PostulateADom (genGHEntropy.{u} g h) (NaturalGHDomain.{u} g) ↔
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
        (f : X → ℝ), Measurable f → (∀ᵐ x ∂μ, 0 < f x) →
        Integrable (fun x ↦ (f x)⁻¹) μ → Integrable (fun x ↦ g (f x)) μ →
        powerMean μ (-1) f ≤ quasiArithmeticMean g f μ ∧
          (quasiArithmeticMean g f μ = powerMean μ (-1) f ↔
            ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun _ ↦ c) := by
  constructor
  · intro hA X _ μ _ _ f hf_meas hf_pos hf_inv hgf_int
    rw [postulateADom_def] at hA
    let f' : X → ℝ := fun x ↦ if 0 < f x then f x else 1
    have hf'_meas : Measurable f' :=
      Measurable.ite (measurableSet_lt measurable_const hf_meas) hf_meas measurable_const
    have hf'_pos : ∀ x, 0 < f' x := fun x ↦ by
      dsimp only [f']
      split_ifs with hx
      · exact hx
      · exact one_pos
    have hf'_ae : f' =ᵐ[μ] f := hf_pos.mono fun x hx ↦ by
      dsimp only [f']
      exact ite_eq_left_iff.mpr fun h0 ↦ absurd hx h0
    have hf'_inv : Integrable (fun x ↦ (f' x)⁻¹) μ :=
      hf_inv.congr (hf'_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    let ν := invWeightedRef μ f'
    have hν_fin : IsFiniteMeasure ν := invWeightedRef_isFinite hf'_pos hf'_inv
    have hν_ne : NeZero ν := invWeightedRef_neZero hf'_meas hf'_pos
    have hμν : μ ≪ ν := ac_invWeightedRef hf'_meas hf'_pos
    have hrn_f : ∀ᵐ x ∂μ, normRnDeriv μ ν x = f x := by
      filter_upwards [normRnDeriv_invWeightedRef hf'_meas hf'_pos hf'_inv, hf'_ae] with x h1 h2
      exact h1.trans h2
    have hdom : NaturalGHDomain.{u} g μ ν :=
      (naturalGHDomain_def g μ ν).mpr (hgf_int.congr (hrn_f.mono fun x hx ↦ by
        dsimp only; exact congrArg g hx.symm))
    obtain ⟨h_le, h_eq_iff⟩ := hA.1 μ ν hμν hdom
    have hν_mass : ν.real Set.univ = (powerMean μ (-1) f)⁻¹ := by
      rw [invWeightedRef_real_univ (Eventually.of_forall hf'_pos) hf'_inv,
        powerMean_congr_ae (-1) hf'_ae]
    have hν_inv : (ν.real Set.univ)⁻¹ = powerMean μ (-1) f := by rw [hν_mass, inv_inv]
    have h_ent_μ : genGHEntropy g h μ ν = h (quasiArithmeticMean g f μ) := by
      rw [genGHEntropy_def, quasiArithmeticMean_congr_ae hrn_f]
    have h_ent_ν : genGHEntropy g h ν ν = h (powerMean μ (-1) f) := by
      rw [genGHEntropy_self hg_mono ν, hν_inv]
    have hqam_pos : 0 < quasiArithmeticMean g f μ :=
      quasiArithmeticMean_pos hg_cont hf_pos hgf_int
    have hpm_pos : 0 < powerMean μ (-1) f :=
      powerMean_pos_of_integrable (-1) hf_pos fun _ ↦
        hf_inv.congr (Eventually.of_forall fun _ ↦ (Real.rpow_neg_one _).symm)
    rw [h_ent_μ, h_ent_ν] at h_le h_eq_iff
    refine ⟨(hh_anti.le_iff_ge hqam_pos hpm_pos).mp h_le, ⟨fun heq ↦ ?_, ?_⟩⟩
    · obtain ⟨c, hc, hμc⟩ := h_eq_iff.mp (congrArg h heq)
      have hrn_c := normRnDeriv_smul_self_ae ν hc
      rw [← hμc] at hrn_c
      refine ⟨(ν.real Set.univ)⁻¹, inv_pos.mpr (measureReal_univ_pos ν), ?_⟩
      filter_upwards [hrn_f, hrn_c] with x hx1 hx2
      exact hx1.symm.trans hx2
    · rintro ⟨c, hc, hfc⟩
      rw [quasiArithmeticMean_congr_ae hfc, quasiArithmeticMean_const hg_mono hc,
        powerMean_congr_ae (-1) hfc,
        powerMean_const (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (-1) hc]
  · intro h_all
    rw [postulateADom_def]
    constructor
    · intro X _ μ ν _ _ _ _ hμν hdom
      have hgf_int : Integrable (fun x ↦ g (normRnDeriv μ ν x)) μ :=
        (naturalGHDomain_def g μ ν).mp hdom
      obtain ⟨h_le, h_eq_iff⟩ := h_all μ (normRnDeriv μ ν) (measurable_normRnDeriv μ ν)
        (ae_normRnDeriv_pos hμν) (integrable_inv_normRnDeriv hμν) hgf_int
      have hqam_pos : 0 < quasiArithmeticMean g (normRnDeriv μ ν) μ :=
        quasiArithmeticMean_pos hg_cont (ae_normRnDeriv_pos hμν) hgf_int
      have hν_pos : 0 < (ν.real Set.univ)⁻¹ := inv_pos.mpr (measureReal_univ_pos ν)
      have hpm_lb : (ν.real Set.univ)⁻¹ ≤ powerMean μ (-1) (normRnDeriv μ ν) :=
        powerMean_neg_one_normRnDeriv_le hμν
      have hqam_lb : (ν.real Set.univ)⁻¹ ≤ quasiArithmeticMean g (normRnDeriv μ ν) μ :=
        hpm_lb.trans h_le
      rw [genGHEntropy_def, genGHEntropy_self hg_mono ν]
      refine ⟨(hh_anti.le_iff_ge hqam_pos hν_pos).mpr hqam_lb, ⟨fun heq ↦ ?_, ?_⟩⟩
      · have hqam_eq : quasiArithmeticMean g (normRnDeriv μ ν) μ = (ν.real Set.univ)⁻¹ :=
          (hh_anti.injOn.eq_iff hqam_pos hν_pos).mp heq
        have hpm_eq : powerMean μ (-1) (normRnDeriv μ ν) = (ν.real Set.univ)⁻¹ :=
          le_antisymm (h_le.trans_eq hqam_eq) hpm_lb
        exact eq_smul_of_normRnDeriv_ae_const hμν (h_eq_iff.mp (hqam_eq.trans hpm_eq.symm)) hpm_eq
      · rintro ⟨c, hc, hμc⟩
        rw [← genGHEntropy_def g h μ ν, hμc, genGHEntropy_smul_self hg_mono ν hc]
    · intro X Y _ _ ν ξ _ _ _ _ _ _ h_mass
      rw [genGHEntropy_self hg_mono ν, genGHEntropy_self hg_mono ξ, h_mass]

/-- **Theorem `thm:ent-admit` (Entropy Admissibility Theorem)**: for strictly decreasing `h` and
continuous strictly monotone `g` on `(0, ∞)`, `genGHEntropy g h` satisfies Postulate A on
`NaturalGHDomain g` iff `M_g(f, μ) ≥ M⁻¹_μ(f)` universally with equality iff `f` is `μ`-a.e.
constant, iff `t ↦ g t⁻¹` is strictly convex (increasing `g`) or strictly concave (decreasing `g`)
on `(0, ∞)`. -/
theorem thm_ent_admit (g h : ℝ → ℝ) (hh_anti : StrictAntiOn h (Set.Ioi 0))
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) :
    [ PostulateADom (genGHEntropy.{u} g h) (NaturalGHDomain.{u} g),
      ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
        (f : X → ℝ), Measurable f → (∀ᵐ x ∂μ, 0 < f x) →
        Integrable (fun x ↦ (f x)⁻¹) μ → Integrable (fun x ↦ g (f x)) μ →
        powerMean μ (-1) f ≤ quasiArithmeticMean g f μ ∧
          (quasiArithmeticMean g f μ = powerMean μ (-1) f ↔
            ∃ c : ℝ, 0 < c ∧ f =ᵐ[μ] fun _ ↦ c),
      @ite Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _)
        (StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))
        (StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))
    ].TFAE := by
  tfae_have 1 ↔ 2 := entAdmit_part_a g h hh_anti hg_cont hg_mono
  tfae_have 2 ↔ 3 := entAdmit_part_b g hg_cont hg_mono
  tfae_finish

/-! ### 3. Differential Admissibility Criterion (`cor:differential-admissibility`) -/

private lemma deriv2_comp_inv_of_pos {g : ℝ → ℝ}
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x)
    {t : ℝ} (ht : 0 < t) :
    (deriv^[2] (fun s ↦ g s⁻¹)) t =
      t⁻¹ ^ 3 * (2 * deriv g t⁻¹ + t⁻¹ * deriv (deriv g) t⁻¹) := by
  have h_ev : deriv (fun s ↦ g s⁻¹) =ᶠ[𝓝 t] fun s ↦ -(s ^ 2)⁻¹ * deriv g s⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
    have hdg : HasDerivAt g (deriv g s⁻¹) s⁻¹ := (hg_diff s⁻¹ (inv_pos.mpr hs)).1.hasDerivAt
    have hcomp : deriv (fun u ↦ g u⁻¹) s = deriv g s⁻¹ * -(s ^ 2)⁻¹ := (hdg.comp s hinv).deriv
    rw [hcomp, mul_comm]
  have hinv_t : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
  have hsq : HasDerivAt (fun u : ℝ ↦ -((u⁻¹) ^ 2)) (-(2 * t⁻¹ ^ (2 - 1) * (-(t ^ 2)⁻¹))) t :=
    (hinv_t.pow 2).neg
  have h_eq_sq : (fun u : ℝ ↦ -((u⁻¹) ^ 2)) = fun u : ℝ ↦ -(u ^ 2)⁻¹ := by
    ext u; rw [inv_pow]
  rw [h_eq_sq] at hsq
  have hdg2 : HasDerivAt (fun u ↦ deriv g u⁻¹) (deriv (deriv g) t⁻¹ * (-(t ^ 2)⁻¹)) t :=
    (hg_diff t⁻¹ (inv_pos.mpr ht)).2.hasDerivAt.comp t hinv_t
  have hprod : deriv (fun s ↦ -(s ^ 2)⁻¹ * deriv g s⁻¹) t =
      -(2 * t⁻¹ ^ (2 - 1) * -(t ^ 2)⁻¹) * deriv g t⁻¹ +
        -(t ^ 2)⁻¹ * (deriv (deriv g) t⁻¹ * -(t ^ 2)⁻¹) :=
    (hsq.mul hdg2).deriv
  change deriv (deriv (fun s ↦ g s⁻¹)) t = _
  rw [h_ev.deriv_eq, hprod]
  simp only [Nat.reduceSub, pow_one, inv_pow]
  field_simp [ht.ne']

/-- Differential criterion for strict convexity/concavity of `t ↦ g t⁻¹` on `(0, ∞)`. -/
theorem differential_admissibility_criterion (g : ℝ → ℝ)
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x)
    (hg_pos : ∀ x > 0, 0 < generatorSign g * (2 * deriv g x + x * deriv (deriv g) x)) :
    @ite Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _)
      (StrictConvexOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹))
      (StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ g t⁻¹)) := by
  have hφ_cont : ContinuousOn (fun t ↦ g t⁻¹) (Set.Ioi 0) :=
    fun t ht ↦ ((hg_diff t⁻¹ (inv_pos.mpr ht)).1.continuousAt.comp
      (continuousAt_inv₀ ht.ne')).continuousWithinAt
  by_cases hg_inc : StrictMonoOn g (Set.Ioi 0)
  · rw [(@ite_eq_left_iff Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) _ _).mpr
      fun h ↦ absurd hg_inc h]
    refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) hφ_cont fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [deriv2_comp_inv_of_pos hg_diff ht]
    have hsign := hg_pos t⁻¹ (inv_pos.mpr ht)
    rw [generatorSign_of_strictMonoOn hg_inc, one_mul] at hsign
    exact mul_pos (pow_pos (inv_pos.mpr ht) 3) hsign
  · have hg_dec : StrictAntiOn g (Set.Ioi 0) := hg_mono.resolve_left hg_inc
    rw [(@ite_eq_right_iff Prop (StrictMonoOn g (Set.Ioi 0)) (Classical.propDecidable _) _ _).mpr
      fun h ↦ absurd h hg_inc]
    refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) hφ_cont fun t ht ↦ ?_
    rw [interior_Ioi] at ht; rw [deriv2_comp_inv_of_pos hg_diff ht]
    have hsign := hg_pos t⁻¹ (inv_pos.mpr ht)
    rw [generatorSign_of_strictAntiOn hg_dec] at hsign
    have hneg : 2 * deriv g t⁻¹ + t⁻¹ * deriv (deriv g) t⁻¹ < 0 := by linarith
    exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr ht) 3) hneg

/-- **Corollary `cor:differential-admissibility` (Differential Admissibility Criterion)**: if
`g` is twice differentiable and strictly monotone on `(0, ∞)` with
`ε_g * (2 * g'(x) + x * g''(x)) > 0` for all `x > 0`, and `h` is strictly decreasing on `(0, ∞)`,
then `genGHEntropy g h` satisfies Postulate A on `NaturalGHDomain g`. -/
theorem cor_differential_admissibility (g h : ℝ → ℝ) (hh_anti : StrictAntiOn h (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x)
    (hg_pos : ∀ x > 0, 0 < generatorSign g * (2 * deriv g x + x * deriv (deriv g) x)) :
    PostulateADom (genGHEntropy.{u} g h) (NaturalGHDomain.{u} g) := by
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    fun x hx ↦ (hg_diff x hx).1.continuousAt.continuousWithinAt
  exact ((thm_ent_admit g h hh_anti hg_cont hg_mono).out 3 1).mp
    (differential_admissibility_criterion g hg_mono hg_diff hg_pos)

/-- `C^2` version of `cor_differential_admissibility`. -/
theorem cor_differential_admissibility_contDiff (g h : ℝ → ℝ)
    (hh_anti : StrictAntiOn h (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0))
    (hg_pos : ∀ x > 0, 0 < generatorSign g * (2 * deriv g x + x * deriv (deriv g) x)) :
    PostulateADom (genGHEntropy.{u} g h) (NaturalGHDomain.{u} g) := by
  refine cor_differential_admissibility g h hh_anti hg_mono (fun x hx ↦ ?_) hg_pos
  have hc : ContDiffAt ℝ 2 g x := hg_c2.contDiffAt (Ioi_mem_nhds hx)
  exact ⟨hc.differentiableAt (by norm_num),
    (hc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)⟩

/-! ### 4. Shannon, Rényi, and Tsallis Identifications -/

/-- Shannon entropy coincides with `genGEntropy Real.log` when `(dμ/dν) * log (dμ/dν)` is
`ν`-integrable. -/
theorem shannonEntropy_eq_genGEntropy_log {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν) :
    shannonEntropy μ ν = genGEntropy Real.log μ ν := by
  have hm_pos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  have h_rn_int : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = μ.real Set.univ := by
    calc ∫ x, (μ.rnDeriv ν x).toReal ∂ν
        = ∫ x, (μ.rnDeriv ν x).toReal • (1 : ℝ) ∂ν := by simp
      _ = ∫ _, (1 : ℝ) ∂(ν.withDensity (μ.rnDeriv ν)) :=
          (integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
            (Measure.rnDeriv_lt_top μ ν) _).symm
      _ = ∫ _, (1 : ℝ) ∂μ := by rw [Measure.withDensity_rnDeriv_eq μ ν hμν]
      _ = μ.real Set.univ := by simp
  have h_int_log : ∫ x, Real.log (normRnDeriv μ ν x) ∂μ =
      -(Real.log (μ.real Set.univ) * μ.real Set.univ) +
        ∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν := by
    calc ∫ x, Real.log (normRnDeriv μ ν x) ∂μ
        = ∫ x, Real.log (normRnDeriv μ ν x) ∂(ν.withDensity (μ.rnDeriv ν)) := by
          rw [Measure.withDensity_rnDeriv_eq μ ν hμν]
      _ = ∫ x, (μ.rnDeriv ν x).toReal * Real.log (normRnDeriv μ ν x) ∂ν := by
          rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
            (Measure.rnDeriv_lt_top μ ν)]
          simp only [smul_eq_mul]
      _ = ∫ x, (-(Real.log (μ.real Set.univ) * (μ.rnDeriv ν x).toReal) +
            (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ∂ν := by
          congr 1; ext x; rw [normRnDeriv_def]
          by_cases hx : (μ.rnDeriv ν x).toReal = 0
          · simp [hx]
          · have hx_pos : 0 < (μ.rnDeriv ν x).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
            rw [Real.log_mul (inv_pos.mpr hm_pos).ne' hx_pos.ne', Real.log_inv]
            ring
      _ = -(Real.log (μ.real Set.univ) * μ.real Set.univ) +
            ∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν := by
          have h1 : Integrable (fun x ↦ -(Real.log (μ.real Set.univ) * (μ.rnDeriv ν x).toReal)) ν :=
            (Measure.integrable_toReal_rnDeriv.const_mul _).neg
          rw [integral_add h1 hint, integral_neg, integral_const_mul, h_rn_int]
  have h_inv_exp : ∀ y : ℝ, Real.invOnSet Real.log (Set.Ioi 0) y = Real.exp y := fun y ↦ by
    calc Real.invOnSet Real.log (Set.Ioi 0) y
        = Real.invOnSet Real.log (Set.Ioi 0) (Real.log (Real.exp y)) := by rw [Real.log_exp]
      _ = Real.exp y := Real.invOnSet_apply_of_injOn Real.log_injOn_pos (Real.exp_pos y)
  rw [genGEntropy_def, quasiArithmeticMean_def, h_inv_exp, Real.log_exp, h_int_log,
    shannonEntropy_def]
  field_simp [hm_pos.ne']
  ring

private lemma rpow_normRnDeriv_eq {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {p : ℝ} (hp0 : p ≠ 0) (x : X) :
    (μ.rnDeriv ν x).toReal * (normRnDeriv μ ν x) ^ (p - 1) =
      (μ.real Set.univ) ^ (-(p - 1)) * (μ.rnDeriv ν x).toReal ^ p := by
  have hm_pos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  rw [normRnDeriv_def, Real.mul_rpow (inv_pos.mpr hm_pos).le ENNReal.toReal_nonneg,
    ← Real.rpow_neg_one (μ.real Set.univ), ← Real.rpow_mul hm_pos.le, neg_one_mul]
  by_cases hx : (μ.rnDeriv ν x).toReal = 0
  · simp [hx, Real.zero_rpow hp0]
  · have hx_pos : 0 < (μ.rnDeriv ν x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
    calc (μ.rnDeriv ν x).toReal *
          ((μ.real Set.univ) ^ (-(p - 1)) * (μ.rnDeriv ν x).toReal ^ (p - 1))
        = (μ.real Set.univ) ^ (-(p - 1)) *
            ((μ.rnDeriv ν x).toReal ^ (1 : ℝ) * (μ.rnDeriv ν x).toReal ^ (p - 1)) := by
          rw [Real.rpow_one]; ring
      _ = (μ.real Set.univ) ^ (-(p - 1)) * (μ.rnDeriv ν x).toReal ^ p := by
          rw [← Real.rpow_add hx_pos, add_sub_cancel]

private lemma integral_rpow_normRnDeriv_eq {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) {p : ℝ} (hp0 : p ≠ 0) :
    (μ.real Set.univ)⁻¹ * ∫ x, (normRnDeriv μ ν x) ^ (p - 1) ∂μ =
      (μ.real Set.univ ^ p)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν := by
  have hm_pos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  have h_int : ∫ x, (normRnDeriv μ ν x) ^ (p - 1) ∂μ =
      (μ.real Set.univ) ^ (-(p - 1)) * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν := by
    calc ∫ x, (normRnDeriv μ ν x) ^ (p - 1) ∂μ
        = ∫ x, (normRnDeriv μ ν x) ^ (p - 1) ∂(ν.withDensity (μ.rnDeriv ν)) := by
          rw [Measure.withDensity_rnDeriv_eq μ ν hμν]
      _ = ∫ x, (μ.rnDeriv ν x).toReal * (normRnDeriv μ ν x) ^ (p - 1) ∂ν := by
          rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
            (Measure.rnDeriv_lt_top μ ν)]
          simp only [smul_eq_mul]
      _ = ∫ x, (μ.real Set.univ) ^ (-(p - 1)) * (μ.rnDeriv ν x).toReal ^ p ∂ν := by
          congr 1; ext x; exact rpow_normRnDeriv_eq hp0 x
      _ = (μ.real Set.univ) ^ (-(p - 1)) * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν :=
          integral_const_mul _ _
  rw [h_int, ← mul_assoc, ← Real.rpow_neg_one (μ.real Set.univ), ← Real.rpow_add hm_pos,
    show (-1 : ℝ) + -(p - 1) = -p by ring, Real.rpow_neg hm_pos.le]

/-- Rényi entropy of order `p ≠ 0, 1` coincides with `genGEntropy (fun t ↦ t ^ (p - 1))`. -/
theorem renyiEntropy_eq_genGEntropy {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ (normRnDeriv μ ν x) ^ (p - 1)) μ) :
    renyiEntropy p μ ν = genGEntropy (fun t ↦ t ^ (p - 1)) μ ν := by
  have hm_pos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hpm_pos : 0 < powerMean μ (p - 1) (normRnDeriv μ ν) :=
    powerMean_pos_of_integrable (p - 1) (ae_normRnDeriv_pos hμν) (fun _ ↦ hint)
  have h_pm_eq : powerMean μ (p - 1) (normRnDeriv μ ν) =
      ((μ.real Set.univ ^ p)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν) ^ (p - 1)⁻¹ := by
    rw [powerMean_of_ne_zero hp1_ne, integral_rpow_normRnDeriv_eq hμν hp0]
  have h_base_pos : 0 < (μ.real Set.univ ^ p)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν := by
    by_contra h_le
    rw [not_lt] at h_le
    have h_zero : (μ.real Set.univ ^ p)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν = 0 :=
      le_antisymm h_le (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hm_pos.le p))
        (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p))
    rw [h_zero, Real.zero_rpow (inv_ne_zero hp1_ne)] at h_pm_eq
    linarith [hpm_pos]
  have h_inner_pos : 0 < (μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν := by
    have heq : (μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν =
        μ.real Set.univ ^ (p - 1) *
          ((μ.real Set.univ ^ p)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν) := by
      have hpow : μ.real Set.univ ^ (p - 1) * (μ.real Set.univ ^ p)⁻¹ = (μ.real Set.univ)⁻¹ := by
        rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos,
          show (p - 1) + -p = (-1 : ℝ) by ring, Real.rpow_neg_one]
      rw [← mul_assoc, hpow]
    rw [heq]
    exact mul_pos (Real.rpow_pos_of_pos hm_pos _) h_base_pos
  have h_pow_split : (μ.real Set.univ ^ p)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν =
      μ.real Set.univ ^ (1 - p) *
        ((μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν) := by
    have hpow : μ.real Set.univ ^ (1 - p) * (μ.real Set.univ)⁻¹ = (μ.real Set.univ ^ p)⁻¹ := by
      rw [← Real.rpow_neg_one (μ.real Set.univ), ← Real.rpow_add hm_pos,
        show (1 - p) + (-1 : ℝ) = -p by ring, Real.rpow_neg hm_pos.le]
    rw [← mul_assoc, hpow]
  rw [genGEntropy_def,
    (powerMean_eq_quasiArithmeticMean hp1_ne (ae_normRnDeriv_pos hμν) hint).symm,
    h_pm_eq, Real.log_rpow h_base_pos, h_pow_split,
    Real.log_mul (Real.rpow_pos_of_pos hm_pos _).ne' h_inner_pos.ne', Real.log_rpow hm_pos,
    renyiEntropy_of_ne hp0 hp1]
  have h_inv_neg : -((p - 1)⁻¹) = (1 - p)⁻¹ := by rw [← inv_neg, neg_sub]
  rw [neg_mul_eq_neg_mul, h_inv_neg, mul_add, ← mul_assoc, inv_mul_cancel₀ h1p_ne, one_mul]

/-- Rényi entropy of order `p = 0` coincides with `genGEntropy (fun t ↦ t⁻¹)` and
`genGEntropy (fun t ↦ t ^ ((0 : ℝ) - 1))`. -/
theorem renyiEntropy_zero_eq_genGEntropy {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    renyiEntropy 0 μ ν = genGEntropy (fun t ↦ t⁻¹) μ ν ∧
      renyiEntropy 0 μ ν = genGEntropy (fun t ↦ t ^ ((0 : ℝ) - 1)) μ ν := by
  have hint : Integrable (fun x ↦ (normRnDeriv μ ν x) ^ ((0 : ℝ) - 1)) μ := by
    simpa only [zero_sub, Real.rpow_neg_one] using integrable_inv_normRnDeriv hμν
  have h_eq : genGEntropy (fun t ↦ t⁻¹) μ ν = genGEntropy (fun t ↦ t ^ ((0 : ℝ) - 1)) μ ν := by
    rw [genGEntropy_def, genGEntropy_def]
    congr 2
    exact quasiArithmeticMean_congr_gen (fun t _ ↦ by simp [Real.rpow_neg_one])
      (ae_normRnDeriv_pos hμν)
  have h0 : renyiEntropy 0 μ ν = genGEntropy (fun t ↦ t ^ ((0 : ℝ) - 1)) μ ν := by
    rw [renyiEntropy_zero, genGEntropy_def,
      ← powerMean_eq_quasiArithmeticMean (by norm_num : (0 : ℝ) - 1 ≠ 0)
        (ae_normRnDeriv_pos hμν) hint,
      show (0 : ℝ) - 1 = -1 by ring, adm_powerMean_neg_one_normRnDeriv hμν, Real.log_inv,
      neg_neg]
  exact ⟨h0.trans h_eq.symm, h0⟩

/-- **Tsallis entropy** (`ex:tsallis`, `L732-746`): for `q ≠ 0, 1`, `tsallisEntropy q` is the
generalized `(g, h_q)`-entropy with `g(t) = t ^ (q - 1)` and `h_q(u) = (1 - u ^ (q - 1)) / (q - 1)`.
-/
theorem tsallisEntropy_eq_genGHEntropy {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ (normRnDeriv μ ν x) ^ (q - 1)) μ) :
    tsallisEntropy q μ ν =
      genGHEntropy (fun t ↦ t ^ (q - 1)) (fun u ↦ (1 - u ^ (q - 1)) / (q - 1)) μ ν := by
  have hm_pos : 0 < μ.real Set.univ := measureReal_univ_pos μ
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [genGHEntropy_def,
    ← powerMean_eq_quasiArithmeticMean hq1_ne (ae_normRnDeriv_pos hμν) hint,
    powerMean_of_ne_zero hq1_ne, integral_rpow_normRnDeriv_eq hμν hq0]
  have h_nn : 0 ≤ (μ.real Set.univ ^ q)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ q ∂ν :=
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hm_pos.le q))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q)
  rw [Real.rpow_inv_rpow h_nn hq1_ne, tsallisEntropy_def, div_eq_inv_mul]

private lemma adm_neZero_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [NeZero μ] [NeZero ν] [IsFiniteMeasure ν] :
    NeZero (μ.prod ν) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : (μ.prod ν) Set.univ = 0 := by rw [h]; rfl
  rw [← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero] at h0
  rcases h0 with hμ | hν
  · exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp hμ)
  · exact NeZero.ne ν (Measure.measure_univ_eq_zero.mp hν)

/-- **Tsallis $q$-additivity** (`ex:tsallis`, `L758-766`): for `q ≠ 0, 1`, `tsallisEntropy q`
satisfies `Postulate4QDom` on `NaturalGHDomain (fun t ↦ t ^ (q - 1))`. -/
theorem tsallisEntropy_postulate4Q {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    Postulate4QDom (tsallisEntropy.{u} q) q (NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1))) := by
  rw [postulate4QDom_def]
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h1 h2 hd1 hd2 hd12
  have hne_μ : NeZero (μ₁.prod μ₂) := adm_neZero_prod μ₁ μ₂
  have hne_ν : NeZero (ν₁.prod ν₂) := adm_neZero_prod ν₁ ν₂
  have h12 : μ₁.prod μ₂ ≪ ν₁.prod ν₂ := h1.prod h2
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h_ts : ∀ {Z : Type u} [MeasurableSpace Z] (μ ν : Measure Z) [NeZero μ]
      [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν →
      NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1)) μ ν →
      tsallisEntropy q μ ν = (1 - powerMean μ (q - 1) (normRnDeriv μ ν) ^ (q - 1)) / (q - 1) :=
    fun μ ν _ _ _ _ hμν hd ↦ by
      have hint := (naturalGHDomain_def _ μ ν).mp hd
      rw [tsallisEntropy_eq_genGHEntropy hq0 hq1 hμν hint, genGHEntropy_def,
        ← powerMean_eq_quasiArithmeticMean hq1_ne (ae_normRnDeriv_pos hμν) hint]
  rw [h_ts (μ₁.prod μ₂) (ν₁.prod ν₂) h12 hd12, h_ts μ₁ ν₁ h1 hd1, h_ts μ₂ ν₂ h2 hd2]
  have h_prod_ae : normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) =ᵐ[μ₁.prod μ₂]
      fun z ↦ normRnDeriv μ₁ ν₁ z.1 * normRnDeriv μ₂ ν₂ z.2 :=
    h12 (normRnDeriv_prod μ₁ ν₁ μ₂ ν₂)
  have h_if1 : (if q - 1 = 0 then Integrable (fun x ↦ Real.log (normRnDeriv μ₁ ν₁ x)) μ₁
      else Integrable (fun x ↦ normRnDeriv μ₁ ν₁ x ^ (q - 1)) μ₁) := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq1_ne]
    exact (naturalGHDomain_def _ μ₁ ν₁).mp hd1
  have h_if2 : (if q - 1 = 0 then Integrable (fun y ↦ Real.log (normRnDeriv μ₂ ν₂ y)) μ₂
      else Integrable (fun y ↦ normRnDeriv μ₂ ν₂ y ^ (q - 1)) μ₂) := by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq1_ne]
    exact (naturalGHDomain_def _ μ₂ ν₂).mp hd2
  have h_pm_prod : powerMean (μ₁.prod μ₂) (q - 1) (normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂)) =
      powerMean μ₁ (q - 1) (normRnDeriv μ₁ ν₁) * powerMean μ₂ (q - 1) (normRnDeriv μ₂ ν₂) := by
    rw [powerMean_congr_ae (q - 1) h_prod_ae]
    exact powerMean_prod (q - 1) (normRnDeriv μ₁ ν₁) (normRnDeriv μ₂ ν₂) μ₁ μ₂
      (ae_normRnDeriv_pos h1) (ae_normRnDeriv_pos h2) h_if1 h_if2
  have hp1 : 0 < powerMean μ₁ (q - 1) (normRnDeriv μ₁ ν₁) :=
    powerMean_pos_of_integrable (q - 1) (ae_normRnDeriv_pos h1) fun _ ↦
      (naturalGHDomain_def _ μ₁ ν₁).mp hd1
  have hp2 : 0 < powerMean μ₂ (q - 1) (normRnDeriv μ₂ ν₂) :=
    powerMean_pos_of_integrable (q - 1) (ae_normRnDeriv_pos h2) fun _ ↦
      (naturalGHDomain_def _ μ₂ ν₂).mp hd2
  rw [h_pm_prod, Real.mul_rpow hp1.le hp2.le]
  field_simp [hq1_ne]
  ring

private lemma postulateADom_congr_on
    {H₁ H₂ : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hA : PostulateADom H₁ D)
    (heq : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → H₂ μ ν = H₁ μ ν)
    (hself : ∀ {X : Type u} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν], D ν ν) :
    PostulateADom H₂ D := by
  rw [postulateADom_def] at hA ⊢
  constructor
  · intro X _ μ ν _ _ _ _ hμν hdom
    rw [heq μ ν hμν hdom, heq ν ν Measure.AbsolutelyContinuous.rfl (hself ν)]
    exact hA.1 μ ν hμν hdom
  · intro X Y _ _ ν ξ _ _ _ _ hν hξ h_mass
    rw [heq ν ν Measure.AbsolutelyContinuous.rfl hν,
      heq ξ ξ Measure.AbsolutelyContinuous.rfl hξ]
    exact hA.2 ν ξ hν hξ h_mass

private lemma shannonEntropy_eq_genGHEntropy_of_domain {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hdom : Integrable (fun x ↦ Real.log (normRnDeriv μ ν x)) μ) :
    shannonEntropy μ ν = genGHEntropy Real.log (fun u ↦ -Real.log u) μ ν := by
  have hm : 0 < (μ.real Set.univ)⁻¹ := inv_pos.mpr (measureReal_univ_pos μ)
  have h_ae : (fun x ↦ Real.log (normRnDeriv μ ν x)) =ᵐ[μ]
      fun x ↦ Real.log (μ.real Set.univ)⁻¹ + Real.log (μ.rnDeriv ν x).toReal := by
    filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx0 hxtop
    rw [normRnDeriv_def, Real.log_mul hm.ne' (ENNReal.toReal_pos hx0.ne' hxtop.ne).ne']
  have h_log_rn : Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) μ :=
    ((hdom.congr h_ae).sub (integrable_const (Real.log (μ.real Set.univ)⁻¹))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have h_nu : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν :=
    (integrable_rnDeriv_smul_iff (E := ℝ) hμν).mpr h_log_rn
  rw [shannonEntropy_eq_genGEntropy_log hμν h_nu, genGEntropy_eq_genGHEntropy]

/-- **Admissibility of Shannon entropy** (`L1989-1991`): `shannonEntropy` satisfies Postulate A
on `NaturalGHDomain Real.log`. -/
theorem shannonEntropy_postulateA :
    PostulateADom shannonEntropy.{u} (NaturalGHDomain.{u} Real.log) := by
  have h_diff : ∀ x > (0 : ℝ),
      DifferentiableAt ℝ Real.log x ∧ DifferentiableAt ℝ (deriv Real.log) x := fun x hx ↦ by
    have h_ev : deriv Real.log =ᶠ[𝓝 x] fun y ↦ y⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (Real.hasDerivAt_log hy.ne').deriv
    exact ⟨Real.differentiableAt_log hx.ne',
      (hasDerivAt_inv hx.ne').differentiableAt.congr_of_eventuallyEq h_ev⟩
  have h_pos : ∀ x > (0 : ℝ),
      0 < generatorSign Real.log * (2 * deriv Real.log x + x * deriv (deriv Real.log) x) := by
    intro x hx
    have h_ev : deriv Real.log =ᶠ[𝓝 x] fun y ↦ y⁻¹ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (Real.hasDerivAt_log hy.ne').deriv
    have h1 : deriv Real.log x = x⁻¹ := (Real.hasDerivAt_log hx.ne').deriv
    have h2 : deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := by
      rw [h_ev.deriv_eq, (hasDerivAt_inv hx.ne').deriv]
    rw [generatorSign_of_strictMonoOn Real.strictMonoOn_log, one_mul, h1, h2]
    have h_eq : 2 * x⁻¹ + x * -(x ^ 2)⁻¹ = x⁻¹ := by field_simp [hx.ne']; ring
    rw [h_eq]
    exact inv_pos.mpr hx
  have h_gen : PostulateADom (genGHEntropy.{u} Real.log (fun u ↦ -Real.log u))
      (NaturalGHDomain.{u} Real.log) :=
    cor_differential_admissibility Real.log (fun u ↦ -Real.log u)
      (fun _ ha _ hb hab ↦ neg_lt_neg (Real.strictMonoOn_log ha hb hab))
      (Or.inl Real.strictMonoOn_log) h_diff h_pos
  exact postulateADom_congr_on h_gen
    (fun μ ν _ _ _ _ hμν hdom ↦
      shannonEntropy_eq_genGHEntropy_of_domain hμν ((naturalGHDomain_def _ _ _).mp hdom))
    (fun ν _ ↦ naturalGHDomain_self Real.log ν)

private lemma genGHEntropy_rpow_postulateA {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {h : ℝ → ℝ}
    (hh_anti : StrictAntiOn h (Set.Ioi 0)) :
    PostulateADom (genGHEntropy.{u} (fun t ↦ t ^ (q - 1)) h)
      (NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1))) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (q - 1)
  have hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0) := by
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact Or.inr (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt))
    · exact Or.inl
        ((Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hgt)).mono
          Set.Ioi_subset_Ici_self)
  have h_deriv_ev : ∀ x > (0 : ℝ), deriv g =ᶠ[𝓝 x] fun y ↦ (q - 1) * y ^ (q - 2) := fun x hx ↦ by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hd := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hy.ne')).deriv
    simpa only [show q - 1 - 1 = q - 2 by ring] using hd
  have h_diff : ∀ x > (0 : ℝ), DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x :=
    fun x hx ↦ by
      have hd1 : DifferentiableAt ℝ g x :=
        (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).differentiableAt
      have hd2 : HasDerivAt (fun y : ℝ ↦ (q - 1) * y ^ (q - 2))
          ((q - 1) * ((q - 2) * x ^ (q - 2 - 1))) x :=
        (Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hx.ne')).const_mul (q - 1)
      exact ⟨hd1, hd2.differentiableAt.congr_of_eventuallyEq (h_deriv_ev x hx)⟩
  refine cor_differential_admissibility g h hh_anti hg_mono h_diff fun x hx ↦ ?_
  have h1 : deriv g x = (q - 1) * x ^ (q - 2) := by
    have hd := (Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hx.ne')).deriv
    simpa only [show q - 1 - 1 = q - 2 by ring] using hd
  have hd2 : HasDerivAt (fun y : ℝ ↦ (q - 1) * y ^ (q - 2))
      ((q - 1) * ((q - 2) * x ^ (q - 3))) x := by
    have hr := (Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hx.ne')).const_mul (q - 1)
    simpa only [show q - 2 - 1 = q - 3 by ring] using hr
  have h2 : deriv (deriv g) x = (q - 1) * ((q - 2) * x ^ (q - 3)) := by
    rw [(h_deriv_ev x hx).deriv_eq, hd2.deriv]
  have h_pow : x * x ^ (q - 3) = x ^ (q - 2) := by
    calc x * x ^ (q - 3) = x ^ (1 : ℝ) * x ^ (q - 3) := by rw [Real.rpow_one]
      _ = x ^ (1 + (q - 3)) := (Real.rpow_add hx _ _).symm
      _ = x ^ (q - 2) := by ring_nf
  have h_comb : 2 * deriv g x + x * deriv (deriv g) x = q * (q - 1) * x ^ (q - 2) := by
    rw [h1, h2]
    calc 2 * ((q - 1) * x ^ (q - 2)) + x * ((q - 1) * ((q - 2) * x ^ (q - 3)))
        = 2 * ((q - 1) * x ^ (q - 2)) + (q - 1) * (q - 2) * (x * x ^ (q - 3)) := by ring
      _ = 2 * ((q - 1) * x ^ (q - 2)) + (q - 1) * (q - 2) * x ^ (q - 2) := by rw [h_pow]
      _ = q * (q - 1) * x ^ (q - 2) := by ring
  rw [h_comb]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have ha : StrictAntiOn g (Set.Ioi 0) :=
      Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt)
    rw [generatorSign_of_strictAntiOn ha,
      show (-1 : ℝ) * (q * (q - 1) * x ^ (q - 2)) = q * (1 - q) * x ^ (q - 2) by ring]
    exact mul_pos (mul_pos hq0 (sub_pos.mpr hlt)) (Real.rpow_pos_of_pos hx _)
  · have hm : StrictMonoOn g (Set.Ioi 0) :=
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hgt)).mono Set.Ioi_subset_Ici_self
    rw [generatorSign_of_strictMonoOn hm, one_mul]
    exact mul_pos (mul_pos hq0 (sub_pos.mpr hgt)) (Real.rpow_pos_of_pos hx _)

/-- **Admissibility of Rényi entropy** for `p > 0, p ≠ 1` (`L1989-1991`): `renyiEntropy p`
satisfies Postulate A on `NaturalGHDomain (fun t ↦ t ^ (p - 1))`. -/
theorem renyiEntropy_postulateA_of_ne_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) :
    PostulateADom (renyiEntropy.{u} p) (NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1))) := by
  have h_gen : PostulateADom (genGHEntropy.{u} (fun t ↦ t ^ (p - 1)) (fun u ↦ -Real.log u))
      (NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1))) :=
    genGHEntropy_rpow_postulateA hp0 hp1
      (fun _ ha _ hb hab ↦ neg_lt_neg (Real.strictMonoOn_log ha hb hab))
  exact postulateADom_congr_on h_gen
    (fun μ ν _ _ _ _ hμν hdom ↦ by
      rw [renyiEntropy_eq_genGEntropy hp0.ne' hp1 hμν ((naturalGHDomain_def _ _ _).mp hdom),
        genGEntropy_eq_genGHEntropy])
    (fun ν _ ↦ naturalGHDomain_self (fun t ↦ t ^ (p - 1)) ν)

/-- **Admissibility of Rényi entropy** for all `p > 0` (`L1989-1991`), using
`NaturalGHDomain Real.log` at `p = 1` and `NaturalGHDomain (fun t ↦ t ^ (p - 1))` for `p ≠ 1`. -/
theorem renyiEntropy_postulateA {p : ℝ} (hp : 0 < p) :
    PostulateADom (renyiEntropy.{u} p)
      (if p = 1 then NaturalGHDomain.{u} Real.log
      else NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1))) := by
  by_cases hp1 : p = 1
  · subst hp1
    have h_dom : (fun {X : Type u} [MeasurableSpace X] ↦ if (1 : ℝ) = 1 then
        NaturalGHDomain.{u} Real.log else NaturalGHDomain.{u} (fun t ↦ t ^ ((1 : ℝ) - 1))) =
        @NaturalGHDomain.{u} Real.log := by simp only [ite_true]
    rw [h_dom, postulateADom_def]
    simp only [renyiEntropy_one]
    exact (postulateADom_def _ _).mp shannonEntropy_postulateA
  · have h_dom : (fun {X : Type u} [MeasurableSpace X] ↦ if p = 1 then
        NaturalGHDomain.{u} Real.log else NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1))) =
        @NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1)) := by
      simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hp1]
    rw [h_dom]
    exact renyiEntropy_postulateA_of_ne_one hp hp1

/-- **Admissibility of Tsallis entropy** (`ex:tsallis`, `L767-770`): for `q > 0, q ≠ 1`,
`tsallisEntropy q` satisfies Postulate A on `NaturalGHDomain (fun t ↦ t ^ (q - 1))`. -/
theorem tsallisEntropy_postulateA {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    PostulateADom (tsallisEntropy.{u} q) (NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1))) := by
  let hq : ℝ → ℝ := fun u ↦ (1 - u ^ (q - 1)) / (q - 1)
  have hh_anti : StrictAntiOn hq (Set.Ioi 0) := by
    intro a ha b hb hab
    dsimp only [hq]
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · have hpow : b ^ (q - 1) < a ^ (q - 1) :=
        Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt) ha hb hab
      have hneg : (q - 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hlt)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right (by linarith) hneg
    · have hpow : a ^ (q - 1) < b ^ (q - 1) :=
        Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hgt) ha.le hb.le hab
      exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hgt)
  have h_gen : PostulateADom (genGHEntropy.{u} (fun t ↦ t ^ (q - 1)) hq)
      (NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1))) :=
    genGHEntropy_rpow_postulateA hq0 hq1 hh_anti
  exact postulateADom_congr_on h_gen
    (fun μ ν _ _ _ _ hμν hdom ↦
      tsallisEntropy_eq_genGHEntropy hq0.ne' hq1 hμν ((naturalGHDomain_def _ _ _).mp hdom))
    (fun ν _ ↦ naturalGHDomain_self (fun t ↦ t ^ (q - 1)) ν)

end Papers.arxiv_2608_13917
