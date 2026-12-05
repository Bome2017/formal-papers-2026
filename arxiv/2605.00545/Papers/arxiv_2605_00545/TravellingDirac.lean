module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_00545.Defs
public import Papers.arxiv_2605_00545.SemiCoupling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical `wfrDist` Bridge, Static Dirac Integral, and Dynamic WFR Travelling Dirac

Formalizes the normalization bridge from `staticWfrSqValue` and `oetValue` to
`MeasureTheory.wfrDist`, the closed-form static Dirac–Dirac WFR cost and semi-coupling
Dirac-integral representation, the dynamic WFR travelling Dirac variational problem and
Euler–Lagrange system, the sharp `MeasureTheory.wfrKernel` single-Dirac cone lower bound, and the
equal-mass quadratic dip theorem of `arXiv:2605.00545v1` (Table 1, Appendix D.2, and Appendix E.1)
under standard Lean axioms. General RUOT travelling Dirac ODEs and single-Dirac variational values
(Appendix E.1–E.2) are formalized in `Papers.arxiv_2605_00545.RuotTravellingDirac`.

## Main declarations

- `wfrDist_sq_eq_two_mul_staticWfrSqValue`, `wfrDist_eq_sqrt_two_mul_staticWfrSqValue`,
  `ofReal_wfrDist_sq_eq_two_mul_oetValue`: normalization bridge to `MeasureTheory.wfrDist`.
- `staticWfrSqValue_smul_dirac`, `wfrDist_smul_dirac`,
  `staticWfrFunctionalWith_eq_integral_dirac`, `staticWfrFunctional_eq_integral_dirac`,
  `staticWfrSqValue_eq_sInf_integral_dirac`: Dirac–Dirac WFR cost and Dirac-integral formulas.
- `wfrDiracAction`, `deriv_momentum_eq_zero_on_Ioo_iff_const_on_Icc`,
  `position_eq_add_intervalIntegral_of_momentum_const`, `wfrDirac_eulerLagrange_mass_iff`,
  `wfrDirac_mass_ode_iff`, `quadraticMass`, `quadraticMass_discriminant_eq`,
  `quadraticMass_satisfies_ode_bvp_iff`: dynamic WFR Dirac Euler–Lagrange and quadratic ODEs.
- `wfrKernel_dirac_le_wfrDiracAction`, `staticWfr_dirac_le_wfrDiracAction`, `travellingDiracMass`,
  `travellingDiracPos`, `wfrDiracAction_travellingDirac_eq`,
  `travellingDirac_isOptimal_sub_cutLocus`, `travellingDiracMass_equal_dip`: sharp single-Dirac
  cone lower bound, optimal sub-cut-locus travelling Dirac, and equal-mass dip law.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 4.4 Table 1 `\label{tab:coupling and conditionals}` (line 499):
  `position_eq_add_intervalIntegral_of_momentum_const`, `travellingDiracMass`,
  `travellingDiracPos`.
- Appendix D.2 `\label{relation:WFR-FM}` (line 1822): `travellingDiracMass_equal_dip`.
- Appendix E.1 `\label{supp:travelling dirac}`, Eqs. `\label{supp:Dirac integral}`, lines
  1868–1920: Sections 2–3 declarations.

## Formalization Notes

- Appendix E.1 Eq. `\label{Dirac WFR}` (line 1878) and line 1912 equate the single-Dirac
  variational infimum $\mathrm{WFR\text{-}DD}_{\delta}^2$ with the two-spike measure WFR formula
  using $\overline{\cos}(\|\bm{x}_0 - \bm{x}_1\|_2 / (2\delta))$. Above the cut locus
  $\|\bm{x}_0 - \bm{x}_1\|_2 > \pi\delta$, `wfrKernel_dirac_le_wfrDiracAction` proves that every
  positive $C^1$ single-Dirac path has action bounded below by `MeasureTheory.wfrKernel`
  ($\cos(\min(\cdot, \pi)) < 0 = \overline{\cos}(\cdot)$); see `RuotTravellingDirac.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Pure-measure Dirac helpers -/

section PureMeasureDirac

variable {X : Type*} [MeasurableSpace X]

private lemma ae_rnDeriv_eq_zero_of_measure_eq_zero {μ σ : Measure (X × X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure σ] (hμσ : μ ≪ σ)
    {E : Set (X × X)} (hE : MeasurableSet E) (h0 : μ E = 0) :
    ∀ᵐ z ∂σ, z ∈ E → μ.rnDeriv σ z = 0 := by
  have hwd : ∫⁻ z in E, μ.rnDeriv σ z ∂σ = 0 := by
    rw [← withDensity_apply _ hE, Measure.withDensity_rnDeriv_eq μ σ hμσ, h0]
  exact (setLIntegral_eq_zero_iff' hE (Measure.measurable_rnDeriv μ σ).aemeasurable).mp hwd

private lemma eq_univ_smul_dirac_of_ac {ν : Measure X} {c : ℝ≥0∞} {x : X}
    (hac : ν ≪ c • Measure.dirac x) : ν = (ν univ) • Measure.dirac x := by
  ext s hs
  by_cases hx : x ∈ s
  · have hνsc : ν sᶜ = 0 := hac (by simp [Measure.dirac_apply' x hs.compl, hx])
    have huniv : ν univ = ν s + ν sᶜ := by
      rw [← measure_union disjoint_compl_right hs.compl, union_compl_self]
    rw [hνsc, add_zero] at huniv
    simp [Measure.dirac_apply' x hs, hx, huniv]
  · have hνs : ν s = 0 := hac (by simp [Measure.dirac_apply' x hs, hx])
    simp [Measure.dirac_apply' x hs, hx, hνs]

private lemma eq_univ_smul_dirac_prod_of_ac {γ : Measure (X × X)} [IsFiniteMeasure γ]
    {c₀ c₁ : ℝ≥0∞} {x₀ x₁ : X} (h₀ : γ.map Prod.fst ≪ c₀ • Measure.dirac x₀)
    (h₁ : γ.map Prod.snd ≪ c₁ • Measure.dirac x₁) : γ = (γ univ) • Measure.dirac (x₀, x₁) := by
  have hfst := eq_univ_smul_dirac_of_ac h₀; have hsnd := eq_univ_smul_dirac_of_ac h₁
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  by_cases hx₀ : x₀ ∈ A
  · by_cases hx₁ : x₁ ∈ B
    · have hsub : (A ×ˢ B)ᶜ ⊆ (Prod.fst ⁻¹' Aᶜ) ∪ (Prod.snd ⁻¹' Bᶜ) := fun z hz ↦ by
        simpa only [mem_compl_iff, mem_prod, not_and_or, mem_union, mem_preimage] using hz
      have hA0 : γ (Prod.fst ⁻¹' Aᶜ) = 0 := by
        rw [← Measure.map_apply measurable_fst hA.compl, hfst]
        simp [Measure.dirac_apply' x₀ hA.compl, hx₀]
      have hB0 : γ (Prod.snd ⁻¹' Bᶜ) = 0 := by
        rw [← Measure.map_apply measurable_snd hB.compl, hsnd]
        simp [Measure.dirac_apply' x₁ hB.compl, hx₁]
      have huniv : γ univ = γ (A ×ˢ B) + γ (A ×ˢ B)ᶜ := by
        rw [← measure_union disjoint_compl_right (hA.prod hB).compl, union_compl_self]
      rw [measure_mono_null hsub (measure_union_null hA0 hB0), add_zero] at huniv
      simp [Measure.dirac_apply' (x₀, x₁) (hA.prod hB), hx₀, hx₁, huniv]
    · have h0 : γ (Prod.snd ⁻¹' B) = 0 := by
        rw [← Measure.map_apply measurable_snd hB, hsnd]; simp [Measure.dirac_apply' x₁ hB, hx₁]
      rw [measure_mono_null (s := A ×ˢ B) (fun _ hz ↦ hz.2) h0]
      simp [Measure.dirac_apply' (x₀, x₁) (hA.prod hB), hx₁]
  · have h0 : γ (Prod.fst ⁻¹' A) = 0 := by
      rw [← Measure.map_apply measurable_fst hA, hfst]; simp [Measure.dirac_apply' x₀ hA, hx₀]
    rw [measure_mono_null (s := A ×ˢ B) (fun _ hz ↦ hz.1) h0]
    simp [Measure.dirac_apply' (x₀, x₁) (hA.prod hB), hx₀]

private lemma klDiv_ofReal_smul_dirac {w m : ℝ} (hw : 0 ≤ w) (hm : 0 < m) (x : X) :
    InformationTheory.klDiv (ENNReal.ofReal w • Measure.dirac x)
      (ENNReal.ofReal m • Measure.dirac x) =
      ENNReal.ofReal (m * InformationTheory.klFun (w / m)) := by
  set ν := ENNReal.ofReal m • Measure.dirac x
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hwd : ENNReal.ofReal w • Measure.dirac x =
      ν.withDensity (fun _ ↦ ENNReal.ofReal (w / m)) := by
    ext s hs; rw [withDensity_apply _ hs, lintegral_const, Measure.restrict_apply_univ]
    simp only [ν, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hw hm.le), div_mul_cancel₀ w hm.ne']
  rw [hwd]
  have hfin : IsFiniteMeasure (ν.withDensity (fun _ ↦ ENNReal.ofReal (w / m))) := by
    rw [← hwd]; exact ⟨by simp⟩
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous ν _)]
  have heq : ∫⁻ y, ENNReal.ofReal (InformationTheory.klFun
      ((ν.withDensity (fun _ ↦ ENNReal.ofReal (w / m))).rnDeriv ν y).toReal) ∂ν =
      ∫⁻ _, ENNReal.ofReal (InformationTheory.klFun (w / m)) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity ν
      (measurable_const (a := ENNReal.ofReal (w / m)))] with y hy
    rw [hy, ENNReal.toReal_ofReal (div_nonneg hw hm.le)]
  rw [heq, lintegral_const, show ν univ = ENNReal.ofReal m by simp [ν], mul_comm,
    ← ENNReal.ofReal_mul hm.le]

private lemma klDiv_ofReal_smul_dirac_ite {w m : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ m) (x : X) :
    InformationTheory.klDiv (ENNReal.ofReal w • Measure.dirac x)
      (ENNReal.ofReal m • Measure.dirac x) =
      if m = 0 then (if w = 0 then 0 else ∞)
      else ENNReal.ofReal (m * InformationTheory.klFun (w / m)) := by
  by_cases hm0 : m = 0
  · subst hm0; simp only [ENNReal.ofReal_zero, zero_smul, ↓reduceIte]
    by_cases hw0 : w = 0
    · simp [hw0]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hw0 h).elim]
      refine InformationTheory.klDiv_of_not_ac fun hac ↦ ?_
      have h1 := hac (s := univ) (by simp)
      simp [(ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hw (Ne.symm hw0))).ne'] at h1
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
    exact klDiv_ofReal_smul_dirac hw (lt_of_le_of_ne hm (Ne.symm hm0)) x

end PureMeasureDirac

/-! ### 2. Canonical `MeasureTheory.wfrDist` bridge and static Dirac–Dirac WFR cost -/

section WfrDistAndDirac

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pointwise comparison `2 * staticWfrFunctional δ γ₀ γ₁ ≤ MeasureTheory.wfrFunctional δ γ₀ γ₁`
for `0 < δ`. -/
theorem two_mul_staticWfrFunctional_le_wfrFunctional [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (γ₀ γ₁ : Measure (X × X)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    2 * staticWfrFunctional δ γ₀ γ₁ ≤ MeasureTheory.wfrFunctional δ γ₀ γ₁ := by
  rw [staticWfrFunctional_def, staticWfrFunctionalWith_def,
    MeasureTheory.wfrFunctional_def, MeasureTheory.wfrFunctionalWith_def]
  set σ := γ₀ + γ₁
  have hle_int : ∫ z, Real.sqrt (γ₀.rnDeriv σ z).toReal * Real.sqrt (γ₁.rnDeriv σ z).toReal *
        MeasureTheory.wfrKernel δ z.1 z.2 ∂σ ≤
      ∫ z, Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) ∂σ := by
    refine integral_mono (MeasureTheory.integrable_wfrCross δ γ₀ γ₁ σ)
      (integrable_staticWfrCross δ γ₀ γ₁ σ) fun z ↦ ?_
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, MeasureTheory.wfrKernel_def]
    exact mul_le_mul_of_nonneg_left
      (cos_min_pi_le_truncCos (div_nonneg dist_nonneg (by positivity))) (by positivity)
  have h4δ : 0 ≤ 4 * δ ^ 2 := by positivity
  nlinarith

/-- Truncating a semi-coupling to $\{d(x, y) < \pi\delta\}$ and pushing exterior mass onto the
diagonal yields a semi-coupling with `wfrFunctional ≤ 2 * staticWfrFunctional`. -/
theorem exists_isSemiCoupling_wfrFunctional_le_two_mul_staticWfrFunctional
    [OpensMeasurableSpace (X × X)] {δ : ℝ} (hδ : 0 < δ)
    {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ₀ γ₁ : Measure (X × X)} (hsc : MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁) :
    ∃ γ₀' γ₁', MeasureTheory.IsSemiCoupling γ₀' γ₁' μ₀ μ₁ ∧
      MeasureTheory.wfrFunctional δ γ₀' γ₁' ≤ 2 * staticWfrFunctional δ γ₀ γ₁ := by
  have := hsc.isFiniteMeasure_fst; have := hsc.isFiniteMeasure_snd
  set S : Set (X × X) := {z : X × X | dist z.1 z.2 < Real.pi * δ}
  have hS : MeasurableSet S := (isOpen_lt continuous_dist continuous_const).measurableSet
  have hdiag : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  set ν₀ : Measure (X × X) := ((γ₀.restrict Sᶜ).map Prod.fst).map (fun x ↦ (x, x))
  set ν₁ : Measure (X × X) := ((γ₁.restrict Sᶜ).map Prod.snd).map (fun y ↦ (y, y))
  set γ₀' : Measure (X × X) := γ₀.restrict S + ν₀
  set γ₁' : Measure (X × X) := γ₁.restrict S + ν₁
  have hsc' : MeasureTheory.IsSemiCoupling γ₀' γ₁' μ₀ μ₁ := by
    rw [MeasureTheory.isSemiCoupling_iff]
    exact ⟨by rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
        show Prod.fst ∘ (fun x : X ↦ (x, x)) = id from rfl, Measure.map_id,
        ← Measure.map_add _ _ measurable_fst, Measure.restrict_add_restrict_compl hS, hsc.fst_eq],
      by rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
        show Prod.snd ∘ (fun y : X ↦ (y, y)) = id from rfl, Measure.map_id,
        ← Measure.map_add _ _ measurable_snd, Measure.restrict_add_restrict_compl hS, hsc.snd_eq]⟩
  refine ⟨γ₀', γ₁', hsc', ?_⟩
  have := hsc'.isFiniteMeasure_fst; have := hsc'.isFiniteMeasure_snd
  set τ : Measure (X × X) := (γ₀ + γ₁) + (γ₀' + γ₁')
  have hγ₀τ : γ₀ ≪ τ :=
    ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hγ₁τ : γ₁ ≪ τ :=
    ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous
  have hγ₀'τ : γ₀' ≪ τ :=
    ((Measure.le_add_right le_rfl).trans (Measure.le_add_left le_rfl)).absolutelyContinuous
  have hγ₁'τ : γ₁' ≪ τ :=
    ((Measure.le_add_left le_rfl).trans (Measure.le_add_left le_rfl)).absolutelyContinuous
  rw [← MeasureTheory.wfrFunctionalWith_eq_wfrFunctional δ hγ₀'τ hγ₁'τ,
    ← staticWfrFunctionalWith_eq δ hγ₀τ hγ₁τ,
    MeasureTheory.wfrFunctionalWith_def, staticWfrFunctionalWith_def]
  have hreal₀ : γ₀'.real univ = γ₀.real univ := by
    simpa [Measure.real, Measure.map_apply measurable_fst MeasurableSet.univ] using
      congrArg (fun μ ↦ (μ univ).toReal) (hsc'.fst_eq.trans hsc.fst_eq.symm)
  have hreal₁ : γ₁'.real univ = γ₁.real univ := by
    simpa [Measure.real, Measure.map_apply measurable_snd MeasurableSet.univ] using
      congrArg (fun μ ↦ (μ univ).toReal) (hsc'.snd_eq.trans hsc.snd_eq.symm)
  rw [hreal₀, hreal₁]
  have hpre_empty : (fun x : X ↦ (x, x)) ⁻¹' Sᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (by simp [S, mul_pos Real.pi_pos hδ])
  have hγ₀'_Sc : γ₀' Sᶜ = 0 := by
    rw [add_apply, Measure.restrict_apply hS.compl, compl_inter_self, measure_empty,
      zero_add, Measure.map_apply hdiag hS.compl, hpre_empty, measure_empty]
  have hz_γ₀'_Sc := ae_rnDeriv_eq_zero_of_measure_eq_zero hγ₀'τ hS.compl hγ₀'_Sc
  have hz_γ₀Sc_S := ae_rnDeriv_eq_zero_of_measure_eq_zero (μ := γ₀.restrict Sᶜ)
    (Measure.restrict_le_self.absolutelyContinuous.trans hγ₀τ) hS
    (by rw [Measure.restrict_apply hS, inter_compl_self, measure_empty])
  have hz_γ₁Sc_S := ae_rnDeriv_eq_zero_of_measure_eq_zero (μ := γ₁.restrict Sᶜ)
    (Measure.restrict_le_self.absolutelyContinuous.trans hγ₁τ) hS
    (by rw [Measure.restrict_apply hS, inter_compl_self, measure_empty])
  have hadd_γ₀ : γ₀.rnDeriv τ =ᵐ[τ] (γ₀.restrict S).rnDeriv τ + (γ₀.restrict Sᶜ).rnDeriv τ := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := γ₀) hS]
    exact Measure.rnDeriv_add' (γ₀.restrict S) (γ₀.restrict Sᶜ) τ
  have hadd_γ₁ : γ₁.rnDeriv τ =ᵐ[τ] (γ₁.restrict S).rnDeriv τ + (γ₁.restrict Sᶜ).rnDeriv τ := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := γ₁) hS]
    exact Measure.rnDeriv_add' (γ₁.restrict S) (γ₁.restrict Sᶜ) τ
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_of_le γ₀' (Measure.le_add_left le_rfl)
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le γ₁' (Measure.le_add_left le_rfl)
  have hle_int : ∫ z, Real.sqrt ((γ₀.rnDeriv τ z).toReal * (γ₁.rnDeriv τ z).toReal) *
        truncCos (dist z.1 z.2 / (2 * δ)) ∂τ ≤
      ∫ z, Real.sqrt (γ₀'.rnDeriv τ z).toReal * Real.sqrt (γ₁'.rnDeriv τ z).toReal *
        MeasureTheory.wfrKernel δ z.1 z.2 ∂τ := by
    refine integral_mono_ae (integrable_staticWfrCross δ γ₀ γ₁ τ)
      (MeasureTheory.integrable_wfrCross δ γ₀' γ₁' τ) ?_
    filter_upwards [hz_γ₀'_Sc, hz_γ₀Sc_S, hz_γ₁Sc_S, hadd_γ₀, hadd_γ₁,
      Measure.rnDeriv_add' (γ₀.restrict S) ν₀ τ, Measure.rnDeriv_add' (γ₁.restrict S) ν₁ τ,
      Measure.rnDeriv_lt_top γ₀' τ, Measure.rnDeriv_lt_top γ₁' τ] with
      z hz0'Sc hz0S hz1S ha0 ha1 ha0' ha1' ht0' ht1'
    have hu0 : 0 ≤ dist z.1 z.2 / (2 * δ) := by positivity
    by_cases hz : z ∈ S
    · have hle0 : (γ₀.rnDeriv τ z).toReal ≤ (γ₀'.rnDeriv τ z).toReal :=
        ENNReal.toReal_mono ht0'.ne (by
          rw [ha0, Pi.add_apply, hz0S hz, add_zero, ha0', Pi.add_apply]; exact le_self_add)
      have hle1 : (γ₁.rnDeriv τ z).toReal ≤ (γ₁'.rnDeriv τ z).toReal :=
        ENNReal.toReal_mono ht1'.ne (by
          rw [ha1, Pi.add_apply, hz1S hz, add_zero, ha1', Pi.add_apply]; exact le_self_add)
      have hu_lt : dist z.1 z.2 / (2 * δ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [show _ < _ from hz]
      have hker : MeasureTheory.wfrKernel δ z.1 z.2 = truncCos (dist z.1 z.2 / (2 * δ)) := by
        rw [MeasureTheory.wfrKernel_def, truncCos_def,
          min_eq_left (hu_lt.le.trans (by linarith [Real.pi_pos])), min_eq_left hu_lt.le]
      rw [hker, Real.sqrt_mul ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hle0)
        (Real.sqrt_le_sqrt hle1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (truncCos_nonneg hu0)
    · have hge : Real.pi / 2 ≤ dist z.1 z.2 / (2 * δ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith [not_lt.mp (show ¬ dist z.1 z.2 < Real.pi * δ from hz)]
      simp [(truncCos_eq_zero_iff hu0).mpr hge, hz0'Sc hz]
  nlinarith [show 0 ≤ 4 * δ ^ 2 by positivity]

/-- **Canonical `wfrDist` Squared Bridge**: `(wfrDist δ μ₀ μ₁) ^ 2 = 2 * staticWfrSqValue δ μ₀ μ₁`
for finite measures `μ₀, μ₁` and `0 < δ`. -/
theorem wfrDist_sq_eq_two_mul_staticWfrSqValue [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    (MeasureTheory.wfrDist δ μ₀ μ₁) ^ 2 = 2 * staticWfrSqValue δ μ₀ μ₁ := by
  rw [staticWfrSqValue_def]
  refine le_antisymm ?_ ?_
  · suffices h : (MeasureTheory.wfrDist δ μ₀ μ₁) ^ 2 / 2 ≤
        sInf {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
          staticWfrFunctional δ γ₀ γ₁ = r} by linarith
    refine le_csInf (staticWfrFunctional_set_nonempty δ μ₀ μ₁) fun r ⟨γ₀, γ₁, hsc, hr⟩ ↦ ?_
    subst hr
    obtain ⟨γ₀', γ₁', hsc', hle⟩ :=
      exists_isSemiCoupling_wfrFunctional_le_two_mul_staticWfrFunctional hδ hsc
    linarith [MeasureTheory.wfrDist_sq_le_wfrFunctional δ hsc']
  · refine MeasureTheory.le_wfrDist_sq_of_forall δ fun γ₀ γ₁ hsc ↦ ?_
    have := hsc.isFiniteMeasure_fst; have := hsc.isFiniteMeasure_snd
    linarith [csInf_le (staticWfrFunctional_set_bddBelow δ μ₀ μ₁) ⟨γ₀, γ₁, hsc, rfl⟩,
      two_mul_staticWfrFunctional_le_wfrFunctional hδ γ₀ γ₁]

/-- **Canonical `wfrDist` Bridge**: `wfrDist δ μ₀ μ₁ = √(2 * staticWfrSqValue δ μ₀ μ₁)`. -/
theorem wfrDist_eq_sqrt_two_mul_staticWfrSqValue [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    MeasureTheory.wfrDist δ μ₀ μ₁ = Real.sqrt (2 * staticWfrSqValue δ μ₀ μ₁) := by
  rw [← wfrDist_sq_eq_two_mul_staticWfrSqValue hδ μ₀ μ₁,
    Real.sqrt_sq (MeasureTheory.wfrDist_nonneg δ μ₀ μ₁)]

/-- **Canonical `wfrDist` ↔ OET Bridge**: `ofReal (wfrDist δ μ₀ μ₁ ^ 2) = 2 * oetValue δ μ₀ μ₁`. -/
theorem ofReal_wfrDist_sq_eq_two_mul_oetValue [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    ENNReal.ofReal ((MeasureTheory.wfrDist δ μ₀ μ₁) ^ 2) = 2 * oetValue δ μ₀ μ₁ := by
  rw [wfrDist_sq_eq_two_mul_staticWfrSqValue hδ μ₀ μ₁, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ofReal_staticWfrSqValue_eq_oetValue hδ μ₀ μ₁]

private lemma oetFunctional_ofReal_smul_dirac [OpensMeasurableSpace (X × X)]
    (δ : ℝ) {m₀ m₁ w : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hw : 0 ≤ w) (x₀ x₁ : X) :
    let c := truncCos (dist x₀ x₁ / (2 * δ))
    oetFunctional δ (ENNReal.ofReal m₀ • Measure.dirac x₀)
      (ENNReal.ofReal m₁ • Measure.dirac x₁) (ENNReal.ofReal w • Measure.dirac (x₀, x₁)) =
      ENNReal.ofReal (2 * δ ^ 2) *
        ((if 0 < c then ENNReal.ofReal (-2 * Real.log c) else ∞) * ENNReal.ofReal w +
          (if m₀ = 0 then (if w = 0 then 0 else ∞) else
            ENNReal.ofReal (m₀ * InformationTheory.klFun (w / m₀))) +
          (if m₁ = 0 then (if w = 0 then 0 else ∞) else
            ENNReal.ofReal (m₁ * InformationTheory.klFun (w / m₁)))) := by
  intro c
  rw [oetFunctional_def, lintegral_smul_measure,
    lintegral_dirac' (x₀, x₁) (measurable_oetCostKernel δ), smul_eq_mul,
    mul_comm (ENNReal.ofReal w), oetCostKernel_def,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd,
    klDiv_ofReal_smul_dirac_ite hw hm₀ x₀, klDiv_ofReal_smul_dirac_ite hw hm₁ x₁]

/-- **Dirac–Dirac Static WFR Evaluation**: for `0 < δ`, `0 ≤ m₀`, `0 ≤ m₁`, the static WFR
squared cost between $m_0 \delta_{x_0}$ and $m_1 \delta_{x_1}$ equals
$2\delta^2 \bigl(m_0 + m_1 - 2\sqrt{m_0 m_1}\,\overline{\cos}(d(x_0, x_1)/(2\delta))\bigr)$. -/
theorem staticWfrSqValue_smul_dirac [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) {m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (x₀ x₁ : X) :
    staticWfrSqValue δ (ENNReal.ofReal m₀ • Measure.dirac x₀)
      (ENNReal.ofReal m₁ • Measure.dirac x₁) =
      2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) := by
  set μ₀ := ENNReal.ofReal m₀ • Measure.dirac x₀
  set μ₁ := ENNReal.ofReal m₁ • Measure.dirac x₁
  have : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  set c := truncCos (dist x₀ x₁ / (2 * δ))
  have hc0 : 0 ≤ c := truncCos_nonneg (div_nonneg dist_nonneg (by positivity))
  have hc1 : c ≤ 1 := truncCos_le_one _
  set w₀ := Real.sqrt (m₀ * m₁) * c
  have hw₀_nn : 0 ≤ w₀ := mul_nonneg (Real.sqrt_nonneg _) hc0
  have hrhs_nn : 0 ≤ 2 * δ ^ 2 * (m₀ + m₁ - 2 * w₀) := by
    refine mul_nonneg (by positivity) ?_
    have hw_eq : w₀ = Real.sqrt m₀ * Real.sqrt m₁ * c := by dsimp only [w₀]; rw [Real.sqrt_mul hm₀]
    rw [hw_eq]
    nlinarith [Real.sq_sqrt hm₀, Real.sq_sqrt hm₁, sq_nonneg (Real.sqrt m₀ - Real.sqrt m₁),
      mul_nonneg (Real.sqrt_nonneg m₀) (Real.sqrt_nonneg m₁)]
  suffices hoet : oetValue δ μ₀ μ₁ = ENNReal.ofReal (2 * δ ^ 2 * (m₀ + m₁ - 2 * w₀)) by
    rw [show 2 * Real.sqrt (m₀ * m₁) * c = 2 * w₀ by dsimp only [w₀]; ring]
    exact (ENNReal.ofReal_eq_ofReal_iff (staticWfrSqValue_nonneg δ μ₀ μ₁) hrhs_nn).mp
      ((ofReal_staticWfrSqValue_eq_oetValue hδ μ₀ μ₁).trans hoet)
  rw [oetValue_def]
  refine le_antisymm ?_ ?_
  · set γ_opt := ENNReal.ofReal w₀ • Measure.dirac (x₀, x₁)
    refine (iInf₂_le γ_opt ⟨by simp [γ_opt]⟩).trans ?_
    rw [oetFunctional_ofReal_smul_dirac δ hm₀ hm₁ hw₀_nn x₀ x₁]
    have h0_s : (if m₀ = 0 then (if w₀ = 0 then (0 : ℝ≥0∞) else ∞) else
        ENNReal.ofReal (m₀ * InformationTheory.klFun (w₀ / m₀))) =
        (if m₀ = 0 then 0 else ENNReal.ofReal (m₀ * InformationTheory.klFun (w₀ / m₀))) := by
      by_cases hm0_eq : m₀ = 0 <;> simp [hm0_eq, w₀]
    have h1_s : (if m₁ = 0 then (if w₀ = 0 then (0 : ℝ≥0∞) else ∞) else
        ENNReal.ofReal (m₁ * InformationTheory.klFun (w₀ / m₁))) =
        (if m₁ = 0 then 0 else ENNReal.ofReal (m₁ * InformationTheory.klFun (w₀ / m₁))) := by
      by_cases hm1_eq : m₁ = 0 <;> simp [hm1_eq, w₀]
    rw [h0_s, h1_s, pointwise_oet_eq_staticWfr hm₀ hm₁ hc0 hc1,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2)]
  · refine le_iInf₂ fun γ hγ_fin ↦ ?_
    by_cases htop : oetFunctional δ μ₀ μ₁ γ = ∞
    · rw [htop]; exact le_top
    have h2δ_ne0 : ENNReal.ofReal (2 * δ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hsum_ne_top : (∫⁻ z, oetCostKernel δ z ∂γ) +
        InformationTheory.klDiv (γ.map Prod.fst) μ₀ +
        InformationTheory.klDiv (γ.map Prod.snd) μ₁ ≠ ∞ := fun h ↦
      htop (by rw [oetFunctional_def, h, ENNReal.mul_top h2δ_ne0])
    have hac₀ := (InformationTheory.klDiv_ne_top_iff.mp
      (ne_top_of_le_ne_top hsum_ne_top (le_add_self.trans le_self_add))).1
    have hac₁ := (InformationTheory.klDiv_ne_top_iff.mp
      (ne_top_of_le_ne_top hsum_ne_top le_add_self)).1
    have hγ_eq : γ = ENNReal.ofReal (γ.real univ) • Measure.dirac (x₀, x₁) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top γ univ)]
      exact eq_univ_smul_dirac_prod_of_ac hac₀ hac₁
    set w := γ.real univ
    have hw_nn : 0 ≤ w := measureReal_nonneg
    rw [hγ_eq, oetFunctional_ofReal_smul_dirac δ hm₀ hm₁ hw_nn x₀ x₁,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2)]
    gcongr
    by_cases hw0 : w = 0
    · have h1 : (if 0 < c then ENNReal.ofReal (-2 * Real.log c) else ∞) *
          ENNReal.ofReal w = 0 := by simp [hw0]
      have h2 : (if m₀ = 0 then (if w = 0 then (0 : ℝ≥0∞) else ∞) else
          ENNReal.ofReal (m₀ * InformationTheory.klFun (w / m₀))) = ENNReal.ofReal m₀ := by
        by_cases hm0_eq : m₀ = 0 <;> simp [hm0_eq, hw0, InformationTheory.klFun_zero]
      have h3 : (if m₁ = 0 then (if w = 0 then (0 : ℝ≥0∞) else ∞) else
          ENNReal.ofReal (m₁ * InformationTheory.klFun (w / m₁))) = ENNReal.ofReal m₁ := by
        by_cases hm1_eq : m₁ = 0 <;> simp [hm1_eq, hw0, InformationTheory.klFun_zero]
      rw [h1, h2, h3, zero_add, ← ENNReal.ofReal_add hm₀ hm₁]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
      by_cases hc_pos : 0 < c
      swap
      · rw [ite_eq_right_iff.mpr fun h ↦ (hc_pos h).elim,
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr hw_pos).ne', top_add, top_add]
        exact le_top
      by_cases hm0_eq : m₀ = 0
      · subst hm0_eq; simp [hw0]
      by_cases hm1_eq : m₁ = 0
      · subst hm1_eq; simp [hw0]
      have hm0_pos : 0 < m₀ := lt_of_le_of_ne hm₀ (Ne.symm hm0_eq)
      have hm1_pos : 0 < m₁ := lt_of_le_of_ne hm₁ (Ne.symm hm1_eq)
      have hw0_pos : 0 < w₀ := mul_pos (Real.sqrt_pos.mpr (mul_pos hm0_pos hm1_pos)) hc_pos
      have ht1_nn : 0 ≤ -2 * Real.log c := by linarith [Real.log_nonpos hc_pos.le hc1]
      have ht2_nn : 0 ≤ m₀ * InformationTheory.klFun (w / m₀) :=
        mul_nonneg hm₀ (InformationTheory.klFun_nonneg (div_nonneg hw_nn hm₀))
      have ht3_nn : 0 ≤ m₁ * InformationTheory.klFun (w / m₁) :=
        mul_nonneg hm₁ (InformationTheory.klFun_nonneg (div_nonneg hw_nn hm₁))
      rw [ite_eq_left_iff.mpr fun h ↦ (h hc_pos).elim,
        ite_eq_right_iff.mpr fun h ↦ (hm0_eq h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hm1_eq h).elim,
        ← ENNReal.ofReal_mul ht1_nn, ← ENNReal.ofReal_add (mul_nonneg ht1_nn hw_nn) ht2_nn,
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg ht1_nn hw_nn) ht2_nn) ht3_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hkl_w0 : 0 ≤ 2 * w₀ * InformationTheory.klFun (w / w₀) :=
        mul_nonneg (by positivity) (InformationTheory.klFun_nonneg (div_nonneg hw_nn hw0_pos.le))
      have hlog_id : Real.log (w / m₀) + Real.log (w / m₁) - 2 * Real.log c =
          2 * Real.log (w / w₀) := by
        rw [Real.log_div hw_pos.ne' hm0_pos.ne', Real.log_div hw_pos.ne' hm1_pos.ne',
          Real.log_div hw_pos.ne' hw0_pos.ne']
        have hlog_w0 : Real.log w₀ = (Real.log m₀ + Real.log m₁) / 2 + Real.log c := by
          dsimp only [w₀]
          rw [Real.log_mul (Real.sqrt_pos.mpr (mul_pos hm0_pos hm1_pos)).ne' hc_pos.ne',
            Real.log_sqrt (mul_pos hm0_pos hm1_pos).le, Real.log_mul hm0_pos.ne' hm1_pos.ne']
        linarith
      simp only [InformationTheory.klFun_apply] at hkl_w0 ⊢
      have hm0_id : m₀ * (w / m₀ * Real.log (w / m₀) + 1 - w / m₀) =
          w * Real.log (w / m₀) + m₀ - w := by field_simp [hm0_pos.ne']
      have hm1_id : m₁ * (w / m₁ * Real.log (w / m₁) + 1 - w / m₁) =
          w * Real.log (w / m₁) + m₁ - w := by field_simp [hm1_pos.ne']
      have hw0_id : 2 * w₀ * (w / w₀ * Real.log (w / w₀) + 1 - w / w₀) =
          2 * w * Real.log (w / w₀) + 2 * w₀ - 2 * w := by field_simp [hw0_pos.ne']
      rw [hm0_id, hm1_id]; rw [hw0_id] at hkl_w0; nlinarith [hlog_id]

/-- **Dirac–Dirac Canonical `wfrDist` Evaluation**: closed-form `MeasureTheory.wfrDist` between
$m_0 \delta_{x_0}$ and $m_1 \delta_{x_1}$ for `0 < δ`, `0 ≤ m₀`, `0 ≤ m₁`. -/
theorem wfrDist_smul_dirac [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) {m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (x₀ x₁ : X) :
    MeasureTheory.wfrDist δ (ENNReal.ofReal m₀ • Measure.dirac x₀)
      (ENNReal.ofReal m₁ • Measure.dirac x₁) =
      2 * δ * Real.sqrt
        (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) := by
  have : IsFiniteMeasure (ENNReal.ofReal m₀ • Measure.dirac x₀) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal m₁ • Measure.dirac x₁) := ⟨by simp⟩
  rw [wfrDist_eq_sqrt_two_mul_staticWfrSqValue hδ, staticWfrSqValue_smul_dirac hδ hm₀ hm₁ x₀ x₁,
    show 2 * (2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ)))) =
      (2 * δ) ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Static Dirac-Integral Representation (Dominating Measure Form)**: `staticWfrFunctional`
equals the `σ`-integral of pairwise Dirac–Dirac static WFR squared costs when `γ₀, γ₁ ≪ σ`. -/
theorem staticWfrFunctionalWith_eq_integral_dirac [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) {γ₀ γ₁ σ : Measure (X × X)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure σ] (h₀ : γ₀ ≪ σ) (h₁ : γ₁ ≪ σ) :
    staticWfrFunctional δ γ₀ γ₁ = ∫ z, staticWfrSqValue δ
      (ENNReal.ofReal (γ₀.rnDeriv σ z).toReal • Measure.dirac z.1)
      (ENNReal.ofReal (γ₁.rnDeriv σ z).toReal • Measure.dirac z.2) ∂σ := by
  have hpt : ∀ z : X × X, staticWfrSqValue δ
        (ENNReal.ofReal (γ₀.rnDeriv σ z).toReal • Measure.dirac z.1)
        (ENNReal.ofReal (γ₁.rnDeriv σ z).toReal • Measure.dirac z.2) =
      2 * δ ^ 2 * ((γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal -
        2 * (Real.sqrt ((γ₀.rnDeriv σ z).toReal * (γ₁.rnDeriv σ z).toReal) *
          truncCos (dist z.1 z.2 / (2 * δ)))) := fun z ↦ by
    rw [staticWfrSqValue_smul_dirac hδ ENNReal.toReal_nonneg ENNReal.toReal_nonneg z.1 z.2]; ring
  simp_rw [hpt, integral_const_mul]
  have hint₀ : Integrable (fun z ↦ (γ₀.rnDeriv σ z).toReal) σ := Measure.integrable_toReal_rnDeriv
  have hint₁ : Integrable (fun z ↦ (γ₁.rnDeriv σ z).toReal) σ := Measure.integrable_toReal_rnDeriv
  have hint01 : Integrable (fun z ↦ (γ₀.rnDeriv σ z).toReal + (γ₁.rnDeriv σ z).toReal) σ :=
    hint₀.add hint₁
  have h0_eq : ∫ z, (γ₀.rnDeriv σ z).toReal ∂σ = γ₀.real univ := by
    simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₀
  have h1_eq : ∫ z, (γ₁.rnDeriv σ z).toReal ∂σ = γ₁.real univ := by
    simpa [Measure.real] using Measure.integral_toReal_rnDeriv h₁
  rw [integral_sub hint01 ((integrable_staticWfrCross δ γ₀ γ₁ σ).const_mul 2),
    integral_add hint₀ hint₁, integral_const_mul, h0_eq, h1_eq,
    ← staticWfrFunctionalWith_eq δ h₀ h₁, staticWfrFunctionalWith_def]

/-- **Static Dirac-Integral Representation**: `staticWfrFunctional δ γ₀ γ₁` equals the `γ₀ + γ₁`-
integral of pairwise Dirac–Dirac static WFR squared costs. -/
theorem staticWfrFunctional_eq_integral_dirac [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (γ₀ γ₁ : Measure (X × X)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    staticWfrFunctional δ γ₀ γ₁ = ∫ z, staticWfrSqValue δ
      (ENNReal.ofReal (γ₀.rnDeriv (γ₀ + γ₁) z).toReal • Measure.dirac z.1)
      (ENNReal.ofReal (γ₁.rnDeriv (γ₀ + γ₁) z).toReal • Measure.dirac z.2) ∂(γ₀ + γ₁) :=
  staticWfrFunctionalWith_eq_integral_dirac hδ
    (Measure.le_add_right le_rfl).absolutelyContinuous
    (Measure.le_add_left le_rfl).absolutelyContinuous

/-- **Static WFR Infimum via Pairwise Dirac–Dirac Costs**: `staticWfrSqValue δ μ₀ μ₁` equals the
infimum over semi-couplings `(γ₀, γ₁)` of the integrated Dirac–Dirac WFR cost. -/
theorem staticWfrSqValue_eq_sInf_integral_dirac [OpensMeasurableSpace (X × X)]
    {δ : ℝ} (hδ : 0 < δ) (μ₀ μ₁ : Measure X) [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    staticWfrSqValue δ μ₀ μ₁ =
      sInf {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
        (∫ z, staticWfrSqValue δ
          (ENNReal.ofReal (γ₀.rnDeriv (γ₀ + γ₁) z).toReal • Measure.dirac z.1)
          (ENNReal.ofReal (γ₁.rnDeriv (γ₀ + γ₁) z).toReal • Measure.dirac z.2)
          ∂(γ₀ + γ₁)) = r} := by
  rw [staticWfrSqValue_def]; congr 1; ext r
  constructor <;> rintro ⟨γ₀, γ₁, hsc, rfl⟩ <;>
    (have := hsc.isFiniteMeasure_fst; have := hsc.isFiniteMeasure_snd)
  · exact ⟨γ₀, γ₁, hsc, (staticWfrFunctional_eq_integral_dirac hδ γ₀ γ₁).symm⟩
  · exact ⟨γ₀, γ₁, hsc, staticWfrFunctional_eq_integral_dirac hδ γ₀ γ₁⟩

end WfrDistAndDirac

/-! ### 3. Dynamic WFR travelling Dirac action, Euler–Lagrange system, and cone optimality -/

section WfrTravellingDirac

variable {d : ℕ}

private lemma setIntegral_Icc_zero_one_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t in Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Dynamic WFR action functional along a travelling Dirac trajectory $t \mapsto m(t)\delta_{x(t)}$
on $[0, 1]$. -/
def wfrDiracAction (δ : ℝ) (m : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (1 / 2) * (‖deriv x t‖ ^ 2 + δ ^ 2 * (deriv m t / m t) ^ 2) * m t

/-- Definitional unfolding of `wfrDiracAction`. -/
theorem wfrDiracAction_def (δ : ℝ) (m : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    wfrDiracAction δ m x =
      ∫ t in Icc (0 : ℝ) 1,
        (1 / 2) * (‖deriv x t‖ ^ 2 + δ ^ 2 * (deriv m t / m t) ^ 2) * m t := by rfl

/-- Pointwise Lagrangian of the dynamic WFR Dirac action. -/
def wfrDiracLagrangian (δ : ℝ) (v : EuclideanSpace ℝ (Fin d)) (m md : ℝ) : ℝ :=
  (1 / 2) * (‖v‖ ^ 2 + δ ^ 2 * (md / m) ^ 2) * m

/-- **Momentum conservation characterization**: `(d/dt)(m(t) • deriv x t) = 0` on `(0, 1)` iff
`m(t) • deriv x t` equals a constant vector `ω` on `[0, 1]`. -/
theorem deriv_momentum_eq_zero_on_Ioo_iff_const_on_Icc
    {m : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hp_cont : ContinuousOn (fun s ↦ m s • deriv x s) (Icc (0 : ℝ) 1))
    (hp_diff : DifferentiableOn ℝ (fun s ↦ m s • deriv x s) (Ioo (0 : ℝ) 1)) :
    (∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun s ↦ m s • deriv x s) t = 0) ↔
      ∃ ω : EuclideanSpace ℝ (Fin d), ∀ t ∈ Icc (0 : ℝ) 1, m t • deriv x t = ω := by
  set p : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ m s • deriv x s
  constructor
  · intro h0
    have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨p (1 / 2), ?_⟩
    have heq_open : EqOn p (fun _ ↦ p (1 / 2)) (Ioo (0 : ℝ) 1) := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hp_diff h0 ht hmid
    exact heq_open.of_subset_closure hp_cont continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  · rintro ⟨ω, hω⟩ t ht
    have hev : p =ᶠ[𝓝 t] fun _ ↦ ω := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hω s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, deriv_const]

/-- **Integrated position formula under constant momentum**: if `m s • deriv x s = ω` with `m`
continuous and nonvanishing on `[0, 1]`, then `x t = x 0 + ∫ s in (0 : ℝ)..t, (m s)⁻¹ • ω`. -/
theorem position_eq_add_intervalIntegral_of_momentum_const
    {m : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {ω : EuclideanSpace ℝ (Fin d)}
    (hm_cont : ContinuousOn m (Icc (0 : ℝ) 1)) (hm_ne : ∀ s ∈ Icc (0 : ℝ) 1, m s ≠ 0)
    (hx_cont : ContinuousOn x (Icc (0 : ℝ) 1))
    (hx_diff : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ x s)
    (hω : ∀ s ∈ Icc (0 : ℝ) 1, m s • deriv x s = ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x t = x 0 + ∫ s in (0 : ℝ)..t, (m s)⁻¹ • ω := by
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, deriv x s = (m s)⁻¹ • ω := fun s hs ↦ by
    rw [← hω s hs, smul_smul, inv_mul_cancel₀ (hm_ne s hs), one_smul]
  have hint_cont : ContinuousOn (fun s ↦ (m s)⁻¹ • ω) (Icc (0 : ℝ) t) :=
    ((hm_cont.mono (Icc_subset_Icc_right ht.2)).inv₀ fun s hs ↦
      hm_ne s ⟨hs.1, hs.2.trans ht.2⟩).smul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hvel s ⟨hs.1.le, hs.2.le.trans ht.2⟩) ▸
      (hx_diff s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt)
    (hint_cont.intervalIntegrable_of_Icc ht.1)
  rw [hftc, add_sub_cancel]

/-- **Pointwise WFR Mass Euler–Lagrange Equation**: for twice-differentiable `m` with `m t ≠ 0`,
vanishing of `(∂L/∂m) - (d/dt)(∂L/∂md)` for `wfrDiracLagrangian` is equivalent to
$\frac{1}{2}\|\dot{x}(t)\|^2 - \frac{\delta^2 \dot{m}(t)^2}{2 m(t)^2} =
\delta^2 \frac{\ddot{m}(t) m(t) - \dot{m}(t)^2}{m(t)^2}$. -/
theorem wfrDirac_eulerLagrange_mass_iff {δ : ℝ} {m : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hm0 : m t ≠ 0) (hm1 : DifferentiableAt ℝ m t) (hm2 : DifferentiableAt ℝ (deriv m) t) :
    (deriv (fun μ ↦ wfrDiracLagrangian δ (deriv x t) μ (deriv m t)) (m t) =
      deriv (fun s ↦ deriv (fun md ↦ wfrDiracLagrangian δ (deriv x s) (m s) md) (deriv m s)) t) ↔
      (1 / 2) * ‖deriv x t‖ ^ 2 - δ ^ 2 * (deriv m t) ^ 2 / (2 * (m t) ^ 2) =
        δ ^ 2 * (deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2 := by
  have hd_m : HasDerivAt (fun μ ↦ wfrDiracLagrangian δ (deriv x t) μ (deriv m t))
      ((1 / 2) * ‖deriv x t‖ ^ 2 - δ ^ 2 * (deriv m t) ^ 2 / (2 * (m t) ^ 2)) (m t) := by
    have hrew : (fun μ ↦ wfrDiracLagrangian δ (deriv x t) μ (deriv m t)) =ᶠ[𝓝 (m t)]
        fun μ ↦ (1 / 2) * ‖deriv x t‖ ^ 2 * μ +
          ((1 / 2) * δ ^ 2 * (deriv m t) ^ 2) * μ⁻¹ := by
      filter_upwards [eventually_ne_nhds hm0] with μ hμ
      rw [wfrDiracLagrangian]; field_simp [hμ]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
    have h12 := ((hasDerivAt_id (m t)).const_mul ((1 / 2) * ‖deriv x t‖ ^ 2)).add
      ((hasDerivAt_inv hm0).const_mul ((1 / 2) * δ ^ 2 * (deriv m t) ^ 2))
    change HasDerivAt (fun μ ↦ (1 / 2) * ‖deriv x t‖ ^ 2 * μ +
      ((1 / 2) * δ ^ 2 * (deriv m t) ^ 2) * μ⁻¹) _ (m t) at h12
    exact (by simp only [div_eq_mul_inv, mul_inv]; ring :
      (1 / 2) * ‖deriv x t‖ ^ 2 * 1 + (1 / 2) * δ ^ 2 * (deriv m t) ^ 2 * -((m t) ^ 2)⁻¹ =
        (1 / 2) * ‖deriv x t‖ ^ 2 - δ ^ 2 * (deriv m t) ^ 2 / (2 * (m t) ^ 2)) ▸ h12
  have hd_md_eq : (fun s ↦ deriv (fun md ↦ wfrDiracLagrangian δ (deriv x s) (m s) md)
      (deriv m s)) =ᶠ[𝓝 t] fun s ↦ δ ^ 2 * (deriv m s / m s) := by
    filter_upwards [hm1.continuousAt.eventually_ne hm0] with s hs
    have hfun : (fun md ↦ wfrDiracLagrangian δ (deriv x s) (m s) md) =
        fun md ↦ (δ ^ 2 / (2 * m s)) * md ^ 2 + (1 / 2) * ‖deriv x s‖ ^ 2 * m s := by
      funext md; rw [wfrDiracLagrangian]; field_simp [hs]; ring
    have hsq := ((hasDerivAt_pow 2 (deriv m s)).const_mul (δ ^ 2 / (2 * m s))).add_const
      ((1 / 2) * ‖deriv x s‖ ^ 2 * m s)
    rw [hfun, hsq.deriv]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hs]
  have hd_time : HasDerivAt (fun s ↦ δ ^ 2 * (deriv m s / m s))
      (δ ^ 2 * (deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) t := by
    have hq := (hm2.hasDerivAt.div hm1.hasDerivAt hm0).const_mul (δ ^ 2)
    change HasDerivAt (fun s ↦ δ ^ 2 * (deriv m s / m s)) _ t at hq
    exact (by ring : δ ^ 2 * ((deriv (deriv m) t * m t - deriv m t * deriv m t) / (m t) ^ 2) =
      δ ^ 2 * (deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) ▸ hq
  rw [hd_m.deriv, hd_md_eq.deriv_eq, hd_time.deriv]

/-- **Reduction of the WFR Mass Euler–Lagrange ODE under Constant Momentum**: when
`m t • deriv x t = ω`, `m t ≠ 0`, and `δ ≠ 0`, the mass Euler–Lagrange equation reduces to
$2 \ddot{m}(t) m(t) - \dot{m}(t)^2 = \|\omega\|^2 / \delta^2$. -/
theorem wfrDirac_mass_ode_iff {δ : ℝ} {m : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    {ω : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hω : m t • deriv x t = ω) (hm : m t ≠ 0) (hδ : δ ≠ 0) :
    ((1 / 2) * ‖deriv x t‖ ^ 2 - δ ^ 2 * (deriv m t) ^ 2 / (2 * (m t) ^ 2) =
      δ ^ 2 * (deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) ↔
      2 * deriv (deriv m) t * m t - (deriv m t) ^ 2 = ‖ω‖ ^ 2 / δ ^ 2 := by
  have hnorm_ω : ‖ω‖ ^ 2 = (m t) ^ 2 * ‖deriv x t‖ ^ 2 := by
    rw [← hω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hm2 : (m t) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  rw [show ‖deriv x t‖ ^ 2 = ‖ω‖ ^ 2 / (m t) ^ 2 by rw [hnorm_ω, mul_div_cancel_left₀ _ hm2]]
  constructor <;> intro h <;> (field_simp [hm2, hδ2] at h ⊢; linarith)

/-- Quadratic mass trajectory $m(t) = A t^2 + B t + C$. -/
def quadraticMass (A B C t : ℝ) : ℝ :=
  A * t ^ 2 + B * t + C

/-- Definitional unfolding of `quadraticMass`. -/
theorem quadraticMass_def (A B C t : ℝ) :
    quadraticMass A B C t = A * t ^ 2 + B * t + C := by rfl

/-- `HasDerivAt` formula for `quadraticMass`. -/
theorem hasDerivAt_quadraticMass (A B C t : ℝ) :
    HasDerivAt (quadraticMass A B C) (2 * A * t + B) t := by
  have h := (((hasDerivAt_pow 2 t).const_mul A).add ((hasDerivAt_id t).const_mul B)).add_const C
  change HasDerivAt (quadraticMass A B C) _ t at h
  exact (show A * (2 * t ^ 1) + B * 1 = 2 * A * t + B by ring) ▸ h

/-- First derivative of `quadraticMass`: $\dot{m}(t) = 2 A t + B$. -/
@[simp]
theorem deriv_quadraticMass (A B C t : ℝ) :
    deriv (quadraticMass A B C) t = 2 * A * t + B :=
  (hasDerivAt_quadraticMass A B C t).deriv

/-- Second derivative of `quadraticMass`: $\ddot{m}(t) = 2 A$. -/
@[simp] theorem deriv_deriv_quadraticMass (A B C t : ℝ) :
    deriv (deriv (quadraticMass A B C)) t = 2 * A := by
  rw [show deriv (quadraticMass A B C) = fun s ↦ 2 * A * s + B from
    funext (deriv_quadraticMass A B C)]; simp

/-- **Discriminant invariant of `quadraticMass`**:
$2\ddot{m}(t) m(t) - \dot{m}(t)^2 = 4 A C - B^2$. -/
theorem quadraticMass_discriminant_eq (A B C t : ℝ) :
    2 * deriv (deriv (quadraticMass A B C)) t * quadraticMass A B C t -
      (deriv (quadraticMass A B C) t) ^ 2 = 4 * A * C - B ^ 2 := by
  rw [deriv_deriv_quadraticMass, deriv_quadraticMass, quadraticMass]; ring

/-- **Equivalence of the quadratic mass BVP with the $(A, B, C)$ discriminant system**. -/
theorem quadraticMass_satisfies_ode_bvp_iff (A B C m₀ m₁ δ : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    (quadraticMass A B C 0 = m₀ ∧ quadraticMass A B C 1 = m₁ ∧
      ∀ t : ℝ, 2 * deriv (deriv (quadraticMass A B C)) t * quadraticMass A B C t -
        (deriv (quadraticMass A B C) t) ^ 2 = ‖ω‖ ^ 2 / δ ^ 2) ↔
      (C = m₀ ∧ A + B + C = m₁ ∧ 4 * A * C - B ^ 2 = ‖ω‖ ^ 2 / δ ^ 2) := by
  simp_rw [quadraticMass_discriminant_eq, quadraticMass]
  exact ⟨fun ⟨h0, h1, hode⟩ ↦ ⟨by linarith, by linarith, hode 0⟩,
    fun ⟨hC, h1, hdisc⟩ ↦ ⟨by linarith, by linarith, fun _ ↦ hdisc⟩⟩

private lemma rot_sq_add_sq (a b θ : ℝ) :
    (a * Real.cos θ - b * Real.sin θ) ^ 2 + (a * Real.sin θ + b * Real.cos θ) ^ 2 =
      a ^ 2 + b ^ 2 := by
  linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma sq_intervalIntegral_le_sub_mul {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set I := ∫ t in a..b, f t; set c := I / (b - a)
    have hf_int : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
    have hf2_int : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have hnonneg : 0 ≤ ∫ t in a..b, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have hexp : ∫ t in a..b, (f t - c) ^ 2 =
        (∫ t in a..b, (f t) ^ 2) - 2 * c * I + c ^ 2 * (b - a) := by
      rw [show (fun t ↦ (f t - c) ^ 2) = fun t ↦ ((f t) ^ 2 - 2 * c * f t) + c ^ 2 by
          funext t; ring,
        intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul (2 * c)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hf2_int (hf_int.const_mul (2 * c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hexp] at hnonneg
    nlinarith [mul_nonneg (sub_pos.mpr hlt).le hnonneg,
      div_mul_cancel₀ I (sub_ne_zero.mpr hlt.ne')]

private lemma chord_sq_le_intervalIntegral_add_sq {a b : ℝ} (hab : a ≤ b) {U V U' V' : ℝ → ℝ}
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hU'c : ContinuousOn U' (Icc a b)) (hV'c : ContinuousOn V' (Icc a b))
    (hUd : ∀ t ∈ Ioo a b, HasDerivAt U (U' t) t) (hVd : ∀ t ∈ Ioo a b, HasDerivAt V (V' t) t) :
    (U b - U a) ^ 2 + (V b - V a) ^ 2 ≤ (b - a) * ∫ t in a..b, ((U' t) ^ 2 + (V' t) ^ 2) := by
  have h1 := sq_intervalIntegral_le_sub_mul hab hU'c
  have h2 := sq_intervalIntegral_le_sub_mul hab hV'c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hUc hUd
    (hU'c.intervalIntegrable_of_Icc (μ := volume) hab)] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hVc hVd
    (hV'c.intervalIntegrable_of_Icc (μ := volume) hab)] at h2
  have hsum := intervalIntegral.integral_add
    ((hU'c.pow 2).intervalIntegrable_of_Icc (μ := volume) hab)
    ((hV'c.pow 2).intervalIntegrable_of_Icc (μ := volume) hab)
  change ∫ t in a..b, ((U' t) ^ 2 + (V' t) ^ 2) =
    (∫ t in a..b, (U' t) ^ 2) + ∫ t in a..b, (V' t) ^ 2 at hsum
  rw [hsum]; linarith

private lemma split_cone_pi_energy_ge_add_sq {t₀ r₀ r₁ rM : ℝ} (ht0 : 0 < t₀) (ht1 : t₀ < 1) :
    (r₀ + r₁) ^ 2 ≤ (r₀ + rM) ^ 2 / t₀ + (r₁ - rM) ^ 2 / (1 - t₀) := by
  have h1t : 0 < 1 - t₀ := sub_pos.mpr ht1
  rw [div_add_div _ _ ht0.ne' h1t.ne', le_div_iff₀ (mul_pos ht0 h1t)]
  nlinarith [sq_nonneg (rM + (1 - t₀) * r₀ - t₀ * r₁)]

/-- **Sharp Cone-Coordinate Single-Dirac Lower Bound (`wfrKernel`)**: for `0 < δ`, `0 < m₀`,
`0 < m₁`, and any $C^1$ positive trajectory `(m, x)` on `[0, 1]` connecting `(m₀, x₀)` to
`(m₁, x₁)`, $2\delta^2(m_0 + m_1 - 2\sqrt{m_0 m_1}\,\mathrm{wfrKernel}\;\delta\;x_0\;x_1)$ bounds
`wfrDiracAction δ m x` from below (holding at all distances including above the cut locus). -/
theorem wfrKernel_dirac_le_wfrDiracAction {δ m₀ m₁ : ℝ} (hδ : 0 < δ)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    {m : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ m t)
    (hm'_cont : ContinuousOn (deriv m) (Icc (0 : ℝ) 1))
    (hx_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ x t)
    (hx'_cont : ContinuousOn (deriv x) (Icc (0 : ℝ) 1)) (hm_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < m t)
    (hm0_eq : m 0 = m₀) (hm1_eq : m 1 = m₁) (hx0_eq : x 0 = x₀) (hx1_eq : x 1 = x₁) :
    2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * MeasureTheory.wfrKernel δ x₀ x₁) ≤
      wfrDiracAction δ m x := by
  have hm_cont : ContinuousOn m (Icc (0 : ℝ) 1) := fun t ht ↦
    (hm_diff t ht).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn x (Icc (0 : ℝ) 1) := fun t ht ↦
    (hx_diff t ht).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun s ↦ ‖deriv x (max 0 (min s 1))‖
  have hg_cont : Continuous g :=
    hx'_cont.norm.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hg_eq : ∀ s ∈ Icc (0 : ℝ) 1, g s = ‖deriv x s‖ := fun s hs ↦ by
    simp [g, min_eq_left hs.2, max_eq_right hs.1]
  set θ : ℝ → ℝ := fun t ↦ (2 * δ)⁻¹ * ∫ s in (0 : ℝ)..t, g s
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θ ((2 * δ)⁻¹ * g t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_mul (2 * δ)⁻¹
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hθ0 : θ 0 = 0 := by simp [θ]
  set r : ℝ → ℝ := fun t ↦ Real.sqrt (m t)
  set r' : ℝ → ℝ := fun t ↦ deriv m t / (2 * r t)
  set U : ℝ → ℝ := fun t ↦ r t * Real.cos (θ t)
  set V : ℝ → ℝ := fun t ↦ r t * Real.sin (θ t)
  set U' : ℝ → ℝ := fun t ↦ r' t * Real.cos (θ t) - (r t * ((2 * δ)⁻¹ * g t)) * Real.sin (θ t)
  set V' : ℝ → ℝ := fun t ↦ r' t * Real.sin (θ t) + (r t * ((2 * δ)⁻¹ * g t)) * Real.cos (θ t)
  have hr_cont : ContinuousOn r (Icc (0 : ℝ) 1) := hm_cont.sqrt
  have hr_ne : ∀ t ∈ Icc (0 : ℝ) 1, 2 * r t ≠ 0 := fun t ht ↦
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hm_pos t ht)).ne'
  have hr'_cont : ContinuousOn r' (Icc (0 : ℝ) 1) :=
    hm'_cont.div (continuousOn_const.mul hr_cont) hr_ne
  have hr_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := fun t ht ↦ by
    convert (hm_diff t ht).hasDerivAt.sqrt (hm_pos t ht).ne' using 1
  have hUc : ContinuousOn U (Icc (0 : ℝ) 1) :=
    hr_cont.mul (Real.continuous_cos.comp hθ_cont).continuousOn
  have hVc : ContinuousOn V (Icc (0 : ℝ) 1) :=
    hr_cont.mul (Real.continuous_sin.comp hθ_cont).continuousOn
  have hU'c : ContinuousOn U' (Icc (0 : ℝ) 1) :=
    (hr'_cont.mul (Real.continuous_cos.comp hθ_cont).continuousOn).sub
      ((hr_cont.mul (continuous_const.mul hg_cont).continuousOn).mul
        (Real.continuous_sin.comp hθ_cont).continuousOn)
  have hV'c : ContinuousOn V' (Icc (0 : ℝ) 1) :=
    (hr'_cont.mul (Real.continuous_sin.comp hθ_cont).continuousOn).add
      ((hr_cont.mul (continuous_const.mul hg_cont).continuousOn).mul
        (Real.continuous_cos.comp hθ_cont).continuousOn)
  have hUd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt U (U' t) t := fun t ht ↦ by
    convert (hr_deriv t ht).mul ((hθ_deriv t).cos) using 1; ring
  have hVd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V (V' t) t := fun t ht ↦ by
    convert (hr_deriv t ht).mul ((hθ_deriv t).sin) using 1; ring
  have hact_eq : wfrDiracAction δ m x =
      2 * δ ^ 2 * ∫ t in (0 : ℝ)..1, ((U' t) ^ 2 + (V' t) ^ 2) := by
    rw [wfrDiracAction, setIntegral_Icc_zero_one_eq_intervalIntegral,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hmt : m t ≠ 0 := (hm_pos t ht).ne'
    have hrt : (r t) ^ 2 = m t := Real.sq_sqrt (hm_pos t ht).le
    have hr'2 : (r' t) ^ 2 = (deriv m t) ^ 2 / (4 * m t) := by
      dsimp only [r']; rw [div_pow, mul_pow, hrt]; ring
    have hrg2 : (r t * ((2 * δ)⁻¹ * g t)) ^ 2 = (m t * ‖deriv x t‖ ^ 2) / (4 * δ ^ 2) := by
      rw [hg_eq t ht, mul_pow, mul_pow, inv_pow, hrt]; ring
    dsimp only [U', V']; rw [rot_sq_add_sq, hr'2, hrg2]
    have h1 : (1 / 2) * (‖deriv x t‖ ^ 2 + δ ^ 2 * (deriv m t / m t) ^ 2) * m t =
        (1 / 2) * ‖deriv x t‖ ^ 2 * m t + (1 / 2) * δ ^ 2 * (deriv m t) ^ 2 / m t := by
      field_simp [hmt]
    have h2 : 2 * δ ^ 2 * ((deriv m t) ^ 2 / (4 * m t) +
        (m t * ‖deriv x t‖ ^ 2) / (4 * δ ^ 2)) =
        (1 / 2) * δ ^ 2 * (deriv m t) ^ 2 / m t + (1 / 2) * ‖deriv x t‖ ^ 2 * m t := by
      field_simp [hmt, hδ.ne']; ring
    rw [h1, h2, add_comm]
  rw [hact_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdist_le : dist x₀ x₁ / (2 * δ) ≤ θ 1 := by
    have hx_ftc : ∫ s in (0 : ℝ)..1, deriv x s = x 1 - x 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hx_cont
        (fun s hs ↦ (hx_diff s (Ioo_subset_Icc_self hs)).hasDerivAt)
        (hx'_cont.intervalIntegrable_of_Icc zero_le_one)
    have hnorm_le : dist x₀ x₁ ≤ ∫ s in (0 : ℝ)..1, g s := by
      rw [dist_comm, dist_eq_norm, ← hx0_eq, ← hx1_eq, ← hx_ftc]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq
        (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [uIcc_of_le zero_le_one] at hs; exact (hg_eq s hs).symm
    dsimp only [θ]; rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)
  rcases le_or_gt (θ 1) Real.pi with hθ_le | hθ_gt
  · have hchord := chord_sq_le_intervalIntegral_add_sq zero_le_one hUc hVc hU'c hV'c
      (fun t ht ↦ hUd t (Ioo_subset_Icc_self ht)) (fun t ht ↦ hVd t (Ioo_subset_Icc_self ht))
    rw [sub_zero, one_mul] at hchord
    have hα_le : dist x₀ x₁ / (2 * δ) ≤ Real.pi := hdist_le.trans hθ_le
    have hcos_le : Real.cos (θ 1) ≤ MeasureTheory.wfrKernel δ x₀ x₁ := by
      rw [MeasureTheory.wfrKernel_def, min_eq_left hα_le]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨div_nonneg dist_nonneg (by positivity), hα_le⟩
        ⟨(div_nonneg dist_nonneg (by positivity)).trans hdist_le, hθ_le⟩ hdist_le
    have hlhs : (U 1 - U 0) ^ 2 + (V 1 - V 0) ^ 2 =
        m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * Real.cos (θ 1) := by
      dsimp only [U, V, r]
      rw [hθ0, Real.cos_zero, Real.sin_zero, hm0_eq, hm1_eq, Real.sqrt_mul hm₀.le]
      linear_combination (Real.sq_sqrt hm₀.le) + (Real.sq_sqrt hm₁.le) +
        (Real.sqrt m₁ ^ 2) * (Real.cos_sq_add_sin_sq (θ 1))
    rw [hlhs] at hchord
    linarith [mul_le_mul_of_nonneg_left hcos_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (m₀ * m₁))]
  · obtain ⟨t₀, ht₀, hθ_t₀⟩ := intermediate_value_Icc zero_le_one hθ_cont.continuousOn
      ⟨by rw [hθ0]; exact Real.pi_pos.le, hθ_gt.le⟩
    have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h ↦ by
      rw [← h, hθ0] at hθ_t₀; linarith [Real.pi_pos]
    have ht0_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h ↦ by rw [h] at hθ_t₀; linarith
    have hpart1 := chord_sq_le_intervalIntegral_add_sq ht0_pos.le
      (hUc.mono (Icc_subset_Icc_right ht₀.2)) (hVc.mono (Icc_subset_Icc_right ht₀.2))
      (hU'c.mono (Icc_subset_Icc_right ht₀.2)) (hV'c.mono (Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ hUd t ⟨ht.1.le, ht.2.le.trans ht₀.2⟩)
      (fun t ht ↦ hVd t ⟨ht.1.le, ht.2.le.trans ht₀.2⟩)
    rw [sub_zero, show (U t₀ - U 0) ^ 2 + (V t₀ - V 0) ^ 2 = (r 0 + r t₀) ^ 2 by
      dsimp only [U, V]; rw [hθ0, hθ_t₀, Real.cos_zero, Real.sin_zero, Real.cos_pi,
        Real.sin_pi]; ring] at hpart1
    have hr_cs := sq_intervalIntegral_le_sub_mul ht0_lt1.le
      (hr'_cont.mono (Icc_subset_Icc_left ht₀.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0_lt1.le
      (hr_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ hr_deriv t ⟨ht₀.1.trans ht.1.le, ht.2.le⟩)
      ((hr'_cont.mono (Icc_subset_Icc_left ht₀.1)).intervalIntegrable_of_Icc ht0_lt1.le)] at hr_cs
    have hUVc := (hU'c.pow 2).add (hV'c.pow 2)
    have hr'_le_UV : ∫ t in t₀..1, (r' t) ^ 2 ≤ ∫ t in t₀..1, ((U' t) ^ 2 + (V' t) ^ 2) := by
      refine intervalIntegral.integral_mono_on ht0_lt1.le
        (((hr'_cont.mono (Icc_subset_Icc_left ht₀.1)).pow 2).intervalIntegrable_of_Icc ht0_lt1.le)
        ((hUVc.mono (Icc_subset_Icc_left ht₀.1)).intervalIntegrable_of_Icc ht0_lt1.le) fun t _ ↦ ?_
      dsimp only [U', V']; rw [rot_sq_add_sq]; linarith [sq_nonneg (r t * ((2 * δ)⁻¹ * g t))]
    have hpart2 : (r 1 - r t₀) ^ 2 ≤ (1 - t₀) * ∫ t in t₀..1, ((U' t) ^ 2 + (V' t) ^ 2) :=
      hr_cs.trans (mul_le_mul_of_nonneg_left hr'_le_UV (sub_pos.mpr ht0_lt1).le)
    have hsplit_int : (∫ t in (0 : ℝ)..t₀, ((U' t) ^ 2 + (V' t) ^ 2)) +
        ∫ t in t₀..1, ((U' t) ^ 2 + (V' t) ^ 2) = ∫ t in (0 : ℝ)..1, ((U' t) ^ 2 + (V' t) ^ 2) :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hUVc.mono (Icc_subset_Icc_right ht₀.2)).intervalIntegrable_of_Icc ht0_pos.le)
        ((hUVc.mono (Icc_subset_Icc_left ht₀.1)).intervalIntegrable_of_Icc ht0_lt1.le)
    have hdiv1 : (r 0 + r t₀) ^ 2 / t₀ ≤ ∫ t in (0 : ℝ)..t₀, ((U' t) ^ 2 + (V' t) ^ 2) :=
      (div_le_iff₀ ht0_pos).mpr (by linarith)
    have hdiv2 : (r 1 - r t₀) ^ 2 / (1 - t₀) ≤ ∫ t in t₀..1, ((U' t) ^ 2 + (V' t) ^ 2) :=
      (div_le_iff₀ (sub_pos.mpr ht0_lt1)).mpr (by linarith)
    have hsum_sq := split_cone_pi_energy_ge_add_sq (r₀ := r 0) (r₁ := r 1) (rM := r t₀)
      ht0_pos ht0_lt1
    have hr0_sq : (r 0) ^ 2 = m₀ := by dsimp only [r]; rw [hm0_eq, Real.sq_sqrt hm₀.le]
    have hr1_sq : (r 1) ^ 2 = m₁ := by dsimp only [r]; rw [hm1_eq, Real.sq_sqrt hm₁.le]
    have hr01 : r 0 * r 1 = Real.sqrt (m₀ * m₁) := by
      dsimp only [r]; rw [hm0_eq, hm1_eq, Real.sqrt_mul hm₀.le]
    have hadd_sq : (r 0 + r 1) ^ 2 = m₀ + m₁ + 2 * Real.sqrt (m₀ * m₁) := by
      calc (r 0 + r 1) ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 + 2 * (r 0 * r 1) := by ring
        _ = m₀ + m₁ + 2 * Real.sqrt (m₀ * m₁) := by rw [hr0_sq, hr1_sq, hr01]
    have hker_ge : -1 ≤ MeasureTheory.wfrKernel δ x₀ x₁ := by
      rw [MeasureTheory.wfrKernel_def]; exact Real.neg_one_le_cos _
    have hker_mul : -2 * Real.sqrt (m₀ * m₁) * MeasureTheory.wfrKernel δ x₀ x₁ ≤
        2 * Real.sqrt (m₀ * m₁) := by
      nlinarith [Real.sqrt_nonneg (m₀ * m₁)]
    linarith

/-- **Universal Cone-Coordinate Lower Bound on Dynamic WFR Dirac Action**: for `0 < δ`, `0 < m₀`,
`0 < m₁`, and any $C^1$ positive trajectory `(m, x)` on `[0, 1]` connecting `(m₀, x₀)` to
`(m₁, x₁)`, the static Dirac–Dirac WFR squared cost bounds `wfrDiracAction δ m x` from below. -/
theorem staticWfr_dirac_le_wfrDiracAction {δ m₀ m₁ : ℝ} (hδ : 0 < δ)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    {m : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ m t)
    (hm'_cont : ContinuousOn (deriv m) (Icc (0 : ℝ) 1))
    (hx_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ x t)
    (hx'_cont : ContinuousOn (deriv x) (Icc (0 : ℝ) 1)) (hm_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < m t)
    (hm0_eq : m 0 = m₀) (hm1_eq : m 1 = m₁) (hx0_eq : x 0 = x₀) (hx1_eq : x 1 = x₁) :
    2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) ≤
      wfrDiracAction δ m x := by
  have hle : MeasureTheory.wfrKernel δ x₀ x₁ ≤ truncCos (dist x₀ x₁ / (2 * δ)) := by
    rw [MeasureTheory.wfrKernel_def]
    exact cos_min_pi_le_truncCos (div_nonneg dist_nonneg (by positivity))
  have hmul : 2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) ≤
      2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * MeasureTheory.wfrKernel δ x₀ x₁) :=
    mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg (m₀ * m₁)]) (by positivity)
  exact hmul.trans (wfrKernel_dirac_le_wfrDiracAction hδ hm₀ hm₁ hm_diff hm'_cont hx_diff hx'_cont
    hm_pos hm0_eq hm1_eq hx0_eq hx1_eq)

/-- Quadratic leading coefficient $A$ of the WFR travelling Dirac mass trajectory. -/
abbrev travellingDiracA (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * Real.cos (dist x₀ x₁ / (2 * δ))

/-- Linear coefficient $B$ of the WFR travelling Dirac mass trajectory. -/
abbrev travellingDiracB (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Real.sqrt (m₀ * m₁) * Real.cos (dist x₀ x₁ / (2 * δ)) - 2 * m₀

/-- Angular cone coordinate $\theta(t)$ of the WFR travelling Dirac trajectory. -/
abbrev travellingDiracAngle (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Real.arctan ((t * Real.sqrt m₁ * Real.sin (dist x₀ x₁ / (2 * δ))) /
    ((1 - t) * Real.sqrt m₀ + t * Real.sqrt m₁ * Real.cos (dist x₀ x₁ / (2 * δ))))

/-- Explicit quadratic mass trajectory $m(t) = A t^2 + B t + m_0$ of the WFR travelling Dirac. -/
def travellingDiracMass (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ℝ → ℝ :=
  quadraticMass (travellingDiracA δ m₀ m₁ x₀ x₁) (travellingDiracB δ m₀ m₁ x₀ x₁) m₀

/-- Explicit position trajectory $x(t)$ of the WFR travelling Dirac. -/
def travellingDiracPos (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  x₀ + (2 * δ * travellingDiracAngle δ m₀ m₁ x₀ x₁ t) • ((dist x₀ x₁)⁻¹ • (x₁ - x₀))

/-- Constant momentum vector $\omega$ of the WFR travelling Dirac. -/
def travellingDiracMomentum (δ m₀ m₁ : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * δ * Real.sqrt (m₀ * m₁) * Real.sin (dist x₀ x₁ / (2 * δ))) • ((dist x₀ x₁)⁻¹ • (x₁ - x₀))

private lemma travellingDirac_sum_sq_eq {δ m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    travellingDiracMass δ m₀ m₁ x₀ x₁ t =
      ((1 - t) * Real.sqrt m₀ + t * Real.sqrt m₁ * Real.cos (dist x₀ x₁ / (2 * δ))) ^ 2 +
        (t * Real.sqrt m₁ * Real.sin (dist x₀ x₁ / (2 * δ))) ^ 2 := by
  rw [travellingDiracMass, quadraticMass, travellingDiracA, travellingDiracB, Real.sqrt_mul hm₀]
  linear_combination ((1 - t) ^ 2) * (Real.sq_sqrt hm₀).symm +
    (t ^ 2) * (Real.sq_sqrt hm₁).symm +
    (t ^ 2 * Real.sqrt m₁ ^ 2) * (Real.cos_sq_add_sin_sq (dist x₀ x₁ / (2 * δ))).symm

private lemma travellingDirac_coneU_pos {δ m₀ m₁ : ℝ} (hδ : 0 < δ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hcut : dist x₀ x₁ < Real.pi * δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - t) * Real.sqrt m₀ + t * Real.sqrt m₁ * Real.cos (dist x₀ x₁ / (2 * δ)) := by
  have hα_nn : 0 ≤ dist x₀ x₁ / (2 * δ) := div_nonneg dist_nonneg (by positivity)
  have hα_lt : dist x₀ x₁ / (2 * δ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcos_pos : 0 < Real.cos (dist x₀ x₁ / (2 * δ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hr0 : 0 < Real.sqrt m₀ := Real.sqrt_pos.mpr hm₀
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hr0]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hr0.le)
      (mul_pos (mul_pos ht_pos (Real.sqrt_pos.mpr hm₁)) hcos_pos)

/-- Below the cut locus $d(x_0, x_1) < \pi\delta$, `travellingDiracMass` is positive on `[0, 1]`. -/
theorem travellingDiracMass_pos {δ m₀ m₁ : ℝ} (hδ : 0 < δ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hcut : dist x₀ x₁ < Real.pi * δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < travellingDiracMass δ m₀ m₁ x₀ x₁ t := by
  rw [travellingDirac_sum_sq_eq hm₀.le hm₁.le x₀ x₁ t]
  exact add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (travellingDirac_coneU_pos hδ hm₀ hm₁ hcut ht)) (sq_nonneg _)

/-- Boundary value of `travellingDiracMass` at `t = 0`. -/
@[simp] theorem travellingDiracMass_zero (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    travellingDiracMass δ m₀ m₁ x₀ x₁ 0 = m₀ := by simp [travellingDiracMass, quadraticMass]

/-- Boundary value of `travellingDiracMass` at `t = 1`. -/
@[simp] theorem travellingDiracMass_one (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    travellingDiracMass δ m₀ m₁ x₀ x₁ 1 = m₁ := by
  rw [travellingDiracMass, quadraticMass, travellingDiracA, travellingDiracB]; ring

/-- Boundary value of `travellingDiracPos` at `t = 0`. -/
@[simp] theorem travellingDiracPos_zero (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    travellingDiracPos δ m₀ m₁ x₀ x₁ 0 = x₀ := by
  unfold travellingDiracPos travellingDiracAngle; simp

/-- Boundary value of `travellingDiracPos` at `t = 1` below the cut locus. -/
theorem travellingDiracPos_one {δ m₀ m₁ : ℝ} (hδ : 0 < δ) (hm₁ : 0 < m₁)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hcut : dist x₀ x₁ < Real.pi * δ) :
    travellingDiracPos δ m₀ m₁ x₀ x₁ 1 = x₁ := by
  have hα_nn : 0 ≤ dist x₀ x₁ / (2 * δ) := div_nonneg dist_nonneg (by positivity)
  have hα_lt : dist x₀ x₁ / (2 * δ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcos_pos : 0 < Real.cos (dist x₀ x₁ / (2 * δ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hr1 : Real.sqrt m₁ ≠ 0 := (Real.sqrt_pos.mpr hm₁).ne'
  have hang : travellingDiracAngle δ m₀ m₁ x₀ x₁ 1 = dist x₀ x₁ / (2 * δ) := by
    rw [travellingDiracAngle, show (1 * Real.sqrt m₁ * Real.sin (dist x₀ x₁ / (2 * δ))) /
        ((1 - 1) * Real.sqrt m₀ + 1 * Real.sqrt m₁ * Real.cos (dist x₀ x₁ / (2 * δ))) =
        Real.tan (dist x₀ x₁ / (2 * δ)) by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hr1, hcos_pos.ne']; ring]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hα_lt
  rw [travellingDiracPos, hang, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * δ ≠ 0)]
  by_cases hne : x₀ = x₁
  · subst hne; simp
  · rw [smul_smul, mul_inv_cancel₀ (dist_pos.mpr hne).ne', one_smul, add_sub_cancel]

/-- Derivative and constant-momentum law of `travellingDiracPos` on `[0, 1]` below the cut locus. -/
theorem hasDerivAt_travellingDiracPos {δ m₀ m₁ : ℝ} (hδ : 0 < δ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hcut : dist x₀ x₁ < Real.pi * δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (travellingDiracPos δ m₀ m₁ x₀ x₁)
      ((travellingDiracMass δ m₀ m₁ x₀ x₁ t)⁻¹ • travellingDiracMomentum δ m₀ m₁ x₀ x₁) t := by
  set α := dist x₀ x₁ / (2 * δ)
  set u : ℝ → ℝ := fun s ↦ (1 - s) * Real.sqrt m₀ + s * Real.sqrt m₁ * Real.cos α
  set v : ℝ → ℝ := fun s ↦ s * Real.sqrt m₁ * Real.sin α
  have hu_pos : 0 < u t := travellingDirac_coneU_pos hδ hm₀ hm₁ hcut ht
  have hu_d : HasDerivAt u (Real.sqrt m₁ * Real.cos α - Real.sqrt m₀) t := by
    have hsum := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (Real.sqrt m₀)).add
      (((hasDerivAt_id t).mul_const (Real.sqrt m₁)).mul_const (Real.cos α))
    change HasDerivAt u _ t at hsum
    exact (show (0 - 1) * Real.sqrt m₀ + 1 * Real.sqrt m₁ * Real.cos α =
      Real.sqrt m₁ * Real.cos α - Real.sqrt m₀ by ring) ▸ hsum
  have hv_d : HasDerivAt v (Real.sqrt m₁ * Real.sin α) t := by
    have hp := ((hasDerivAt_id t).mul_const (Real.sqrt m₁)).mul_const (Real.sin α)
    change HasDerivAt v _ t at hp
    exact (show 1 * Real.sqrt m₁ * Real.sin α = Real.sqrt m₁ * Real.sin α by ring) ▸ hp
  have hang_d : HasDerivAt (travellingDiracAngle δ m₀ m₁ x₀ x₁)
      (Real.sqrt (m₀ * m₁) * Real.sin α / travellingDiracMass δ m₀ m₁ x₀ x₁ t) t := by
    have hq := (hv_d.div hu_d hu_pos.ne').arctan
    change HasDerivAt (travellingDiracAngle δ m₀ m₁ x₀ x₁) _ t at hq
    have hval : 1 / (1 + (v t / u t) ^ 2) *
        ((Real.sqrt m₁ * Real.sin α * u t - v t * (Real.sqrt m₁ * Real.cos α - Real.sqrt m₀)) /
          (u t) ^ 2) =
        Real.sqrt (m₀ * m₁) * Real.sin α / travellingDiracMass δ m₀ m₁ x₀ x₁ t := by
      rw [travellingDirac_sum_sq_eq hm₀.le hm₁.le x₀ x₁ t, Real.sqrt_mul hm₀.le]
      change _ = Real.sqrt m₀ * Real.sqrt m₁ * Real.sin α / ((u t) ^ 2 + (v t) ^ 2)
      have hsum_ne : (u t) ^ 2 + (v t) ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu_pos) (sq_nonneg _)).ne'
      have hnum : Real.sqrt m₁ * Real.sin α * u t -
          v t * (Real.sqrt m₁ * Real.cos α - Real.sqrt m₀) =
          Real.sqrt m₀ * Real.sqrt m₁ * Real.sin α := by dsimp only [u, v]; ring
      rw [hnum]; field_simp [hu_pos.ne', hsum_ne]
    exact hval ▸ hq
  have hpos_d := ((hang_d.const_mul (2 * δ)).smul_const ((dist x₀ x₁)⁻¹ • (x₁ - x₀))).const_add x₀
  change HasDerivAt (travellingDiracPos δ m₀ m₁ x₀ x₁) _ t at hpos_d
  have hvec : (2 * δ * (Real.sqrt (m₀ * m₁) * Real.sin α /
        travellingDiracMass δ m₀ m₁ x₀ x₁ t)) • ((dist x₀ x₁)⁻¹ • (x₁ - x₀)) =
      (travellingDiracMass δ m₀ m₁ x₀ x₁ t)⁻¹ • travellingDiracMomentum δ m₀ m₁ x₀ x₁ := by
    rw [travellingDiracMomentum, smul_smul (travellingDiracMass δ m₀ m₁ x₀ x₁ t)⁻¹]
    exact congrArg (· • ((dist x₀ x₁)⁻¹ • (x₁ - x₀))) (by dsimp only [α]; ring)
  exact hvec ▸ hpos_d

private lemma travellingDirac_discriminant_eq {δ m₀ m₁ : ℝ} (hδ : 0 < δ)
    (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    4 * travellingDiracA δ m₀ m₁ x₀ x₁ * m₀ - (travellingDiracB δ m₀ m₁ x₀ x₁) ^ 2 =
      ‖travellingDiracMomentum δ m₀ m₁ x₀ x₁‖ ^ 2 / δ ^ 2 := by
  set α := dist x₀ x₁ / (2 * δ)
  have hsq : Real.sqrt (m₀ * m₁) ^ 2 = m₀ * m₁ := Real.sq_sqrt (mul_nonneg hm₀ hm₁)
  have hlhs : 4 * travellingDiracA δ m₀ m₁ x₀ x₁ * m₀ - (travellingDiracB δ m₀ m₁ x₀ x₁) ^ 2 =
      4 * m₀ * m₁ * Real.sin α ^ 2 := by
    rw [travellingDiracA, travellingDiracB]
    linear_combination -4 * Real.cos α ^ 2 * hsq - 4 * m₀ * m₁ * Real.cos_sq_add_sin_sq α
  rw [hlhs, travellingDiracMomentum]
  by_cases hne : x₀ = x₁
  · subst hne; simp [α]
  · have hd_pos : 0 < dist x₀ x₁ := dist_pos.mpr hne
    have hnorm_e : ‖(dist x₀ x₁)⁻¹ • (x₁ - x₀)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← dist_eq_norm,
        dist_comm x₁ x₀, inv_mul_cancel₀ hd_pos.ne']
    rw [norm_smul, hnorm_e, mul_one, Real.norm_eq_abs, sq_abs]
    field_simp [hδ.ne']; rw [hsq]; ring

/-- **Exact Action Attainment of the Sub-Cut-Locus Travelling Dirac**: below `dist x₀ x₁ < π * δ`,
`(travellingDiracMass, travellingDiracPos)` attains the static Dirac–Dirac WFR squared cost. -/
theorem wfrDiracAction_travellingDirac_eq {δ m₀ m₁ : ℝ} (hδ : 0 < δ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hcut : dist x₀ x₁ < Real.pi * δ) :
    wfrDiracAction δ (travellingDiracMass δ m₀ m₁ x₀ x₁) (travellingDiracPos δ m₀ m₁ x₀ x₁) =
      2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) ∧
    wfrDiracAction δ (travellingDiracMass δ m₀ m₁ x₀ x₁) (travellingDiracPos δ m₀ m₁ x₀ x₁) =
      staticWfrSqValue δ (ENNReal.ofReal m₀ • Measure.dirac x₀)
        (ENNReal.ofReal m₁ • Measure.dirac x₁) := by
  set m := travellingDiracMass δ m₀ m₁ x₀ x₁; set x := travellingDiracPos δ m₀ m₁ x₀ x₁
  set ω := travellingDiracMomentum δ m₀ m₁ x₀ x₁; set A := travellingDiracA δ m₀ m₁ x₀ x₁
  set B := travellingDiracB δ m₀ m₁ x₀ x₁
  have hdisc := travellingDirac_discriminant_eq hδ hm₀.le hm₁.le x₀ x₁
  have hω_sq : ‖ω‖ ^ 2 = δ ^ 2 * (4 * A * m₀ - B ^ 2) := by field_simp [hδ.ne'] at hdisc; linarith
  have hconst_int : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 2) * (‖deriv x t‖ ^ 2 + δ ^ 2 * (deriv m t / m t) ^ 2) * m t = 2 * δ ^ 2 * A := by
    intro t ht
    have hm_pos : 0 < m t := travellingDiracMass_pos hδ hm₀ hm₁ hcut ht
    have hdx_sq : ‖deriv x t‖ ^ 2 = ‖ω‖ ^ 2 / (m t) ^ 2 := by
      rw [(hasDerivAt_travellingDiracPos hδ hm₀ hm₁ hcut ht).deriv, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hm_pos), mul_pow, inv_pow, inv_mul_eq_div]
    rw [hdx_sq, hω_sq, show deriv m t = 2 * A * t + B from deriv_quadraticMass A B m₀ t]
    field_simp [hm_pos.ne']; rw [show m t = A * t ^ 2 + B * t + m₀ from rfl]; ring
  have hα_lt : dist x₀ x₁ / (2 * δ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hA_eq : A = m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ)) := by
    rw [show A = travellingDiracA δ m₀ m₁ x₀ x₁ from rfl, travellingDiracA, truncCos_def,
      min_eq_left hα_lt.le]
  have hact : wfrDiracAction δ m x = 2 * δ ^ 2 * A := by
    rw [wfrDiracAction, setIntegral_Icc_zero_one_eq_intervalIntegral,
      intervalIntegral.integral_congr fun t ht ↦
        hconst_int t (by rwa [uIcc_of_le zero_le_one] at ht),
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hact, hA_eq]
  exact ⟨rfl, (staticWfrSqValue_smul_dirac hδ hm₀.le hm₁.le x₀ x₁).symm⟩

/-- **Sub-Cut-Locus Variational Optimality of the Travelling Dirac**: below `dist x₀ x₁ < π * δ`,
`(travellingDiracMass, travellingDiracPos)` satisfies positivity, boundary conditions, momentum
conservation, the mass Euler–Lagrange equation, and minimizes `wfrDiracAction δ`. -/
theorem travellingDirac_isOptimal_sub_cutLocus {δ m₀ m₁ : ℝ} (hδ : 0 < δ)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hcut : dist x₀ x₁ < Real.pi * δ) :
    let m := travellingDiracMass δ m₀ m₁ x₀ x₁
    let x := travellingDiracPos δ m₀ m₁ x₀ x₁
    let ω := travellingDiracMomentum δ m₀ m₁ x₀ x₁
    m 0 = m₀ ∧ m 1 = m₁ ∧ x 0 = x₀ ∧ x 1 = x₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < m t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, m t • deriv x t = ω) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (1 / 2) * ‖deriv x t‖ ^ 2 - δ ^ 2 * (deriv m t) ^ 2 / (2 * (m t) ^ 2) =
          δ ^ 2 * (deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) ∧
      wfrDiracAction δ m x =
        staticWfrSqValue δ (ENNReal.ofReal m₀ • Measure.dirac x₀)
          (ENNReal.ofReal m₁ • Measure.dirac x₁) ∧
      ∀ (m' : ℝ → ℝ) (x' : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ m' t) → ContinuousOn (deriv m') (Icc (0 : ℝ) 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ x' t) → ContinuousOn (deriv x') (Icc (0 : ℝ) 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, 0 < m' t) → m' 0 = m₀ → m' 1 = m₁ → x' 0 = x₀ → x' 1 = x₁ →
        wfrDiracAction δ m x ≤ wfrDiracAction δ m' x' := by
  intro m x ω
  have hmom : ∀ t ∈ Icc (0 : ℝ) 1, m t • deriv x t = ω := fun t ht ↦ by
    rw [(hasDerivAt_travellingDiracPos hδ hm₀ hm₁ hcut ht).deriv, smul_smul,
      mul_inv_cancel₀ (travellingDiracMass_pos hδ hm₀ hm₁ hcut ht).ne', one_smul]
  have hel : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 2) * ‖deriv x t‖ ^ 2 - δ ^ 2 * (deriv m t) ^ 2 / (2 * (m t) ^ 2) =
        δ ^ 2 * (deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2 := fun t ht ↦ by
    rw [wfrDirac_mass_ode_iff (hmom t ht) (travellingDiracMass_pos hδ hm₀ hm₁ hcut ht).ne' hδ.ne']
    exact (quadraticMass_discriminant_eq _ _ _ t).trans
      (travellingDirac_discriminant_eq hδ hm₀.le hm₁.le x₀ x₁)
  have ⟨hact1, hact2⟩ := wfrDiracAction_travellingDirac_eq hδ hm₀ hm₁ hcut
  refine ⟨travellingDiracMass_zero δ m₀ m₁ x₀ x₁, travellingDiracMass_one δ m₀ m₁ x₀ x₁,
    travellingDiracPos_zero δ m₀ m₁ x₀ x₁, travellingDiracPos_one hδ hm₁ hcut,
    fun t ht ↦ travellingDiracMass_pos hδ hm₀ hm₁ hcut ht, hmom, hel, hact2, ?_⟩
  intro m' x' hm'd hm'c hx'd hx'c hm'p hm'0 hm'1 hx'0 hx'1
  rw [hact1]
  exact staticWfr_dirac_le_wfrDiracAction hδ hm₀ hm₁ hm'd hm'c hx'd hx'c hm'p hm'0 hm'1 hx'0 hx'1

/-- **Equal-Mass Quadratic Dip Theorem**: for distinct equal-mass Diracs ($m > 0$,
$0 < d(x_0, x_1) < \pi\delta$), `travellingDiracMass` strictly decreases on $[0, 1/2]$ to
$m(1 + \cos(d/(2\delta)))/2 < m$, strictly increases on $[1/2, 1]$, and stays $< m$ on $(0, 1)$. -/
theorem travellingDiracMass_equal_dip {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hpos_dist : 0 < dist x₀ x₁)
    (hcut : dist x₀ x₁ < Real.pi * δ) :
    (∀ t ∈ Ioo (0 : ℝ) 1, travellingDiracMass δ m m x₀ x₁ t < m) ∧
      travellingDiracMass δ m m x₀ x₁ (1 / 2) =
        m * (1 + Real.cos (dist x₀ x₁ / (2 * δ))) / 2 ∧
      travellingDiracMass δ m m x₀ x₁ (1 / 2) < m ∧
      StrictAntiOn (travellingDiracMass δ m m x₀ x₁) (Icc (0 : ℝ) (1 / 2)) ∧
      StrictMonoOn (travellingDiracMass δ m m x₀ x₁) (Icc (1 / 2 : ℝ) 1) := by
  set α := dist x₀ x₁ / (2 * δ)
  have hα_pos : 0 < α := div_pos hpos_dist (by positivity)
  have hα_lt : α < Real.pi / 2 := by
    dsimp only [α]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcos_lt_one : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hα_pos.le, hα_lt.le.trans (by linarith [Real.pi_pos])⟩ hα_pos
  have hform : ∀ t : ℝ, travellingDiracMass δ m m x₀ x₁ t =
      m * (1 + Real.cos α) / 2 + 2 * m * (1 - Real.cos α) * (t - 1 / 2) ^ 2 := fun t ↦ by
    rw [travellingDiracMass, quadraticMass, travellingDiracA, travellingDiracB,
      Real.sqrt_mul_self hm.le]; ring
  have hk_pos : 0 < 2 * m * (1 - Real.cos α) := by nlinarith
  refine ⟨?_, by rw [hform (1 / 2)]; ring, by rw [hform (1 / 2)]; nlinarith, ?_, ?_⟩
  · intro t ht
    rw [show travellingDiracMass δ m m x₀ x₁ t = m - 2 * m * (1 - Real.cos α) * (t * (1 - t)) by
      rw [hform t]; ring]
    nlinarith [mul_pos hk_pos (mul_pos ht.1 (sub_pos.mpr ht.2))]
  · intro t₁ ht₁ t₂ ht₂ hlt
    rw [hform t₁, hform t₂]
    nlinarith [mul_lt_mul_of_pos_left (show (t₂ - 1 / 2) ^ 2 < (t₁ - 1 / 2) ^ 2 by
      nlinarith [ht₁.2, ht₂.2]) hk_pos]
  · intro t₁ ht₁ t₂ ht₂ hlt
    rw [hform t₁, hform t₂]
    nlinarith [mul_lt_mul_of_pos_left (show (t₁ - 1 / 2) ^ 2 < (t₂ - 1 / 2) ^ 2 by
      nlinarith [ht₁.1, ht₂.1]) hk_pos]

end WfrTravellingDirac

end Papers.arxiv_2605_00545
