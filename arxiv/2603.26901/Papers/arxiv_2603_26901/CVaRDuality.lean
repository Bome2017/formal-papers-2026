module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26901.Basic

/-!
# CVaR Optimization Formula, Quantile Quadrangle, and Superexpectation Duality

This module formalizes the foundational optimization and Fenchel–Legendre duality results for
Conditional Value-at-Risk (CVaR), the Quantile Quadrangle, and the Rockafellar–Royset
superexpectation functional on `Lp ℝ 1 P` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_26901.cvar_eq_iInf_ruObj`,
  `Papers.arxiv_2603_26901.isMinOn_ruObj_iff_mem_varInterval`: the Rockafellar–Uryasev CVaR
  optimization formula and characterization of the minimizer set as the VaR interval
  `[VaR_α⁻(X), VaR_α⁺(X)]`.
* `Papers.arxiv_2603_26901.isRegularRiskQuadrangle_quantile`,
  `Papers.arxiv_2603_26901.isCoherentRiskQuadrangle_quantile`: regularity and coherence of the
  Quantile Quadrangle `(CVaR_α, CVaR_α - 𝔼, (1 - α)⁻¹ 𝔼[·₊], (α / (1 - α)) 𝔼[·₊] + 𝔼[·₋])`
  with statistic `VaR_α`.
* `Papers.arxiv_2603_26901.superExp_le_add_cvarScaled`,
  `Papers.arxiv_2603_26901.superExp_eq_add_cvarScaled_of_mem_Icc`,
  `Papers.arxiv_2603_26901.isGreatest_superExp_dual`,
  `Papers.arxiv_2603_26901.mem_Icc_real_iff_superExp_eq`,
  `Papers.arxiv_2603_26901.fenchelTransform_superExp`: the dual CVaR representation of
  superexpectation, maximizer interval `[ℙ(X < x), ℙ(X ≤ x)]`, and Fenchel–Legendre conjugate.

## Source correspondence

* `\label{CVaR opt th}` (`main.tex:586-592`): `cvar_eq_iInf_ruObj`,
  `isMinOn_ruObj_iff_mem_varInterval`.
* `\label{diag 2}` (`main.tex:554-579`): `isRegularRiskQuadrangle_quantile`,
  `isCoherentRiskQuadrangle_quantile`.
* `\label{dual cvar th}` (`main.tex:610-619`): `superExp_le_add_cvarScaled`,
  `superExp_eq_add_cvarScaled_of_mem_Icc`, `isGreatest_superExp_dual`,
  `mem_Icc_real_iff_superExp_eq`, `fenchelTransform_superExp`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26901

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-! ### Private Quantile and Integral Decomposition Helpers -/

private lemma isProbabilityMeasure_map_coeFn [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    IsProbabilityMeasure (P.map X) :=
  inferInstance

private lemma integrable_id_map_coeFn (X : Lp ℝ 1 P) :
    Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id (L1.aemeasurable_coeFn X)).mpr
    (L1.integrable_coeFn X)

private lemma l1PosPartMean_sub_l1Const_eq_integral_map [IsProbabilityMeasure P]
    (X : Lp ℝ 1 P) (x : ℝ) :
    l1PosPartMean P (X - l1Const P x) = ∫ y, max (y - x) 0 ∂(P.map X) := by
  have hae : (fun ω ↦ posPart ((X - l1Const P x) ω)) =ᵐ[P] fun ω ↦ max (X ω - x) 0 := by
    filter_upwards [Lp.coeFn_sub X (l1Const P x), Lp.coeFn_const 1 P x] with ω hsub hconst
    simp only [Function.const_apply] at hconst
    rw [hsub, Pi.sub_apply, l1Const_apply, hconst, posPart_apply, max_comm]
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ max (y - x) 0) (P.map X) :=
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
  rw [l1PosPartMean_apply, integral_congr_ae hae,
    ← integral_map (L1.aemeasurable_coeFn X) hmeas]

private lemma ruObj_eq_rockafellarUryasevObj [IsProbabilityMeasure P]
    (α : ℝ) (X : Lp ℝ 1 P) (x : ℝ) :
    x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x) =
      rockafellarUryasevObj (P.map X) α x := by
  rw [rockafellarUryasevObj_apply, l1PosPartMean_sub_l1Const_eq_integral_map]

private lemma integral_map_max_sub_eq_setIntegral_quantile [IsProbabilityMeasure P]
    (X : Lp ℝ 1 P) (x : ℝ) :
    ∫ y, max (y - x) 0 ∂(P.map X) =
      ∫ u in Ioo (0 : ℝ) 1, max ((P.map X).quantile u - x) 0 := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ max (y - x) 0)
      ((volume.restrict (Ioo (0 : ℝ) 1)).map (P.map X).quantile) :=
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
  conv_lhs => rw [← (P.map X).map_quantile_volume_Ioo]
  exact integral_map (P.map X).measurable_quantile.aemeasurable hmeas

private lemma integrableOn_quantile_Ioo [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    IntegrableOn (P.map X).quantile (Ioo (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
  exact ((P.map X).integrableOn_quantile_iff).mpr (integrable_id_map_coeFn P X)

private lemma integrableOn_max_quantile_sub [IsProbabilityMeasure P] (X : Lp ℝ 1 P) (x : ℝ) :
    IntegrableOn (fun u ↦ max ((P.map X).quantile u - x) 0) (Ioo (0 : ℝ) 1) := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ x) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ∞)
  exact ((integrableOn_quantile_Ioo P X).sub hconst).sup integrableOn_zero

private lemma integrableOn_max_sub_quantile [IsProbabilityMeasure P] (X : Lp ℝ 1 P) (x : ℝ) :
    IntegrableOn (fun u ↦ max (x - (P.map X).quantile u) 0) (Ioo (0 : ℝ) 1) := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ x) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ∞)
  exact (hconst.sub (integrableOn_quantile_Ioo P X)).sup integrableOn_zero

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    ∫ u in Ioo (0 : ℝ) 1, f u = (∫ u in Ioo (0 : ℝ) α, f u) + (∫ u in Ioo α 1, f u) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · simp
  have hae_set : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) α ∪ Ioo α 1 := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton α)
      rw [Set.mem_sdiff, mem_Ioo, mem_union, mem_Ioo, mem_Ioo] at hu
      rw [mem_singleton_iff]
      by_contra hne
      rcases lt_trichotomy u α with hlt | rfl | hgt
      · exact hu.2 (Or.inl ⟨hu.1.1, hlt⟩)
      · exact hne rfl
      · exact hu.2 (Or.inr ⟨hgt, hu.1.2⟩)
    · refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton α)
      rw [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioo, mem_Ioo] at hu
      exfalso
      rcases hu.1 with ⟨hu0, huα⟩ | ⟨huα, hu1⟩
      · exact hu.2 ⟨hu0, huα.trans hα1⟩
      · exact hu.2 ⟨hα0.trans huα, hu1⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) α) (Ioo α 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1
  have hsub1 : Ioo (0 : ℝ) α ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hα1.le
  have hsub2 : Ioo α 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hα0.le le_rfl
  rw [setIntegral_congr_set hae_set]
  exact setIntegral_union hdisj measurableSet_Ioo (hf.mono_set hsub1) (hf.mono_set hsub2)

private lemma superExp_sub_dual_eq_setIntegrals [IsProbabilityMeasure P]
    (X : Lp ℝ 1 P) (x : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    superExp P X x - (α * x + cvarScaled P α X) =
      (∫ u in Ioo (0 : ℝ) α, max ((P.map X).quantile u - x) 0) +
        (∫ u in Ioo α 1, max (x - (P.map X).quantile u) 0) := by
  let q := (P.map X).quantile
  have hq : IntegrableOn q (Ioo (0 : ℝ) 1) := integrableOn_quantile_Ioo P X
  have hmax : IntegrableOn (fun u ↦ max (q u - x) 0) (Ioo (0 : ℝ) 1) :=
    integrableOn_max_quantile_sub P X x
  have hsub2 : Ioo α 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hα.1 le_rfl
  have hconst_b : IntegrableOn (fun _ : ℝ ↦ x) (Ioo α 1) :=
    integrableOn_const (by simp : volume (Ioo α 1) ≠ ∞)
  have hvol_b : ∫ _ in Ioo α 1, x = (1 - α) * x := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2), smul_eq_mul]
  have hse : superExp P X x =
      (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) +
        (∫ u in Ioo α 1, max (q u - x) 0) + (α * x + (1 - α) * x) := by
    rw [superExp_apply, l1PosPartMean_sub_l1Const_eq_integral_map,
      integral_map_max_sub_eq_setIntegral_quantile, setIntegral_Ioo_split hα hmax]
    linarith
  have hcvar : cvarScaled P α X = ∫ u in Ioo α 1, q u := cvarScaled_apply P α X
  have hadd : ∫ u in Ioo α 1, (max (q u - x) 0 + x) =
      (∫ u in Ioo α 1, max (q u - x) 0) + ∫ _ in Ioo α 1, x :=
    integral_add (hmax.mono_set hsub2) hconst_b
  have hsub : ∫ u in Ioo α 1, ((max (q u - x) 0 + x) - q u) =
      (∫ u in Ioo α 1, (max (q u - x) 0 + x)) - ∫ u in Ioo α 1, q u :=
    integral_sub ((hmax.mono_set hsub2).add hconst_b) (hq.mono_set hsub2)
  have hdiff_b : (∫ u in Ioo α 1, max (q u - x) 0) + (1 - α) * x - ∫ u in Ioo α 1, q u =
      ∫ u in Ioo α 1, max (x - q u) 0 := by
    rw [← hvol_b, ← hadd, ← hsub]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rcases le_total (q u) x with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]
      ring
  linarith

private lemma ruObj_sub_cvar_eq_setIntegrals [IsProbabilityMeasure P]
    (X : Lp ℝ 1 P) (x : ℝ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x)) - cvar P α X =
      (1 - α)⁻¹ * ((∫ u in Ioo (0 : ℝ) α, max ((P.map X).quantile u - x) 0) +
        (∫ u in Ioo α 1, max (x - (P.map X).quantile u) 0)) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hlink : (x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x)) - cvar P α X =
      (1 - α)⁻¹ * (superExp P X x - (α * x + cvarScaled P α X)) := by
    rw [superExp_apply, cvarScaled_eq_mul_cvar P (ne_of_lt hα.2)]
    field_simp [h1α]
    ring
  rw [hlink, superExp_sub_dual_eq_setIntegrals P X x (Ioo_subset_Icc_self hα)]

private lemma ae_quantile_le_iff_le_cdf [IsProbabilityMeasure P] (X : Lp ℝ 1 P) (x : ℝ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) α)), (P.map X).quantile u ≤ x) ↔
      α ≤ P.real {ω | X ω ≤ x} := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
  have hcdf : cdf (P.map X) x = P.real {ω | X ω ≤ x} :=
    Measure.cdf_map P X (L1.aemeasurable_coeFn X) x
  constructor
  · intro hae
    by_contra hlt
    push Not at hlt
    have hp0 : 0 ≤ P.real {ω | X ω ≤ x} := measureReal_nonneg
    have hpos : (0 : ℝ≥0∞) < volume (Ioo (P.real {ω | X ω ≤ x}) α) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    have hae' : ∀ᵐ u ∂volume, u ∈ Ioo (P.real {ω | X ω ≤ x}) α → (P.map X).quantile u ≤ x := by
      filter_upwards [ae_imp_of_ae_restrict hae] with u hu hmem
      exact hu ⟨hp0.trans_lt hmem.1, hmem.2⟩
    have hne : ({u | u ∈ Ioo (P.real {ω | X ω ≤ x}) α} ∩
        {u | (P.map X).quantile u ≤ x}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hzero : volume (Ioo (P.real {ω | X ω ≤ x}) α) = 0 := by
        refine measure_mono_null (fun u hmem ↦ ?_) hae'
        change ¬ (u ∈ Ioo (P.real {ω | X ω ≤ x}) α → (P.map X).quantile u ≤ x)
        push Not
        refine ⟨hmem, ?_⟩
        by_contra hle
        exact Set.eq_empty_iff_forall_notMem.mp hempty u ⟨hmem, Set.mem_ofPred.mpr (not_lt.mp hle)⟩
      exact hpos.ne' hzero
    rcases hne with ⟨u, ⟨hpu, huα⟩, hqu⟩
    have hu0 : 0 < u := hp0.trans_lt hpu
    have hu1 : u < 1 := huα.trans_le hα.2
    have hle_cdf : u ≤ cdf (P.map X) x :=
      ((P.map X).quantile_le_iff hu0 hu1).mp hqu
    linarith
  · intro hle
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2.trans_le hα.2
    exact ((P.map X).quantile_le_iff hu0 hu1).mpr (hu.2.le.trans (hle.trans_eq hcdf.symm))

private lemma ae_le_quantile_iff_measureReal_Iio_le [IsProbabilityMeasure P] (X : Lp ℝ 1 P) (x : ℝ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ᵐ u ∂(volume.restrict (Ioo α 1)), x ≤ (P.map X).quantile u) ↔
      P.real {ω | X ω < x} ≤ α := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
  have hmap_lt : (P.map X).real (Iio x) = P.real {ω | X ω < x} := by
    simp only [Measure.real]
    rw [Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn X) measurableSet_Iio]
    rfl
  have hp1 : P.real {ω | X ω < x} ≤ 1 := by
    rw [← probReal_univ (μ := P)]
    exact measureReal_mono (subset_univ _)
  constructor
  · intro hae
    by_contra hlt
    push Not at hlt
    have hpos : (0 : ℝ≥0∞) < volume (Ioo α (P.real {ω | X ω < x})) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    have hae' : ∀ᵐ u ∂volume, u ∈ Ioo α (P.real {ω | X ω < x}) → x ≤ (P.map X).quantile u := by
      filter_upwards [ae_imp_of_ae_restrict hae] with u hu hmem
      exact hu ⟨hmem.1, hmem.2.trans_le hp1⟩
    have hne : ({u | u ∈ Ioo α (P.real {ω | X ω < x})} ∩
        {u | x ≤ (P.map X).quantile u}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hzero : volume (Ioo α (P.real {ω | X ω < x})) = 0 := by
        refine measure_mono_null (fun u hmem ↦ ?_) hae'
        change ¬ (u ∈ Ioo α (P.real {ω | X ω < x}) → x ≤ (P.map X).quantile u)
        push Not
        refine ⟨hmem, ?_⟩
        by_contra hle
        exact Set.eq_empty_iff_forall_notMem.mp hempty u ⟨hmem, Set.mem_ofPred.mpr (not_lt.mp hle)⟩
      exact hpos.ne' hzero
    rcases hne with ⟨u, ⟨hαu, hup⟩, hqu⟩
    have hu0 : 0 < u := hα.1.trans_lt hαu
    have hu1 : u < 1 := hup.trans_le hp1
    have hqu_upper : x ≤ (P.map X).upperQuantile u :=
      hqu.trans ((P.map X).quantile_le_upperQuantile hu0 hu1)
    have hp_le : P.real {ω | X ω < x} ≤ u :=
      hmap_lt ▸ ((P.map X).le_upperQuantile_iff hu0 hu1).mp hqu_upper
    linarith
  · intro hle
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hs0 : 0 < (α + u) / 2 := by linarith [hα.1, hu.1]
    have hsu : (α + u) / 2 < u := by linarith [hu.1]
    have hu1 : u < 1 := hu.2
    have hp_le_s : (P.map X).real (Iio x) ≤ (α + u) / 2 := by
      rw [hmap_lt]
      linarith [hu.1]
    exact (((P.map X).le_upperQuantile_iff hs0 (hsu.trans hu1)).mpr hp_le_s).trans
      ((P.map X).upperQuantile_le_quantile hs0 hsu hu1)

/-! ### Theorem 2.1: CVaR Optimization Formula -/

/-- **CVaR Optimization Formula** (`\label{CVaR opt th}`, first part): for `α ∈ (0, 1)` and
`X ∈ Lp ℝ 1 P`, `CVaR_α(X)` is the infimum over `x ∈ ℝ` of `x + (1 - α)⁻¹ * 𝔼[(X - x)₊]`. -/
theorem cvar_eq_iInf_ruObj [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (X : Lp ℝ 1 P) :
    IsGLB (Set.range fun x : ℝ ↦ x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x))
      (cvar P α X) := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj
    (integrable_id_map_coeFn P X) hα
  have hfun : (fun x : ℝ ↦ x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x)) =
      rockafellarUryasevObj (P.map X) α :=
    funext (ruObj_eq_rockafellarUryasevObj P α X)
  rw [hfun, cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply]
  exact hleast.isGLB

/-- **CVaR Optimization Formula** (`\label{CVaR opt th}`, second part): for `α ∈ (0, 1)` and
`X ∈ Lp ℝ 1 P`, the minimizers of `x ↦ x + (1 - α)⁻¹ * 𝔼[(X - x)₊]` form the Value-at-Risk
interval `VaR_α(X) = [VaR_α⁻(X), VaR_α⁺(X)]`. -/
theorem isMinOn_ruObj_iff_mem_varInterval [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (X : Lp ℝ 1 P) (x : ℝ) :
    IsMinOn (fun x : ℝ ↦ x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x)) Set.univ x ↔
      x ∈ varInterval P α X := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
  let q := (P.map X).quantile
  have h1α_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr (sub_pos.mpr hα.2)
  have hmax : IntegrableOn (fun u ↦ max (q u - x) 0) (Ioo (0 : ℝ) 1) :=
    integrableOn_max_quantile_sub P X x
  have hmin : IntegrableOn (fun u ↦ max (x - q u) 0) (Ioo (0 : ℝ) 1) :=
    integrableOn_max_sub_quantile P X x
  have hsub1 : Ioo (0 : ℝ) α ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hα.2.le
  have hsub2 : Ioo α 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hα.1.le le_rfl
  have hint1_nonneg : 0 ≤ ∫ u in Ioo (0 : ℝ) α, max (q u - x) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  have hint2_nonneg : 0 ≤ ∫ u in Ioo α 1, max (x - q u) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  have hglb := cvar_eq_iInf_ruObj P hα X
  have hmin_iff_le :
      IsMinOn (fun y : ℝ ↦ y + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P y)) Set.univ x ↔
        (x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x)) - cvar P α X ≤ 0 := by
    rw [isMinOn_univ_iff]
    constructor
    · intro hmin_x
      have hle : cvar P α X ≤ x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x) :=
        hglb.1 ⟨x, rfl⟩
      have hge : x + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x) ≤ cvar P α X := by
        rw [cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply,
          ← rockafellarUryasevObj_valueAtRisk (integrable_id_map_coeFn P X) hα,
          ← ruObj_eq_rockafellarUryasevObj]
        exact hmin_x (valueAtRisk (P.map X) α)
      linarith
    · intro hle y
      have hy : cvar P α X ≤ y + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P y) :=
        hglb.1 ⟨y, rfl⟩
      linarith
  rw [hmin_iff_le, ruObj_sub_cvar_eq_setIntegrals P X x hα, mul_nonpos_iff]
  have hsum_iff :
      (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) + (∫ u in Ioo α 1, max (x - q u) 0) ≤ 0 ↔
        (∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) α)), q u ≤ x) ∧
          (∀ᵐ u ∂(volume.restrict (Ioo α 1)), x ≤ q u) := by
    have hzero_iff :
        (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) + (∫ u in Ioo α 1, max (x - q u) 0) ≤ 0 ↔
          (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) = 0 ∧
            (∫ u in Ioo α 1, max (x - q u) 0) = 0 := by
      constructor
      · intro h; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; linarith
    rw [hzero_iff,
      integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun u ↦ le_max_right (q u - x) (0 : ℝ))
        (hmax.mono_set hsub1),
      integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun u ↦ le_max_right (x - q u) (0 : ℝ))
        (hmin.mono_set hsub2)]
    refine and_congr ?_ ?_
    · refine eventually_congr (Filter.Eventually.of_forall fun u ↦ ?_)
      simp
    · refine eventually_congr (Filter.Eventually.of_forall fun u ↦ ?_)
      simp
  have hcases :
      ((0 ≤ (1 - α)⁻¹ ∧
          (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) +
            (∫ u in Ioo α 1, max (x - q u) 0) ≤ 0) ∨
        ((1 - α)⁻¹ ≤ 0 ∧
          0 ≤ (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) +
            (∫ u in Ioo α 1, max (x - q u) 0))) ↔
      (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) +
        (∫ u in Ioo α 1, max (x - q u) 0) ≤ 0 := by
    constructor
    · rintro (⟨_, h⟩ | ⟨hneg, _⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨h1α_pos.le, h⟩
  have hmap_lt : (P.map X).real (Iio x) = P.real {ω | X ω < x} := by
    simp only [Measure.real]
    rw [Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn X) measurableSet_Iio]
    rfl
  rw [hcases, hsum_iff, ae_quantile_le_iff_le_cdf P X x (Ioo_subset_Icc_self hα),
    ae_le_quantile_iff_measureReal_Iio_le P X x (Ioo_subset_Icc_self hα),
    mem_varInterval_iff, varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply, varUpper_apply,
    (P.map X).quantile_le_iff hα.1 hα.2, Measure.cdf_map P X (L1.aemeasurable_coeFn X) x,
    (P.map X).le_upperQuantile_iff hα.1 hα.2, hmap_lt]
  rfl

/-! ### Example 2.1: Quantile Quadrangle -/

/-- **Quantile Quadrangle Regularity** (`\label{diag 2}`, Example 2.1): for `α ∈ (0, 1)`, the
quartet `(CVaR_α, CVaR_α - 𝔼, (1 - α)⁻¹ 𝔼[·₊], (α / (1 - α)) 𝔼[·₊] + 𝔼[·₋])` with statistic
`VaR_α` forms a regular risk quadrangle. -/
theorem isRegularRiskQuadrangle_quantile [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsRegularRiskQuadrangle P (quantileRisk P α) (quantileDeviation P α)
      (quantileRegret P α) (quantileError P α) (quantileStatistic P α) := by
  have : IsProbabilityMeasure (P.map (0 : Lp ℝ 1 P)) := isProbabilityMeasure_map_coeFn P 0
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hc_pos : 0 < α / (1 - α) := div_pos hα.1 h1α_pos
  have hE_reg : IsRegularError P (quantileError P α) := by
    rw [isRegularError_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [quantileError_def]
      have hcont1 : Continuous fun X : Lp ℝ 1 P ↦ (α / (1 - α)) * l1PosPartMean P X :=
        continuous_const.mul (lipschitzWith_l1PosPartMean P).continuous
      exact hcont1.add (lipschitzWith_l1NegPartMean P).continuous
    · rw [quantileError_def]
      exact ((convexOn_l1PosPartMean P).smul hc_pos.le).add (convexOn_l1NegPartMean P)
    · simp [quantileError_apply]
    · intro X hX
      rw [quantileError_apply]
      have hp := l1PosPartMean_nonneg P X
      have hn := l1NegPartMean_nonneg P X
      by_contra hle
      push Not at hle
      have hp0 : l1PosPartMean P X = 0 := by nlinarith
      have hn0 : l1NegPartMean P X = 0 := by nlinarith
      have hnorm : ‖X‖ = 0 := by
        rw [l1Norm_eq_posPart_add_negPart, hp0, hn0, add_zero]
      exact hX (norm_eq_zero.mp hnorm)
  have hE_props := (isRegularError_iff P).mp hE_reg
  have hV_reg : IsRegularRegret P (quantileRegret P α) := by
    rw [isRegularRegret_iff]
    have hV_eq : quantileRegret P α = fun X : Lp ℝ 1 P ↦ quantileError P α X + l1Mean P X :=
      funext (quantileRegret_eq_quantileError_add_l1Mean P (ne_of_lt hα.2))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hV_eq]
      exact hE_props.1.add (lipschitzWith_l1Mean P).continuous
    · rw [hV_eq]
      refine hE_props.2.1.add ⟨convex_univ, fun X _ Y _ a b _ _ _ ↦ ?_⟩
      rw [l1Mean_add, l1Mean_smul, l1Mean_smul]
      rfl
    · rw [hV_eq]; simp
    · intro X hX
      rw [hV_eq]
      linarith [hE_props.2.2.2 X hX]
  have hQ3 : ∀ X : Lp ℝ 1 P,
      quantileRisk P α X = quantileDeviation P α X + l1Mean P X ∧
        quantileRegret P α X = quantileError P α X + l1Mean P X := fun X ↦
    ⟨by simp [quantileRisk_apply, quantileDeviation_apply],
      quantileRegret_eq_quantileError_add_l1Mean P (ne_of_lt hα.2) X⟩
  have hid : ∀ (X : Lp ℝ 1 P) (C : ℝ),
      quantileError P α (X - l1Const P C) =
        (C + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P C)) - l1Mean P X := by
    intro X C
    have h1 := (hQ3 (X - l1Const P C)).2
    rw [quantileRegret_apply, l1Mean_sub, l1Mean_l1Const] at h1
    linarith
  have hQ1 : ∀ X : Lp ℝ 1 P,
      IsGLB (Set.range fun C : ℝ ↦ quantileError P α (X - l1Const P C))
        (quantileDeviation P α X) := by
    intro X
    have hglb := cvar_eq_iInf_ruObj P hα X
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨C, rfl⟩
      dsimp only
      rw [hid, quantileDeviation_apply]
      have hle : cvar P α X ≤ C + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P C) :=
        hglb.1 ⟨C, rfl⟩
      linarith
    · rw [quantileDeviation_apply]
      have hb' : b + l1Mean P X ≤ cvar P α X := by
        refine hglb.2 ?_
        rintro _ ⟨C, rfl⟩
        have hC : b ≤ quantileError P α (X - l1Const P C) := hb ⟨C, rfl⟩
        rw [hid] at hC
        linarith
      linarith
  have hquad_raw := isRiskQuadrangle_of_proj_center P hQ1 hQ3
  have hS_eq : (fun X : Lp ℝ 1 P ↦
      {C : ℝ | IsMinOn (fun c : ℝ ↦ quantileError P α (X - l1Const P c)) Set.univ C}) =
      quantileStatistic P α := by
    ext X C
    simp only [Set.mem_ofPred_eq, quantileStatistic_apply,
      ← isMinOn_ruObj_iff_mem_varInterval P hα X C, isMinOn_univ_iff, hid]
    constructor
    · intro h y; linarith [h y]
    · intro h y; linarith [h y]
  have hquad : IsRiskQuadrangle P (quantileRisk P α) (quantileDeviation P α)
      (quantileRegret P α) (quantileError P α) (quantileStatistic P α) := by
    rwa [hS_eq] at hquad_raw
  have hcoh := isCoherentRiskMeasure_l1ExpectedShortfall (P := P) hα
  have hR_reg : IsRegularRisk P (quantileRisk P α) := by
    rw [isRegularRisk_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Metric.continuous_iff]
      intro X ε hε
      refine ⟨ε * (1 - α), mul_pos hε h1α_pos, fun Y hdist ↦ ?_⟩
      have hbound : ∀ Z : Lp ℝ 1 P, cvar P α Z ≤ (1 - α)⁻¹ * ‖Z‖ := by
        intro Z
        have : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_coeFn P Z
        rw [cvar_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_apply,
          expectedShortfall_apply]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1α_pos.le)
        have hq_abs : IntegrableOn (fun u ↦ |(P.map Z).quantile u|) (Ioo (0 : ℝ) 1) :=
          (integrableOn_quantile_Ioo P Z).abs
        calc ∫ u in Ioo α 1, (P.map Z).quantile u
            ≤ ∫ u in Ioo α 1, |(P.map Z).quantile u| :=
              setIntegral_mono_on ((integrableOn_quantile_Ioo P Z).mono_set
                (Ioo_subset_Ioo hα.1.le le_rfl))
                (hq_abs.mono_set (Ioo_subset_Ioo hα.1.le le_rfl))
                measurableSet_Ioo fun u _ ↦ le_abs_self _
          _ ≤ ∫ u in Ioo (0 : ℝ) 1, |(P.map Z).quantile u| :=
              setIntegral_mono_set hq_abs
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Eventually.of_forall (Ioo_subset_Ioo hα.1.le le_rfl))
          _ = ∫ y, |y| ∂(P.map Z) := by
              have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ |y|)
                  ((volume.restrict (Ioo (0 : ℝ) 1)).map (P.map Z).quantile) :=
                continuous_abs.aestronglyMeasurable
              conv_rhs => rw [← (P.map Z).map_quantile_volume_Ioo]
              exact (integral_map (P.map Z).measurable_quantile.aemeasurable hmeas).symm
          _ = ‖Z‖ := by
              rw [L1.norm_eq_integral_norm]
              have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ |y|) (P.map Z) :=
                continuous_abs.aestronglyMeasurable
              rw [integral_map (L1.aemeasurable_coeFn Z) hmeas]
              simp [Real.norm_eq_abs]
      have h1 : cvar P α X - cvar P α Y ≤ (1 - α)⁻¹ * ‖X - Y‖ := by
        have hsub : X = Y + (X - Y) := (add_sub_cancel Y X).symm
        have hle1 : cvar P α X ≤ cvar P α Y + cvar P α (X - Y) := by
          rw [cvar_apply, cvar_apply, cvar_apply]
          conv_lhs => rw [hsub]
          exact hcoh.map_add_le Y (X - Y)
        linarith [hbound (X - Y)]
      have h2 : cvar P α Y - cvar P α X ≤ (1 - α)⁻¹ * ‖X - Y‖ := by
        have hsub : Y = X + (Y - X) := (add_sub_cancel X Y).symm
        have hle2 : cvar P α Y ≤ cvar P α X + cvar P α (Y - X) := by
          rw [cvar_apply, cvar_apply, cvar_apply]
          conv_lhs => rw [hsub]
          exact hcoh.map_add_le X (Y - X)
        have hb2 := hbound (Y - X)
        rw [norm_sub_rev] at hb2
        linarith
      rw [Real.dist_eq, quantileRisk_apply, quantileRisk_apply, abs_lt]
      rw [dist_eq_norm, norm_sub_rev] at hdist
      have hmul : (1 - α)⁻¹ * ‖X - Y‖ < ε := by
        rw [inv_mul_lt_iff₀ h1α_pos]
        linarith
      exact ⟨by linarith, by linarith⟩
    · rw [quantileRisk_def, cvar_def]
      exact (isConvexRiskMeasure_l1ExpectedShortfall (P := P) hα).convexOn
    · intro C
      rw [quantileRisk_apply, cvar_apply]
      have hc : l1Const P C = C • Lp.const 1 P (1 : ℝ) := by
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_const 1 P C, Lp.coeFn_smul C (Lp.const 1 P (1 : ℝ)),
          Lp.coeFn_const 1 P (1 : ℝ)] with ω h1 h2 h3
        rw [l1Const_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3,
          Function.const_apply, Function.const_apply, mul_one]
      rw [hc]
      exact hcoh.map_smul_unit C
    · intro X hX
      let x₀ := varLower P α X
      have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
      have hx₀ : x₀ ∈ varInterval P α X := by
        rw [mem_varInterval_iff]
        dsimp only [x₀]
        rw [varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply, varUpper_apply]
        exact ⟨le_rfl, (P.map X).quantile_le_upperQuantile hα.1 hα.2⟩
      have hmin := (isMinOn_ruObj_iff_mem_varInterval P hα X x₀).mpr hx₀
      have hglb := cvar_eq_iInf_ruObj P hα X
      have heq : cvar P α X = x₀ + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P x₀) :=
        le_antisymm (hglb.1 ⟨x₀, rfl⟩)
          (hglb.2 (by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.mp hmin y))
      have hne : X - l1Const P x₀ ≠ 0 := sub_ne_zero.mpr (hX x₀)
      have herr := hE_props.2.2.2 (X - l1Const P x₀) hne
      rw [hid] at herr
      rw [quantileRisk_apply]
      linarith
  have hR_props := (isRegularRisk_iff P).mp hR_reg
  have hD_reg : IsRegularDeviation P (quantileDeviation P α) := by
    rw [isRegularDeviation_iff]
    have hD_eq : quantileDeviation P α = fun X : Lp ℝ 1 P ↦ quantileRisk P α X - l1Mean P X :=
      funext fun X ↦ by simp [quantileDeviation_apply, quantileRisk_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hD_eq]
      exact hR_props.1.sub (lipschitzWith_l1Mean P).continuous
    · rw [hD_eq]
      refine hR_props.2.1.add ⟨convex_univ, fun X _ Y _ a b _ _ _ ↦ ?_⟩
      simp only [l1Mean_add, l1Mean_smul]
      ring_nf
      exact le_rfl
    · intro C
      rw [quantileDeviation_apply, ← quantileRisk_apply, hR_props.2.2.1 C, l1Mean_l1Const, sub_self]
    · intro X hX
      rw [quantileDeviation_apply, ← quantileRisk_apply]
      linarith [hR_props.2.2.2 X hX]
  rw [isRegularRiskQuadrangle_iff]
  exact ⟨hR_reg, hD_reg, hV_reg, hE_reg, hquad⟩

/-- **Quantile Quadrangle Coherence** (`\label{diag 2}`, Example 2.1): for `α ∈ (0, 1)`, the
Quantile Quadrangle is a coherent risk quadrangle. -/
theorem isCoherentRiskQuadrangle_quantile [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsCoherentRiskQuadrangle P (quantileRisk P α) (quantileDeviation P α)
      (quantileRegret P α) (quantileError P α) (quantileStatistic P α) := by
  rw [isCoherentRiskQuadrangle_iff]
  refine ⟨((isRegularRiskQuadrangle_iff P).mp (isRegularRiskQuadrangle_quantile P hα)).2.2.2.2, ?_⟩
  rw [l1Const_def, quantileRisk_def, cvar_def]
  exact isCoherentRiskMeasure_l1ExpectedShortfall (P := P) hα

/-! ### Theorem 2.2: Dual CVaR Optimization Formula and Superexpectation Conjugate -/

/-- **Dual CVaR Inequality**: for all `X ∈ Lp ℝ 1 P`, `x ∈ ℝ`, and
`α ∈ [0, 1]`, `α * x + (1 - α) * CVaR_α(X) ≤ E_X(x)`. -/
theorem superExp_le_add_cvarScaled [IsProbabilityMeasure P]
    (X : Lp ℝ 1 P) (x : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    α * x + cvarScaled P α X ≤ superExp P X x := by
  have hint1 : 0 ≤ ∫ u in Ioo (0 : ℝ) α, max ((P.map X).quantile u - x) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  have hint2 : 0 ≤ ∫ u in Ioo α 1, max (x - (P.map X).quantile u) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  linarith [superExp_sub_dual_eq_setIntegrals P X x hα]

/-- **Dual CVaR Attainment**: if `α ∈ [ℙ(X < x), ℙ(X ≤ x)]`, then
`E_X(x) = α * x + (1 - α) * CVaR_α(X)`. -/
theorem superExp_eq_add_cvarScaled_of_mem_Icc [IsProbabilityMeasure P]
    (X : Lp ℝ 1 P) (x α : ℝ)
    (hα : α ∈ Icc (P.real {ω | X ω < x}) (P.real {ω | X ω ≤ x})) :
    superExp P X x = α * x + cvarScaled P α X := by
  have hα01 : α ∈ Icc (0 : ℝ) 1 := by
    refine ⟨measureReal_nonneg.trans hα.1, hα.2.trans ?_⟩
    rw [← probReal_univ (μ := P)]
    exact measureReal_mono (subset_univ _)
  have hae1 : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) α)), (P.map X).quantile u ≤ x :=
    (ae_quantile_le_iff_le_cdf P X x hα01).mpr hα.2
  have hae2 : ∀ᵐ u ∂(volume.restrict (Ioo α 1)), x ≤ (P.map X).quantile u :=
    (ae_le_quantile_iff_measureReal_Iio_le P X x hα01).mpr hα.1
  have hint1 : ∫ u in Ioo (0 : ℝ) α, max ((P.map X).quantile u - x) 0 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_imp_of_ae_restrict hae1] with u hu hmem
    simp [max_eq_right (sub_nonpos.mpr (hu hmem))]
  have hint2 : ∫ u in Ioo α 1, max (x - (P.map X).quantile u) 0 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_imp_of_ae_restrict hae2] with u hu hmem
    simp [max_eq_right (sub_nonpos.mpr (hu hmem))]
  linarith [superExp_sub_dual_eq_setIntegrals P X x hα01]

/-- **Dual CVaR Optimization Formula**: for `X ∈ Lp ℝ 1 P` and `x ∈ ℝ`,
`E_X(x)` is the maximum over `α ∈ [0, 1]` of `α * x + (1 - α) * CVaR_α(X)`. -/
theorem isGreatest_superExp_dual [IsProbabilityMeasure P] (X : Lp ℝ 1 P) (x : ℝ) :
    IsGreatest ((fun α : ℝ ↦ α * x + cvarScaled P α X) '' Icc (0 : ℝ) 1)
      (superExp P X x) := by
  let α₀ := P.real {ω | X ω ≤ x}
  have hα₀_mem : α₀ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨measureReal_nonneg, ?_⟩
    rw [← probReal_univ (μ := P)]
    exact measureReal_mono (subset_univ _)
  have hle : P.real {ω | X ω < x} ≤ α₀ :=
    measureReal_mono fun _ hω ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω))
  refine ⟨⟨α₀, hα₀_mem, (superExp_eq_add_cvarScaled_of_mem_Icc P X x α₀ ⟨hle, le_rfl⟩).symm⟩, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact superExp_le_add_cvarScaled P X x hα

/-- **Dual CVaR Maximizer Characterization**: for `α ∈ [0, 1]`,
`E_X(x) = α * x + (1 - α) * CVaR_α(X)` if and only if `α ∈ [ℙ(X < x), ℙ(X ≤ x)]`. -/
theorem mem_Icc_real_iff_superExp_eq [IsProbabilityMeasure P]
    (X : Lp ℝ 1 P) (x : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    superExp P X x = α * x + cvarScaled P α X ↔
      α ∈ Icc (P.real {ω | X ω < x}) (P.real {ω | X ω ≤ x}) := by
  refine ⟨fun heq ↦ ?_, superExp_eq_add_cvarScaled_of_mem_Icc P X x α⟩
  let q := (P.map X).quantile
  have hmax : IntegrableOn (fun u ↦ max (q u - x) 0) (Ioo (0 : ℝ) 1) :=
    integrableOn_max_quantile_sub P X x
  have hmin : IntegrableOn (fun u ↦ max (x - q u) 0) (Ioo (0 : ℝ) 1) :=
    integrableOn_max_sub_quantile P X x
  have hsub1 : Ioo (0 : ℝ) α ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hα.2
  have hsub2 : Ioo α 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hα.1 le_rfl
  have hint1_nonneg : 0 ≤ ∫ u in Ioo (0 : ℝ) α, max (q u - x) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  have hint2_nonneg : 0 ≤ ∫ u in Ioo α 1, max (x - q u) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  have hsum_zero :
      (∫ u in Ioo (0 : ℝ) α, max (q u - x) 0) + (∫ u in Ioo α 1, max (x - q u) 0) = 0 := by
    linarith [superExp_sub_dual_eq_setIntegrals P X x hα]
  have hint1 : ∫ u in Ioo (0 : ℝ) α, max (q u - x) 0 = 0 := by linarith
  have hint2 : ∫ u in Ioo α 1, max (x - q u) 0 = 0 := by linarith
  have hae1 : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) α)), q u ≤ x := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun u ↦ le_max_right (q u - x) (0 : ℝ))
      (hmax.mono_set hsub1)).mp hint1
    filter_upwards [h0] with u hu
    exact sub_nonpos.mp ((max_eq_right_iff (a := q u - x) (b := (0 : ℝ))).mp hu)
  have hae2 : ∀ᵐ u ∂(volume.restrict (Ioo α 1)), x ≤ q u := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun u ↦ le_max_right (x - q u) (0 : ℝ))
      (hmin.mono_set hsub2)).mp hint2
    filter_upwards [h0] with u hu
    exact sub_nonpos.mp ((max_eq_right_iff (a := x - q u) (b := (0 : ℝ))).mp hu)
  exact ⟨(ae_le_quantile_iff_measureReal_Iio_le P X x hα).mp hae2,
    (ae_quantile_le_iff_le_cdf P X x hα).mp hae1⟩

/-- **Fenchel–Legendre Transform of Superexpectation**: for `X ∈ Lp ℝ 1 P`,
`E_X*(α) = -(1 - α) * CVaR_α(X)` for `α ∈ [0, 1]` and `⊤` otherwise. -/
theorem fenchelTransform_superExp [IsProbabilityMeasure P] (X : Lp ℝ 1 P) (α : ℝ) :
    fenchelTransform (fun x : ℝ ↦ (superExp P X x : EReal)) α =
      if α ∈ Icc (0 : ℝ) 1 then ((-cvarScaled P α X : ℝ) : EReal) else ⊤ := by
  rw [fenchelTransform_apply]
  have hterm : ∀ x : ℝ, (((x * α : ℝ) : EReal) - (superExp P X x : EReal)) =
      (((x * α - superExp P X x : ℝ)) : EReal) := fun x ↦ by
    rw [EReal.coe_sub]
  simp_rw [hterm]
  split_ifs with hα
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun x ↦ ?_
      rw [EReal.coe_le_coe_iff]
      linarith [superExp_le_add_cvarScaled P X x hα]
    · rcases eq_or_lt_of_le hα.1 with rfl | hα0
      · rw [cvarScaled_zero]
        have ht : Tendsto (fun n : ℕ ↦ (-(n : ℝ)) * 0 - superExp P X (-(n : ℝ)))
            atTop (nhds (-l1Mean P X)) := by
          have hfn : ∀ n : ℕ, (-(n : ℝ)) * 0 - superExp P X (-(n : ℝ)) =
              -(∫ ω, max (X ω) (-(n : ℝ)) ∂P) := by
            intro n
            have hae : (fun ω ↦ posPart ((X - l1Const P (-(n : ℝ))) ω)) =ᵐ[P]
                fun ω ↦ max (X ω) (-(n : ℝ)) + (n : ℝ) := by
              filter_upwards [Lp.coeFn_sub X (l1Const P (-(n : ℝ))),
                Lp.coeFn_const 1 P (-(n : ℝ))] with ω hsub hconst
              simp only [Function.const_apply] at hconst
              rw [hsub, Pi.sub_apply, l1Const_apply, hconst, posPart_apply]
              rcases le_total (X ω) (-(n : ℝ)) with hle | hge
              · rw [max_eq_left (by linarith), max_eq_right hle]; ring
              · rw [max_eq_right (by linarith), max_eq_left hge]; ring
            have hint_const : Integrable (fun _ : Ω ↦ (n : ℝ)) P := integrable_const (n : ℝ)
            have hint_neg_const : Integrable (fun _ : Ω ↦ -(n : ℝ)) P :=
              integrable_const (-(n : ℝ))
            have hint_max : Integrable (fun ω ↦ max (X ω) (-(n : ℝ))) P :=
              (L1.integrable_coeFn X).sup hint_neg_const
            rw [superExp_apply, l1PosPartMean_apply, integral_congr_ae hae,
              integral_add hint_max hint_const, integral_const, probReal_univ, one_smul]
            ring
          simp_rw [hfn]
          refine Filter.Tendsto.neg ?_
          rw [l1Mean_apply]
          refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X ω‖)
            (fun n ↦ ((L1.aemeasurable_coeFn X).aestronglyMeasurable).sup
              aestronglyMeasurable_const)
            (L1.integrable_coeFn X).norm
            (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
            constructor
            · exact le_trans (neg_abs_le (X ω)) (le_max_left _ _)
            · exact max_le (le_abs_self _) (by linarith [abs_nonneg (X ω)])
          · refine tendsto_nhds_of_eventually_eq ?_
            obtain ⟨N, hN⟩ := exists_nat_ge (-X ω)
            filter_upwards [eventually_ge_atTop N] with n hn
            have hle : -(n : ℝ) ≤ X ω := by
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith
            exact max_eq_left hle
        rw [EReal.coe_neg]
        refine le_of_forall_lt fun z hz ↦ ?_
        rcases eq_bot_or_bot_lt z with rfl | hbot
        · exact (EReal.bot_lt_coe _).trans_le
            (le_iSup (fun x : ℝ ↦ (((x * 0 - superExp P X x : ℝ)) : EReal)) 0)
        · have hz_top : z < ⊤ := hz.trans_le le_top
          lift z to ℝ using ⟨hz_top.ne, hbot.ne'⟩
          rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at hz
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).1 z hz)
          exact (EReal.coe_lt_coe_iff.mpr (hN N le_rfl)).trans_le
            (le_iSup (fun x : ℝ ↦ (((x * 0 - superExp P X x : ℝ)) : EReal)) (-(N : ℝ)))
      · rcases eq_or_lt_of_le hα.2 with rfl | hα1
        · rw [cvarScaled_one, neg_zero, EReal.coe_zero]
          have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * 1 - superExp P X (n : ℝ))
              atTop (nhds 0) := by
            have hfn : ∀ n : ℕ, (n : ℝ) * 1 - superExp P X (n : ℝ) =
                -(∫ ω, posPart (X ω - (n : ℝ)) ∂P) := by
              intro n
              have hae : (fun ω ↦ posPart ((X - l1Const P (n : ℝ)) ω)) =ᵐ[P]
                  fun ω ↦ posPart (X ω - (n : ℝ)) := by
                filter_upwards [Lp.coeFn_sub X (l1Const P (n : ℝ)),
                  Lp.coeFn_const 1 P (n : ℝ)] with ω hsub hconst
                simp only [Function.const_apply] at hconst
                rw [hsub, Pi.sub_apply, l1Const_apply, hconst]
              rw [superExp_apply, l1PosPartMean_apply, integral_congr_ae hae]
              ring
            simp_rw [hfn]
            rw [← neg_zero]
            refine Filter.Tendsto.neg ?_
            have hzero : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P := by simp
            rw [hzero]
            refine tendsto_integral_of_dominated_convergence (fun ω ↦ posPart (X ω))
              (fun n ↦ (integrable_posPart_of_integrable P
                ((L1.integrable_coeFn X).sub (integrable_const (n : ℝ)))).aestronglyMeasurable)
              (integrable_posPart_coeFn P X)
              (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
              (Filter.Eventually.of_forall fun ω ↦ ?_)
            · rw [Real.norm_of_nonneg (posPart_nonneg _), posPart_apply, posPart_apply]
              exact max_le_max_left 0 (sub_le_self _ (Nat.cast_nonneg n))
            · refine tendsto_nhds_of_eventually_eq ?_
              obtain ⟨N, hN⟩ := exists_nat_ge (X ω)
              filter_upwards [eventually_ge_atTop N] with n hn
              have hle : X ω - (n : ℝ) ≤ 0 := by
                have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                linarith
              rw [posPart_apply]
              exact max_eq_left hle
          refine le_of_forall_lt fun z hz ↦ ?_
          rcases eq_bot_or_bot_lt z with rfl | hbot
          · exact (EReal.bot_lt_coe _).trans_le
              (le_iSup (fun x : ℝ ↦ (((x * 1 - superExp P X x : ℝ)) : EReal)) 0)
          · have hz_top : z < ⊤ := hz.trans_le le_top
            lift z to ℝ using ⟨hz_top.ne, hbot.ne'⟩
            rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hz
            obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).1 z hz)
            exact (EReal.coe_lt_coe_iff.mpr (hN N le_rfl)).trans_le
              (le_iSup (fun x : ℝ ↦ (((x * 1 - superExp P X x : ℝ)) : EReal)) (N : ℝ))
        · let x₀ := varLower P α X
          have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_coeFn P X
          have hmap_lt : (P.map X).real (Iio x₀) = P.real {ω | X ω < x₀} := by
            simp only [Measure.real]
            rw [Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn X) measurableSet_Iio]
            rfl
          have hmem_Icc : α ∈ Icc (P.real {ω | X ω < x₀}) (P.real {ω | X ω ≤ x₀}) := by
            refine ⟨?_, ?_⟩
            · rw [← hmap_lt]
              dsimp only [x₀]
              rw [varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply]
              exact (P.map X).measureReal_Iio_quantile_le hα0
            · change α ≤ P.real (X ⁻¹' Iic x₀)
              rw [← Measure.cdf_map P X (L1.aemeasurable_coeFn X) x₀]
              dsimp only [x₀]
              rw [varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply]
              exact (P.map X).le_cdf_quantile hα1
          have heq := superExp_eq_add_cvarScaled_of_mem_Icc P X x₀ α hmem_Icc
          have hval : x₀ * α - superExp P X x₀ = -cvarScaled P α X := by linarith
          rw [← hval]
          exact le_iSup (fun x : ℝ ↦ (((x * α - superExp P X x : ℝ)) : EReal)) x₀
  · rw [mem_Icc, not_and_or, not_le, not_le] at hα
    rw [eq_top_iff]
    refine le_of_forall_lt fun z hz ↦ ?_
    rcases eq_bot_or_bot_lt z with rfl | hbot
    · exact (EReal.bot_lt_coe _).trans_le
        (le_iSup (fun x : ℝ ↦ (((x * α - superExp P X x : ℝ)) : EReal)) 0)
    lift z to ℝ using ⟨hz.ne, hbot.ne'⟩
    rcases hα with hneg | hgt1
    · have hslope : 0 < -α := neg_pos.mpr hneg
      obtain ⟨N, hN⟩ := exists_nat_ge ((z + l1PosPartMean P X + 1) / (-α))
      let x₀ : ℝ := -(N : ℝ)
      have hpos_le : l1PosPartMean P (X - l1Const P x₀) ≤ l1PosPartMean P X + (N : ℝ) := by
        have hconst_pos : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
        calc l1PosPartMean P (X - l1Const P x₀)
            = l1PosPartMean P (X + l1Const P (N : ℝ)) := by
              congr 1
              rw [Lp.ext_iff]
              filter_upwards [Lp.coeFn_sub X (l1Const P x₀),
                Lp.coeFn_add X (l1Const P (N : ℝ)),
                Lp.coeFn_const 1 P x₀, Lp.coeFn_const 1 P (N : ℝ)] with ω h1 h2 h3 h4
              simp only [Function.const_apply] at h3 h4
              rw [h1, Pi.sub_apply, l1Const_apply, h3, h2, Pi.add_apply, l1Const_apply, h4]
              dsimp only [x₀]
              ring
          _ ≤ l1PosPartMean P X + l1PosPartMean P (l1Const P (N : ℝ)) :=
              l1PosPartMean_add_le P X (l1Const P (N : ℝ))
          _ = l1PosPartMean P X + (N : ℝ) := by
              congr 1
              rw [l1PosPartMean_apply]
              have hae : (fun ω ↦ posPart ((l1Const P (N : ℝ)) ω)) =ᵐ[P] fun _ ↦ (N : ℝ) := by
                filter_upwards [Lp.coeFn_const 1 P (N : ℝ)] with ω hω
                simp only [Function.const_apply] at hω
                rw [l1Const_apply, hω, posPart_apply, max_eq_right hconst_pos]
              rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
      have hbound : z < x₀ * α - superExp P X x₀ := by
        have hN_mul : z + l1PosPartMean P X + 1 ≤ (N : ℝ) * (-α) :=
          (div_le_iff₀ hslope).mp hN
        rw [superExp_apply]
        dsimp only [x₀]
        linarith
      exact (EReal.coe_lt_coe_iff.mpr hbound).trans_le
        (le_iSup (fun x : ℝ ↦ (((x * α - superExp P X x : ℝ)) : EReal)) x₀)
    · have hslope : 0 < α - 1 := sub_pos.mpr hgt1
      obtain ⟨N, hN⟩ := exists_nat_ge ((z + l1PosPartMean P X + 1) / (α - 1))
      let x₀ : ℝ := N
      have hpos_le : l1PosPartMean P (X - l1Const P x₀) ≤ l1PosPartMean P X := by
        rw [l1PosPartMean_apply, l1PosPartMean_apply]
        refine integral_mono_ae (integrable_posPart_coeFn P (X - l1Const P x₀))
          (integrable_posPart_coeFn P X) ?_
        filter_upwards [Lp.coeFn_sub X (l1Const P x₀), Lp.coeFn_const 1 P x₀] with ω h1 h2
        simp only [Function.const_apply] at h2
        rw [h1, Pi.sub_apply, l1Const_apply, h2, posPart_apply, posPart_apply]
        exact max_le_max_left 0 (sub_le_self _ (Nat.cast_nonneg N))
      have hbound : z < x₀ * α - superExp P X x₀ := by
        have hN_mul : z + l1PosPartMean P X + 1 ≤ (N : ℝ) * (α - 1) :=
          (div_le_iff₀ hslope).mp hN
        rw [superExp_apply]
        dsimp only [x₀]
        linarith
      exact (EReal.coe_lt_coe_iff.mpr hbound).trans_le
        (le_iSup (fun x : ℝ ↦ (((x * α - superExp P X x : ℝ)) : EReal)) x₀)

end Papers.arxiv_2603_26901
