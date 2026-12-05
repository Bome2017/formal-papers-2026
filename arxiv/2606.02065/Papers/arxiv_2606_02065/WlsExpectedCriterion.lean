module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.CellPairBounds
public import Papers.arxiv_2606_02065.OverparameterizationGeometry

import Mathlib.MeasureTheory.Integral.Prod

/-! # Poisson-Laguerre Regularity Summary and Expected Criterion Function (Sections 2 & 4.1)

Formalization of the combined Poisson–Laguerre regularity and general-position theorem
(`main.tex:215–222`) and Lemma 3 (`criterion_function_expected_value_lemma`, `main.tex:358–363`)
of `arXiv:2606.02065v1`, proved under standard Lean axioms:
- `ae_isRegularSiteSet`, `ae_isBounded_laguerreCell_all`, `ae_isRegular_and_isGeneralPosition`,
  and `isGeneralPositionSiteSet_iff_fst` (`main.tex:215–222`),
- `integrable_critFun` and `criterion_function_expected_value_lemma` (`Lemma 3`, `main.tex:358`).
-/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace ENNReal Topology BigOperators
open Filter MeasureTheory Set TauCeti.Probability

namespace Papers.arxiv_2606_02065

section RegularityAndGeneralPositionSummary

/-- Almost surely a Poisson point process `N` on `ℝ^d × (0, ∞)` (`1 ≤ d`) with intensity
`volume.prod Fmeas` (`Fmeas (Iic 0) = 0`, `Fmeas (Ioi 0) ≠ 0`) satisfies `IsRegularSiteSet`. -/
theorem ae_isRegularSiteSet {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, IsRegularSiteSet (N ω).support := by
  filter_upwards [ae_convexHull_fst_support_eq_univ hFpos hN,
    ae_locallyFinite_power_support hF0 hN] with ω h1 h2
  rw [isRegularSiteSet_iff]
  exact ⟨h1, h2⟩

/-- Almost surely every Laguerre cell `Metric.laguerreCell (N ω).support p` (for all
`p : ℝ^d × ℝ`) is bounded when `1 ≤ d` and `Fmeas` is nontrivial on `(0, ∞)`. -/
theorem ae_isBounded_laguerreCell_all {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
      Bornology.IsBounded (Metric.laguerreCell (N ω).support p) := by
  filter_upwards [ae_isRegularSiteSet hF0 hFpos hN] with ω hreg p
  exact isBounded_laguerreCell_of_isRegularSiteSet hreg p

/-- Almost surely a Poisson point process `N` on `ℝ^d × (0, ∞)` (`2 ≤ d`) with intensity
`volume.prod Fmeas` (`Fmeas (Iic 0) = 0`, `Fmeas (Ioi 0) ≠ 0`) satisfies both the regularity
conditions (`IsRegularSiteSet`) and general position (`IsGeneralPositionSiteSet d`)
(`main.tex:222`). -/
theorem ae_isRegular_and_isGeneralPosition {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2 ≤ d)
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas)) :
    ∀ᵐ ω ∂P, IsRegularSiteSet (N ω).support ∧ IsGeneralPositionSiteSet d (N ω).support := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [ae_isRegularSiteSet hF0 hFpos hN,
    ae_no_affine_dependent_support hd hN, ae_no_equal_power_support hN] with ω hreg h3 h4
  rw [isGeneralPositionSiteSet_iff]
  exact ⟨hreg, ⟨h3, h4⟩⟩

/-- When `Prod.fst` is injective on `S`, `IsGeneralPositionSiteSet d S` is equivalent to the
spatial-image formulation (`main.tex:215–219`). -/
theorem isGeneralPositionSiteSet_iff_fst {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hinj : Set.InjOn Prod.fst S) :
    IsGeneralPositionSiteSet d S ↔
      (∀ k ∈ Set.Icc 2 d, ∀ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        Module.finrank ℝ V.direction ≤ k - 1 →
        ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
          ↑T ⊆ Prod.fst '' S → (∀ x ∈ T, x ∈ V) → T.card ≤ k) ∧
      (∀ (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) (T : Finset (EuclideanSpace ℝ (Fin d) × ℝ)),
        ↑T ⊆ S → (∀ p ∈ T, Metric.laguerreWeightPower y p = t) → T.card ≤ d + 1) := by
  classical
  rw [isGeneralPositionSiteSet_iff]
  refine and_congr_left' (forall₂_congr fun k _ ↦ forall₂_congr fun V _ ↦ ?_)
  constructor
  · intro h T hTS hTV
    have hex : ∀ x : T, ∃ p ∈ S, p.1 = x.1 := fun x ↦ hTS x.2
    choose f hfS hffst using hex
    let T' : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := Finset.univ.image f
    have hT'S : ↑T' ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨x, _, rfl⟩
      exact hfS x
    have hT'V : ∀ p ∈ T', p.1 ∈ V := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rw [hffst x]
      exact hTV x.1 x.2
    have hfinj : Function.Injective f := fun x y hxy ↦
      Subtype.ext ((hffst x).symm.trans ((congrArg Prod.fst hxy).trans (hffst y)))
    have hcard : T.card = T'.card := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe]
    exact hcard ▸ h T' hT'S hT'V
  · intro h T hTS hTV
    have hcard : T.card = (T.image Prod.fst).card :=
      (Finset.card_image_of_injOn (hinj.mono hTS)).symm
    rw [hcard]
    refine h (T.image Prod.fst) ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, hp, rfl⟩
      exact ⟨p, hTS hp, rfl⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact hTV p hp

end RegularityAndGeneralPositionSummary

section LemmaThreeExpectedCriterion

/-- `ℝ≥0∞`-valued single-cell squared-error integrand for the WLS criterion function. -/
@[expose] def critKernelENN {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ y in Metric.laguerreCell μ.support p,
    ENNReal.ofReal (‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2)

/-- Definitional equality for `critKernelENN`. -/
lemma critKernelENN_def {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    critKernelENN lam0 c0 lam c p μ =
      ∫⁻ y in Metric.laguerreCell μ.support p,
        ENNReal.ofReal (‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) := rfl

private lemma measurable_critKernelENN {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      critKernelENN lam0 c0 lam c q.1 q.2 := by
  let S : Set ((EuclideanSpace ℝ (Fin d) × ℝ) ×
      Measure (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
    {t | t.2.2 ∈ Metric.laguerreCell t.2.1.support t.1}
  have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
    (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  let F : ((EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ×
      EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun t ↦ S.indicator
      (fun r ↦ ENNReal.ofReal (‖lam • (lam0⁻¹ • r.1.1 - lam0⁻¹ • c0) + c - r.2.2‖ ^ 2))
      (t.1.1, t.1.2, t.2)
  have hF_m : Measurable F := by
    refine Measurable.indicator ?_ (hS.preimage
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    fun_prop
  have heq : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      critKernelENN lam0 c0 lam c q.1 q.2) = fun q ↦ ∫⁻ y, F (q, y) := by
    ext1 q
    rw [critKernelENN_def,
      ← lintegral_indicator (Metric.measurableSet_laguerreCell q.2.support q.1)]
    congr 1 with y
  rw [heq]
  exact hF_m.lintegral_prod_right'

private lemma critKernelENN_add_dirac_self {d : ℕ} (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    critKernelENN lam0 c0 lam c p (μ + Measure.dirac p) = critKernelENN lam0 c0 lam c p μ := by
  simp only [critKernelENN_def, laguerreCell_support_add_dirac, Metric.laguerreCell_insert_self]

private lemma crit_vec_sub_eq {d : ℕ} (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c x y : EuclideanSpace ℝ (Fin d)) :
    lam • (lam0⁻¹ • x - lam0⁻¹ • c0) + c - y =
      ((lam / lam0 - 1) • x + c - (lam / lam0) • c0) - (y - x) := by
  simp only [div_eq_mul_inv, sub_smul, smul_sub, smul_smul, one_smul]
  abel

private lemma ofReal_critKernel_eq_of_isBounded {d : ℕ} (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hbd : Bornology.IsBounded (Metric.laguerreCell μ.support p)) :
    ENNReal.ofReal (∫ y in Metric.laguerreCell μ.support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) =
      critKernelENN lam0 c0 lam c p μ := by
  obtain ⟨R, hR⟩ := hbd.subset_closedBall 0
  have hint : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2)
      (Metric.laguerreCell μ.support p) volume :=
    ((continuousOn_const.sub continuousOn_id).norm.pow 2).integrableOn_compact
      (isCompact_closedBall 0 R) |>.mono_set hR
  rw [critKernelENN_def]
  exact ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)

/-- Mecke formula evaluation and finiteness for the `ℝ≥0∞` criterion kernel. -/
lemma lintegral_critKernelENN_mecke {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ ω, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
        critKernelENN lam0 c0 lam c p (N ω) ∂N ω ∂P) =
      (∫⁻ x in W, ∫⁻ u : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ‖((lam / lam0 - 1) • x + c - (lam / lam0) • c0) - u‖ ^ 2 *
          pFENN d Fmeas u ∂volume ∂volume) ∧
    (∫⁻ ω, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
        critKernelENN lam0 c0 lam c p (N ω) ∂N ω ∂P) < ∞ := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let B := W ×ˢ Set.Ioi (0 : ℝ)
  have hB : MeasurableSet B := hWm.prod measurableSet_Ioi
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (lam / lam0 - 1) • x + c - (lam / lam0) • c0
  let g : (EuclideanSpace ℝ (Fin d) × ℝ) × Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ :=
    (B ×ˢ (univ : Set _)).indicator (fun q ↦ critKernelENN lam0 c0 lam c q.1 q.2)
  have hg : Measurable g :=
    (measurable_critKernelENN lam0 c0 lam c).indicator (hB.prod MeasurableSet.univ)
  have hrew : (∫⁻ ω, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
        critKernelENN lam0 c0 lam c p (N ω) ∂N ω ∂P) =
      ∫⁻ ω, ∫⁻ p, g (p, N ω) ∂N ω ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_indicator hB]
    exact lintegral_congr fun p ↦ by by_cases hp : p ∈ B <;> simp [g, B, hp]
  have hinner (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      ∫⁻ ω, g (p, N ω + Measure.dirac p) ∂P =
        B.indicator (fun q ↦ ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ‖a q.1 - u‖ ^ 2 * radialPhi d Fmeas q.2 ‖u‖) p := by
    by_cases hp : p ∈ B
    · simp only [g, indicator_of_mem (mk_mem_prod hp (mem_univ _)), indicator_of_mem hp,
        critKernelENN_add_dirac_self]
      let S : Set (Ω × EuclideanSpace ℝ (Fin d)) :=
        {q | q.2 ∈ Metric.laguerreCell (N q.1).support p}
      have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support_pair p).preimage
        ((hN.measurable.comp measurable_fst).prodMk measurable_snd)
      let F : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        S.indicator fun q ↦ ENNReal.ofReal (‖a p.1 - (q.2 - p.1)‖ ^ 2)
      have hF_m : Measurable F := (by fun_prop : Measurable fun q : Ω × _ ↦
        ENNReal.ofReal (‖a p.1 - (q.2 - p.1)‖ ^ 2)).indicator hS
      have hω_eq (ω : Ω) : critKernelENN lam0 c0 lam c p (N ω) = ∫⁻ y, F (ω, y) := by
        rw [critKernelENN_def,
          ← lintegral_indicator (Metric.measurableSet_laguerreCell (N ω).support p)]
        refine lintegral_congr fun y ↦ ?_
        dsimp only [F]
        by_cases hy : y ∈ Metric.laguerreCell (N ω).support p
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show (ω, y) ∈ S from hy),
            crit_vec_sub_eq lam0]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show (ω, y) ∉ S from hy)]
      simp_rw [hω_eq]
      rw [lintegral_lintegral_swap (f := fun ω y ↦ F (ω, y)) hF_m.aemeasurable]
      have hy_eq (y : EuclideanSpace ℝ (Fin d)) :
          ∫⁻ ω, F (ω, y) ∂P =
            ENNReal.ofReal ‖a p.1 - (y - p.1)‖ ^ 2 *
              P {ω | y ∈ Metric.laguerreCell (N ω).support p} := by
        let T : Set Ω := {ω | y ∈ Metric.laguerreCell (N ω).support p}
        have h1 : (fun ω ↦ F (ω, y)) =
            fun ω ↦ T.indicator (fun _ ↦ ENNReal.ofReal ‖a p.1 - (y - p.1)‖ ^ 2) ω := by
          ext ω
          dsimp only [F]
          by_cases hy : y ∈ Metric.laguerreCell (N ω).support p
          · rw [Set.indicator_of_mem (show (ω, y) ∈ S from hy),
              Set.indicator_of_mem (show ω ∈ T from hy), ENNReal.ofReal_pow (norm_nonneg _)]
          · rw [Set.indicator_of_notMem (show (ω, y) ∉ S from hy),
              Set.indicator_of_notMem (show ω ∉ T from hy)]
        have hm_set : MeasurableSet T := hS.preimage measurable_prodMk_right
        rw [h1, lintegral_indicator hm_set, lintegral_const, Measure.restrict_apply_univ, mul_comm]
      simp_rw [hy_eq]
      rw [← (measurePreserving_add_left
        (volume : Measure (EuclideanSpace ℝ (Fin d))) p.1).lintegral_comp_emb
        (MeasurableEquiv.addLeft p.1).measurableEmbedding]
      refine lintegral_congr fun u ↦ ?_
      simp only [add_sub_cancel_left]
      rw [ennreal_point_inclusion_probability hF0 hN p.1 u p.2, radialPhi_def, kernInt_def]
    · simp [g, hp]
  have hPhi_m : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      radialPhi d Fmeas q.1 ‖q.2‖ :=
    measurable_radialPhi_of d Fmeas measurable_fst (measurable_norm.comp measurable_snd)
  have houter_eq : (∫⁻ ω, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
        critKernelENN lam0 c0 lam c p (N ω) ∂N ω ∂P) =
      ∫⁻ x in W, ∫⁻ u : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ‖a x - u‖ ^ 2 * pFENN d Fmeas u ∂volume ∂volume := by
    rw [hrew, hN.lintegral_mecke hg, lintegral_congr hinner, lintegral_indicator hB,
      ← Measure.prod_restrict]
    have hm_prod : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ‖a p.1 - u‖ ^ 2 * radialPhi d Fmeas p.2 ‖u‖ :=
      ((by fun_prop : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × _ ↦
        ENNReal.ofReal ‖a q.1.1 - q.2‖ ^ 2).mul
        (hPhi_m.comp (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
    rw [lintegral_prod _ hm_prod.aemeasurable]
    refine setLIntegral_congr_fun hWm fun x _ ↦ ?_
    have hm_swap : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ‖a x - q.2‖ ^ 2 * radialPhi d Fmeas q.1 ‖q.2‖ :=
      (by fun_prop : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ‖a x - q.2‖ ^ 2).mul hPhi_m
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    dsimp only
    rw [← ENNReal.ofReal_pow (norm_nonneg _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← pFENN_eq_lintegral_radialPhi]
  refine ⟨houter_eq, houter_eq ▸ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hWb.subset_closedBall 0
  let R := max R₀ 0
  have hW_sub : W ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hW_lt : volume W < ∞ :=
    (measure_mono hW_sub).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  let Ca : ℝ := 2 * ((|lam / lam0 - 1| * R + ‖c - (lam / lam0) • c0‖) ^ 2)
  have hCa_nn : 0 ≤ Ca := by positivity
  have ha_bd : ∀ x ∈ W, 2 * ‖a x‖ ^ 2 ≤ Ca := fun x hx ↦ by
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hW_sub hx
    have hnorm : ‖a x‖ ≤ |lam / lam0 - 1| * R + ‖c - (lam / lam0) • c0‖ := by
      calc ‖a x‖ = ‖(lam / lam0 - 1) • x + (c - (lam / lam0) • c0)‖ := by
            dsimp only [a]; rw [add_sub_assoc]
        _ ≤ ‖(lam / lam0 - 1) • x‖ + ‖c - (lam / lam0) • c0‖ := norm_add_le _ _
        _ = |lam / lam0 - 1| * ‖x‖ + ‖c - (lam / lam0) • c0‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |lam / lam0 - 1| * R + ‖c - (lam / lam0) • c0‖ := by gcongr
    have hsq : ‖a x‖ ^ 2 ≤ (|lam / lam0 - 1| * R + ‖c - (lam / lam0) • c0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    dsimp only [Ca]; linarith
  let I₂ : ℝ≥0∞ :=
    2 * ∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (‖u‖ ^ 2) * pFENN d Fmeas u
  have hI₂_lt : I₂ < ∞ :=
    ENNReal.mul_lt_top (by norm_num) (lintegral_norm_pow_pFENN_lt_top (d := d) hF0 2)
  have hrow_le (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ W) :
      (∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ‖a x - u‖ ^ 2 * pFENN d Fmeas u) ≤
        ENNReal.ofReal Ca + I₂ := by
    have hpt (u : EuclideanSpace ℝ (Fin d)) :
        ENNReal.ofReal ‖a x - u‖ ^ 2 * pFENN d Fmeas u ≤
          ENNReal.ofReal Ca * pFENN d Fmeas u +
            2 * (ENNReal.ofReal (‖u‖ ^ 2) * pFENN d Fmeas u) := by
      have hreal : ‖a x - u‖ ^ 2 ≤ Ca + 2 * ‖u‖ ^ 2 := by
        have htri : ‖a x - u‖ ≤ ‖a x‖ + ‖u‖ := norm_sub_le _ _
        have hsq : ‖a x - u‖ ^ 2 ≤ (‖a x‖ + ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2ab : 2 * (‖a x‖ * ‖u‖) ≤ ‖a x‖ ^ 2 + ‖u‖ ^ 2 := by
          simpa [mul_assoc] using two_mul_le_add_sq ‖a x‖ ‖u‖
        have hCa := ha_bd x hx
        linarith
      calc ENNReal.ofReal ‖a x - u‖ ^ 2 * pFENN d Fmeas u
          = ENNReal.ofReal (‖a x - u‖ ^ 2) * pFENN d Fmeas u := by
            rw [← ENNReal.ofReal_pow (norm_nonneg _)]
        _ ≤ ENNReal.ofReal (Ca + 2 * ‖u‖ ^ 2) * pFENN d Fmeas u := by
            gcongr
        _ = (ENNReal.ofReal Ca + 2 * ENNReal.ofReal (‖u‖ ^ 2)) * pFENN d Fmeas u := by
            rw [ENNReal.ofReal_add hCa_nn (by positivity),
              show ENNReal.ofReal (2 * ‖u‖ ^ 2) = 2 * ENNReal.ofReal (‖u‖ ^ 2) by
                rw [ENNReal.ofReal_mul (by norm_num)]; norm_num]
        _ = ENNReal.ofReal Ca * pFENN d Fmeas u +
              2 * (ENNReal.ofReal (‖u‖ ^ 2) * pFENN d Fmeas u) := by ring
    refine (lintegral_mono hpt).trans ?_
    have hm1 : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal Ca * pFENN d Fmeas u :=
      (measurable_pFENN d Fmeas).const_mul (ENNReal.ofReal Ca)
    have hm2 : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖u‖ ^ 2) * pFENN d Fmeas u :=
      (by fun_prop : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖u‖ ^ 2)).mul (measurable_pFENN d Fmeas)
    rw [lintegral_add_left hm1, lintegral_const_mul _ (measurable_pFENN d Fmeas),
      integral_pFENN_eq_one (d := d) Fmeas hF0 hFpos, mul_one,
      lintegral_const_mul (2 : ℝ≥0∞) hm2]
  calc (∫⁻ x in W, ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ‖a x - u‖ ^ 2 * pFENN d Fmeas u ∂volume ∂volume)
      ≤ ∫⁻ _ in W, (ENNReal.ofReal Ca + I₂) ∂volume := setLIntegral_mono' hWm hrow_le
    _ = (ENNReal.ofReal Ca + I₂) * volume W := setLIntegral_const W _
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hI₂_lt⟩) hW_lt

/-- Reduction of `W ×ˢ univ` to `W ×ˢ S` when `ν (univ ×ˢ Sᶜ) = 0`. -/
lemma ae_prod_univ_eq_Ioi {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {S : Set ℝ} (hS : ν (Set.univ ×ˢ Sᶜ) = 0) (W : Set (EuclideanSpace ℝ (Fin d))) :
    (W ×ˢ (Set.univ : Set ℝ) : Set _) =ᵐ[ν] (W ×ˢ S) := by
  rw [MeasureTheory.ae_eq_set]
  have h1 : (W ×ˢ (Set.univ : Set ℝ)) \ (W ×ˢ S) ⊆ Set.univ ×ˢ Sᶜ := by
    rintro ⟨x, h⟩ ⟨hx, hn⟩; exact ⟨trivial, fun hs ↦ hn ⟨hx.1, hs⟩⟩
  have h2 : (W ×ˢ S) \ (W ×ˢ (Set.univ : Set ℝ)) = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.prod_mono Subset.rfl (Set.subset_univ S))
  exact ⟨measure_mono_null h1 hS, by rw [h2, measure_empty]⟩

private lemma aemeasurable_setLIntegral_critKernelENN {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Λ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [SigmaFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (lam0 : ℝ) (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    AEMeasurable (fun ω ↦ ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ),
      critKernelENN lam0 c0 lam c p (N ω) ∂N ω) P := by
  let B := W ×ˢ Set.Ioi (0 : ℝ)
  have hB : MeasurableSet B := hWm.prod measurableSet_Ioi
  let D := disjointed (spanningSets Λ)
  have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (measurableSet_spanningSets Λ)
  let Ψ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞ := fun ν ↦ ∑' n,
    {ν : Measure _ | ν (D n) < ∞}.indicator (fun ν ↦ ∫⁻ p in D n,
      (B ×ˢ (univ : Set _)).indicator
        (fun q ↦ critKernelENN lam0 c0 lam c q.1 q.2) (p, ν) ∂ν) ν
  have hΨ : Measurable Ψ := Measurable.tsum fun n ↦
    Measure.measurable_indicator_lt_top_setLIntegral (hD n)
      ((measurable_critKernelENN lam0 c0 lam c).indicator (hB.prod MeasurableSet.univ))
  have hae : ∀ᵐ ω ∂P, ∀ n, N ω (D n) < ∞ := ae_all_iff.mpr fun n ↦ hN.ae_lt_top (hD n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))
  refine (hΨ.comp hN.measurable).aemeasurable.congr (hae.mono fun ω hω ↦ ?_)
  dsimp only [Ψ, Function.comp_apply]
  have hind (n : ℕ) : {ν : Measure _ | ν (D n) < ∞}.indicator (fun ν ↦ ∫⁻ p in D n,
        (B ×ˢ (univ : Set _)).indicator
          (fun q ↦ critKernelENN lam0 c0 lam c q.1 q.2) (p, ν) ∂ν) (N ω) =
      ∫⁻ p in D n, (B ×ˢ (univ : Set _)).indicator
        (fun q ↦ critKernelENN lam0 c0 lam c q.1 q.2) (p, N ω) ∂N ω :=
    indicator_of_mem (hω n) _
  simp_rw [hind]
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _) hD,
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ, ← lintegral_indicator hB]
  exact lintegral_congr fun p ↦ by by_cases hp : p ∈ B <;> simp [B, hp]

private lemma ae_critKernelENN_lt_top {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) (lam0 : ℝ)
    (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂P, ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ), critKernelENN lam0 c0 lam c p (N ω) ∂N ω < ∞ := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  exact ae_lt_top' (aemeasurable_setLIntegral_critKernelENN hN hWm lam0 c0 lam c)
    (lintegral_critKernelENN_mecke hF0 hFpos hN hWm hWb lam0 c0 lam c).2.ne

private lemma ae_ofReal_critFun_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    (fun ω ↦ ENNReal.ofReal (critFun W lam0 c0 (N ω) lam c)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (volume.real W)⁻¹ *
        ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ), critKernelENN lam0 c0 lam c p (N ω) ∂N ω := by
  filter_upwards [ae_measure_upperHalf_compl_eq_zero hF0 hN,
    ae_isBounded_laguerreCell_all hF0 hFpos hN,
    ae_critKernelENN_lt_top hF0 hFpos hN hWm hWb lam0 c0 lam c] with ω hU hbd hfin
  rw [critFun_eq hlam0, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
    setIntegral_congr_set (ae_prod_univ_eq_Ioi (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) W)]
  congr 1
  have hsub_eq : Set.EqOn
      (fun p ↦ ENNReal.ofReal (∫ y in Metric.laguerreCell (N ω).support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2))
      (fun p ↦ critKernelENN lam0 c0 lam c p (N ω)) (W ×ˢ Set.Ioi (0 : ℝ)) :=
    fun p _ ↦ ofReal_critKernel_eq_of_isBounded lam0 c0 lam c p (N ω) (hbd p)
  rw [← setLIntegral_congr_fun (hWm.prod measurableSet_Ioi) hsub_eq]
  have hm_k : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∫ y in Metric.laguerreCell (N ω).support p,
        ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2 := by
    let S : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
      {q | q.2 ∈ Metric.laguerreCell (N ω).support q.1}
    have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    let F : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
      S.indicator fun q ↦ ‖lam • (lam0⁻¹ • q.1.1 - lam0⁻¹ • c0) + c - q.2‖ ^ 2
    have hF_m : Measurable F :=
      (by fun_prop : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
      EuclideanSpace ℝ (Fin d) ↦
      ‖lam • (lam0⁻¹ • q.1.1 - lam0⁻¹ • c0) + c - q.2‖ ^ 2).indicator hS
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫ y in Metric.laguerreCell (N ω).support p,
          ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) = fun p ↦ ∫ y, F (p, y) := by
      ext1 p
      rw [← integral_indicator (Metric.measurableSet_laguerreCell (N ω).support p)]
      congr 1 with y
    exact heq ▸ hF_m.stronglyMeasurable.integral_prod_right'.measurable
  have hint_k : IntegrableOn (fun p ↦ ∫ y in Metric.laguerreCell (N ω).support p,
      ‖lam • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + c - y‖ ^ 2) (W ×ˢ Set.Ioi (0 : ℝ)) (N ω) := by
    refine ⟨hm_k.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    refine hfin.trans_le' (setLIntegral_mono' (hWm.prod measurableSet_Ioi) fun p hp ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact (hsub_eq hp).le
  exact ofReal_integral_eq_lintegral_ofReal hint_k
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Integrability of the criterion function `ω ↦ critFun W lam0 c0 (N ω) lam c` (`main.tex:357`).
-/
theorem integrable_critFun {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (c0 : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ critFun W lam0 c0 (N ω) lam c) P := by
  have : SigmaFinite Fmeas := MeasureTheory.sigmaFinite_of_locallyFinite
  have hae := ae_ofReal_critFun_eq hF0 hFpos hN hWm hWb hlam0 c0 lam c
  have hm_enn : AEMeasurable (fun ω ↦ ENNReal.ofReal (critFun W lam0 c0 (N ω) lam c)) P :=
    ((aemeasurable_setLIntegral_critKernelENN hN hWm lam0 c0 lam c).const_mul _).congr hae.symm
  have hm_real : AEMeasurable (fun ω ↦ critFun W lam0 c0 (N ω) lam c) P := by
    have heq : (fun ω ↦ (ENNReal.ofReal (critFun W lam0 c0 (N ω) lam c)).toReal) =
        fun ω ↦ critFun W lam0 c0 (N ω) lam c := funext fun ω ↦
      ENNReal.toReal_ofReal (critFun_nonneg W lam0 c0 (N ω) lam c)
    exact heq ▸ ENNReal.measurable_toReal.comp_aemeasurable hm_enn
  refine ⟨hm_real.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hen : (fun ω ↦ ‖critFun W lam0 c0 (N ω) lam c‖ₑ) =
      fun ω ↦ ENNReal.ofReal (critFun W lam0 c0 (N ω) lam c) := funext fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (critFun_nonneg W lam0 c0 (N ω) lam c)]
  rw [hen, lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_critKernelENN_mecke hF0 hFpos hN hWm hWb lam0 c0 lam c).2

/-- **Lemma 3** (`main.tex:358–363`): explicit formula for the expected criterion function
`E[T_n(λ, c)]`, its specialization at `λ = λ₀`, and global minimality at `(λ₀, c₀)`. -/
theorem criterion_function_expected_value_lemma {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {Fmeas : Measure ℝ} [IsFiniteMeasureOnCompacts Fmeas]
    (hF0 : Fmeas (Set.Iic 0) = 0) (hFpos : Fmeas (Set.Ioi 0) ≠ 0)
    (hN : IsPoissonRandomMeasure P N ((volume : Measure _).prod Fmeas))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hWb : Bornology.IsBounded W) (hWpos : 0 < volume.real W)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (c0 : EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, critFun W lam0 c0 (N ω) lam c ∂P =
      (volume.real W)⁻¹ *
        (∫ x in W, ‖(lam / lam0 - 1) • x + c - (lam / lam0) • c0‖ ^ 2) +
        ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) ∧
    (∫ ω, critFun W lam0 c0 (N ω) lam0 c ∂P =
      ‖c - c0‖ ^ 2 + ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y) ∧
    (∀ (lam' : ℝ) (c' : EuclideanSpace ℝ (Fin d)),
      ∫ ω, critFun W lam0 c0 (N ω) lam0 c0 ∂P ≤
        ∫ ω, critFun W lam0 c0 (N ω) lam' c' ∂P) := by
  obtain ⟨hInt_pF, hId_pF⟩ := integral_pF_eq_one (d := d) Fmeas hF0 hFpos
  have hpF_lt : ∀ᵐ u : EuclideanSpace ℝ (Fin d) ∂volume, pFENN d Fmeas u < ∞ :=
    ae_lt_top (measurable_pFENN d Fmeas)
      (by rw [integral_pFENN_eq_one (d := d) Fmeas hF0 hFpos]; exact ENNReal.one_ne_top)
  obtain ⟨R₀, hR₀⟩ := hWb.subset_closedBall 0
  let R := max R₀ 0
  have hW_sub : W ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hW_ne_top : volume W ≠ ∞ :=
    ((measure_mono hW_sub).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne
  have hmain : ∀ (l : ℝ) (a₀ : EuclideanSpace ℝ (Fin d)),
      ∫ ω, critFun W lam0 c0 (N ω) l a₀ ∂P =
        (volume.real W)⁻¹ *
          (∫ x in W, ‖(l / lam0 - 1) • x + a₀ - (l / lam0) • c0‖ ^ 2) +
          ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 * pF d Fmeas y := by
    intro l a₀
    let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (l / lam0 - 1) • x + a₀ - (l / lam0) • c0
    have hint := integrable_critFun hF0 hFpos hN hWm hWb hlam0 c0 l a₀
    have henn_lhs : ENNReal.ofReal (∫ ω, critFun W lam0 c0 (N ω) l a₀ ∂P) =
        ∫⁻ ω, ENNReal.ofReal (critFun W lam0 c0 (N ω) l a₀) ∂P :=
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun ω ↦ critFun_nonneg W lam0 c0 (N ω) l a₀)
    have hae_ofReal : (fun ω ↦ ENNReal.ofReal (critFun W lam0 c0 (N ω) l a₀)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (volume.real W)⁻¹ *
          ∫⁻ p in W ×ˢ Set.Ioi (0 : ℝ), critKernelENN lam0 c0 l a₀ p (N ω) ∂N ω := by
      filter_upwards [ae_measure_upperHalf_compl_eq_zero hF0 hN,
        ae_isBounded_laguerreCell_all hF0 hFpos hN,
        ae_critKernelENN_lt_top hF0 hFpos hN hWm hWb lam0 c0 l a₀] with ω hU hbd hfin
      rw [critFun_eq hlam0, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
        setIntegral_congr_set (ae_prod_univ_eq_Ioi (Set.compl_Ioi (a := (0 : ℝ)) ▸ hU) W)]
      congr 1
      have hsub_eq : Set.EqOn
          (fun p ↦ ENNReal.ofReal (∫ y in Metric.laguerreCell (N ω).support p,
            ‖l • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + a₀ - y‖ ^ 2))
          (fun p ↦ critKernelENN lam0 c0 l a₀ p (N ω)) (W ×ˢ Set.Ioi (0 : ℝ)) :=
        fun p _ ↦ ofReal_critKernel_eq_of_isBounded lam0 c0 l a₀ p (N ω) (hbd p)
      rw [← setLIntegral_congr_fun (hWm.prod measurableSet_Ioi) hsub_eq]
      have hm_k : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ∫ y in Metric.laguerreCell (N ω).support p,
            ‖l • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + a₀ - y‖ ^ 2 := by
        let S : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
          {q | q.2 ∈ Metric.laguerreCell (N ω).support q.1}
        have hS : MeasurableSet S := (measurableSet_mem_laguerreCell_support d).preimage
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
        let F : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
          S.indicator fun q ↦ ‖l • (lam0⁻¹ • q.1.1 - lam0⁻¹ • c0) + a₀ - q.2‖ ^ 2
        have hF_m : Measurable F :=
          (by fun_prop : Measurable fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦
          ‖l • (lam0⁻¹ • q.1.1 - lam0⁻¹ • c0) + a₀ - q.2‖ ^ 2).indicator hS
        have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            ∫ y in Metric.laguerreCell (N ω).support p,
              ‖l • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + a₀ - y‖ ^ 2) = fun p ↦ ∫ y, F (p, y) := by
          ext1 p
          rw [← integral_indicator (Metric.measurableSet_laguerreCell (N ω).support p)]
          congr 1 with y
        exact heq ▸ hF_m.stronglyMeasurable.integral_prod_right'.measurable
      have hint_k : IntegrableOn (fun p ↦ ∫ y in Metric.laguerreCell (N ω).support p,
          ‖l • (lam0⁻¹ • p.1 - lam0⁻¹ • c0) + a₀ - y‖ ^ 2) (W ×ˢ Set.Ioi (0 : ℝ)) (N ω) := by
        refine ⟨hm_k.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
        refine hfin.trans_le' (setLIntegral_mono' (hWm.prod measurableSet_Ioi) fun p hp ↦ ?_)
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact (hsub_eq hp).le
      exact ofReal_integral_eq_lintegral_ofReal hint_k
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hinner_id (x : EuclideanSpace ℝ (Fin d)) :
        Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖a x - u‖ ^ 2 * pF d Fmeas u) volume ∧
        ∫ u : EuclideanSpace ℝ (Fin d), ‖a x - u‖ ^ 2 * pF d Fmeas u =
          ‖a x‖ ^ 2 + ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u := by
      have hi1 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖a x‖ ^ 2 * pF d Fmeas u) volume :=
        hInt_pF.const_mul _
      have hi2 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
          2 * ⟪a x, pF d Fmeas u • u⟫) volume :=
        ((innerSL ℝ (a x)).integrable_comp (integrable_smul_pF hF0)).const_mul 2
      have hi3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * pF d Fmeas u) volume :=
        (pF_moments_lemma hF0).2 2
      have hfun : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖a x - u‖ ^ 2 * pF d Fmeas u) =
          fun u ↦ (‖a x‖ ^ 2 * pF d Fmeas u - 2 * ⟪a x, pF d Fmeas u • u⟫) +
            ‖u‖ ^ 2 * pF d Fmeas u := by
        ext1 u
        rw [norm_sub_sq_real, real_inner_smul_right]
        ring
      have hi12 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
          ‖a x‖ ^ 2 * pF d Fmeas u - 2 * ⟪a x, pF d Fmeas u • u⟫) volume := hi1.sub hi2
      refine ⟨hfun ▸ hi12.add hi3, ?_⟩
      have hinner_comm : ∫ u : EuclideanSpace ℝ (Fin d), ⟪a x, pF d Fmeas u • u⟫ =
          ⟪a x, ∫ u : EuclideanSpace ℝ (Fin d), pF d Fmeas u • u⟫ := by
        simpa only [innerSL_apply_apply] using
          (innerSL ℝ (a x)).integral_comp_comm (integrable_smul_pF hF0)
      rw [hfun, integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, hId_pF,
        mul_one, integral_const_mul, hinner_comm, integral_smul_pF_eq_zero,
        inner_zero_right, mul_zero, sub_zero]
    have hW_int_a : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖a x‖ ^ 2) W volume :=
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖a x‖ ^ 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set hW_sub
    have hW_int_c : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u)
        W volume := integrableOn_const hW_ne_top
    have hrhs_enn : ENNReal.ofReal ((volume.real W)⁻¹ *
          ((∫ x in W, ‖a x‖ ^ 2) +
            volume.real W * ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u)) =
        ENNReal.ofReal (volume.real W)⁻¹ *
          ∫⁻ x in W, ∫⁻ u : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal ‖a x - u‖ ^ 2 * pFENN d Fmeas u ∂volume ∂volume := by
      have hsum_eq : (∫ x in W, ‖a x‖ ^ 2) +
          volume.real W * (∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u) =
          ∫ x in W, (‖a x‖ ^ 2 + ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u) := by
        have hc_eq : (∫ _ in W, ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u) =
            volume.real W * ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u := by
          rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
            ← measureReal_def]
        exact hc_eq ▸ (integral_add hW_int_a hW_int_c).symm
      rw [hsum_eq, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg)]
      congr 1
      have hnn_W : ∀ x ∈ W, 0 ≤ ‖a x‖ ^ 2 +
          ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u := fun x _ ↦
        add_nonneg (sq_nonneg _)
          (integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (pF_nonneg d Fmeas u))
      have hW_int_sum : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖a x‖ ^ 2 + ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u) W volume :=
        hW_int_a.add hW_int_c
      rw [ofReal_integral_eq_lintegral_ofReal hW_int_sum ((ae_restrict_mem hWm).mono hnn_W)]
      refine setLIntegral_congr_fun hWm fun x _ ↦ ?_
      obtain ⟨hint_x, hid_x⟩ := hinner_id x
      rw [← hid_x, ofReal_integral_eq_lintegral_ofReal hint_x
        (.of_forall fun u ↦ mul_nonneg (sq_nonneg _) (pF_nonneg d Fmeas u))]
      refine lintegral_congr_ae (hpF_lt.mono fun u hu ↦ ?_)
      dsimp only
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        pF_def, ENNReal.ofReal_toReal hu.ne]
    have henn_eq : ENNReal.ofReal (∫ ω, critFun W lam0 c0 (N ω) l a₀ ∂P) =
        ENNReal.ofReal ((volume.real W)⁻¹ *
          ((∫ x in W, ‖a x‖ ^ 2) +
            volume.real W * ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u)) := by
      rw [henn_lhs, lintegral_congr_ae hae_ofReal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        (lintegral_critKernelENN_mecke hF0 hFpos hN hWm hWb lam0 c0 l a₀).1, ← hrhs_enn]
    have hlhs_nn : 0 ≤ ∫ ω, critFun W lam0 c0 (N ω) l a₀ ∂P :=
      integral_nonneg fun ω ↦ critFun_nonneg W lam0 c0 (N ω) l a₀
    have hrhs_nn : 0 ≤ (volume.real W)⁻¹ *
        ((∫ x in W, ‖a x‖ ^ 2) +
          volume.real W * ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ 2 * pF d Fmeas u) :=
      mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (add_nonneg (setIntegral_nonneg hWm fun _ _ ↦ sq_nonneg _)
          (mul_nonneg measureReal_nonneg
            (integral_nonneg fun u ↦ mul_nonneg (sq_nonneg _) (pF_nonneg d Fmeas u))))
    have hreal_eq := congrArg ENNReal.toReal henn_eq
    rw [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at hreal_eq
    rw [hreal_eq, mul_add, ← mul_assoc, inv_mul_cancel₀ hWpos.ne', one_mul]
  refine ⟨hmain lam c, ?_, fun lam' c' ↦ ?_⟩
  · have h := hmain lam0 c
    have hzero : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖(lam0 / lam0 - 1) • x + c - (lam0 / lam0) • c0‖ ^ 2) = fun _ ↦ ‖c - c0‖ ^ 2 := by
      ext1 x
      rw [div_self hlam0.ne', sub_self, zero_smul, zero_add, one_smul]
    rw [hzero, setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hWpos.ne', one_mul] at h
    exact h
  · have h0 := hmain lam0 c0
    have hzero0 : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖(lam0 / lam0 - 1) • x + c0 - (lam0 / lam0) • c0‖ ^ 2) = fun _ ↦ 0 := by
      ext1 x
      rw [div_self hlam0.ne', sub_self, zero_smul, zero_add, one_smul, sub_self, norm_zero,
        zero_pow two_ne_zero]
    rw [hzero0, integral_zero, mul_zero, zero_add] at h0
    rw [h0, hmain lam' c']
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg hWm fun _ _ ↦ sq_nonneg _))

end LemmaThreeExpectedCriterion

end Papers.arxiv_2606_02065
end
