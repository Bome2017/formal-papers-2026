module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.PoissonIsometry

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.MeasureTheory.Function.Floor

/-!
# Explicit Compensated Poisson Integrals (`arXiv:2606.18433`)

Constructs explicit pathwise compensated Poisson integrals `finitePoissonIntegral` for
$L^2(\lambda)$ deterministic jump integrands under a finite Lévy intensity measure $\lambda$,
proves sample-path càdlàg regularity, and derives `IsCompensatedPoissonIntegral` and
`IsVecCompensatedPoissonIntegral` for general $L^2(\lambda)$ and constant jump integrands.

## Main declarations

* `Papers.«arxiv-2606.18433».finitePoissonIntegral`, `finitePoissonIntegral_def`,
  `finitePoissonIntegral_eq_zero_of_le`: pathwise compensated Poisson integral on $(t, T]$.
* `Papers.«arxiv-2606.18433».isCompensatedPoissonIntegral_of_finiteMeasure`: explicit realization of
  `IsCompensatedPoissonIntegral` for `h ∈ L²(λ)` when `[IsFiniteMeasure lam]`.
* `Papers.«arxiv-2606.18433».isCompensatedPoissonIntegral_const_finite`,
  `Papers.«arxiv-2606.18433».isVecCompensatedPoissonIntegral_const_finite`: constant-jump
  evaluations.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 2 (`\label{sec2}`), compensated
  Poisson martingale measure $\tilde{N}(dr, de) = N(dr, de) - dr\,\lambda(de)$.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_18433

/-! ### 1. Pathwise Finite-Measure Compensated Poisson Integral -/

section FinitePoissonIntegral

/-- Explicit pathwise compensated Poisson integral of a deterministic jump integrand `h(e)`
over `(t, T]`:
`∫_{(min t s, min T s] × E} h(e) N(dr, de) - (min T s - min t s) * ∫_E h(e) λ(de)`. -/
def finitePoissonIntegral {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (h : NonZeroEuclidean k → ℝ) (t T s : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ p in Set.Ioc (min t s) (min T s) ×ˢ Set.univ, h p.2 ∂(N ω)) -
    (((min T s : ℝ) - (min t s : ℝ)) * ∫ e, h e ∂lam)

/-- Definitional expansion of `finitePoissonIntegral`. -/
theorem finitePoissonIntegral_def {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (h : NonZeroEuclidean k → ℝ) (t T s : ℝ≥0) (ω : Ω) :
    finitePoissonIntegral N lam h t T s ω =
      (∫ p in Set.Ioc (min t s) (min T s) ×ˢ Set.univ, h p.2 ∂(N ω)) -
        (((min T s : ℝ) - (min t s : ℝ)) * ∫ e, h e ∂lam) := by
  unfold finitePoissonIntegral
  rfl

/-- `finitePoissonIntegral` vanishes at all times `s ≤ t`. -/
@[simp]
theorem finitePoissonIntegral_eq_zero_of_le {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (h : NonZeroEuclidean k → ℝ) {t T s : ℝ≥0} (htT : t ≤ T) (hst : s ≤ t) (ω : Ω) :
    finitePoissonIntegral N lam h t T s ω = 0 := by
  simp [finitePoissonIntegral, hst, hst.trans htT]

private lemma measurable_restrict_set {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) :
    Measurable (fun μ : Measure X ↦ μ.restrict S) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter hS)

private lemma prod_restrict_Ioc_univ {k : ℕ} (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (a b : ℝ≥0) :
    (nnvolume.prod lam).restrict (Set.Ioc a b ×ˢ Set.univ) =
      (nnvolume.restrict (Set.Ioc a b)).prod lam := by
  rw [← Measure.restrict_univ (μ := lam), Measure.prod_restrict, Measure.restrict_univ]

private lemma list_sum_map_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ j ∈ s, f j := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s]
  rfl

private lemma measurable_integral_measure {X : Type*} [MeasurableSpace X]
    {g : X → ℝ} (hg : Measurable g) :
    Measurable (fun μ : Measure X ↦ ∫ x, g x ∂μ) := by
  let Lpos : Measure X → ℝ≥0∞ := fun μ ↦ ∫⁻ x, ENNReal.ofReal (g x) ∂μ
  let Lneg : Measure X → ℝ≥0∞ := fun μ ↦ ∫⁻ x, ENNReal.ofReal (-g x) ∂μ
  have hLpos : Measurable Lpos :=
    Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg)
  have hLneg : Measurable Lneg :=
    Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg.neg)
  have henorm : ∀ x, ‖g x‖ₑ = ENNReal.ofReal (g x) + ENNReal.ofReal (-g x) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (g x) with hx | hx
    · rw [abs_of_nonneg hx, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx), add_zero]
    · rw [abs_of_nonpos hx, ENNReal.ofReal_eq_zero.mpr hx, zero_add]
  have heq : (fun μ : Measure X ↦ ∫ x, g x ∂μ) = fun μ ↦
      if Lpos μ < ⊤ ∧ Lneg μ < ⊤ then (Lpos μ).toReal - (Lneg μ).toReal else 0 := by
    ext μ
    have hlint : ∫⁻ x, ‖g x‖ₑ ∂μ = Lpos μ + Lneg μ := by
      simp_rw [henorm]
      exact lintegral_add_left (ENNReal.measurable_ofReal.comp hg) _
    have hint_iff : Integrable g μ ↔ Lpos μ < ⊤ ∧ Lneg μ < ⊤ := by
      constructor
      · intro hint
        have hfin : Lpos μ + Lneg μ < ⊤ := hlint ▸ hint.hasFiniteIntegral
        exact ENNReal.add_lt_top.mp hfin
      · rintro ⟨hp, hn⟩
        refine ⟨hg.aestronglyMeasurable, ?_⟩
        change ∫⁻ x, ‖g x‖ₑ ∂μ < ⊤
        rw [hlint]
        exact ENNReal.add_lt_top.mpr ⟨hp, hn⟩
    split_ifs with hcond
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_iff.mpr hcond)
    · exact integral_undef (fun h ↦ hcond (hint_iff.mp h))
  rw [heq]
  exact Measurable.ite ((measurableSet_lt hLpos measurable_const).inter
      (measurableSet_lt hLneg measurable_const))
    (hLpos.ennreal_toReal.sub hLneg.ennreal_toReal) measurable_const

private lemma isCadlag_finitePoissonIntegral_path {k : ℕ}
    {μ : Measure (ℝ≥0 × NonZeroEuclidean k)} {h : NonZeroEuclidean k → ℝ}
    (hm : Measurable h) {t T : ℝ≥0} (htT : t ≤ T)
    (hint : Integrable (fun p : ℝ≥0 × NonZeroEuclidean k ↦ h p.2)
      (μ.restrict (Set.Ioc t T ×ˢ Set.univ))) :
    IsCadlag (fun s ↦ ∫ p in Set.Ioc (min t s) (min T s) ×ˢ Set.univ, h p.2 ∂μ) := by
  let μR := μ.restrict (Set.Ioc t T ×ˢ Set.univ)
  let F : Set ℝ≥0 → ℝ≥0 × NonZeroEuclidean k → ℝ := fun I p ↦ I.indicator (fun _ ↦ h p.2) p.1
  have hI_eq : ∀ s : ℝ≥0,
      (∫ p in Set.Ioc (min t s) (min T s) ×ˢ Set.univ, h p.2 ∂μ) =
        ∫ p, F (Set.Ioc (min t s) (min T s)) p ∂μR := by
    intro s
    have hsub : Set.Ioc (min t s) (min T s) ×ˢ (Set.univ : Set (NonZeroEuclidean k)) ⊆
        Set.Ioc t T ×ˢ Set.univ := by
      by_cases hs : s ≤ t
      · simp [min_eq_right hs, min_eq_right (hs.trans htT)]
      · rw [min_eq_left (lt_of_not_ge hs).le]
        exact Set.prod_mono (Set.Ioc_subset_Ioc_right (min_le_left _ _)) Subset.rfl
    have hmeas_s : MeasurableSet (Set.Ioc (min t s) (min T s) ×ˢ
        (Set.univ : Set (NonZeroEuclidean k))) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have heq_f : (Set.Ioc (min t s) (min T s) ×ˢ (Set.univ : Set (NonZeroEuclidean k))).indicator
        (fun p : ℝ≥0 × NonZeroEuclidean k ↦ h p.2) = F (Set.Ioc (min t s) (min T s)) := by
      ext ⟨r, e⟩
      by_cases hr : r ∈ Set.Ioc (min t s) (min T s) <;> simp [F, hr]
    rw [← integral_indicator hmeas_s, heq_f]
    dsimp only [μR]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ⟨r, e⟩ hp ↦ ?_).symm
    have : (r, e) ∉ Set.Ioc (min t s) (min T s) ×ˢ (Set.univ : Set (NonZeroEuclidean k)) :=
      fun hmem ↦ hp (hsub hmem)
    simp only [Set.mem_prod, Set.mem_univ, and_true] at this
    simp [F, this]
  have hmeas_F : ∀ I : Set ℝ≥0, MeasurableSet I →
      AEStronglyMeasurable (F I) μR := fun I hI ↦
    ((hm.comp measurable_snd).indicator (measurable_fst hI)).stronglyMeasurable.aestronglyMeasurable
  have hbound : ∀ I : Set ℝ≥0, ∀ᵐ p ∂μR, ‖F I p‖ ≤ |h p.2| := fun I ↦
    ae_of_all μR fun ⟨r, e⟩ ↦ by
      by_cases hmem : r ∈ I <;> simp [F, hmem]
  have hint_abs : Integrable (fun p : ℝ≥0 × NonZeroEuclidean k ↦ |h p.2|) μR := hint.abs
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · change Tendsto (fun x ↦ ∫ p in Set.Ioc (min t x) (min T x) ×ˢ Set.univ, h p.2 ∂μ)
      (𝓝[>] s) (𝓝 (∫ p in Set.Ioc (min t s) (min T s) ×ˢ Set.univ, h p.2 ∂μ))
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    obtain ⟨hu_lim, hu_ev⟩ := tendsto_nhdsWithin_iff.mp hu
    have hpt : ∀ᵐ p ∂μR, Tendsto (fun n ↦ F (Set.Ioc (min t (u n)) (min T (u n))) p) atTop
        (𝓝 (F (Set.Ioc (min t s) (min T s)) p)) := by
      refine ae_of_all μR fun ⟨r, e⟩ ↦ ?_
      by_cases hmem : r ∈ Set.Ioc (min t s) (min T s)
      · rcases hmem with ⟨har, hrb⟩
        have hT : Tendsto (fun n ↦ min t (u n)) atTop (𝓝 (min t s)) :=
          (continuous_const.min continuous_id).tendsto s |>.comp hu_lim
        have hev : ∀ᶠ n in atTop, min t (u n) < r := hT.eventually (gt_mem_nhds har)
        refine tendsto_const_nhds.congr' ((hu_ev.and hev).mono fun n ⟨hn_gt, hn⟩ ↦ ?_)
        have hsu : s ≤ u n := (Set.mem_Ioi.mp hn_gt).le
        have hrb' : r ≤ min T (u n) := hrb.trans (min_le_min le_rfl hsu)
        simp [F, har, hrb, hn, hrb']
      · rcases le_or_gt r (min t s) with hlo | hhi
        · refine tendsto_const_nhds.congr' (hu_ev.mono fun n hn_gt ↦ ?_)
          have hsu : s ≤ u n := (Set.mem_Ioi.mp hn_gt).le
          have hlo' : r ≤ min t (u n) := hlo.trans (min_le_min le_rfl hsu)
          simp [F, not_lt.mpr hlo', not_lt.mpr hlo]
        · have hrb : min T s < r := by
            by_contra hle
            exact hmem ⟨hhi, le_of_not_gt hle⟩
          have hT : Tendsto (fun n ↦ min T (u n)) atTop (𝓝 (min T s)) :=
            (continuous_const.min continuous_id).tendsto s |>.comp hu_lim
          have hev : ∀ᶠ n in atTop, min T (u n) < r := hT.eventually (gt_mem_nhds hrb)
          refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
          simp [F, not_le.mpr hn, not_le.mpr hrb]
    have hlim_int := tendsto_integral_of_dominated_convergence (fun p ↦ |h p.2|)
      (fun n ↦ hmeas_F _ measurableSet_Ioc) hint_abs (fun n ↦ hbound _) hpt
    simpa only [hI_eq, Function.comp_def] using hlim_int
  · by_cases hsT : T < s
    · refine ⟨∫ p, F (Set.Ioc t T) p ∂μR, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hsT)] with x hx
      have hxT : T < x := Set.mem_Ioi.mp hx
      rw [hI_eq x, min_eq_left hxT.le, min_eq_left (htT.trans hxT.le)]
    · have hs_le_T : s ≤ T := le_of_not_gt hsT
      refine ⟨∫ p, F (Set.Ioo (min t s) s) p ∂μR, ?_⟩
      rw [tendsto_iff_seq_tendsto]
      intro u hu
      obtain ⟨hu_lim, hu_ev⟩ := tendsto_nhdsWithin_iff.mp hu
      have hpt : ∀ᵐ p ∂μR, Tendsto (fun n ↦ F (Set.Ioc (min t (u n)) (min T (u n))) p) atTop
          (𝓝 (F (Set.Ioo (min t s) s) p)) := by
        refine ae_of_all μR fun ⟨r, e⟩ ↦ ?_
        by_cases hmem : r ∈ Set.Ioo (min t s) s
        · rcases hmem with ⟨har, hrs⟩
          have hev : ∀ᶠ n in atTop, r ≤ u n :=
            (hu_lim.eventually (lt_mem_nhds hrs)).mono fun _ hn ↦ hn.le
          refine tendsto_const_nhds.congr' ((hu_ev.and hev).mono fun n ⟨hn_lt, hn⟩ ↦ ?_)
          have hus : u n < s := Set.mem_Iio.mp hn_lt
          have hu_minT : min T (u n) = u n := min_eq_right (hus.le.trans hs_le_T)
          have har' : min t (u n) < r := (min_le_min le_rfl hus.le).trans_lt har
          simp [F, hu_minT, har', hn, har, hrs]
        · rcases le_or_gt r (min t s) with hlo | hhi
          · by_cases hts : t < s
            · have hev : ∀ᶠ n in atTop, t < u n := hu_lim.eventually (lt_mem_nhds hts)
              refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
              have hts' : min t s = t := min_eq_left hts.le
              have htu : min t (u n) = t := min_eq_left hn.le
              simp [F, hts', htu, not_lt.mpr (hlo.trans_eq hts')]
            · have hst : s ≤ t := le_of_not_gt hts
              have hms : min t s = s := min_eq_right hst
              rcases eq_or_lt_of_le (hlo.trans_eq hms) with hrs_eq | hrs
              · refine tendsto_const_nhds.congr' (hu_ev.mono fun n hn_lt ↦ ?_)
                have hus : u n < s := Set.mem_Iio.mp hn_lt
                have hu_minT : min T (u n) = u n := min_eq_right (hus.le.trans hs_le_T)
                have h1 : r ∉ Set.Ioc (min t (u n)) (min T (u n)) := by
                  rw [hu_minT, hrs_eq]
                  exact fun h' ↦ not_le_of_gt hus h'.2
                have h2 : r ∉ Set.Ioo (min t s) s := by
                  rw [hms, hrs_eq]
                  exact fun h' ↦ lt_irrefl _ (h'.1.trans h'.2)
                simp only [F, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
              · have hev : ∀ᶠ n in atTop, r < u n := hu_lim.eventually (lt_mem_nhds hrs)
                refine tendsto_const_nhds.congr' ((hu_ev.and hev).mono fun n ⟨hn_lt, hn⟩ ↦ ?_)
                have hus : u n < s := Set.mem_Iio.mp hn_lt
                have hmu : min t (u n) = u n := min_eq_right (hus.le.trans hst)
                have h1 : r ∉ Set.Ioc (min t (u n)) (min T (u n)) := by
                  rw [hmu]
                  exact fun h' ↦ lt_asymm hn h'.1
                have h2 : r ∉ Set.Ioo (min t s) s := by
                  rw [hms]
                  exact fun h' ↦ lt_asymm hrs h'.1
                simp only [F, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
          · have hrs : s ≤ r := by
              by_contra hlt
              exact hmem ⟨hhi, lt_of_not_ge hlt⟩
            refine tendsto_const_nhds.congr' (hu_ev.mono fun n hn_lt ↦ ?_)
            have hus : u n < s := Set.mem_Iio.mp hn_lt
            have hu_minT : min T (u n) = u n := min_eq_right (hus.le.trans hs_le_T)
            simp [F, hu_minT, not_le.mpr (hus.trans_le hrs), not_lt.mpr hrs]
      have hlim_int := tendsto_integral_of_dominated_convergence (fun p ↦ |h p.2|)
        (fun n ↦ hmeas_F _ measurableSet_Ioc) hint_abs (fun n ↦ hbound _) hpt
      simpa only [hI_eq, Function.comp_def] using hlim_int

end FinitePoissonIntegral

/-! ### 2. $L^2(\lambda)$ Realization and Constant-Jump Evaluations -/

section FiniteMeasureRealization

private def dyadicApprox {k : ℕ} (m : ℕ) (h : NonZeroEuclidean k → ℝ)
    (e : NonZeroEuclidean k) : ℝ :=
  if |h e| ≤ (m : ℝ) + 1 then (⌊(2 : ℝ) ^ m * h e⌋ : ℝ) / (2 : ℝ) ^ m else 0

private lemma measurable_dyadicApprox {k : ℕ} (m : ℕ) {h : NonZeroEuclidean k → ℝ}
    (hm : Measurable h) : Measurable (dyadicApprox m h) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)
    (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp (measurable_const.mul hm))).div_const _)
    measurable_const

private lemma abs_dyadicApprox_sub_le {k : ℕ} (m : ℕ) (h : NonZeroEuclidean k → ℝ)
    (e : NonZeroEuclidean k) :
    |dyadicApprox m h e - h e| ≤ 1 + |h e| := by
  by_cases hc : |h e| ≤ (m : ℝ) + 1
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hfl : ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) ≤ (2 : ℝ) ^ m * h e := Int.floor_le _
    have hcl : (2 : ℝ) ^ m * h e < (⌊(2 : ℝ) ^ m * h e⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiv1 : dyadicApprox m h e ≤ h e := by
      simp only [dyadicApprox, hc, ↓reduceIte]
      exact (div_le_iff₀ h2pos).mpr (by linarith)
    have hdiv2 : h e - dyadicApprox m h e ≤ 1 / (2 : ℝ) ^ m := by
      simp only [dyadicApprox, hc, ↓reduceIte]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]
      linarith
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hone : 1 / (2 : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ h2ge h2pos.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdiv1)]
    linarith [abs_nonneg (h e)]
  · simp [dyadicApprox, hc]

private lemma tendsto_dyadicApprox {k : ℕ} (h : NonZeroEuclidean k → ℝ)
    (e : NonZeroEuclidean k) :
    Tendsto (fun m ↦ dyadicApprox m h e) atTop (𝓝 (h e)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge |h e|
  obtain ⟨M₂, hM₂⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
  have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : M₂ ≤ m := (le_max_right _ _).trans hm
  have hc : |h e| ≤ (m : ℝ) + 1 := by
    have : (M₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm₁
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hfl : ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) ≤ (2 : ℝ) ^ m * h e := Int.floor_le _
  have hcl : (2 : ℝ) ^ m * h e < (⌊(2 : ℝ) ^ m * h e⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff : |dyadicApprox m h e - h e| < (1 / 2 : ℝ) ^ m := by
    simp only [dyadicApprox, hc, ↓reduceIte]
    have h1 : (⌊(2 : ℝ) ^ m * h e⌋ : ℝ) / (2 : ℝ) ^ m ≤ h e :=
      (div_le_iff₀ h2pos).mpr (by linarith)
    have h2 : h e - (⌊(2 : ℝ) ^ m * h e⌋ : ℝ) / (2 : ℝ) ^ m < 1 / (2 : ℝ) ^ m := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]
      linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    simpa [one_div, inv_pow] using h2
  have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M₂ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm₂
  rw [Real.dist_eq]
  exact hdiff.trans_le (hpow.trans hM₂.le)

private lemma dyadicApprox_eq_sum {k : ℕ} (m : ℕ) (h : NonZeroEuclidean k → ℝ)
    (e : NonZeroEuclidean k) :
    let N := ((m : ℤ) + 1) * (2 : ℤ) ^ m
    let S := Finset.Icc (-N) N
    let B : ℤ → Set (NonZeroEuclidean k) := fun j ↦
      {x | |h x| ≤ (m : ℝ) + 1 ∧ (j : ℝ) / (2 : ℝ) ^ m ≤ h x ∧
        h x < ((j : ℝ) + 1) / (2 : ℝ) ^ m}
    ∑ j ∈ S, (B j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) e = dyadicApprox m h e := by
  intro N S B
  by_cases hc : |h e| ≤ (m : ℝ) + 1
  · let j₀ : ℤ := ⌊(2 : ℝ) ^ m * h e⌋
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hj₀_mem : j₀ ∈ S := by
      rw [Finset.mem_Icc]
      rcases abs_le.mp hc with ⟨hlo, hhi⟩
      have hN_cast : ((N : ℤ) : ℝ) = ((m : ℝ) + 1) * (2 : ℝ) ^ m := by push_cast [N]; ring
      constructor
      · refine Int.le_floor.mpr ?_
        push_cast [N]
        nlinarith [hlo, h2pos]
      · refine Int.floor_le_iff.mpr ?_
        have hlt : (2 : ℝ) ^ m * h e < (N : ℝ) + 1 := by
          rw [hN_cast]
          nlinarith [hhi, h2pos]
        exact_mod_cast hlt
    have he_mem : e ∈ B j₀ := by
      refine ⟨hc, ?_, ?_⟩
      · exact (div_le_iff₀ h2pos).mpr (by linarith [Int.floor_le ((2 : ℝ) ^ m * h e)])
      · exact (lt_div_iff₀ h2pos).mpr (by linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * h e)])
    have huniq : ∀ j ∈ S, j ≠ j₀ → e ∉ B j := by
      intro j _ hjne ⟨_, h1, h2⟩
      apply hjne
      have hfl : Int.floor ((2 : ℝ) ^ m * h e) = j := by
        rw [Int.floor_eq_iff]
        exact ⟨((div_le_iff₀ h2pos).mp h1).trans_eq (mul_comm _ _),
          (mul_comm (h e) ((2 : ℝ) ^ m)) ▸ (lt_div_iff₀ h2pos).mp h2⟩
      exact hfl.symm
    rw [Finset.sum_eq_single j₀ (fun j hjS hjne ↦ by simp [huniq j hjS hjne])
      (fun hnot ↦ absurd hj₀_mem hnot)]
    simp [dyadicApprox, hc, he_mem, j₀]
  · rw [Finset.sum_eq_zero]
    · simp [dyadicApprox, hc]
    · intro j _
      have he_not : e ∉ B j := fun ⟨hc', _⟩ ↦ hc hc'
      simp [he_not]

/-- Realizes `IsCompensatedPoissonIntegral` explicitly as `finitePoissonIntegral` for any
deterministic $L^2(\lambda)$ integrand `h` under `[IsFiniteMeasure lam]`. -/
theorem isCompensatedPoissonIntegral_of_finiteMeasure
    {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    {P : Measure Ω} [IsFiniteMeasure lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (hnull : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {t T : ℝ≥0} (htT : t ≤ T) {h : NonZeroEuclidean k → ℝ}
    (hm : Measurable h) (hL2 : MemLp h 2 lam) :
    IsCompensatedPoissonIntegral ℱ N lam P
      (fun r e _ ↦ if t < r ∧ r ≤ T then h e else 0)
      (fun s ω ↦ finitePoissonIntegral N lam h t T s ω) := by
  have := hN.isProbabilityMeasure
  have hL1 : Integrable h lam := hL2.integrable one_le_two
  let Λ : Measure (ℝ≥0 × NonZeroEuclidean k) := nnvolume.prod lam
  have hΛ_fin : ∀ s : ℝ≥0, Λ (Set.Ioc (min t s) (min T s) ×ˢ Set.univ) < ⊤ := by
    intro s
    simp only [Λ, Measure.prod_prod, nnvolume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top lam _)
  have hmeas_I : ∀ s : ℝ≥0, Measurable (fun ω ↦ finitePoissonIntegral N lam h t T s ω) := by
    intro s
    have hrest : Measurable (fun μ : Measure (ℝ≥0 × NonZeroEuclidean k) ↦
        μ.restrict (Set.Ioc (min t s) (min T s) ×ˢ Set.univ)) :=
      measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ)
    have hint : Measurable (fun ω ↦
        ∫ p in Set.Ioc (min t s) (min T s) ×ˢ Set.univ, h p.2 ∂(N ω)) :=
      (measurable_integral_measure (hm.comp measurable_snd)).comp (hrest.comp hN.measurable)
    exact hint.sub measurable_const
  have hcad_I : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ finitePoissonIntegral N lam h t T s ω) := by
    have hΛ_Ioc : Integrable (fun p : ℝ≥0 × NonZeroEuclidean k ↦ h p.2)
        (Λ.restrict (Set.Ioc t T ×ˢ Set.univ)) := by
      rw [show Λ.restrict (Set.Ioc t T ×ˢ Set.univ) = (nnvolume.restrict (Set.Ioc t T)).prod lam
        from prod_restrict_Ioc_univ lam t T]
      simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ))
        (hs := by rw [nnvolume_Ioc t T]; exact ENNReal.coe_ne_top)).mul_prod hL1
    have hae_int : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × NonZeroEuclidean k ↦ h p.2)
        ((N ω).restrict (Set.Ioc t T ×ˢ Set.univ)) := by
      have h := hN.ae_integrable
        ((hm.comp measurable_snd).indicator (measurableSet_Ioc.prod MeasurableSet.univ))
        ((integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mpr hΛ_Ioc)
      filter_upwards [h] with ω hω
      exact (integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mp hω
    filter_upwards [hae_int] with ω hω
    have hcont : Continuous (fun s : ℝ≥0 ↦
        ((min T s : ℝ) - (min t s : ℝ)) * ∫ e, h e ∂lam) :=
      ((NNReal.continuous_coe.comp (continuous_const.min continuous_id)).sub
        (NNReal.continuous_coe.comp (continuous_const.min continuous_id))).mul continuous_const
    exact (isCadlag_finitePoissonIntegral_path hm htT hω).sub hcont.isCadlag
  have hL_I : ∀ s : ℝ≥0, MemLp (fun ω ↦ finitePoissonIntegral N lam h t T s ω) 2 P := by
    intro s
    let g : ℝ≥0 × NonZeroEuclidean k → ℝ :=
      (Set.Ioc (min t s) (min T s) ×ˢ Set.univ).indicator (fun p ↦ h p.2)
    have hg_meas : Measurable g :=
      (hm.comp measurable_snd).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    have hg_L1 : Integrable g Λ := by
      rw [integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ), IntegrableOn,
        show Λ.restrict (Set.Ioc (min t s) (min T s) ×ˢ Set.univ) =
          (nnvolume.restrict (Set.Ioc (min t s) (min T s))).prod lam
          from prod_restrict_Ioc_univ lam (min t s) (min T s)]
      simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ))
        (hs := by rw [nnvolume_Ioc (min t s) (min T s)]; exact ENNReal.coe_ne_top)).mul_prod hL1
    have hg_L2 : Integrable (fun p ↦ g p ^ 2) Λ := by
      have hsq : (fun p : ℝ≥0 × NonZeroEuclidean k ↦ g p ^ 2) =
          (Set.Ioc (min t s) (min T s) ×ˢ Set.univ).indicator (fun p ↦ h p.2 ^ 2) := by
        ext p
        by_cases hp : p ∈ Set.Ioc (min t s) (min T s) ×ˢ Set.univ <;> simp [g, hp]
      rw [hsq, integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ), IntegrableOn,
        show Λ.restrict (Set.Ioc (min t s) (min T s) ×ˢ Set.univ) =
          (nnvolume.restrict (Set.Ioc (min t s) (min T s))).prod lam
          from prod_restrict_Ioc_univ lam (min t s) (min T s)]
      simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ))
        (hs := by rw [nnvolume_Ioc (min t s) (min T s)]; exact ENNReal.coe_ne_top)).mul_prod
        ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hL2)
    have hmem_int : MemLp (fun ω ↦ ∫ p, g p ∂(N ω)) 2 P :=
      hN.memLp_two_integral hg_meas hg_L1 hg_L2
    have hsub : MemLp (fun ω ↦ (∫ p, g p ∂(N ω)) -
        ((min T s : ℝ) - (min t s : ℝ)) * ∫ e, h e ∂lam) 2 P :=
      hmem_int.sub (memLp_const (((min T s : ℝ) - (min t s : ℝ)) * ∫ e, h e ∂lam))
    refine hsub.ae_eq (ae_of_all P fun ω ↦ ?_)
    simp only [g, finitePoissonIntegral, integral_indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hzero_I : ∀ᵐ ω ∂P, finitePoissonIntegral N lam h t T 0 ω = 0 :=
    ae_of_all P fun ω ↦ finitePoissonIntegral_eq_zero_of_le N lam h htT zero_le ω
  refine IsCompensatedPoissonIntegral.of_seq hN hN_adapt hN_indep hnull
    hmeas_I hcad_I hL_I hzero_I ?_
  intro u
  let a := min t u
  let b := min T u
  have hab : a ≤ b := min_le_min htT le_rfl
  let S : ℕ → Finset ℤ := fun m ↦ Finset.Icc (-(((m : ℤ) + 1) * (2 : ℤ) ^ m))
    (((m : ℤ) + 1) * (2 : ℤ) ^ m)
  let B : ℕ → ℤ → Set (NonZeroEuclidean k) := fun m j ↦
    {e | |h e| ≤ (m : ℝ) + 1 ∧ (j : ℝ) / (2 : ℝ) ^ m ≤ h e ∧
      h e < ((j : ℝ) + 1) / (2 : ℝ) ^ m}
  have hB_meas : ∀ m j, MeasurableSet (B m j) := fun m j ↦
    (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const).inter
      ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const))
  let terms : ℕ → List (SimplePoissonTerm k Ω) := fun m ↦
    (S m).toList.map fun j ↦
      ⟨a, b, B m j, fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m⟩
  have hvalid : ∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ lam P term := by
    intro m term hmem
    rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
    exact isValidSimplePoissonTerm_iff.mpr
      ⟨hab, hB_meas m j, measure_lt_top lam _, stronglyMeasurable_const, memLp_const _⟩
  have hL2_approx : Tendsto (fun m ↦ ∫ e, (dyadicApprox m h e - h e) ^ 2 ∂lam) atTop (𝓝 0) := by
    have hdom_int : Integrable (fun e ↦ (1 + |h e|) ^ 2) lam := by
      have hm1 : MemLp (fun e : NonZeroEuclidean k ↦ 1 + |h e|) 2 lam :=
        (memLp_const 1).add hL2.abs
      exact (memLp_two_iff_integrable_sq hm1.aestronglyMeasurable).mp hm1
    have hmeas_diff : ∀ m, AEStronglyMeasurable (fun e ↦ (dyadicApprox m h e - h e) ^ 2) lam :=
      fun m ↦ ((measurable_dyadicApprox m hm).sub hm).pow_const 2 |>.aestronglyMeasurable
    have hbound_diff : ∀ m, ∀ᵐ e ∂lam, ‖(dyadicApprox m h e - h e) ^ 2‖ ≤ (1 + |h e|) ^ 2 :=
      fun m ↦ ae_of_all lam fun e ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq,
          abs_of_nonneg (by positivity : 0 ≤ 1 + |h e|)]
        exact abs_dyadicApprox_sub_le m h e
    have hpt_diff : ∀ᵐ e ∂lam,
        Tendsto (fun m ↦ (dyadicApprox m h e - h e) ^ 2) atTop (𝓝 0) := by
      refine ae_of_all lam fun e ↦ ?_
      simpa using ((tendsto_dyadicApprox h e).sub (tendsto_const_nhds (x := h e))).pow 2
    simpa using tendsto_integral_of_dominated_convergence (fun e ↦ (1 + |h e|) ^ 2)
      hmeas_diff hdom_int hbound_diff hpt_diff
  have heval_eq : ∀ m r e ω,
      simplePoissonEval (terms m) r e ω =
        (Set.Ioc a b).indicator (fun _ ↦ dyadicApprox m h e) r := by
    intro m r e ω
    simp only [simplePoissonEval_def, terms, List.map_map, Function.comp_def]
    rw [list_sum_map_toList (S m) fun j ↦
      (Set.Ioc a b ×ˢ B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) (r, e)]
    have hsum : ∑ j ∈ S m, (Set.Ioc a b ×ˢ B m j).indicator
        (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) (r, e) =
        (Set.Ioc a b).indicator (fun _ ↦ ∑ j ∈ S m,
          (B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) e) r := by
      by_cases hr : r ∈ Set.Ioc a b
      · simp only [Set.indicator_of_mem hr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases he : e ∈ B m j <;> simp [hr, he]
      · simp only [Set.indicator_of_notMem hr]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hr]
    rw [hsum, dyadicApprox_eq_sum m h e]
  let μu := ((nnvolume.restrict (Set.Ioc 0 u)).prod lam).prod P
  have htend_eval : Tendsto (fun m ↦ eLpNorm
      (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
        simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
          (if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0)) 2 μu) atTop (𝓝 0) := by
    have hmem_eval : ∀ m, MemLp (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
        simplePoissonEval (terms m) p.1.1 p.1.2 p.2) 2 μu := fun m ↦
      memLp_simplePoissonEval u (terms m) (hvalid m)
    have hmem_H : MemLp (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
        if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0) 2 μu := by
      have heq_H : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0) =
          fun p ↦ (Set.Ioc t T).indicator (fun _ ↦ (1 : ℝ)) p.1.1 * h p.1.2 := by
        ext ⟨⟨r, e⟩, ω⟩
        by_cases hr : t < r ∧ r ≤ T <;> simp [Set.mem_Ioc, hr]
      rw [heq_H]
      have hmeas_H : AEStronglyMeasurable (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          (Set.Ioc t T).indicator (fun _ ↦ (1 : ℝ)) p.1.1 * h p.1.2) μu :=
        (((measurable_one.indicator measurableSet_Ioc).comp
          (measurable_fst.comp measurable_fst)).mul
          (hm.comp (measurable_snd.comp measurable_fst))).stronglyMeasurable.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hmeas_H).mpr ?_
      let f₁ : ℝ≥0 × NonZeroEuclidean k → ℝ :=
        fun q ↦ (Set.Ioc t T).indicator (fun _ ↦ (1 : ℝ)) q.1 * h q.2 ^ 2
      have hsq : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            ((Set.Ioc t T).indicator (fun _ ↦ (1 : ℝ)) p.1.1 * h p.1.2) ^ 2) =
          fun p ↦ f₁ p.1 * (1 : ℝ) := by
        ext ⟨⟨r, e⟩, ω⟩
        by_cases hr : r ∈ Set.Ioc t T <;> simp [f₁, hr]
      rw [hsq]
      have hf₁ : Integrable f₁ ((nnvolume.restrict (Set.Ioc 0 u)).prod lam) := by
        have hf₁_raw : Integrable f₁ (nnvolume.prod lam) :=
          (integrableOn_const (C := (1 : ℝ))
            (hs := by rw [nnvolume_Ioc t T]; exact ENNReal.coe_ne_top)).integrable_indicator
            measurableSet_Ioc |>.mul_prod
            ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hL2)
        exact hf₁_raw.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      exact hf₁.mul_prod (integrable_const (1 : ℝ))
    have h_sq_eq : ∀ m, ∫ p : (ℝ≥0 × NonZeroEuclidean k) × Ω,
        (simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
          (if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0)) ^ 2 ∂μu =
        ((b : ℝ) - (a : ℝ)) * ∫ e, (dyadicApprox m h e - h e) ^ 2 ∂lam := by
      intro m
      have hae_sub : (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
            (simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
              (if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0)) ^ 2) =ᵐ[μu]
          fun p ↦ ((Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.1.1 *
            (dyadicApprox m h p.1.2 - h p.1.2) ^ 2) * (1 : ℝ) := by
        have hIoc_sub : ∀ᵐ p : (ℝ≥0 × NonZeroEuclidean k) × Ω ∂μu,
            p.1.1 ∈ Set.Ioc 0 u := by
          rw [ae_iff]
          have heq : {p : (ℝ≥0 × NonZeroEuclidean k) × Ω | p.1.1 ∉ Set.Ioc 0 u} =
              ((Set.Ioc 0 u)ᶜ ×ˢ (Set.univ : Set (NonZeroEuclidean k))) ×ˢ
                (Set.univ : Set Ω) := by
            ext ⟨⟨r, e⟩, ω⟩; simp
          rw [heq, Measure.prod_prod, Measure.prod_prod,
            Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
            measure_empty, zero_mul, zero_mul]
        filter_upwards [hIoc_sub] with ⟨⟨r, e⟩, ω⟩ hr
        have hiff : r ∈ Set.Ioc a b ↔ t < r ∧ r ≤ T := by
          rcases hr with ⟨_, hru⟩
          simp only [a, b, Set.mem_Ioc, min_lt_iff, le_min_iff]
          constructor
          · rintro ⟨htr, hrT, _⟩
            exact ⟨htr.resolve_right (not_lt.mpr hru), hrT⟩
          · rintro ⟨htr, hrT⟩
            exact ⟨Or.inl htr, hrT, hru⟩
        rw [heval_eq]
        by_cases hmem : r ∈ Set.Ioc a b
        · have hmem' : t < r ∧ r ≤ T := hiff.mp hmem
          simp [hmem, hmem'.1, hmem'.2]
        · have hmem' : ¬ (t < r ∧ r ≤ T) := fun h' ↦ hmem (hiff.mpr h')
          simp only [Set.indicator_of_notMem hmem, zero_mul, mul_one]
          by_cases h1 : t < r
          · have h2 : ¬ r ≤ T := fun h2 ↦ hmem' ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
      rw [integral_congr_ae hae_sub, integral_prod_mul
        (f := fun q : ℝ≥0 × NonZeroEuclidean k ↦
          (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) q.1 * (dyadicApprox m h q.2 - h q.2) ^ 2)
        (g := fun _ : Ω ↦ (1 : ℝ)),
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, mul_one,
        mul_one,
        integral_prod_mul
          (f := fun r : ℝ≥0 ↦ (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) r)
          (g := fun e : NonZeroEuclidean k ↦ (dyadicApprox m h e - h e) ^ 2),
        integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply measurableSet_Ioc]
      have hinter : Set.Ioc a b ∩ Set.Ioc 0 u = Set.Ioc a b := by
        refine Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ?_ ?_)
        · exact (bot_le : (0 : ℝ≥0) ≤ a)
        · exact min_le_right _ _
      rw [hinter, nnvolume_Ioc a b, ENNReal.coe_toReal, NNReal.coe_sub hab]
    have htend_sq : Tendsto (fun m ↦ ∫ p : (ℝ≥0 × NonZeroEuclidean k) × Ω,
        (simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
          (if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0)) ^ 2 ∂μu) atTop (𝓝 0) := by
      simp_rw [h_sq_eq]
      simpa using (tendsto_const_nhds.mul hL2_approx :
        Tendsto (fun m ↦ ((b : ℝ) - (a : ℝ)) * ∫ e, (dyadicApprox m h e - h e) ^ 2 ∂lam)
          atTop (𝓝 (((b : ℝ) - (a : ℝ)) * 0)))
    have hnorm_eq : ∀ m, eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦
          simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
            (if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0)) 2 μu =
        ENNReal.ofReal (Real.sqrt (∫ p : (ℝ≥0 × NonZeroEuclidean k) × Ω,
          (simplePoissonEval (terms m) p.1.1 p.1.2 p.2 -
            (if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0)) ^ 2 ∂μu)) := by
      intro m
      have heq_sq := ((hmem_eval m).sub hmem_H).eLpNorm_eq_integral_rpow_norm
        two_ne_zero (by norm_num)
      change eLpNorm ((fun p ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2) -
          fun p ↦ if t < p.1.1 ∧ p.1.1 ≤ T then h p.1.2 else 0) 2 μu = _
      rw [heq_sq, Real.sqrt_eq_rpow]
      norm_num
    simp_rw [hnorm_eq]
    exact (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp htend_sq |>.congr
      (fun _ ↦ rfl) |>.mono_right (by simp)
  have htend_gain : Tendsto (fun m ↦ eLpNorm (fun ω ↦
      simplePoissonGain N lam (terms m) u ω - finitePoissonIntegral N lam h t T u ω) 2 P)
      atTop (𝓝 0) := by
    have hN_fin : ∀ᵐ ω ∂P, N ω (Set.Ioc a b ×ˢ Set.univ) < ⊤ :=
      hN.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin u)
    have hN_int : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × NonZeroEuclidean k ↦ h p.2)
        ((N ω).restrict (Set.Ioc a b ×ˢ Set.univ)) := by
      have hΛ_res : Integrable ((Set.Ioc a b ×ˢ (Set.univ : Set (NonZeroEuclidean k))).indicator
          (fun p : ℝ≥0 × NonZeroEuclidean k ↦ h p.2)) Λ := by
        rw [integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ), IntegrableOn,
          show Λ.restrict (Set.Ioc a b ×ˢ Set.univ) = (nnvolume.restrict (Set.Ioc a b)).prod lam
            from prod_restrict_Ioc_univ lam a b]
        simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ))
          (hs := by rw [nnvolume_Ioc a b]; exact ENNReal.coe_ne_top)).mul_prod hL1
      filter_upwards [hN.ae_integrable
        ((hm.comp measurable_snd).indicator (measurableSet_Ioc.prod MeasurableSet.univ))
        hΛ_res] with ω hω
      exact (integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ)).mp hω
    have hgain_ae : ∀ m, ∀ᵐ ω ∂P,
        simplePoissonGain N lam (terms m) u ω - finitePoissonIntegral N lam h t T u ω =
        (∫ p, (Set.Ioc a b ×ˢ (Set.univ : Set (NonZeroEuclidean k))).indicator
          (fun p ↦ dyadicApprox m h p.2 - h p.2) p ∂(N ω)) -
        ∫ p, (Set.Ioc a b ×ˢ (Set.univ : Set (NonZeroEuclidean k))).indicator
          (fun p ↦ dyadicApprox m h p.2 - h p.2) p ∂Λ := by
      intro m
      filter_upwards [hN_fin, hN_int] with ω hfin hint_ω
      have : IsFiniteMeasure ((N ω).restrict (Set.Ioc a b ×ˢ Set.univ)) :=
        ⟨by simp [hfin]⟩
      have hN_sum : ∑ j ∈ S m, ((j : ℝ) / (2 : ℝ) ^ m) *
            (N ω (Set.Ioc a b ×ˢ B m j)).toReal =
          ∫ p in Set.Ioc a b ×ˢ Set.univ, dyadicApprox m h p.2 ∂(N ω) := by
        have hmeas_term : ∀ j ∈ S m, Integrable (fun p : ℝ≥0 × NonZeroEuclidean k ↦
              (Set.Ioc a b ×ˢ B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) p)
            ((N ω).restrict (Set.Ioc a b ×ˢ Set.univ)) := fun j _ ↦
          integrable_indicator_iff (measurableSet_Ioc.prod (hB_meas m j)) |>.mpr
            (integrableOn_const (C := (j : ℝ) / (2 : ℝ) ^ m) (hs := (measure_lt_top _ _).ne))
        calc ∑ j ∈ S m, ((j : ℝ) / (2 : ℝ) ^ m) * (N ω (Set.Ioc a b ×ˢ B m j)).toReal
            = ∑ j ∈ S m, ∫ p in Set.Ioc a b ×ˢ Set.univ,
                (Set.Ioc a b ×ˢ B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) p ∂(N ω) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp_rw [integral_indicator (measurableSet_Ioc.prod (hB_meas m j)),
                setIntegral_const, smul_eq_mul, Measure.real, Measure.restrict_apply
                  (measurableSet_Ioc.prod (hB_meas m j)), Set.inter_eq_left.mpr
                  (Set.prod_mono Subset.rfl (Set.subset_univ _))]
              ring
          _ = ∫ p in Set.Ioc a b ×ˢ Set.univ, ∑ j ∈ S m,
                (Set.Ioc a b ×ˢ B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) p ∂(N ω) :=
              (integral_finsetSum _ hmeas_term).symm
          _ = ∫ p in Set.Ioc a b ×ˢ Set.univ, dyadicApprox m h p.2 ∂(N ω) := by
              refine setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
                fun ⟨r, e⟩ hr ↦ ?_
              dsimp only
              rw [← dyadicApprox_eq_sum m h e]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hr1 : r ∈ Set.Ioc a b := (Set.mem_prod.mp hr).1
              by_cases he : e ∈ B m j
              · have he' : |h e| ≤ (m : ℝ) + 1 ∧ (j : ℝ) / (2 : ℝ) ^ m ≤ h e ∧
                    h e < ((j : ℝ) + 1) / (2 : ℝ) ^ m := he
                have h1 : (Set.Ioc a b ×ˢ B m j).indicator
                    (fun _ : ℝ≥0 × NonZeroEuclidean k ↦ (j : ℝ) / (2 : ℝ) ^ m) (r, e) =
                    (j : ℝ) / (2 : ℝ) ^ m :=
                  Set.indicator_of_mem (Set.mk_mem_prod hr1 he) _
                have h2 : ({x : NonZeroEuclidean k | |h x| ≤ (m : ℝ) + 1 ∧
                      (j : ℝ) / (2 : ℝ) ^ m ≤ h x ∧
                      h x < ((j : ℝ) + 1) / (2 : ℝ) ^ m}).indicator
                    (fun _ : NonZeroEuclidean k ↦ (j : ℝ) / (2 : ℝ) ^ m) e =
                    (j : ℝ) / (2 : ℝ) ^ m :=
                  Set.indicator_of_mem he' _
                rw [h1, h2]
              · have he' : ¬(|h e| ≤ (m : ℝ) + 1 ∧ (j : ℝ) / (2 : ℝ) ^ m ≤ h e ∧
                    h e < ((j : ℝ) + 1) / (2 : ℝ) ^ m) := he
                have h1 : (Set.Ioc a b ×ˢ B m j).indicator
                    (fun _ : ℝ≥0 × NonZeroEuclidean k ↦ (j : ℝ) / (2 : ℝ) ^ m) (r, e) = 0 :=
                  Set.indicator_of_notMem (fun (hmem : (r, e) ∈ Set.Ioc a b ×ˢ B m j) ↦ he hmem.2) _
                have h2 : ({x : NonZeroEuclidean k | |h x| ≤ (m : ℝ) + 1 ∧
                      (j : ℝ) / (2 : ℝ) ^ m ≤ h x ∧
                      h x < ((j : ℝ) + 1) / (2 : ℝ) ^ m}).indicator
                    (fun _ : NonZeroEuclidean k ↦ (j : ℝ) / (2 : ℝ) ^ m) e = 0 :=
                  Set.indicator_of_notMem he' _
                rw [h1, h2]
      have hlam_sum : ∑ j ∈ S m, ((j : ℝ) / (2 : ℝ) ^ m) * (lam (B m j)).toReal =
          ∫ e, dyadicApprox m h e ∂lam := by
        have hmeas_term : ∀ j ∈ S m, Integrable (fun e : NonZeroEuclidean k ↦
            (B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) e) lam := fun j _ ↦
          integrable_indicator_iff (hB_meas m j) |>.mpr
            (integrableOn_const (C := (j : ℝ) / (2 : ℝ) ^ m) (hs := (measure_lt_top _ _).ne))
        calc ∑ j ∈ S m, ((j : ℝ) / (2 : ℝ) ^ m) * (lam (B m j)).toReal
            = ∑ j ∈ S m, ∫ e, (B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) e ∂lam := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [integral_indicator (hB_meas m j), setIntegral_const, smul_eq_mul, Measure.real,
                mul_comm]
          _ = ∫ e, ∑ j ∈ S m, (B m j).indicator (fun _ ↦ (j : ℝ) / (2 : ℝ) ^ m) e ∂lam :=
              (integral_finsetSum _ hmeas_term).symm
          _ = ∫ e, dyadicApprox m h e ∂lam := by
              congr 1; ext e; exact dyadicApprox_eq_sum m h e
      have hgain_expand : simplePoissonGain N lam (terms m) u ω =
          ∑ j ∈ S m, ((j : ℝ) / (2 : ℝ) ^ m) * (N ω (Set.Ioc a b ×ˢ B m j)).toReal -
          ((b : ℝ) - (a : ℝ)) * ∑ j ∈ S m, ((j : ℝ) / (2 : ℝ) ^ m) * (lam (B m j)).toReal := by
        simp only [simplePoissonGain_def, terms, List.map_map, Function.comp_def]
        rw [list_sum_map_toList]
        have ha_min : min a u = a := min_eq_left (min_le_right t u)
        have hb_min : min b u = b := min_eq_left (min_le_right T u)
        simp_rw [ha_min, hb_min, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_hm : Integrable (fun p : ℝ≥0 × NonZeroEuclidean k ↦ dyadicApprox m h p.2)
          ((N ω).restrict (Set.Ioc a b ×ˢ Set.univ)) := by
        refine Integrable.of_bound
          ((measurable_dyadicApprox m hm).comp measurable_snd).aestronglyMeasurable
          ((m : ℝ) + 2) (ae_of_all _ fun ⟨_, e⟩ ↦ ?_)
        by_cases hc : |h e| ≤ (m : ℝ) + 1
        · have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hfl : ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) / (2 : ℝ) ^ m ≤ h e :=
            (div_le_iff₀ h2pos).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))
          have hcl : h e - 1 < ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) / (2 : ℝ) ^ m := by
            have hlt : (2 : ℝ) ^ m * h e < (⌊(2 : ℝ) ^ m * h e⌋ : ℝ) + 1 := Int.lt_floor_add_one _
            have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            nlinarith [div_mul_cancel₀ ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) h2pos.ne']
          simp only [dyadicApprox, hc, ↓reduceIte, Real.norm_eq_abs, abs_le]
          rcases abs_le.mp hc with ⟨hlo, hhi⟩
          constructor <;> linarith
        · simp [dyadicApprox, hc, show (0 : ℝ) ≤ (m : ℝ) + 2 by positivity]
      have hhm_lam : Integrable (dyadicApprox m h) lam := by
        refine Integrable.of_bound (measurable_dyadicApprox m hm).aestronglyMeasurable
          ((m : ℝ) + 2) (ae_of_all _ fun e ↦ ?_)
        by_cases hc : |h e| ≤ (m : ℝ) + 1
        · have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hfl : ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) / (2 : ℝ) ^ m ≤ h e :=
            (div_le_iff₀ h2pos).mpr ((Int.floor_le _).trans_eq (mul_comm _ _))
          have hcl : h e - 1 < ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) / (2 : ℝ) ^ m := by
            have hlt : (2 : ℝ) ^ m * h e < (⌊(2 : ℝ) ^ m * h e⌋ : ℝ) + 1 := Int.lt_floor_add_one _
            have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            nlinarith [div_mul_cancel₀ ((⌊(2 : ℝ) ^ m * h e⌋ : ℝ)) h2pos.ne']
          simp only [dyadicApprox, hc, ↓reduceIte, Real.norm_eq_abs, abs_le]
          rcases abs_le.mp hc with ⟨hlo, hhi⟩
          constructor <;> linarith
        · simp [dyadicApprox, hc, show (0 : ℝ) ≤ (m : ℝ) + 2 by positivity]
      have hΛ_ind : ∫ p, (Set.Ioc a b ×ˢ (Set.univ : Set (NonZeroEuclidean k))).indicator
            (fun p ↦ dyadicApprox m h p.2 - h p.2) p ∂Λ =
          ((b : ℝ) - (a : ℝ)) * (∫ e, dyadicApprox m h e ∂lam - ∫ e, h e ∂lam) := by
        rw [integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
          show Λ.restrict (Set.Ioc a b ×ˢ Set.univ) = (nnvolume.restrict (Set.Ioc a b)).prod lam
            from prod_restrict_Ioc_univ lam a b,
          show (∫ p : ℝ≥0 × NonZeroEuclidean k, dyadicApprox m h p.2 - h p.2
            ∂((nnvolume.restrict (Set.Ioc a b)).prod lam)) =
            ∫ p : ℝ≥0 × NonZeroEuclidean k, (1 : ℝ) * (dyadicApprox m h p.2 - h p.2)
              ∂((nnvolume.restrict (Set.Ioc a b)).prod lam) by
            simp only [one_mul],
          integral_prod_mul (f := fun _ : ℝ≥0 ↦ (1 : ℝ))
            (g := fun e : NonZeroEuclidean k ↦ dyadicApprox m h e - h e),
          integral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_apply_univ, nnvolume_Ioc a b, ENNReal.coe_toReal, NNReal.coe_sub hab,
          integral_sub hhm_lam hL1]
      have hN_ind : ∫ p, (Set.Ioc a b ×ˢ (Set.univ : Set (NonZeroEuclidean k))).indicator
            (fun p ↦ dyadicApprox m h p.2 - h p.2) p ∂(N ω) =
          ∫ p in Set.Ioc a b ×ˢ Set.univ, dyadicApprox m h p.2 ∂(N ω) -
            ∫ p in Set.Ioc a b ×ˢ Set.univ, h p.2 ∂(N ω) := by
        rw [integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
          integral_sub hint_hm hint_ω]
      rw [hgain_expand, hN_sum, hlam_sum, finitePoissonIntegral, hN_ind, hΛ_ind]
      dsimp only [a, b]
      simp only [NNReal.coe_min]
      ring
    have h_sq_eq : ∀ m, ∫ ω, (simplePoissonGain N lam (terms m) u ω -
          finitePoissonIntegral N lam h t T u ω) ^ 2 ∂P =
        ((b : ℝ) - (a : ℝ)) * ∫ e, (dyadicApprox m h e - h e) ^ 2 ∂lam := by
      intro m
      let g : ℝ≥0 × NonZeroEuclidean k → ℝ :=
        (Set.Ioc a b ×ˢ Set.univ).indicator (fun p ↦ dyadicApprox m h p.2 - h p.2)
      have hg_meas : Measurable g :=
        ((measurable_dyadicApprox m hm).sub hm).comp measurable_snd |>.indicator
          (measurableSet_Ioc.prod MeasurableSet.univ)
      have hdiff_L2 : MemLp (fun e ↦ dyadicApprox m h e - h e) 2 lam := by
        have hdom : MemLp (fun e : NonZeroEuclidean k ↦ 1 + |h e|) 2 lam :=
          (memLp_const 1).add hL2.abs
        exact hdom.mono (((measurable_dyadicApprox m hm).sub hm).aestronglyMeasurable)
          (ae_of_all lam fun e ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by positivity : 0 ≤ 1 + |h e|)]
            exact abs_dyadicApprox_sub_le m h e)
      have hg_L1 : Integrable g Λ := by
        rw [integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ), IntegrableOn,
          show Λ.restrict (Set.Ioc a b ×ˢ Set.univ) = (nnvolume.restrict (Set.Ioc a b)).prod lam
            from prod_restrict_Ioc_univ lam a b]
        simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ))
          (hs := by rw [nnvolume_Ioc a b]; exact ENNReal.coe_ne_top)).mul_prod
          (hdiff_L2.integrable one_le_two)
      have hg_L2 : Integrable (fun p ↦ g p ^ 2) Λ := by
        have hsq : (fun p : ℝ≥0 × NonZeroEuclidean k ↦ g p ^ 2) =
            (Set.Ioc a b ×ˢ Set.univ).indicator (fun p ↦ (dyadicApprox m h p.2 - h p.2) ^ 2) := by
          ext p
          by_cases hp : p ∈ Set.Ioc a b ×ˢ Set.univ <;> simp [g, hp]
        rw [hsq, integrable_indicator_iff (measurableSet_Ioc.prod MeasurableSet.univ), IntegrableOn,
          show Λ.restrict (Set.Ioc a b ×ˢ Set.univ) = (nnvolume.restrict (Set.Ioc a b)).prod lam
            from prod_restrict_Ioc_univ lam a b]
        simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ))
          (hs := by rw [nnvolume_Ioc a b]; exact ENNReal.coe_ne_top)).mul_prod
          ((memLp_two_iff_integrable_sq hdiff_L2.aestronglyMeasurable).mp hdiff_L2)
      have hcov := hN.integral_sub_mul_sub hg_meas hg_meas hg_L1 hg_L1 hg_L2 hg_L2
      have hae_sq : (fun ω ↦ (simplePoissonGain N lam (terms m) u ω -
            finitePoissonIntegral N lam h t T u ω) ^ 2) =ᵐ[P]
          fun ω ↦ (∫ p, g p ∂(N ω) - ∫ p, g p ∂Λ) * (∫ p, g p ∂(N ω) - ∫ p, g p ∂Λ) := by
        filter_upwards [hgain_ae m] with ω hω
        rw [hω, sq]
      rw [integral_congr_ae hae_sq, hcov]
      have hsq : (fun p : ℝ≥0 × NonZeroEuclidean k ↦ g p * g p) =
          fun p ↦ (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            (dyadicApprox m h p.2 - h p.2) ^ 2 := by
        ext ⟨r, e⟩
        by_cases hr : r ∈ Set.Ioc a b <;> simp [g, hr, sq]
      rw [hsq, integral_prod_mul
          (f := fun r : ℝ≥0 ↦ (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) r)
          (g := fun e : NonZeroEuclidean k ↦ (dyadicApprox m h e - h e) ^ 2),
        integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, nnvolume_Ioc a b, ENNReal.coe_toReal, NNReal.coe_sub hab]
    have htend_sq : Tendsto (fun m ↦ ∫ ω, (simplePoissonGain N lam (terms m) u ω -
        finitePoissonIntegral N lam h t T u ω) ^ 2 ∂P) atTop (𝓝 0) := by
      simp_rw [h_sq_eq]
      simpa using (tendsto_const_nhds.mul hL2_approx :
        Tendsto (fun m ↦ ((b : ℝ) - (a : ℝ)) * ∫ e, (dyadicApprox m h e - h e) ^ 2 ∂lam)
          atTop (𝓝 (((b : ℝ) - (a : ℝ)) * 0)))
    have hnorm_eq : ∀ m, eLpNorm (fun ω ↦ simplePoissonGain N lam (terms m) u ω -
          finitePoissonIntegral N lam h t T u ω) 2 P =
        ENNReal.ofReal (Real.sqrt (∫ ω, (simplePoissonGain N lam (terms m) u ω -
          finitePoissonIntegral N lam h t T u ω) ^ 2 ∂P)) := by
      intro m
      have hmem : MemLp (fun ω ↦ simplePoissonGain N lam (terms m) u ω -
          finitePoissonIntegral N lam h t T u ω) 2 P :=
        (memLp_simplePoissonGain hN hN_indep u (terms m) (hvalid m)).sub (hL_I u)
      simp [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num),
        Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]
    exact (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp htend_sq |>.congr
      (fun _ ↦ rfl) |>.mono_right (by simp)
  exact ⟨terms, hvalid, htend_eval, htend_gain⟩

/-- Constant scalar compensated Poisson integral evaluation under `[IsFiniteMeasure lam]`. -/
theorem isCompensatedPoissonIntegral_const_finite
    {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    {P : Measure Ω} [IsFiniteMeasure lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (hnull : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {t T : ℝ≥0} (htT : t ≤ T) (c : ℝ) :
    IsCompensatedPoissonIntegral ℱ N lam P
      (fun r _ _ ↦ if t < r ∧ r ≤ T then c else 0)
      (fun s ω ↦ finitePoissonIntegral N lam (fun _ ↦ c) t T s ω) :=
  isCompensatedPoissonIntegral_of_finiteMeasure hN hN_adapt hN_indep hnull htT
    measurable_const (memLp_const c)

/-- Constant vector compensated Poisson integral evaluation under `[IsFiniteMeasure lam]`. -/
theorem isVecCompensatedPoissonIntegral_const_finite
    {d k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)}
    {P : Measure Ω} [IsFiniteMeasure lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (hnull : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {t T : ℝ≥0} (htT : t ≤ T) (v : EuclideanSpace ℝ (Fin d)) :
    IsVecCompensatedPoissonIntegral ℱ N lam P
      (fun r _ _ ↦ if t < r ∧ r ≤ T then v else 0)
      (fun s ω ↦ (N ω (Set.Ioc (min t s) (min T s) ×ˢ Set.univ)).toReal • v -
        (((min T s : ℝ) - (min t s : ℝ)) * (lam Set.univ).toReal) • v) := by
  refine isVecCompensatedPoissonIntegral_iff.mpr fun i ↦ ?_
  have hcomp := isCompensatedPoissonIntegral_const_finite hN hN_adapt hN_indep hnull htT (v.ofLp i)
  have heq1 : (fun r (_ : NonZeroEuclidean k) (_ : Ω) ↦
        (if t < r ∧ r ≤ T then v else 0).ofLp i) =
      fun r _ _ ↦ if t < r ∧ r ≤ T then v.ofLp i else 0 := by
    ext r e ω
    by_cases h : t < r ∧ r ≤ T <;> simp [h]
  have heq2 : (fun s ω ↦ ((N ω (Set.Ioc (min t s) (min T s) ×ˢ Set.univ)).toReal • v -
        (((min T s : ℝ) - (min t s : ℝ)) * (lam Set.univ).toReal) • v).ofLp i) =
      fun s ω ↦ finitePoissonIntegral N lam (fun _ ↦ v.ofLp i) t T s ω := by
    ext s ω
    simp [finitePoissonIntegral, smul_eq_mul, Measure.real]
    ring
  rw [heq1, heq2]
  exact hcomp

end FiniteMeasureRealization

end Papers.arxiv_2606_18433
