module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29564.ExtremeDegreeRankLaw

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.Portmanteau
import Papers.arxiv_2610_29564.WeakHubsAndComponents
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

/-!
# Vague Convergence of the Degree Point Process and Maximum Degree Law

This module formalizes Section 1.2.3 and the conclusion of Section 6 of arXiv:2610.29564 in the
infinite-mean regime $\alpha \in (0, 1)$ under standard Lean axioms: vague convergence in
distribution $\Psi_n \Rightarrow \Pi[h]$ of the rescaled degree point process, convergence in
distribution $\Delta_{(1)} / n \xrightarrow{d} h(Z_{(1)})$ of the rescaled maximum degree, and the
continuous Fréchet-transformed law and saturation atom at $1$ of Remark 1.8.

## Main declarations

- **Vague convergence $\Psi_n \Rightarrow \Pi[h]$ and $\Delta_{(1)} / n \xrightarrow{d} h(Z_{(1)})$
  (Theorem 6 `\label{thm:maxdegree}`)**:
  `Papers.arxiv_2610_29564.tendstoInDistribution_empiricalDegreeMeasure_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_empiricalDegreeMeasure`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_empiricalDegreeMeasure_graphLaw`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_maxDegree_div_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_maxDegree_div`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_maxDegree_div_graphLaw`.
- **CDF and saturation atom of $\Delta_{(1)}$ (Remark 1.8 `\label{oss:max_degree}`)**:
  `Papers.arxiv_2610_29564.tendsto_prob_maxDegree_div_le_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_prob_maxDegree_div_le`,
  `Papers.arxiv_2610_29564.tendsto_prob_maxDegree_div_pred_eq_one_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_prob_maxDegree_div_pred_eq_one`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.2.3 & Section 6 (`\label{sec:maxdegree}`, Theorem 6 `\label{thm:maxdegree}`, lines
  790–805 & 1995–2017):
  `tendstoInDistribution_empiricalDegreeMeasure_of_tendsto`,
  `tendstoInDistribution_empiricalDegreeMeasure`,
  `tendstoInDistribution_empiricalDegreeMeasure_graphLaw`,
  `tendstoInDistribution_maxDegree_div_of_tendsto`,
  `tendstoInDistribution_maxDegree_div`,
  `tendstoInDistribution_maxDegree_div_graphLaw`.
- Section 1.2.3, Remark 1.8 (`\label{oss:max_degree}`, lines 808–821):
  `tendsto_prob_maxDegree_div_le_of_tendsto`,
  `tendsto_prob_maxDegree_div_le`,
  `tendsto_prob_maxDegree_div_pred_eq_one_of_tendsto`,
  `tendsto_prob_maxDegree_div_pred_eq_one`.

## Formalization Notes

None in this module (Erratum 3 on Lemma 6.4 line 1911 is formalized in
`Papers.arxiv_2610_29564.ExtremeDegreeRankLaw`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### Common helpers -/

private lemma integrable_of_measurable_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma exp_neg_integral_le_one {f : C_c(UnitIoc, ℝ)} (hf : ∀ x, 0 ≤ f x)
    (ν : LocallyFiniteMeasure UnitIoc) :
    Real.exp (- ∫ y, f y ∂(ν : Measure UnitIoc)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf))

private lemma integrable_exp_neg_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → LocallyFiniteMeasure UnitIoc}
    (hg : Measurable g) {f : C_c(UnitIoc, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    Integrable (fun ω ↦ Real.exp (- ∫ y, f y ∂(g ω : Measure UnitIoc))) μ :=
  integrable_of_measurable_norm_le
    ((LocallyFiniteMeasure.continuous_exp_neg_integral f).measurable.comp hg)
    (C := 1) fun ω ↦ by
      rw [abs_of_nonneg (Real.exp_pos _).le]; exact exp_neg_integral_le_one hf (g ω)

private lemma tendsto_nat_mul_canonicalEps_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (canonicalEps α lam n) ^ α) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [canonicalEps_rpow_alpha hα hlam hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma card_le_of_lt_sortDesc {n : ℕ} (w : Fin n → ℝ) (r₀ : Fin n) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, w (Tuple.sortDesc w r₀) < w i) : S.card ≤ r₀.1 := by
  let σ := Tuple.sortDesc w
  have hsub : S ⊆ (Finset.Iio r₀).image σ := by
    intro i hi
    have hr : σ.symm i < r₀ := by
      by_contra hnlt
      have hanti := Tuple.antitone_sortDesc w (not_lt.mp hnlt)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, σ] at hanti
      exact not_lt_of_ge hanti (hS i hi)
    exact Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_Iio.mpr hr, σ.apply_symm_apply i⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fin.card_Iio r₀))

private lemma coreHub_of_one_le_mul {ε w : ℝ} (hε : 0 < ε) (h : 1 ≤ ε * w) : ε⁻¹ ≤ w := by
  have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hε.le)
  rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at this

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    have hpos : 0 ≤ v - u := sub_nonneg.mpr huv
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
    rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]]
    nlinarith
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h1 b a hb hba

/-! ### Vague convergence $\Psi_n \Rightarrow \Pi[h]$ and max degree (Theorem 6, Remark 1.8) -/

private lemma tendstoInDistribution_graphLaw_of_modelLaw {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {α lam : ℝ}
    {f : (n : ℕ) → SimpleGraph (Fin n) → E} {Z : PPPSpace → E}
    (h : TendstoInDistribution (fun n ω ↦ f n ω.2) atTop Z
      (fun n ↦ modelLaw n α (canonicalEps α lam n)) (pppLaw α lam : Measure PPPSpace)) :
    TendstoInDistribution f atTop Z
      (fun n ↦ graphLaw n α (canonicalEps α lam n)) (pppLaw α lam : Measure PPPSpace) := by
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, h.aemeasurable_limit, ?_⟩
  refine h.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change ((modelLaw n α (canonicalEps α lam n)).map (fun ω ↦ f n ω.2)) =
    ((graphLaw n α (canonicalEps α lam n)).map (f n))
  rw [graphLaw_def, Measure.map_map Measurable.of_discrete measurable_snd]
  rfl

private lemma tendsto_pppLaw_real_kthLargestAtom_ge {α lam r : ℝ} (hr : 0 < r) :
    Tendsto (fun K : ℕ ↦ (pppLaw α lam : Measure PPPSpace).real
      {μ : PPPSpace | r ≤ kthLargestAtom (K + 1) μ}) atTop (𝓝 0) := by
  let P_lim : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let S₀ : Set PosENNReal := Set.Ici (posENNRealOfReal r hr)
  have hanti : Antitone (fun K : ℕ ↦ {μ : PPPSpace | ((K + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀}) :=
    fun K₁ K₂ hK μ (hμ : ((K₂ + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀) ↦
      le_trans (by exact_mod_cast Nat.add_le_add_right hK 1) hμ
  have hinter_null :
      P_lim (⋂ K : ℕ, {μ : PPPSpace | ((K + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀}) = 0 := by
    rw [show (⋂ K : ℕ, {μ : PPPSpace | ((K + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀}) =
        {μ : PPPSpace | ¬ ∃ K : ℕ, (μ : Measure _) S₀ < ((K + 1 : ℕ) : ℝ≥0∞)} by ext μ; simp,
      ← ae_iff]
    filter_upwards with μ
    have hlt_top : (μ : Measure PosENNReal) S₀ < ∞ :=
      (isCompact_Ici_posENNRealOfReal hr).measure_lt_top
    obtain ⟨K, hK⟩ := exists_nat_gt ((μ : Measure PosENNReal) S₀).toReal
    refine ⟨K, ?_⟩; rw [← ENNReal.ofReal_toReal hlt_top.ne]
    calc ENNReal.ofReal ((μ : Measure PosENNReal) S₀).toReal
        < ENNReal.ofReal (K : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hK
      _ = (K : ℝ≥0∞) := ENNReal.ofReal_natCast K
      _ < ((K + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self K
  have htend := tendsto_measure_iInter_atTop (μ := P_lim)
    (s := fun K : ℕ ↦ {μ : PPPSpace | ((K + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀})
    (fun K ↦ (measurableSet_le measurable_const
      ((Measure.measurable_coe measurableSet_Ici).comp
        LocallyFiniteMeasure.measurable_toMeasure)).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have htend0 :
      Tendsto (fun K : ℕ ↦ P_lim {μ : PPPSpace | ((K + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀})
        atTop (𝓝 0) := by
    rwa [hinter_null] at htend
  have htend_r :
      Tendsto (fun K : ℕ ↦ P_lim.real {μ : PPPSpace | ((K + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀})
        atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend0).congr
      (f₂ := fun K : ℕ ↦ P_lim.real {μ : PPPSpace | ((K + 1 : ℕ) : ℝ≥0∞) ≤ (μ : Measure _) S₀})
      fun _ ↦ rfl
    simpa only [ENNReal.toReal_zero] using h
  refine htend_r.congr' (Eventually.of_forall fun K ↦ measureReal_congr ?_)
  filter_upwards [ae_isIntegerValued_pppLaw α lam, ae_singleton_top_eq_zero_pppLaw α lam] with
    μ hμ_int hμ_top
  dsimp only [S₀]
  simp only [← not_lt,
    kthLargestAtom_lt_iff_of_isIntegerValued (by omega : 1 ≤ K + 1) hμ_int hμ_top hr]

private lemma abs_integral_exp_neg_empiricalDegree_sub_hub_lt {n : ℕ}
    {α δ ε_n θ η_f η_uc η₀ x₀ : ℝ} {a : UnitIoc} {f : C_c(UnitIoc, ℝ)} {K : ℕ}
    (hnK : K + 1 ≤ n) (hα0 : 0 < α) (hα1 : α < 1) (hεn : 0 < ε_n)
    (hthr_lt : ε_n * (n : ℝ) ^ ((1 - δ) / α) < x₀ / 2)
    (hf : ∀ x, 0 ≤ f x) (hsupp : tsupport f ⊆ Set.Ici a)
    (hx₀ : 0 < x₀) (hx₀_eq : degreeProfile α x₀ = a.1 / 2)
    (hη_f : 0 < η_f) (hη_f_eq : η_f = θ / (4 * ((K : ℝ) + 1)))
    (huc : ∀ x y : UnitIoc, dist x y < η_uc → dist (f x) (f y) < η_f)
    (hη₀_le1 : η₀ ≤ a.1 / 4) (hη₀_le2 : η₀ ≤ η_uc / 2) (hη_uc : 0 < η_uc)
    (hBad_lt :
      (modelLaw n α ε_n).real
        {ω : SampleSpace n |
          (∃ i : Fin n, η₀ < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε_n * ω.1 i)|) ∨
          x₀ / 2 ≤ ε_n * kthLargestWeight (K + 1) ω.1} < θ / 4) :
    |(∫ ω : SampleSpace n, Real.exp (- ∫ y, f y ∂(empiricalDegreeMeasure n ω : Measure UnitIoc))
        ∂modelLaw n α ε_n) -
      (∫ ω : SampleSpace n, Real.exp (- ∫ y, f y ∂(pushDegreeProfile α
        (empiricalHubMeasure n α δ ε_n ω) : Measure UnitIoc)) ∂modelLaw n α ε_n)| < θ / 2 := by
  let Bad : Set (SampleSpace n) :=
    {ω : SampleSpace n |
      (∃ i : Fin n, η₀ < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε_n * ω.1 i)|) ∨
      x₀ / 2 ≤ ε_n * kthLargestWeight (K + 1) ω.1}
  have hBad_meas : MeasurableSet Bad := by
    rw [show Bad = (⋃ i : Fin n, {ω : SampleSpace n |
        η₀ < ‖((degreeRV n i ω : ℝ) / (n : ℝ)) - degreeProfile α (ε_n * ω.1 i)‖}) ∪
        {ω : SampleSpace n | x₀ / 2 ≤ ε_n * kthLargestWeight (K + 1) ω.1} by
      ext ω; simp only [Bad, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Real.norm_eq_abs]]
    refine (MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const ?_).union
      (measurableSet_le measurable_const
        (measurable_const.mul ((measurable_kthLargestWeight (K + 1)).comp measurable_fst)))
    exact ((((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_degreeRV n i)).div_const (n : ℝ)).sub
      ((continuous_degreeProfile hα0 hα1).measurable.comp
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)))).norm
  have hint1 := integrable_exp_neg_integral (μ := modelLaw n α ε_n)
    (measurable_empiricalDegreeMeasure n) hf
  have hint2 :
      Integrable
        (fun ω : SampleSpace n ↦
          Real.exp (- ∫ y, f y ∂(pushDegreeProfile α (empiricalHubMeasure n α δ ε_n ω) :
            Measure UnitIoc)))
        (modelLaw n α ε_n) :=
    integrable_exp_neg_integral (μ := modelLaw n α ε_n)
      ((continuous_pushDegreeProfile hα0 hα1).measurable.comp
        (measurable_empiricalHubMeasure n α δ ε_n)) hf
  rw [← integral_sub hint1 hint2]
  have hae_dom :
      ∀ᵐ ω ∂modelLaw n α ε_n,
        |Real.exp (- ∫ y, f y ∂(empiricalDegreeMeasure n ω : Measure UnitIoc)) -
          Real.exp (- ∫ y, f y ∂(pushDegreeProfile α (empiricalHubMeasure n α δ ε_n ω) :
            Measure UnitIoc))| ≤ θ / 4 + Bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [ae_forall_one_le_modelLaw n α ε_n] with ω hw1
    by_cases hbad : ω ∈ Bad
    · rw [Set.indicator_of_mem hbad, abs_le]
      have h1 := (Real.exp_pos (- ∫ y, f y ∂(empiricalDegreeMeasure n ω : Measure UnitIoc))).le
      have h2 := exp_neg_integral_le_one hf (empiricalDegreeMeasure n ω)
      have h3 := (Real.exp_pos (- ∫ y, f y ∂(pushDegreeProfile α
        (empiricalHubMeasure n α δ ε_n ω) : Measure UnitIoc))).le
      have h4 := exp_neg_integral_le_one hf (pushDegreeProfile α (empiricalHubMeasure n α δ ε_n ω))
      have hθ0 : 0 ≤ θ := by linarith [measureReal_nonneg (μ := modelLaw n α ε_n) (s := Bad)]
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hbad, add_zero]
      simp only [Bad, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hbad
      obtain ⟨hconc_ω, hwK_ω⟩ := hbad
      refine (abs_exp_neg_sub_exp_neg_le (integral_nonneg hf) (integral_nonneg hf)).trans ?_
      have hf_meas : Measurable (fun x : UnitIoc ↦ f x) := f.continuous.measurable
      have hf_aesm :
          AEStronglyMeasurable (fun x : UnitIoc ↦ f x)
            ((empiricalHubMeasure n α δ ε_n ω : Measure PosENNReal).map
              (degreeProfileMap α)) :=
        f.continuous.aestronglyMeasurable
      have hf_comp : Measurable (fun z : PosENNReal ↦ f (degreeProfileMap α z)) :=
        hf_meas.comp (continuous_degreeProfileMap α).measurable
      rw [integral_empiricalDegreeMeasure n ω hf_meas,
        toMeasure_pushDegreeProfile hα0 hα1,
        integral_map (continuous_degreeProfileMap α).measurable.aemeasurable hf_aesm,
        integral_empiricalHubMeasure n α δ ε_n ω hf_comp]
      classical
      let Big : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x₀ / 2 ≤ ε_n * ω.1 i)
      have hBig_sub_weak : Big ⊆ weakHubs n α δ ω := by
        intro i hi; refine mem_weakHubs_iff.mpr ?_; by_contra hle_thr
        have : ε_n * ω.1 i < x₀ / 2 :=
          (mul_le_mul_of_nonneg_left (not_lt.mp hle_thr) hεn.le).trans_lt hthr_lt
        exact not_lt_of_ge (Finset.mem_filter.mp hi).2 this
      have hBig_card : Big.card ≤ K := by
        let rK : Fin n := ⟨K, by omega⟩
        exact card_le_of_lt_sortDesc ω.1 rK Big fun i hi ↦ lt_of_mul_lt_mul_left
          (calc ε_n * ω.1 (Tuple.sortDesc ω.1 rK) = ε_n * kthLargestWeight (K + 1) ω.1 := by
                  rw [kthLargestWeight_def, dite_eq_left ⟨by omega, hnK⟩]; rfl
            _ < x₀ / 2 := hwK_ω
            _ ≤ ε_n * ω.1 i := (Finset.mem_filter.mp hi).2) hεn.le
      have hdp_small {i : Fin n} (hi : i ∉ Big) : degreeProfile α (ε_n * ω.1 i) ≤ a.1 / 2 := by
        simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact (monotone_degreeProfile hα0 hα1 (hi.le.trans (half_le_self hx₀.le))).trans_eq hx₀_eq
      have hsum_deg_eq :
          (∑ i : Fin n, if h : 1 ≤ degreeRV n i ω then
            f (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0) =
          ∑ i ∈ Big, if h : 1 ≤ degreeRV n i ω then
            f (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        split_ifs with h1
        · apply image_eq_zero_of_notMem_tsupport
          intro hm; have ha_le : a.1 ≤ (degreeRV n i ω : ℝ) / (n : ℝ) := hsupp hm
          have hci := abs_le.mp (not_lt.mp (hconc_ω i)); have hdp_le := hdp_small hi
          linarith [a.2.1]
        · rfl
      have hsum_hub_eq :
          (∑ j ∈ weakHubs n α δ ω,
            f (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 j)))) =
          ∑ i ∈ Big, f (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 i))) := by
        symm; refine Finset.sum_subset hBig_sub_weak fun i _ hi ↦ ?_
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        have ha_le : a.1 ≤ (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 i))).1 :=
          hsupp hm
        have hpos_i : 0 < ε_n * ω.1 i := mul_pos hεn (zero_lt_one.trans_le (hw1 i))
        rw [posENNRealOfRealOrTop_of_pos hpos_i,
          coe_degreeProfileMap_posENNRealOfReal hα0 hα1 hpos_i] at ha_le
        have hdp_le := hdp_small hi; linarith [a.2.1]
      rw [hsum_deg_eq, hsum_hub_eq, ← Finset.sum_sub_distrib]
      calc |∑ i ∈ Big,
              ((if h : 1 ≤ degreeRV n i ω then
                  f (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0) -
                f (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 i))))|
          ≤ ∑ i ∈ Big,
              |(if h : 1 ≤ degreeRV n i ω then
                  f (degreeUnitIoc i (degreeRV n i ω) h (degreeRV_le_pred i ω)) else 0) -
                f (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 i)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Big, η_f := Finset.sum_le_sum fun i _ ↦ ?_
        _ = (Big.card : ℝ) * η_f := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((K : ℝ) + 1) * η_f := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (hBig_card.trans (Nat.le_succ K))) hη_f.le
        _ = θ / 4 := by rw [hη_f_eq]; field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]
      have hpos_i : 0 < ε_n * ω.1 i := mul_pos hεn (zero_lt_one.trans_le (hw1 i))
      have habs : |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε_n * ω.1 i)| ≤ η₀ :=
        not_lt.mp (hconc_ω i)
      have hci := abs_le.mp habs
      by_cases h1 : 1 ≤ degreeRV n i ω
      · rw [dite_eq_left h1, ← Real.dist_eq]; refine (huc _ _ ?_).le
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(degreeRV n i ω : ℝ) / (n : ℝ) -
          (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 i)) : ℝ)| < η_uc
        rw [posENNRealOfRealOrTop_of_pos hpos_i,
          coe_degreeProfileMap_posENNRealOfReal hα0 hα1 hpos_i]
        linarith
      · rw [dite_eq_right h1, zero_sub, abs_neg, abs_of_nonneg (hf _)]
        have h0 : degreeRV n i ω = 0 := by omega
        have hf0 : f (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 i))) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hm
          have ha_le : a.1 ≤ (degreeProfileMap α (posENNRealOfRealOrTop (ε_n * ω.1 i))).1 :=
            hsupp hm
          rw [posENNRealOfRealOrTop_of_pos hpos_i,
            coe_degreeProfileMap_posENNRealOfReal hα0 hα1 hpos_i] at ha_le
          simp only [h0, Nat.cast_zero, zero_div, zero_sub] at hci
          linarith [a.2.1]
        rw [hf0]; exact hη_f.le
  calc |(∫ ω : SampleSpace n,
          (Real.exp (- ∫ y, f y ∂(empiricalDegreeMeasure n ω : Measure UnitIoc)) -
            Real.exp (- ∫ y, f y ∂(pushDegreeProfile α (empiricalHubMeasure n α δ ε_n ω) :
              Measure UnitIoc))) ∂modelLaw n α ε_n)|
      ≤ ∫ ω : SampleSpace n, (θ / 4 + Bad.indicator (fun _ ↦ (1 : ℝ)) ω) ∂modelLaw n α ε_n :=
        abs_integral_le_integral_abs.trans
          (integral_mono_ae (hint1.sub hint2).abs
            ((integrable_const _).add ((integrable_const 1).indicator hBad_meas)) hae_dom)
    _ = θ / 4 + (modelLaw n α ε_n).real Bad := by
        rw [integral_add (integrable_const _) ((integrable_const 1).indicator hBad_meas),
          integral_const, probReal_univ, one_smul, integral_indicator hBad_meas,
          setIntegral_const, smul_eq_mul, mul_one]
    _ < θ / 2 := by linarith

/-- **Theorem 6**: vague convergence in distribution
$\Psi_n \Rightarrow \Pi[h]$ of the rescaled degree point process to the degree-profile pushforward
of the limiting power-law Poisson point process under $n \varepsilon_n^\alpha \to \lambda$
(lines 794, 1995–2017). -/
theorem tendstoInDistribution_empiricalDegreeMeasure_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution empiricalDegreeMeasure atTop (pushDegreeProfile α)
      (fun n ↦ modelLaw n α (ε n)) (pppLaw α lam : Measure PPPSpace) where
  forall_aemeasurable n := (measurable_empiricalDegreeMeasure n).aemeasurable
  aemeasurable_limit := (continuous_pushDegreeProfile hα0 hα1).measurable.aemeasurable
  tendsto := by
    let P_lim : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
    let _ : IsProbabilityMeasure P_lim := (pppLaw α lam).prop
    have hm_push : Measurable (pushDegreeProfile α) :=
      (continuous_pushDegreeProfile hα0 hα1).measurable
    have hpm :
        Tendsto
          (fun n : ℕ ↦
            ProbabilityMeasure.map ⟨modelLaw n α (ε n), inferInstance⟩
              (empiricalDegreeMeasure n))
          atTop
          (𝓝 (ProbabilityMeasure.map ⟨P_lim, inferInstance⟩ (pushDegreeProfile α))) := by
      refine
        (ProbabilityTheory.tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
          (P' := P_lim)
          (fun n ↦ measurable_empiricalDegreeMeasure n) hm_push).mpr fun f hf ↦ ?_
      let δ : ℝ := 1 / 4; have hδ0 : 0 < δ := by norm_num
      have hhub_push :
          TendstoInDistribution (fun n ω ↦ pushDegreeProfile α (empiricalHubMeasure n α δ (ε n) ω))
            atTop (pushDegreeProfile α) (fun n ↦ modelLaw n α (ε n)) P_lim :=
        (tendstoInDistribution_empiricalHubMeasure_of_tendsto (δ := δ) hα0 hlam hδ0
          hε_pos hε_lim).continuous_comp (continuous_pushDegreeProfile hα0 hα1)
      let Φ_bc : LocallyFiniteMeasure UnitIoc →ᵇ ℝ :=
        { toFun := fun ν ↦ Real.exp (- ∫ y, f y ∂(ν : Measure UnitIoc))
          continuous_toFun := LocallyFiniteMeasure.continuous_exp_neg_integral f
          map_bounded' := ⟨2, fun ν₁ ν₂ ↦ by
            rw [Real.dist_eq, abs_le]
            have h1 := (Real.exp_pos (- ∫ y, f y ∂(ν₁ : Measure UnitIoc))).le
            have h2 := exp_neg_integral_le_one hf ν₁
            have h3 := (Real.exp_pos (- ∫ y, f y ∂(ν₂ : Measure UnitIoc))).le
            have h4 := exp_neg_integral_le_one hf ν₂
            constructor <;> linarith⟩ }
      have hlim_eq :
          (∫ ν, Φ_bc ν ∂(P_lim.map (pushDegreeProfile α))) =
            ∫ μ : PPPSpace,
              Real.exp (- ∫ y, f y ∂(pushDegreeProfile α μ : Measure UnitIoc)) ∂P_lim :=
        integral_map hm_push.aemeasurable Φ_bc.continuous.aestronglyMeasurable
      have hint_hub :
          Tendsto
            (fun n : ℕ ↦
              ∫ ω : SampleSpace n,
                Real.exp (- ∫ y, f y ∂(pushDegreeProfile α (empiricalHubMeasure n α δ (ε n) ω) :
                  Measure UnitIoc)) ∂modelLaw n α (ε n))
            atTop
            (𝓝 (∫ μ : PPPSpace,
              Real.exp (- ∫ y, f y ∂(pushDegreeProfile α μ : Measure UnitIoc)) ∂P_lim)) := by
        have hw := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          hhub_push.tendsto) Φ_bc
        simp only [ProbabilityMeasure.coe_mk] at hw
        rw [hlim_eq] at hw
        refine hw.congr' (Eventually.of_forall fun n ↦ ?_)
        exact integral_map (hm_push.comp (measurable_empiricalHubMeasure n α δ (ε n))).aemeasurable
          Φ_bc.continuous.aestronglyMeasurable
      obtain ⟨a, hsupp⟩ := exists_subset_Ici_of_isCompact_unitIoc f.hasCompactSupport
      let x₀ : ℝ := degreeProfileInv α (a.1 / 2)
      have hx₀_eq : degreeProfile α x₀ = a.1 / 2 :=
        degreeProfile_degreeProfileInv hα0 hα1 (half_pos a.2.1).le
          ((half_lt_self a.2.1).le.trans a.2.2)
      have hx₀ : 0 < x₀ := by
        by_contra hle0
        have h0 : degreeProfile α x₀ = 0 := by
          rw [degreeProfile_def, ite_eq_left ⟨hα0, hα1⟩, ite_eq_left (not_lt.mp hle0)]
        linarith [a.2.1]
      have hthr_zero : Tendsto (fun n : ℕ ↦ ε n * (n : ℝ) ^ ((1 - δ) / α)) atTop (𝓝 0) := by
        have hpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ α) ^ (1 / α)) atTop
            (𝓝 (lam ^ (1 / α))) :=
          (continuousAt_rpow_const lam (1 / α) (Or.inl hlam.ne')).tendsto.comp hε_lim
        have hneg_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ / α)) atTop (𝓝 0) := by
          simpa only [neg_div, Function.comp_def] using
            (tendsto_rpow_neg_atTop (div_pos hδ0 hα0)).comp tendsto_natCast_atTop_atTop
        have hprod := hpow_lim.mul hneg_pow; rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop 1, hε_pos] with n hn hεn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hεn.le α),
          ← Real.rpow_mul hεn.le, mul_one_div_cancel hα0.ne', Real.rpow_one,
          mul_comm ((n : ℝ) ^ (1 / α)), mul_assoc, ← Real.rpow_add hn_pos,
          show 1 / α + -δ / α = (1 - δ) / α by ring]
      rw [Metric.tendsto_nhds]; intro θ hθ
      obtain ⟨K, hK_lt⟩ := ((tendsto_pppLaw_real_kthLargestAtom_ge (α := α) (lam := lam)
        (half_pos hx₀)).eventually (gt_mem_nhds (show 0 < θ / 8 by positivity))).exists
      have hev_wK := eventually_measureReal_closed_lt_of_tendsto
        (fun n ↦ measurable_const.mul ((measurable_kthLargestWeight (K + 1)).comp measurable_fst))
        (measurable_kthLargestAtom (K + 1))
        ((tendstoInDistribution_kthLargestWeight_of_tendsto hα0 hlam hε_pos hε_lim
          (K + 1)).continuous_comp (continuous_apply ⟨K, Nat.lt_succ_self K⟩))
        isClosed_Ici hK_lt
      let η_f : ℝ := θ / (4 * ((K : ℝ) + 1)); have hη_f : 0 < η_f := by positivity
      obtain ⟨η_uc, hη_uc_pos, huc⟩ := Metric.uniformContinuous_iff.mp
        (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous) η_f hη_f
      let η₀ : ℝ := min (a.1 / 4) (η_uc / 2)
      have hη₀ : 0 < η₀ := lt_min (by linarith [a.2.1]) (half_pos hη_uc_pos)
      have hconc := tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto hα0 hα1
        (hε_pos.mono fun _ h ↦ h.le) hη₀
      filter_upwards [eventually_ge_atTop (K + 1), hε_pos,
        hthr_zero.eventually (gt_mem_nhds (half_pos hx₀)), hev_wK,
        (Metric.tendsto_nhds.mp hint_hub) (θ / 2) (half_pos hθ),
        (Metric.tendsto_nhds.mp hconc) (θ / 8) (by positivity)] with
        n hnK hεn hthr_n hwK_lt hn_hub hn_conc
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn_conc
      rw [Real.dist_eq] at hn_hub ⊢
      have hwK' :
          (modelLaw n α (ε n)).real
            {ω : SampleSpace n | x₀ / 2 ≤ ε n * kthLargestWeight (K + 1) ω.1} < θ / 8 := hwK_lt
      have hBad_bound :
          (modelLaw n α (ε n)).real
            {ω : SampleSpace n |
              (∃ i : Fin n, η₀ < |(degreeRV n i ω : ℝ) / (n : ℝ) -
                degreeProfile α (ε n * ω.1 i)|) ∨
              x₀ / 2 ≤ ε n * kthLargestWeight (K + 1) ω.1} < θ / 4 :=
        (measureReal_union_le
          {ω : SampleSpace n |
            ∃ i : Fin n, η₀ < |(degreeRV n i ω : ℝ) / (n : ℝ) -
              degreeProfile α (ε n * ω.1 i)|}
          {ω : SampleSpace n | x₀ / 2 ≤ ε n * kthLargestWeight (K + 1) ω.1}).trans_lt
          (by linarith)
      have hdiff_n := abs_integral_exp_neg_empiricalDegree_sub_hub_lt (δ := δ) hnK hα0 hα1 hεn
        hthr_n hf hsupp hx₀ hx₀_eq hη_f rfl huc (min_le_left _ _) (min_le_right _ _) hη_uc_pos
        hBad_bound
      exact (abs_sub_le _ _ _).trans_lt (by linarith)
    have hlim_eq :
        ProbabilityMeasure.map ⟨P_lim, inferInstance⟩ (pushDegreeProfile α) =
          ⟨P_lim.map (pushDegreeProfile α),
            (Measure.isProbabilityMeasure_map_iff hm_push.aemeasurable).mpr inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective
        (ProbabilityMeasure.toMeasure_map ⟨P_lim, inferInstance⟩)
    rw [← hlim_eq]
    exact hpm.congr fun n ↦ ProbabilityMeasure.toMeasure_injective
      (ProbabilityMeasure.toMeasure_map ⟨modelLaw n α (ε n), inferInstance⟩)

/-- Vague convergence in distribution $\Psi_n \Rightarrow \Pi[h]$ under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (Theorem 6). -/
theorem tendstoInDistribution_empiricalDegreeMeasure {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    TendstoInDistribution empiricalDegreeMeasure atTop (pushDegreeProfile α)
      (fun n ↦ modelLaw n α (canonicalEps α lam n)) (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_empiricalDegreeMeasure_of_tendsto hα0 hα1 hlam
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

/-- Vague convergence in distribution $\Psi_n \Rightarrow \Pi[h]$ pushed forward to `graphLaw`
under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (Theorem 6). -/
theorem tendstoInDistribution_empiricalDegreeMeasure_graphLaw {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun G : SimpleGraph (Fin n) ↦ empiricalDegreeMeasure n (fun _ ↦ 0, G))
      atTop (pushDegreeProfile α)
      (fun n ↦ graphLaw n α (canonicalEps α lam n)) (pppLaw α lam : Measure PPPSpace) := by
  have heq :
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ empiricalDegreeMeasure n (fun _ ↦ 0, ω.2)) =
        empiricalDegreeMeasure := by
    funext n ω
    rw [empiricalDegreeMeasure_def, empiricalDegreeMeasure_def]
    congr 1
  exact tendstoInDistribution_graphLaw_of_modelLaw
    (f := fun n G ↦ empiricalDegreeMeasure n (fun _ ↦ 0, G))
    (heq ▸ tendstoInDistribution_empiricalDegreeMeasure hα0 hα1 hlam)

/-- Convergence in distribution $\Delta_{(1)} / n \xrightarrow{d} h(Z_{(1)})$ of the rescaled
maximum degree under general scaling $n \varepsilon_n^\alpha \to \lambda$ (Theorem 6,
eq. (798)). -/
theorem tendstoInDistribution_maxDegree_div_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ))
      atTop
      (fun μ : PPPSpace ↦ degreeProfile α (kthLargestAtom 1 μ))
      (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) :=
  (tendstoInDistribution_kthLargestDegree_div_of_tendsto
    hα0 hα1 hlam hε_pos hε_lim le_rfl).continuous_comp (continuous_apply 0)

/-- Convergence in distribution $\Delta_{(1)} / n \xrightarrow{d} h(Z_{(1)})$ under canonical
scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (Theorem 6). -/
theorem tendstoInDistribution_maxDegree_div {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦ (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ))
      atTop
      (fun μ : PPPSpace ↦ degreeProfile α (kthLargestAtom 1 μ))
      (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_maxDegree_div_of_tendsto hα0 hα1 hlam
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

/-- Convergence in distribution $\Delta_{(1)} / n \xrightarrow{d} h(Z_{(1)})$ pushed forward to
`graphLaw` under canonical scaling $\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (Theorem 6). -/
theorem tendstoInDistribution_maxDegree_div_graphLaw {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun G : SimpleGraph (Fin n) ↦ (kthLargestDegree 1 G : ℝ) / (n : ℝ))
      atTop
      (fun μ : PPPSpace ↦ degreeProfile α (kthLargestAtom 1 μ))
      (fun n ↦ graphLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_graphLaw_of_modelLaw
    (f := fun n : ℕ ↦ fun G : SimpleGraph (Fin n) ↦ (kthLargestDegree 1 G : ℝ) / (n : ℝ))
    (tendstoInDistribution_maxDegree_div hα0 hα1 hlam)

private lemma tendsto_measureReal_Iic_of_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hconv : TendstoInDistribution X atTop Z P P')
    {y : ℝ} (hnull : P' (Z ⁻¹' {y}) = 0) :
    Tendsto (fun n ↦ (P n).real (X n ⁻¹' Set.Iic y)) atTop (𝓝 (P'.real (Z ⁻¹' Set.Iic y))) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(P n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
  let μ : ProbabilityMeasure ℝ :=
    ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance⟩
  have hnull_y : μ (frontier (Set.Iic y)) = 0 := NNReal.eq <| by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    change (P'.map Z).real (frontier (Set.Iic y)) = 0
    rw [frontier_Iic, map_measureReal_apply hZ (measurableSet_singleton y),
      Measure.real, hnull, ENNReal.toReal_zero]
  have hconv_pm : Tendsto μs atTop (𝓝 μ) := hconv.tendsto
  have hport : Tendsto (fun n ↦ (μs n (Set.Iic y) : ℝ)) atTop (𝓝 (μ (Set.Iic y) : ℝ)) :=
    NNReal.tendsto_coe.mpr
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hconv_pm hnull_y)
  have hlim : (μ (Set.Iic y) : ℝ) = P'.real (Z ⁻¹' Set.Iic y) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    change (P'.map Z).real (Set.Iic y) = _
    exact map_measureReal_apply hZ measurableSet_Iic
  rw [hlim] at hport
  refine hport.congr fun n ↦ ?_
  have h1 : (μs n (Set.Iic y) : ℝ) = ((P n).map (X n)).real (Set.Iic y) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]; rfl
  rw [h1]
  exact map_measureReal_apply (hX n) measurableSet_Iic

private lemma le_liminf_measureReal_open_of_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hconv : TendstoInDistribution X atTop Z P P')
    {U : Set ℝ} (hU : IsOpen U) :
    P'.real (Z ⁻¹' U) ≤ liminf (fun n ↦ (P n).real (X n ⁻¹' U)) atTop := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(P n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
  let μ : ProbabilityMeasure ℝ :=
    ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance⟩
  have hconv_pm : Tendsto μs atTop (𝓝 μ) := hconv.tendsto
  have hopen_enn : (P'.map Z) U ≤ liminf (fun n ↦ ((P n).map (X n)) U) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv_pm hU
  refine le_of_forall_lt fun r hr ↦ ?_
  let r' : ℝ := (r + P'.real (Z ⁻¹' U)) / 2
  have hr_mid : r < r' := by dsimp [r']; linarith
  have hr' : r' < P'.real (Z ⁻¹' U) := by dsimp [r']; linarith
  refine lt_of_lt_of_le hr_mid
    (le_liminf_of_le (u := fun n ↦ (P n).real (X n ⁻¹' U))
      (isCoboundedUnder_ge_of_le atTop fun _ ↦ measureReal_le_one) ?_)
  by_cases hr0 : r' ≤ 0
  · exact Eventually.of_forall fun _ ↦ hr0.trans measureReal_nonneg
  · have hr_pos : 0 < r' := not_le.mp hr0
    have hlt_enn : ENNReal.ofReal r' < liminf (fun n ↦ ((P n).map (X n)) U) atTop := by
      refine lt_of_lt_of_le ?_ hopen_enn
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P'.map Z) U),
        show ((P'.map Z) U).toReal = P'.real (Z ⁻¹' U) from
          map_measureReal_apply hZ hU.measurableSet]
      exact (ENNReal.ofReal_lt_ofReal_iff (hr_pos.trans hr')).mpr hr'
    refine (eventually_lt_of_lt_liminf hlt_enn).mono fun n hn ↦ ?_
    have hlt_r : r' < ((P n).map (X n)).real U := by
      simpa only [ENNReal.toReal_ofReal hr_pos.le, ← Measure.real_def] using
        ENNReal.toReal_strict_mono (measure_ne_top ((P n).map (X n)) U) hn
    exact (hlt_r.trans_eq (map_measureReal_apply (hX n) hU.measurableSet)).le

/-- **Remark 1.8, continuous part**: for $y \in (0, 1)$,
$\mathbb{P}(\Delta_{(1)} / n \le y) \to \exp(-\lambda (h^{-1}(y))^{-\alpha})$ (eq. (815)). -/
theorem tendsto_prob_maxDegree_div_le_of_tendsto {α lam y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hy0 : 0 < y) (hy1 : y < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ) ≤ y})
      atTop (𝓝 (Real.exp (-lam * (degreeProfileInv α y) ^ (-α)))) := by
  let P_lim : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
  let Z : PPPSpace → ℝ := fun μ ↦ degreeProfile α (kthLargestAtom 1 μ)
  have hZ_meas : Measurable Z :=
    (continuous_degreeProfile hα0 hα1).measurable.comp (measurable_kthLargestAtom 1)
  have hY_meas (n : ℕ) :
      Measurable (fun ω : SampleSpace n ↦ (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ)) :=
    ((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
      (kthLargestDegree 1 G : ℝ))).comp measurable_snd).div_const _
  have hconv := tendstoInDistribution_maxDegree_div_of_tendsto hα0 hα1 hlam hε_pos hε_lim
  have hnull_y : P_lim (Z ⁻¹' {y}) = 0 := by
    have hpre_eq : Z ⁻¹' {y} = kthLargestAtom 1 ⁻¹' {degreeProfileInv α y} := by
      ext μ'; simp only [Z, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun heq ↦ ?_,
        fun heq ↦ by rw [heq, degreeProfile_degreeProfileInv hα0 hα1 hy0.le hy1.le]⟩
      have hlt1 : kthLargestAtom 1 μ' < 1 := by
        by_contra hge1
        rw [degreeProfile_of_ge_one hα0 hα1 (not_lt.mp hge1)] at heq; linarith
      rw [← heq, degreeProfileInv_degreeProfile hα0 hα1 (kthLargestAtom_nonneg 1 μ') hlt1.le]
    rw [hpre_eq, ← Measure.map_apply (measurable_kthLargestAtom 1) (measurableSet_singleton _),
      (hasLaw_kthLargestAtom_one hα0 hlam).map_eq]
    have := ProbabilityTheory.nullSingletonClass_frechetScaleMeasure α (lam ^ (1 / α))
    exact measure_singleton _
  have hport := tendsto_measureReal_Iic_of_tendsto hY_meas hZ_meas hconv hnull_y
  have hlim_val : P_lim.real (Z ⁻¹' Set.Iic y) = Real.exp (-lam * (degreeProfileInv α y) ^ (-α)) :=
    measureReal_degreeProfile_kthLargestAtom_one_le hα0 hα1 hlam hy0 hy1
  rwa [hlim_val] at hport

/-- Remark 1.8, continuous part under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_prob_maxDegree_div_le {α lam y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ) ≤ y})
      atTop (𝓝 (Real.exp (-lam * (degreeProfileInv α y) ^ (-α)))) :=
  tendsto_prob_maxDegree_div_le_of_tendsto hα0 hα1 hlam hy0 hy1
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

private lemma frechetScale_Ioi_one_eq {α lam : ℝ} (hα0 : 0 < α) (hlam : 0 < lam) :
    ProbabilityTheory.frechetScaleMeasure α (lam ^ (1 / α)) (Set.Ioi 1) =
      ENNReal.ofReal (1 - Real.exp (-lam)) := by
  let s : ℝ := lam ^ (1 / α)
  have hs : 0 < s := rpow_pos_of_pos hlam (1 / α)
  let _ := ProbabilityTheory.isProbabilityMeasure_frechetScaleMeasure hα0 hs
  have := ProbabilityTheory.nullSingletonClass_frechetScaleMeasure α s
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
  have hIic : ProbabilityTheory.frechetScaleMeasure α s (Set.Iic 1) =
      ENNReal.ofReal (Real.exp (-lam)) := by
    rw [← ofReal_measureReal, ← cdf_eq_real,
      ProbabilityTheory.cdf_frechetScaleMeasure_of_pos hα0 hs one_pos]
    congr 1
    rw [div_rpow zero_le_one hs.le, show s = lam ^ (1 / α) from rfl, ← rpow_mul hlam.le,
      show 1 / α * -α = -1 by field_simp [hα0.ne'], rpow_neg_one, div_inv_eq_mul,
      one_rpow, one_mul]
  rw [hIic, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-- **Remark 1.8, saturation atom at $1$**:
$\mathbb{P}(\Delta_{(1)} / (n - 1) = 1) \to 1 - e^{-\lambda}$ (eq. (819)). -/
theorem tendsto_prob_maxDegree_div_pred_eq_one_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / ((n : ℝ) - 1) = 1})
      atTop (𝓝 (1 - Real.exp (-lam))) := by
  let p_n (n : ℕ) : ℝ :=
    (modelLaw n α (ε n)).real
      {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / ((n : ℝ) - 1) = 1}
  have hliminf : 1 - Real.exp (-lam) ≤ liminf p_n atTop := by
    let P_lim : Measure PPPSpace := (pppLaw α lam : Measure PPPSpace)
    have hmW (n : ℕ) :
        Measurable (fun ω : SampleSpace n ↦ ε n * kthLargestWeight 1 ω.1) :=
      measurable_const.mul ((measurable_kthLargestWeight 1).comp measurable_fst)
    have hconv1 :
        TendstoInDistribution (fun n ω ↦ ε n * kthLargestWeight 1 ω.1) atTop (kthLargestAtom 1)
          (fun n ↦ modelLaw n α (ε n)) P_lim :=
      (tendstoInDistribution_kthLargestWeight_of_tendsto hα0 hlam hε_pos hε_lim 1).continuous_comp
        (continuous_apply 0)
    have hopen := le_liminf_measureReal_open_of_tendsto hmW (measurable_kthLargestAtom 1) hconv1
      (isOpen_Ioi (a := (1 : ℝ)))
    have hlhs_open : P_lim.real (kthLargestAtom 1 ⁻¹' Set.Ioi 1) = 1 - Real.exp (-lam) := by
      rw [Measure.real, ← Measure.map_apply (measurable_kthLargestAtom 1) measurableSet_Ioi,
        (hasLaw_kthLargestAtom_one hα0 hlam).map_eq, frechetScale_Ioi_one_eq hα0 hlam,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    have hev_le :
        ∀ᶠ n in atTop,
          (modelLaw n α (ε n)).real
            ((fun ω : SampleSpace n ↦ ε n * kthLargestWeight 1 ω.1) ⁻¹' Set.Ioi 1) ≤ p_n n := by
      filter_upwards [eventually_ge_atTop 2, hε_pos] with n hn hεn
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_forall_mem_coreHubs_degreeRV_eq_pred (n := n) (α := α) hεn] with
        ω hhub hgt1
      have hn1 : 1 ≤ n := by omega
      have hv1_hub : kthLargestWeightVertex hn1 1 ω.1 ∈ coreHubs n (ε n) ω := by
        rw [mem_coreHubs_iff, weight_kthLargestWeightVertex hn1 le_rfl hn1 ω.1]
        exact coreHub_of_one_le_mul hεn hgt1.le
      have hmax_ge : n - 1 ≤ kthLargestDegree 1 ω.2 := by
        let deg : Fin n → ℕ := fun i ↦ degreeRV n i (fun _ ↦ 0, ω.2)
        have hdeg_eq :
            degreeRV n (kthLargestWeightVertex hn1 1 ω.1) ω =
              deg (kthLargestWeightVertex hn1 1 ω.1) := by
          dsimp only [deg]; rw [degreeRV_def, degreeRV_def]
        rw [← hhub _ hv1_hub, hdeg_eq, kthLargestDegree_def, dite_eq_left ⟨le_rfl, hn1⟩]
        have _ : NeZero n := ⟨by omega⟩
        have h1 := Tuple.antitone_sortDesc deg
          (Fin.zero_le ((Tuple.sortDesc deg).symm (kthLargestWeightVertex hn1 1 ω.1)))
        dsimp only [Function.comp_apply] at h1
        rwa [Equiv.apply_symm_apply] at h1
      have hmax_le : kthLargestDegree 1 ω.2 ≤ n - 1 := by
        rw [kthLargestDegree_def, dite_eq_left ⟨le_rfl, hn1⟩]; exact degreeRV_le_pred _ _
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      have hn2 : (n : ℝ) - 1 ≠ 0 := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      change (kthLargestDegree 1 ω.2 : ℝ) / ((n : ℝ) - 1) = 1
      rw [le_antisymm hmax_le hmax_ge, hcast, div_self hn2]
    rw [hlhs_open] at hopen
    exact hopen.trans (liminf_le_liminf hev_le
      (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
      (isCoboundedUnder_ge_of_le _ fun _ ↦ measureReal_le_one))
  have hlimsup : limsup p_n atTop ≤ 1 - Real.exp (-lam) := by
    have hle_seq (m : ℕ) :
        limsup p_n atTop ≤ 1 - Real.exp (-lam * (1 - ((m : ℝ) + 2)⁻¹) ^ (-α)) := by
      let x_m : ℝ := 1 - ((m : ℝ) + 2)⁻¹
      have hx_pos : 0 < x_m := by
        have : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        dsimp only [x_m]; linarith
      have hx_lt1 : x_m < 1 := by
        have : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
        dsimp only [x_m]; linarith
      let y_m : ℝ := degreeProfile α x_m
      have hy_mem := degreeProfile_mem_Ioo hα0 hα1 hx_pos hx_lt1
      have hlim_ym := tendsto_prob_maxDegree_div_le_of_tendsto hα0 hα1 hlam hy_mem.1 hy_mem.2
        hε_pos hε_lim
      rw [degreeProfileInv_degreeProfile hα0 hα1 hx_pos.le hx_lt1.le] at hlim_ym
      have h1sub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_ym
      have hev_le :
          ∀ᶠ n in atTop,
            p_n n ≤
              1 - (modelLaw n α (ε n)).real
                {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ) ≤ y_m} := by
        have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          field_simp [(Nat.cast_pos.mpr hn).ne']
        filter_upwards [eventually_ge_atTop 2, hratio.eventually (lt_mem_nhds hy_mem.2)] with
          n hn hgt
        have hsub :
            {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / ((n : ℝ) - 1) = 1} ⊆
              {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ) ≤ y_m}ᶜ := by
          intro ω (hω : (kthLargestDegree 1 ω.2 : ℝ) / ((n : ℝ) - 1) = 1)
          rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
          have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
            have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          rwa [(div_eq_one_iff_eq hn1_pos.ne').mp hω]
        have hm_le : MeasurableSet
            {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ) ≤ y_m} :=
          measurableSet_le
            (((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
              (kthLargestDegree 1 G : ℝ))).comp measurable_snd).div_const _)
            measurable_const
        calc p_n n ≤ (modelLaw n α (ε n)).real
              {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ) ≤ y_m}ᶜ :=
              measureReal_mono hsub
          _ = 1 - (modelLaw n α (ε n)).real
                {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / (n : ℝ) ≤ y_m} := by
              rw [measureReal_compl hm_le, probReal_univ]
      exact (limsup_le_limsup hev_le
        (isCoboundedUnder_le_of_le _ fun _ ↦ measureReal_nonneg)
        (isBoundedUnder_of ⟨1, fun k ↦ by
          have : 0 ≤ (modelLaw k α (ε k)).real
              {ω : SampleSpace k | (kthLargestDegree 1 ω.2 : ℝ) / (k : ℝ) ≤ y_m} :=
            measureReal_nonneg
          linarith⟩)).trans_eq h1sub.limsup_eq
    have htend_rhs :
        Tendsto (fun m : ℕ ↦ 1 - Real.exp (-lam * (1 - ((m : ℝ) + 2)⁻¹) ^ (-α)))
          atTop (𝓝 (1 - Real.exp (-lam))) := by
      have harg : Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      have hpow : Tendsto (fun m : ℕ ↦ (1 - ((m : ℝ) + 2)⁻¹) ^ (-α)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          ((continuousAt_rpow_const (1 : ℝ) (-α) (Or.inl one_ne_zero)).tendsto.comp harg)
      exact tendsto_const_nhds.sub ((Real.continuous_exp.tendsto (-lam)).comp
        (by simpa using hpow.const_mul (-lam)))
    exact ge_of_tendsto' htend_rhs hle_seq
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
    (isBoundedUnder_of ⟨1, fun _ ↦ measureReal_le_one⟩)
    (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)

/-- Remark 1.8, saturation atom at $1$ under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$. -/
theorem tendsto_prob_maxDegree_div_pred_eq_one {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n | (kthLargestDegree 1 ω.2 : ℝ) / ((n : ℝ) - 1) = 1})
      atTop (𝓝 (1 - Real.exp (-lam))) :=
  tendsto_prob_maxDegree_div_pred_eq_one_of_tendsto hα0 hα1 hlam
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam)

end Papers.arxiv_2610_29564
