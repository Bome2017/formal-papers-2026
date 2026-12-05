module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Khoulane, Aziz El Ghazouani,
   M'hamed El Omari, "Time Reparametrization and Chaotic Dynamics in Conformable
   $C_0$-Semigroups", arXiv:2601.04105, https://arxiv.org/abs/2601.04105. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04105.ConformableTranslation
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Generator Characterization for Classical Left-Translation on $L^p(0, \infty)$

Formalizes the classical half-line translation generator ingredient used in Section 6.2 of Khoulane,
El Ghazouani, and El Omari (`arXiv:2601.04105`, `Confshyon.tex:1145-1146`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
for $1 \le p < \infty$, the infinitesimal generator $\mathcal{G}_{\mathrm{cl}}$ of the classical
left-translation semigroup $\{\tau(t)\}_{t \ge 0}$ on $L^p(0, \infty)$ has domain
$W^{1,p}(0, \infty)$ and acts as the weak derivative $\frac{d}{d\xi}$.

## Main declarations

* `classicalLeftTranslation_generator_iff_hasWeakLineDerivOn`:
  exact equivalence between $\mathcal{G}_{\mathrm{cl}} g = h$ and
  `TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ g h 1`.
* `mem_classicalLeftTranslation_generator_domain_iff`:
  domain characterization $D(\mathcal{G}_{\mathrm{cl}}) = W^{1,p}(0, \infty)$.

## Source correspondence

* `Confshyon.tex` (`arXiv:2601.04105`):
  * Section 6.2 (Proposition 11, L1142–1147):
    `classicalLeftTranslation_generator_iff_hasWeakLineDerivOn`,
    `mem_classicalLeftTranslation_generator_domain_iff`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2601_04105

/-! ### Full $W^{1,p}(0, \infty)$ Characterization of the Classical Left-Translation Generator -/

section ClassicalGeneratorCharacterization

private lemma exists_Icc_of_hasCompactSupport_subset_Ioi' {F : Type*} [Zero F] {u : ℝ → F}
    (hu_supp : HasCompactSupport u) (hu_tsupp : tsupport u ⊆ Set.Ioi (0 : ℝ)) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ B ∧ tsupport u ⊆ Set.Icc δ B := by
  rcases (tsupport u).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
    rw [hemp]
    exact empty_subset _
  · obtain ⟨x₀, hx₀K, hx₀_min⟩ := hu_supp.exists_isMinOn hne continuousOn_id
    obtain ⟨x₁, hx₁K, hx₁_max⟩ := hu_supp.exists_isMaxOn hne continuousOn_id
    exact ⟨x₀, x₁, hu_tsupp hx₀K, hx₀_min hx₁K, fun x hx ↦ ⟨hx₀_min hx, hx₁_max hx⟩⟩

private lemma integrable_smul_extZeroHalfLine {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) {δ B : ℝ} (hδ : 0 < δ) (hψ_sub : tsupport ψ ⊆ Set.Icc δ B)
    (u : LpHalfLine p) :
    Integrable (fun ξ : ℝ ↦ ψ ξ • extZeroHalfLine u ξ) volume := by
  have hu_loc : LocallyIntegrableOn (u : ℝ → ℂ) (Set.Ioi (0 : ℝ)) volume :=
    MeasureTheory.Lp.locallyIntegrableOn u Fact.out
  have hIcc_sub : Set.Icc δ B ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hδ.trans_le hx.1
  have hu_int : IntegrableOn (u : ℝ → ℂ) (Set.Icc δ B) volume :=
    hu_loc.integrableOn_compact_subset hIcc_sub isCompact_Icc
  have hprod : IntegrableOn (fun ξ : ℝ ↦ ψ ξ • (u : ℝ → ℂ) ξ) (Set.Icc δ B) volume :=
    hu_int.continuousOn_smul hψ_cont.continuousOn isCompact_Icc
  have hind :
      Integrable (Set.indicator (Set.Icc δ B) (fun ξ : ℝ ↦ ψ ξ • (u : ℝ → ℂ) ξ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hprod
  refine hind.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  by_cases hξ : ξ ∈ Set.Icc δ B
  · rw [Set.indicator_of_mem hξ, extZeroHalfLine_of_pos u (hIcc_sub hξ)]
  · rw [Set.indicator_of_notMem hξ,
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hξ (hψ_sub hm)), zero_smul]

private lemma pairing_bound_of_tsupport_Icc {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) {δ B : ℝ} (hδ : 0 < δ) (hψ_sub : tsupport ψ ⊆ Set.Icc δ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : LpHalfLine p,
      ‖∫ ξ, ψ ξ • extZeroHalfLine u ξ‖ ≤ C * ‖u‖ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn
  let K : ℝ := max M 0
  have hK : 0 ≤ K := le_max_right M 0
  have hIcc_sub : Set.Icc δ B ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hδ.trans_le hx.1
  let μK := volume.restrict (Set.Icc δ B)
  have hμK_top : μK Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  have hexp_nn : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one, div_one, sub_nonneg]
    by_cases hp_top : p = ⊤
    · simp [hp_top]
    · have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top Fact.out
      rw [ENNReal.toReal_one] at h1
      rw [one_div]
      exact inv_le_one_of_one_le₀ h1
  let R : ℝ := (μK Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal
  refine ⟨K * R, mul_nonneg hK ENNReal.toReal_nonneg, fun u ↦ ?_⟩
  have help_le : eLpNorm (u : ℝ → ℂ) 1 μK ≤
      eLpNorm (u : ℝ → ℂ) p (volume.restrict (Set.Ioi 0)) *
        μK Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos Fact.out zero_lt_one).trans
      (mul_le_mul_of_nonneg_right
        (eLpNorm_mono_measure _ (Measure.restrict_mono hIcc_sub le_rfl)) (by positivity))
  have hint_prod := integrable_smul_extZeroHalfLine hψ_cont hδ hψ_sub u
  have hu_loc : LocallyIntegrableOn (u : ℝ → ℂ) (Set.Ioi (0 : ℝ)) volume :=
    MeasureTheory.Lp.locallyIntegrableOn u Fact.out
  have hu_int : IntegrableOn (u : ℝ → ℂ) (Set.Icc δ B) volume :=
    hu_loc.integrableOn_compact_subset hIcc_sub isCompact_Icc
  have hint_norm : Integrable (Set.indicator (Set.Icc δ B) fun ξ ↦ ‖(u : ℝ → ℂ) ξ‖) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hu_int.norm
  have hdom : ∀ ξ : ℝ, ‖ψ ξ • extZeroHalfLine u ξ‖ ≤
      K * (Set.Icc δ B).indicator (fun ξ ↦ ‖(u : ℝ → ℂ) ξ‖) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ Set.Icc δ B
    · rw [Set.indicator_of_mem hξ, norm_smul, Real.norm_eq_abs,
        extZeroHalfLine_of_pos u (hIcc_sub hξ)]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _).symm.le.trans ((hM ξ hξ).trans (le_max_left M 0))) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hξ, mul_zero,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hξ (hψ_sub hm)), zero_smul, norm_zero]
  have haes : AEStronglyMeasurable (u : ℝ → ℂ) μK :=
    (Lp.aestronglyMeasurable u).mono_measure (Measure.restrict_mono hIcc_sub le_rfl)
  calc ‖∫ ξ, ψ ξ • extZeroHalfLine u ξ‖
      ≤ ∫ ξ, ‖ψ ξ • extZeroHalfLine u ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, K * (Set.Icc δ B).indicator (fun ξ ↦ ‖(u : ℝ → ℂ) ξ‖) ξ :=
        integral_mono hint_prod.norm (hint_norm.const_mul K) hdom
    _ = K * ∫ ξ in Set.Icc δ B, ‖(u : ℝ → ℂ) ξ‖ := by
        rw [integral_const_mul, integral_indicator measurableSet_Icc]
    _ = K * (eLpNorm (u : ℝ → ℂ) 1 μK).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm haes, integral_norm_eq_lintegral_eNorm haes]
    _ ≤ K * (eLpNorm (u : ℝ → ℂ) p (volume.restrict (Set.Ioi 0)) *
          μK Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        exact ENNReal.toReal_mono (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top u)
          (ENNReal.rpow_lt_top_of_nonneg hexp_nn hμK_top.ne)).ne help_le
    _ = K * R * ‖u‖ := by
        rw [ENNReal.toReal_mul, ← Lp.norm_def]
        ring

private def halfLinePairingCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) {δ B : ℝ} (hδ : 0 < δ) (hψ_sub : tsupport ψ ⊆ Set.Icc δ B) :
    LpHalfLine p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ ξ, ψ ξ • extZeroHalfLine u ξ
      map_add' := fun u₁ u₂ ↦ by
        have hIcc_sub : Set.Icc δ B ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hδ.trans_le hx.1
        have hadd := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_add u₁ u₂)
        have hae : (fun ξ ↦ ψ ξ • extZeroHalfLine (u₁ + u₂) ξ) =ᵐ[volume]
            fun ξ ↦ ψ ξ • extZeroHalfLine u₁ ξ + ψ ξ • extZeroHalfLine u₂ ξ := by
          filter_upwards [hadd] with ξ hξ
          by_cases hξ0 : ξ ∈ Set.Ioi (0 : ℝ)
          · have h1 := hξ hξ0
            simp only [Pi.add_apply] at h1
            simp only [extZeroHalfLine_of_pos _ hξ0, h1, smul_add]
          · have hnot : ξ ∉ tsupport ψ := fun hm ↦ hξ0 (hIcc_sub (hψ_sub hm))
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul, zero_smul, add_zero]
        rw [integral_congr_ae hae,
          integral_add (integrable_smul_extZeroHalfLine hψ_cont hδ hψ_sub u₁)
            (integrable_smul_extZeroHalfLine hψ_cont hδ hψ_sub u₂)]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        have hIcc_sub : Set.Icc δ B ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hδ.trans_le hx.1
        have hsm := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_smul c u)
        have hae : (fun ξ ↦ ψ ξ • extZeroHalfLine (c • u) ξ) =ᵐ[volume]
            fun ξ ↦ c • (ψ ξ • extZeroHalfLine u ξ) := by
          filter_upwards [hsm] with ξ hξ
          by_cases hξ0 : ξ ∈ Set.Ioi (0 : ℝ)
          · have h1 := hξ hξ0
            simp only [Pi.smul_apply] at h1
            simp only [extZeroHalfLine_of_pos _ hξ0, h1, smul_comm c]
          · have hnot : ξ ∉ tsupport ψ := fun hm ↦ hξ0 (hIcc_sub (hψ_sub hm))
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul, smul_zero]
        rw [integral_congr_ae hae, integral_smul] }
    (pairing_bound_of_tsupport_Icc hψ_cont hδ hψ_sub).choose
    fun u ↦ (pairing_bound_of_tsupport_Icc hψ_cont hδ hψ_sub).choose_spec.2 u

private lemma generator_implies_hasWeakLineDerivOn (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {g h : LpHalfLine p} (hg : g ∈ (classicalLeftTranslation p hp).generator.domain)
    (hgen : (classicalLeftTranslation p hp).generator ⟨g, hg⟩ = h) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ g h 1 := by
  have hg_loc : LocallyIntegrableOn (g : ℝ → ℂ) (Set.Ioi (0 : ℝ)) volume :=
    MeasureTheory.Lp.locallyIntegrableOn g Fact.out
  have hh_loc : LocallyIntegrableOn (h : ℝ → ℂ) (Set.Ioi (0 : ℝ)) volume :=
    MeasureTheory.Lp.locallyIntegrableOn h Fact.out
  rw [TauCeti.hasWeakLineDerivOn_iff hg_loc hh_loc]
  intro φ hφ_c hφ_supp hφ_tsupp
  obtain ⟨δ, B, hδ, _, hK⟩ := exists_Icc_of_hasCompactSupport_subset_Ioi' hφ_supp hφ_tsupp
  have hIcc_sub : Set.Icc δ B ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ hδ.trans_le hx.1
  let L := halfLinePairingCLM (p := p) hφ_c.continuous hδ hK
  have hgen_tend : Filter.Tendsto
      (fun t : ℝ ↦ (1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds h) := by
    have ht := (classicalLeftTranslation p hp).generator_tendsto
      ⟨g, by rwa [← (classicalLeftTranslation p hp).generator_domain]⟩
    simpa [hgen] using ht
  have hlim1 : Filter.Tendsto (fun t : ℝ ↦
      L ((1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L h)) :=
    (L.continuous.tendsto h).comp hgen_tend
  have hrew_ev : (fun t : ℝ ↦
      L ((1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g))) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun t : ℝ ↦ ∫ η, ((φ (η - t) - φ η) / t) • extZeroHalfLine g η := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hδ)), self_mem_nhdsWithin]
      with t (_ : t < δ / 2) (ht0 : 0 < t)
    have h1 : (1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g) =
        ((1 / t : ℝ) : ℂ) • (classicalLeftTranslationOp p hp t.toNNReal g - g) := by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        classicalLeftTranslation_apply, ← algebraMap_smul ℂ (1 / t)]
      rfl
    rw [h1, map_smul, map_sub]
    have hshift : L (classicalLeftTranslationOp p hp t.toNNReal g) =
        ∫ η, φ (η - t) • extZeroHalfLine g η := by
      change ∫ ξ, φ ξ • extZeroHalfLine (classicalLeftTranslationOp p hp t.toNNReal g) ξ = _
      have hae_shift : (fun ξ ↦ φ ξ •
          extZeroHalfLine (classicalLeftTranslationOp p hp t.toNNReal g) ξ) =ᵐ[volume]
          fun ξ ↦ φ ξ • extZeroHalfLine g (ξ + t) := by
        have hcae := (ae_restrict_iff' measurableSet_Ioi).mp
          (classicalLeftTranslationOp_ae_eq p hp t.toNNReal g)
        filter_upwards [hcae] with ξ hξ
        by_cases hξ0 : ξ ∈ Set.Ioi (0 : ℝ)
        · have hpos : ξ + t ∈ Set.Ioi (0 : ℝ) := add_pos hξ0 ht0
          simp only [extZeroHalfLine_of_pos _ hξ0, extZeroHalfLine_of_pos _ hpos,
            hξ hξ0, Real.coe_toNNReal t ht0.le]
        · have hnot : ξ ∉ tsupport φ := fun hm ↦ hξ0 (hIcc_sub (hK hm))
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul]
      rw [integral_congr_ae hae_shift, ← integral_add_right_eq_self
        (fun ξ ↦ φ (ξ - t) • extZeroHalfLine g ξ) t]
      simp [add_sub_cancel_right]
    have hbase : L g = ∫ η, φ η • extZeroHalfLine g η := rfl
    rw [hshift, hbase]
    have hφ_sub_cont : Continuous (fun η ↦ φ (η - t)) :=
      hφ_c.continuous.comp (continuous_id.sub continuous_const)
    have hφ_sub_tsupp : tsupport (fun η ↦ φ (η - t)) ⊆ Set.Icc (δ / 2) (B + δ / 2) := by
      refine (closure_mono fun η hη ↦ ?_).trans isClosed_Icc.closure_eq.subset
      simp only [Function.mem_support] at hη
      have hmem : η - t ∈ tsupport φ := subset_tsupport _ hη
      have hI := hK hmem
      exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have hint_sub : Integrable (fun η ↦ φ (η - t) • extZeroHalfLine g η) volume :=
      integrable_smul_extZeroHalfLine hφ_sub_cont (half_pos hδ) hφ_sub_tsupp g
    have hint_id : Integrable (fun η ↦ φ η • extZeroHalfLine g η) volume :=
      integrable_smul_extZeroHalfLine hφ_c.continuous hδ hK g
    rw [← integral_sub hint_sub hint_id, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_c.continuous_deriv (by simp)).continuousOn
  let K' : ℝ := max M' 0
  have hK' : 0 ≤ K' := le_max_right M' 0
  have hderiv_bound : ∀ s : ℝ, ‖deriv φ s‖ ≤ K' := fun s ↦ by
    by_cases hs : s ∈ Set.Icc δ B
    · exact (hM' s hs).trans (le_max_left M' 0)
    · have hnot : s ∉ tsupport (deriv φ) := fun hm ↦ hs (tsupport_deriv_subset.trans hK hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero]
      exact hK'
  let K2 := Set.Icc (δ / 2) (B + δ / 2)
  have hK2_sub : K2 ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ (half_pos hδ).trans_le hx.1
  let bound : ℝ → ℝ := fun η ↦ K' * K2.indicator (fun η ↦ ‖extZeroHalfLine g η‖) η
  have hbound_int : Integrable bound volume := by
    have hg_int : IntegrableOn (g : ℝ → ℂ) K2 volume :=
      hg_loc.integrableOn_compact_subset hK2_sub isCompact_Icc
    have h_ind : Integrable (K2.indicator fun η ↦ ‖(g : ℝ → ℂ) η‖) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hg_int.norm
    refine (h_ind.const_mul K').congr (Filter.Eventually.of_forall fun η ↦ ?_)
    by_cases hη : η ∈ K2
    · simp only [bound, Set.indicator_of_mem hη, extZeroHalfLine_of_pos g (hK2_sub hη)]
    · simp only [bound, Set.indicator_of_notMem hη, mul_zero]
  have hlim2 : Filter.Tendsto (fun t : ℝ ↦ ∫ η, ((φ (η - t) - φ η) / t) • extZeroHalfLine g η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ η, (-deriv φ η) • extZeroHalfLine g η)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hδ)), self_mem_nhdsWithin]
        with t _ _
      have hcont : Continuous fun η : ℝ ↦ (φ (η - t) - φ η) / t :=
        ((hφ_c.continuous.comp (continuous_id.sub continuous_const)).sub hφ_c.continuous).div_const
          t
      exact hcont.aestronglyMeasurable.smul (aestronglyMeasurable_extZeroHalfLine g)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hδ)), self_mem_nhdsWithin]
        with t (_ : t < δ / 2) (ht0 : 0 < t)
      filter_upwards with η
      rw [norm_smul]
      by_cases hη : η ∈ K2
      · simp only [bound, Set.indicator_of_mem hη, extZeroHalfLine_of_pos g (hK2_sub hη),
          Real.norm_eq_abs, abs_div, abs_of_pos ht0]
        have hmvt : ‖φ (η - t) - φ η‖ ≤ K' * ‖(η - t) - η‖ :=
          convex_univ.norm_image_sub_le_of_norm_deriv_le
            (fun s _ ↦ (hφ_c.differentiable (by simp) s))
            (fun s _ ↦ hderiv_bound s) (Set.mem_univ _) (Set.mem_univ _)
        simp only [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_pos ht0] at hmvt
        have hdiv : |φ (η - t) - φ η| / t ≤ K' := by
          rw [div_le_iff₀ ht0]
          exact hmvt
        exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      · have hnot1 : η ∉ tsupport φ :=
          fun hm ↦ hη ⟨by linarith [(hK hm).1], by linarith [(hK hm).2]⟩
        have hnot2 : η - t ∉ tsupport φ :=
          fun hm ↦ hη ⟨by linarith [(hK hm).1], by linarith [(hK hm).2]⟩
        simp only [bound, Set.indicator_of_notMem hη, mul_zero]
        rw [image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2,
          sub_zero, zero_div, norm_zero, zero_mul]
    · filter_upwards with η
      have hd : HasDerivAt (fun r : ℝ ↦ φ (η - r)) (-deriv φ η) 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ η - r) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) η).fun_sub (hasDerivAt_id (0 : ℝ))
        have h2 : HasDerivAt φ (deriv φ (η - 0)) (η - 0) :=
          (hφ_c.differentiable (by simp) _).hasDerivAt
        have h12 : HasDerivAt (fun r : ℝ ↦ φ (η - r)) (deriv φ (η - 0) * (-1)) 0 :=
          HasDerivAt.comp (0 : ℝ) h2 h1
        simpa [sub_zero, mul_neg_one] using h12
      have hpt : Filter.Tendsto (fun t : ℝ ↦ (φ (η - t) - φ η) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-deriv φ η)) := by
        simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      exact hpt.smul_const (extZeroHalfLine g η)
  have heq := tendsto_nhds_unique (hlim1.congr' hrew_ev) hlim2
  have hlhs : ∫ x, lineDeriv ℝ φ x 1 • (g : ℝ → ℂ) x =
      ∫ η, deriv φ η • extZeroHalfLine g η := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [TauCeti.lineDeriv_one]
    by_cases hη : η ∈ Set.Ioi (0 : ℝ)
    · rw [extZeroHalfLine_of_pos g hη]
    · have hnot : η ∉ tsupport (deriv φ) :=
        fun hm ↦ hη (hIcc_sub (tsupport_deriv_subset.trans hK hm))
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul]
  have hrhs : -∫ x, φ x • (h : ℝ → ℂ) x = -L h := by
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    by_cases hη : η ∈ Set.Ioi (0 : ℝ)
    · rw [extZeroHalfLine_of_pos h hη]
    · have hnot : η ∉ tsupport φ := fun hm ↦ hη (hIcc_sub (hK hm))
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul, zero_smul]
  have hneg : ∫ η, (-deriv φ η) • extZeroHalfLine g η =
      -∫ η, deriv φ η • extZeroHalfLine g η := by
    simp_rw [neg_smul]
    exact integral_neg _
  rw [hlhs, hrhs, heq, hneg, neg_neg]

private lemma ae_shift_sub_eq_intervalIntegral {p : ℝ≥0∞}
    {g h : LpHalfLine p}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ g h 1)
    {t : ℝ} (ht : 0 < t) :
    (fun ξ : ℝ ↦ (g : ℝ → ℂ) (ξ + t) - (g : ℝ → ℂ) ξ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun ξ : ℝ ↦ ∫ u in (0 : ℝ)..t, (h : ℝ → ℂ) (ξ + u) := by
  have hiUnion : Set.Ioi (0 : ℝ) =
      ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) := by
    ext ξ
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    refine ⟨fun hξ ↦ ?_, fun ⟨n, hn1, _⟩ ↦ lt_trans (by positivity) hn1⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hξ
    obtain ⟨m, hm⟩ := exists_nat_gt ξ
    let k := max n m
    refine ⟨k, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
      have hnk : (n : ℝ) ≤ k := Nat.cast_le.mpr (le_max_left n m)
      linarith)) hn, by
      have hmk : (m : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right n m)
      linarith⟩
  change ∀ᵐ ξ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
    (g : ℝ → ℂ) (ξ + t) - (g : ℝ → ℂ) ξ = ∫ u in (0 : ℝ)..t, (h : ℝ → ℂ) (ξ + u)
  rw [ae_restrict_iff' measurableSet_Ioi]
  nth_rw 1 [hiUnion]
  rw [show ∀ (P : ℝ → Prop),
      (∀ᵐ ξ, ξ ∈ (⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)) → P ξ) ↔
        ∀ n : ℕ, ∀ᵐ ξ ∂(volume.restrict (Set.Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2))), P ξ by
    intro P
    simp_rw [ae_restrict_iff' measurableSet_Ioo, mem_iUnion, exists_imp]
    exact ⟨fun h n ↦ h.mono fun ξ hξ hmem ↦ hξ n hmem,
      fun h ↦ ae_iff.mpr <| by
        have hsub :
            {ξ | ¬ ∀ n : ℕ, ξ ∈ Set.Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) → P ξ} ⊆
              ⋃ n : ℕ, {ξ | ξ ∈ Set.Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ∧ ¬ P ξ} := by
          intro ξ hξ
          simp only [mem_ofPred_eq, not_forall, mem_iUnion, exists_prop] at hξ ⊢
          exact hξ
        exact measure_mono_null hsub (measure_iUnion_null fun n ↦ by
          simpa only [ae_iff, not_imp] using h n)⟩]
  intro n
  let a : ℝ := 1 / ((n : ℝ) + 2)
  let b : ℝ := (n : ℝ) + 2
  have ha : 0 < a := by positivity
  have hab : a < b := by
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have : 2 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  let I : Set ℝ := Set.Ioo (a / 2) (b + t + 1)
  have hweakI : TauCeti.HasWeakLineDerivOn volume ⟨I, isOpen_Ioo⟩ g h 1 :=
    hweak.mono fun ξ hξ ↦ (half_pos ha).trans_le hξ.1.le
  obtain ⟨c, hc⟩ := hweakI.exists_ae_eq_add_intervalIntegral ⟨half_lt_self ha, by linarith⟩
  have hIoo_sub : Set.Ioo a b ⊆ I := fun ξ hξ ↦ ⟨(half_lt_self ha).trans hξ.1, by linarith [hξ.2]⟩
  have hIoo_t_sub : Set.Ioo (a + t) (b + t) ⊆ I :=
    fun ξ hξ ↦ ⟨by linarith [half_lt_self ha, hξ.1], by linarith [hξ.2]⟩
  have hg1 : ∀ᵐ ξ ∂(volume.restrict (Set.Ioo a b)),
      (g : ℝ → ℂ) ξ = c + ∫ r in a..ξ, (h : ℝ → ℂ) r :=
    ae_restrict_of_ae_restrict_of_subset hIoo_sub hc
  have hmp : MeasurePreserving (fun ξ : ℝ ↦ ξ + t)
      (volume.restrict (Set.Ioo a b)) (volume.restrict (Set.Ioo (a + t) (b + t))) := by
    have hpre : (fun ξ : ℝ ↦ ξ + t) ⁻¹' Set.Ioo (a + t) (b + t) = Set.Ioo a b := by
      ext ξ
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := (measurePreserving_add_right volume t).restrict_preimage_emb
      (measurableEmbedding_addRight t) (Set.Ioo (a + t) (b + t))
    rwa [hpre] at h
  have hg2 : ∀ᵐ ξ ∂(volume.restrict (Set.Ioo a b)),
      (g : ℝ → ℂ) (ξ + t) = c + ∫ r in a..(ξ + t), (h : ℝ → ℂ) r :=
    hmp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hIoo_t_sub hc)
  have hh_int : IntegrableOn (h : ℝ → ℂ) (Set.Icc (a / 2) (b + t + 1)) volume :=
    hweak.locallyIntegrableOn_deriv.integrableOn_compact_subset
      (fun x hx ↦ (half_pos ha).trans_le hx.1) isCompact_Icc
  filter_upwards [hg1, hg2, ae_restrict_mem measurableSet_Ioo] with ξ hξ1 hξ2 (hξ : ξ ∈ Set.Ioo a b)
  have hint1 : IntervalIntegrable (h : ℝ → ℂ) volume a ξ :=
    (hh_int.mono_set (Set.uIcc_subset_Icc ⟨(half_lt_self ha).le, by linarith [hab]⟩
      ⟨(half_lt_self ha).le.trans hξ.1.le, by linarith [hξ.2]⟩)).intervalIntegrable
  have hint2 : IntervalIntegrable (h : ℝ → ℂ) volume a (ξ + t) :=
    (hh_int.mono_set (Set.uIcc_subset_Icc ⟨(half_lt_self ha).le, by linarith [hab]⟩
      ⟨(half_lt_self ha).le.trans (by linarith [hξ.1]), by linarith [hξ.2]⟩)).intervalIntegrable
  rw [hξ2, hξ1, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hint2 hint1,
    intervalIntegral.integral_comp_add_left]
  simp

private lemma hasWeakLineDerivOn_implies_generator (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {g h : LpHalfLine p}
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ g h 1) :
    ∃ hg : g ∈ (classicalLeftTranslation p hp).generator.domain,
      (classicalLeftTranslation p hp).generator ⟨g, hg⟩ = h := by
  have hp_pos : (0 : ℝ≥0∞) < p := zero_lt_one.trans_le Fact.out
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp
  let μ₀ := volume.restrict (Set.Ioi (0 : ℝ))
  let h₀ : ℝ → ℂ := (Lp.aestronglyMeasurable h).mk (h : ℝ → ℂ)
  have hh₀_meas : Measurable h₀ := (Lp.aestronglyMeasurable h).measurable_mk
  have hh₀_ae : h₀ =ᵐ[μ₀] (h : ℝ → ℂ) := (Lp.aestronglyMeasurable h).ae_eq_mk.symm
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ (1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds h) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htend_e : Filter.Tendsto (fun u : ℝ ↦
        eLpNorm (fun ξ : ℝ ↦ extZeroHalfLine h (ξ + u) - extZeroHalfLine h ξ) p volume)
        (nhds 0) (nhds 0) :=
      MemLp.tendsto_eLpNorm_comp_add_sub (memLp_extZeroHalfLine h) Fact.out hp
    have htend_r : Filter.Tendsto (fun u : ℝ ↦
        (eLpNorm (fun ξ : ℝ ↦ extZeroHalfLine h (ξ + u) - extZeroHalfLine h ξ) p volume).toReal)
        (nhds 0) (nhds 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_e
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhds_nhds.mp htend_r (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t (ht0 : 0 < t) htd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd
    have hftc := ae_shift_sub_eq_intervalIntegral hweak ht0
    have hrop : (classicalLeftTranslation p hp).realOperator t g =
        classicalLeftTranslationOp p hp t.toNNReal g := by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
        classicalLeftTranslation_apply]
    have hsub1 := Lp.coeFn_sub
      ((1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g)) h
    have hsm := Lp.coeFn_smul (1 / t) ((classicalLeftTranslation p hp).realOperator t g - g)
    have hsub2 := Lp.coeFn_sub ((classicalLeftTranslation p hp).realOperator t g) g
    have htr := classicalLeftTranslationOp_ae_eq p hp t.toNNReal g
    have hae_diff : (↑((1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g) - h) :
        ℝ → ℂ) =ᵐ[μ₀]
        fun ξ : ℝ ↦ t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ) := by
      filter_upwards [hsub1, hsm, hsub2, htr, hftc, hh₀_ae, ae_restrict_mem measurableSet_Ioi]
        with ξ hx1 hx2 hx3 hx4 hxftc hξ0 (hξpos : 0 < ξ)
      rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, hx3, Pi.sub_apply, hrop, hx4,
        Real.coe_toNNReal t ht0.le, hxftc]
      have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ ξ + u)
          (volume.restrict (Set.Ioc 0 t)) μ₀ := by
        refine ⟨(measurable_const.add measurable_id).aemeasurable, ?_⟩
        have hmp := (measurePreserving_add_left volume ξ).restrict_preimage_emb
          (measurableEmbedding_addLeft ξ) (Set.Ioc ξ (ξ + t))
        have hpre : (fun u : ℝ ↦ ξ + u) ⁻¹' Set.Ioc ξ (ξ + t) = Set.Ioc 0 t := by
          ext u; simp [add_comm]
        rw [hpre] at hmp
        rw [hmp.map_eq]
        exact Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono (show Set.Ioc ξ (ξ + t) ⊆ Set.Ioi (0 : ℝ) from
            fun y hy ↦ hξpos.trans hy.1) le_rfl)
      have hh₀_shift : (fun u : ℝ ↦ (h : ℝ → ℂ) (ξ + u)) =ᵐ[volume.restrict (Set.Ioc 0 t)]
          fun u : ℝ ↦ h₀ (ξ + u) := hqmp.ae_eq_comp hh₀_ae.symm
      have hint_eq : ∫ u in (0 : ℝ)..t, (h : ℝ → ℂ) (ξ + u) =
          ∫ u in (0 : ℝ)..t, h₀ (ξ + u) := by
        rw [intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_of_le ht0.le]
        exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
          hh₀_shift)
      have hint_h₀ : IntervalIntegrable (fun u : ℝ ↦ h₀ (ξ + u)) volume 0 t := by
        have hh_int : IntegrableOn (h : ℝ → ℂ) (Set.Ioc ξ (ξ + t)) volume :=
          (hweak.locallyIntegrableOn_deriv.integrableOn_compact_subset
            (fun y (hy : y ∈ Set.Icc ξ (ξ + t)) ↦ hξpos.trans_le hy.1)
            isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        have hh_u : IntegrableOn (fun u : ℝ ↦ (h : ℝ → ℂ) (ξ + u)) (Set.Ioc 0 t) volume := by
          have hmp := (measurePreserving_add_left volume ξ).restrict_preimage_emb
            (measurableEmbedding_addLeft ξ) (Set.Ioc ξ (ξ + t))
          have hpre : (fun u : ℝ ↦ ξ + u) ⁻¹' Set.Ioc ξ (ξ + t) = Set.Ioc 0 t := by
            ext u; simp [add_comm]
          rw [hpre] at hmp
          rw [IntegrableOn, ← hmp.map_eq] at hh_int
          exact (integrable_map_measure hh_int.aestronglyMeasurable
            (measurable_const.add measurable_id).aemeasurable).mp hh_int
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
        exact hh_u.congr hh₀_shift
      rw [hint_eq, intervalIntegral.integral_sub hint_h₀ intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_sub, ← mul_smul, one_div,
        inv_mul_cancel₀ ht0.ne', one_smul, ← hξ0]
    let μ_t := volume.restrict (Set.Ioc (0 : ℝ) t)
    have hpt_bound : ∀ ξ : ℝ,
        ‖t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)‖ₑ ^ p.toReal ≤
          ENNReal.ofReal t⁻¹ * ∫⁻ u in Set.Ioc 0 t, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal := by
      intro ξ
      have h_enorm : ‖t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)‖ₑ ≤
          ENNReal.ofReal t⁻¹ * ∫⁻ u in Set.Ioc 0 t, ‖h₀ (ξ + u) - h₀ ξ‖ₑ := by
        rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr ht0.le),
          intervalIntegral.integral_of_le ht0.le]
        exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) (by positivity)
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ_t)
        (f := fun u : ℝ ↦ h₀ (ξ + u) - h₀ ξ) (p := 1) (q := p) Fact.out zero_lt_one
      have hmeas_u : Measurable (fun u : ℝ ↦ h₀ (ξ + u) - h₀ ξ) :=
        (hh₀_meas.comp (measurable_const.add measurable_id)).sub measurable_const
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas_u.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hp hmeas_u.aestronglyMeasurable,
        Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_one, div_one]
        at hcomp
      have h1 : (ENNReal.ofReal t⁻¹ * ∫⁻ u in Set.Ioc 0 t, ‖h₀ (ξ + u) - h₀ ξ‖ₑ) ^ p.toReal ≤
          (ENNReal.ofReal t⁻¹ * ((∫⁻ u in Set.Ioc 0 t, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal) ^
            (1 / p.toReal) * ENNReal.ofReal t ^ (1 - 1 / p.toReal))) ^ p.toReal := by
        gcongr
      refine (ENNReal.rpow_le_rpow h_enorm hpr_pos.le).trans (h1.trans_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one,
        show (1 - 1 / p.toReal) * p.toReal = p.toReal - 1 by field_simp [hpr_pos.ne'],
        ENNReal.ofReal_inv_of_pos ht0, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
        neg_one_mul, ← mul_assoc, mul_comm (ENNReal.ofReal t ^ (-p.toReal)), mul_assoc,
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top,
        show -p.toReal + (p.toReal - 1) = -1 by ring, ENNReal.rpow_neg_one]
      ring
    have hprod_meas : Measurable (fun z : ℝ × ℝ ↦ ‖h₀ (z.1 + z.2) - h₀ z.1‖ₑ ^ p.toReal) :=
      (((hh₀_meas.comp measurable_add).sub (hh₀_meas.comp measurable_fst)).eNorm).pow_const _
    have hswap : ∫⁻ ξ in Set.Ioi 0, ∫⁻ u in Set.Ioc 0 t, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal =
        ∫⁻ u in Set.Ioc 0 t, ∫⁻ ξ in Set.Ioi 0, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal :=
      lintegral_lintegral_swap hprod_meas.aemeasurable
    have hint_u : ∀ u ∈ Set.Ioc 0 t,
        ∫⁻ ξ in Set.Ioi 0, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal ≤ ENNReal.ofReal (ε / 2) ^ p.toReal := by
      intro u hu
      have hu_lt : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
        exact hu.2.trans_lt htd
      have hspec := hδ_spec hu_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hspec
      have hae_u : (fun ξ : ℝ ↦ h₀ (ξ + u) - h₀ ξ) =ᵐ[μ₀]
          fun ξ : ℝ ↦ extZeroHalfLine h (ξ + u) - extZeroHalfLine h ξ := by
        have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ ξ + u) μ₀ μ₀ := by
          refine ⟨(measurable_id.add_const u).aemeasurable, ?_⟩
          have hmp := (measurePreserving_add_right volume u).restrict_preimage_emb
            (measurableEmbedding_addRight u) (Set.Ioi u)
          have hpre : (fun ξ : ℝ ↦ ξ + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by ext ξ; simp
          rw [hpre] at hmp
          rw [hmp.map_eq]
          exact Measure.absolutelyContinuous_of_le
            (Measure.restrict_mono (Set.Ioi_subset_Ioi hu.1.le) le_rfl)
        filter_upwards [hh₀_ae, hqmp.ae_eq_comp hh₀_ae, ae_restrict_mem measurableSet_Ioi] with
          ξ h1 h2 (hξ : 0 < ξ)
        dsimp only [Function.comp_apply] at h2
        rw [h1, h2, extZeroHalfLine_of_pos h (add_pos hξ hu.1), extZeroHalfLine_of_pos h hξ]
      have help_u : eLpNorm (fun ξ : ℝ ↦ h₀ (ξ + u) - h₀ ξ) p μ₀ ≤ ENNReal.ofReal (ε / 2) := by
        rw [eLpNorm_congr_ae hae_u]
        calc eLpNorm (fun ξ : ℝ ↦ extZeroHalfLine h (ξ + u) - extZeroHalfLine h ξ) p μ₀
            ≤ eLpNorm (fun ξ : ℝ ↦ extZeroHalfLine h (ξ + u) - extZeroHalfLine h ξ) p volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
          _ ≤ ENNReal.ofReal (ε / 2) := by
              have hfin : eLpNorm (fun ξ : ℝ ↦ extZeroHalfLine h (ξ + u) - extZeroHalfLine h ξ)
                  p volume ≠ ⊤ :=
                (((memLp_extZeroHalfLine h).comp_measurePreserving
                  (measurePreserving_add_right volume u)).sub
                  (memLp_extZeroHalfLine h)).eLpNorm_lt_top.ne
              rw [← ENNReal.ofReal_toReal hfin]
              exact ENNReal.ofReal_le_ofReal hspec.le
      have hmeas_diff : Measurable (fun ξ : ℝ ↦ h₀ (ξ + u) - h₀ ξ) :=
        (hh₀_meas.comp (measurable_id.add_const u)).sub hh₀_meas
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hp hmeas_diff.aestronglyMeasurable]
        at help_u
      have hp1 := ENNReal.rpow_le_rpow help_u hpr_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one] at hp1
    have hnorm_lt : ‖(1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g) - h‖ ≤
        ε / 2 := by
      rw [Lp.norm_def, eLpNorm_congr_ae hae_diff]
      have haes_int : AEStronglyMeasurable
          (fun ξ : ℝ ↦ t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)) μ₀ :=
        (Lp.aestronglyMeasurable
          ((1 / t) • ((classicalLeftTranslation p hp).realOperator t g - g) - h)).congr hae_diff
      have hbound_e : eLpNorm (fun ξ : ℝ ↦ t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)) p μ₀ ≤
          ENNReal.ofReal (ε / 2) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hp haes_int]
        have hlint_le : ∫⁻ ξ in Set.Ioi 0,
            ‖t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)‖ₑ ^ p.toReal ≤
            ENNReal.ofReal (ε / 2) ^ p.toReal := by
          calc ∫⁻ ξ in Set.Ioi 0,
                ‖t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)‖ₑ ^ p.toReal
              ≤ ∫⁻ ξ in Set.Ioi 0,
                  ENNReal.ofReal t⁻¹ * ∫⁻ u in Set.Ioc 0 t, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal :=
                lintegral_mono hpt_bound
            _ = ENNReal.ofReal t⁻¹ *
                  ∫⁻ ξ in Set.Ioi 0, ∫⁻ u in Set.Ioc 0 t, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal :=
                lintegral_const_mul _ (Measurable.lintegral_prod_right' hprod_meas)
            _ = ENNReal.ofReal t⁻¹ *
                  ∫⁻ u in Set.Ioc 0 t, ∫⁻ ξ in Set.Ioi 0, ‖h₀ (ξ + u) - h₀ ξ‖ₑ ^ p.toReal := by
                rw [hswap]
            _ ≤ ENNReal.ofReal t⁻¹ * ∫⁻ _ in Set.Ioc 0 t, ENNReal.ofReal (ε / 2) ^ p.toReal := by
                refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun u hu ↦
                  hint_u u hu) (by positivity)
            _ = ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (ε / 2) ^ p.toReal * ENNReal.ofReal t) := by
                rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
            _ = ENNReal.ofReal (ε / 2) ^ p.toReal := by
                rw [mul_comm (ENNReal.ofReal (ε / 2) ^ p.toReal), ← mul_assoc,
                  ← ENNReal.ofReal_mul (inv_nonneg.mpr ht0.le), inv_mul_cancel₀ ht0.ne',
                  ENNReal.ofReal_one, one_mul]
        calc (∫⁻ ξ in Set.Ioi 0,
              ‖t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)‖ₑ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (ENNReal.ofReal (ε / 2) ^ p.toReal) ^ (1 / p.toReal) :=
              ENNReal.rpow_le_rpow hlint_le (by positivity)
          _ = ENNReal.ofReal (ε / 2) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]
      calc (eLpNorm (fun ξ : ℝ ↦ t⁻¹ • ∫ u in (0 : ℝ)..t, (h₀ (ξ + u) - h₀ ξ)) p μ₀).toReal
          ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_e
        _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
    rw [dist_eq_norm]
    exact hnorm_lt.trans_lt (by linarith)
  have hg_dom : g ∈ (classicalLeftTranslation p hp).generator.domain := by
    rw [(classicalLeftTranslation p hp).generator_domain]
    exact ((classicalLeftTranslation p hp).mem_domain_iff_tendsto g).mpr ⟨h, htend⟩
  exact ⟨hg_dom, (classicalLeftTranslation p hp).generator_eq_of_tendsto
    (by rwa [← (classicalLeftTranslation p hp).generator_domain]) htend⟩

/-- **Exact $W^{1,p}(0, \infty)$ characterization of the classical left-translation generator
(`Confshyon.tex:1145-1146`)**: for $1 \le p < \infty$ and $g, h \in L^p(0, \infty)$,
$g \in D(\mathcal{G}_{\mathrm{cl}})$ with $\mathcal{G}_{\mathrm{cl}} g = h$ if and only if
$h$ is the weak derivative of $g$ on $(0, \infty)$. -/
theorem classicalLeftTranslation_generator_iff_hasWeakLineDerivOn (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (g h : LpHalfLine p) :
    (∃ hg : g ∈ (classicalLeftTranslation p hp).generator.domain,
        (classicalLeftTranslation p hp).generator ⟨g, hg⟩ = h) ↔
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ g h 1 :=
  ⟨fun ⟨hg, hgen⟩ ↦ generator_implies_hasWeakLineDerivOn p hp hg hgen,
    fun hweak ↦ hasWeakLineDerivOn_implies_generator p hp hweak⟩

/-- Domain characterization $D(\mathcal{G}_{\mathrm{cl}}) = W^{1,p}(0, \infty)$ for the
classical left-translation semigroup. -/
theorem mem_classicalLeftTranslation_generator_domain_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : LpHalfLine p) :
    g ∈ (classicalLeftTranslation p hp).generator.domain ↔
      ∃ h : LpHalfLine p,
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioi 0, isOpen_Ioi⟩ g h 1 :=
  ⟨fun hg ↦ ⟨_, ((classicalLeftTranslation_generator_iff_hasWeakLineDerivOn p hp g _).mp
      ⟨hg, rfl⟩)⟩,
    fun ⟨_, hh⟩ ↦ ((classicalLeftTranslation_generator_iff_hasWeakLineDerivOn p hp g _).mpr hh).1⟩

end ClassicalGeneratorCharacterization

end Papers.arxiv_2601_04105
