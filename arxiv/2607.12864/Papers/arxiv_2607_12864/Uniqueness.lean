module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.HeatEstimates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Essential Boundedness and Uniqueness of Mild Solutions

Essential boundedness in $L_\infty([0, T] \times \mathbb{R}; \ell_1)$, construction of continuous
strong Duhamel versions on $(0, T] \times \mathbb{R}$, and uniqueness in
$L_{4\deg q_-}([0, T] \times \mathbb{R}, \hat{\lambda}; \ell_1)$ of non-negative local mild
solutions to the spatial Muller's ratchet PDE system under standard Lean axioms
(`arXiv:2607.12864`).

## Main declarations

* `localMildSolution_memLp_top_and_continuous_version`: essential boundedness of $\lambda$-a.e.
  non-negative mild solutions in $L_{4\deg q_-}([0, T] \times \mathbb{R}, \hat{\lambda}; \ell_1)$
  and existence of a version $\tilde{v}$ continuous on $(0, T] \times \mathbb{R}$, taking values
  in $\ell_1^+$, with bounded spatial $L_\infty$ norm across $t \in [0, T]$ and strong Duhamel
  identities everywhere on $[0, T] \times \mathbb{R}$.
* `continuousMildSolution_eq_on_slab`: pointwise uniqueness on $[0, T] \times \mathbb{R}$ for
  non-negative solutions of the strong Duhamel equation that are continuous on
  $(0, T] \times \mathbb{R}$ with finite $\sup_{t \in [0, T]} \|w(t, \cdot)\|_{L_\infty}$.
* `localMildSolution_ae_eq`: Lebesgue-a.e. uniqueness on $[0, T] \times \mathbb{R}$ of
  $\lambda$-a.e. non-negative mild solutions in
  $L_{4\deg q_-}([0, T] \times \mathbb{R}, \hat{\lambda}; \ell_1)$.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_uniform_bound_limiting_process_L_infty_norm}`,
    `\label{Paper02_stronger_formulation_mild_solution}`:
    `localMildSolution_memLp_top_and_continuous_version`.
  * `\label{Paper02_thm_uniqueness_weak_solutions}`: `continuousMildSolution_eq_on_slab`,
    `localMildSolution_ae_eq`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Slab Measure, Finite-Coordinate functionals, and Continuity Helpers -/

private def sumRangeCLM (J : ℕ) : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (J + 1), lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k

private lemma sumRangeCLM_apply (J : ℕ) (z : ℓ¹(ℕ, ℝ)) :
    sumRangeCLM J z = ∑ k ∈ Finset.range (J + 1), z k := by
  rw [sumRangeCLM, sum_apply]
  rfl

private lemma sumRangeCLM_le_norm (J : ℕ) (z : ℓ¹(ℕ, ℝ)) :
    sumRangeCLM J z ≤ ‖z‖ := by
  rw [sumRangeCLM_apply, norm_lp_one_eq_tsum_abs]
  exact (Finset.sum_le_sum fun k _ ↦ le_abs_self (z k)).trans
    ((summable_abs_lp_one z).sum_le_tsum (Finset.range (J + 1)) fun k _ ↦ abs_nonneg (z k))

private lemma ae_fst_pos_slab (T : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), 0 < p.1 := by
  have hne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      ext ⟨t, x⟩; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
    ae_restrict_of_ae hne] with p hp hp_ne
  exact lt_of_le_of_ne hp.1.1 hp_ne.symm

private lemma ae_slab_slice_of_ae {T : ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), P p) :
    ∀ᵐ τ : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ᵐ y : ℝ ∂volume, P (τ, y) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact Measure.ae_ae_of_ae_prod h

private lemma nonneg_on_open_of_continuousOn_ae {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {ν : Measure α} [Measure.IsOpenPosMeasure ν]
    {U : Set α} (hU : IsOpen U) {φ : α → ℝ} (hφ_cont : ContinuousOn φ U)
    (hφ_ae : ∀ᵐ a ∂(ν.restrict U), 0 ≤ φ a) :
    ∀ a ∈ U, 0 ≤ φ a := by
  intro a₀ ha₀
  by_contra hneg
  push Not at hneg
  let W : Set α := U ∩ φ ⁻¹' Iio 0
  have hW_open : IsOpen W := hφ_cont.isOpen_inter_preimage hU isOpen_Iio
  have hW_pos : 0 < ν W := hW_open.measure_pos (μ := ν) ⟨a₀, ha₀, hneg⟩
  have hnull : (ν.restrict U) {a : α | ¬ 0 ≤ φ a} = 0 := ae_iff.mp hφ_ae
  rw [Measure.restrict_apply' hU.measurableSet] at hnull
  have hW_sub : W ⊆ {a : α | ¬ 0 ≤ φ a} ∩ U := fun a ⟨haU, ha_lt⟩ ↦
    ⟨not_le.mpr ha_lt, haU⟩
  exact hW_pos.ne' (measure_mono_null hW_sub hnull)

private lemma nonneg_on_Ioc_slab_of_continuousOn_ae {T : ℝ} (hT : 0 < T) {φ : ℝ × ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Ioc (0 : ℝ) T ×ˢ univ))
    (hφ_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)), 0 ≤ φ p) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, 0 ≤ φ (t, x) := by
  have hIoo_sub_Ioc : Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Ioc (0 : ℝ) T ×ˢ univ :=
    prod_mono Ioo_subset_Ioc_self Subset.rfl
  have hIoo_sub_Icc : Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ) ⊆ Icc (0 : ℝ) T ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hIoo : ∀ p ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set ℝ), 0 ≤ φ p :=
    nonneg_on_open_of_continuousOn_ae (isOpen_Ioo.prod isOpen_univ)
      (hφ_cont.mono hIoo_sub_Ioc) (ae_restrict_of_ae_restrict_of_subset hIoo_sub_Icc hφ_ae)
  intro t ht x
  rcases ht.2.lt_or_eq with ht_lt | ht_eq
  · exact hIoo (t, x) ⟨⟨ht.1, ht_lt⟩, mem_univ x⟩
  · rw [ht_eq]
    let seq : ℕ → ℝ := fun n ↦ T - T / ((n : ℝ) + 2)
    have hseq_mem (n : ℕ) : seq n ∈ Ioo (0 : ℝ) T := by
      have hn_pos : 0 < (n : ℝ) + 2 := by positivity
      have hn_gt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < T / ((n : ℝ) + 2) := div_pos hT hn_pos
      have hdiv_lt : T / ((n : ℝ) + 2) < T := by
        rw [div_lt_iff₀ hn_pos]
        nlinarith
      exact ⟨sub_pos.mpr hdiv_lt, sub_lt_self T hdiv_pos⟩
    have hseq_lim : Tendsto seq atTop (𝓝 T) := by
      have h0 : Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub h0
    have hpair_lim : Tendsto (fun n : ℕ ↦ (seq n, x)) atTop
        (𝓝[(Ioc (0 : ℝ) T ×ˢ univ)] (T, x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim.prodMk_nhds tendsto_const_nhds,
        Filter.Eventually.of_forall fun n ↦ ⟨Ioo_subset_Ioc_self (hseq_mem n), mem_univ x⟩⟩
    have hval_lim : Tendsto (fun n : ℕ ↦ φ (seq n, x)) atTop (𝓝 (φ (T, x))) :=
      (hφ_cont (T, x) ⟨⟨hT, le_rfl⟩, mem_univ x⟩).tendsto.comp hpair_lim
    exact ge_of_tendsto' hval_lim fun n ↦ hIoo (seq n, x) ⟨hseq_mem n, mem_univ x⟩

private lemma stronglyMeasurable_ite_Ioc_of_continuousOn {T : ℝ} {w : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ioc (0 : ℝ) T ×ˢ univ)) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ if p.1 ∈ Ioc (0 : ℝ) T then w p.1 p.2 else 0) := by
  rw [stronglyMeasurable_lp_one_iff]
  intro k
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) T ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  let φ : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 k
  have hφ_cont : ContinuousOn φ S :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_continuousOn hw_cont
  have hφ_meas : Measurable (S.domRestrict φ) :=
    (continuousOn_iff_continuous_domRestrict.mp hφ_cont).measurable
  classical
  let ψ : ℝ × ℝ → ℝ := fun p ↦ if p ∈ S then φ p else 0
  have hψ_eq : (fun p : ℝ × ℝ ↦ (if p.1 ∈ Ioc (0 : ℝ) T then w p.1 p.2 else 0) k) = ψ := by
    ext p
    by_cases hp : p.1 ∈ Ioc (0 : ℝ) T
    · have hpS : p ∈ S := ⟨hp, mem_univ p.2⟩
      simp [ψ, φ, hp, hpS]
    · have hpS : p ∉ S := fun h ↦ hp h.1
      simp [ψ, hp, hpS]
  rw [hψ_eq]
  intro U hU
  have himg : MeasurableSet (((↑) : S → ℝ × ℝ) '' ((S.domRestrict φ) ⁻¹' U)) :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image' (hφ_meas hU)
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : ψ ⁻¹' U = (((↑) : S → ℝ × ℝ) '' ((S.domRestrict φ) ⁻¹' U)) ∪ Sᶜ := by
      ext p
      by_cases hp : p ∈ S
      · simp only [ψ, mem_preimage, ite_eq_left_iff.mpr (absurd hp), mem_union, mem_compl_iff,
          mem_image, Subtype.exists]
        exact ⟨fun h ↦ Or.inl ⟨p, hp, h, rfl⟩,
          fun h ↦ h.elim (fun ⟨q, hq, hqU, hqp⟩ ↦ hqp ▸ hqU) (fun hnot ↦ absurd hp hnot)⟩
      · simp [ψ, hp, h0]
    rw [hpre]
    exact himg.union hS.compl
  · have hpre : ψ ⁻¹' U = (((↑) : S → ℝ × ℝ) '' ((S.domRestrict φ) ⁻¹' U)) := by
      ext p
      by_cases hp : p ∈ S
      · simp only [ψ, mem_preimage, ite_eq_left_iff.mpr (absurd hp), mem_image, Subtype.exists]
        exact ⟨fun h ↦ ⟨p, hp, h, rfl⟩, fun ⟨q, hq, hqU, hqp⟩ ↦ hqp ▸ hqU⟩
      · simp only [ψ, mem_preimage, ite_eq_right_iff.mpr (fun h ↦ absurd h hp), mem_image,
          Subtype.exists]
        exact ⟨fun h ↦ absurd h h0, fun ⟨q, hq, _, hqp⟩ ↦ absurd (hqp ▸ hq) hp⟩
    rwa [hpre]

private lemma duhamel_zero_right (m : ℝ) (f : ℝ → ℓ¹(ℕ, ℝ)) (h : ℝ → ℓ¹(ℕ, ℝ)) (x : ℝ) :
    heatSemigroup m 0 f x + (∫ τ in Icc (0 : ℝ) 0, h τ) = f x := by
  have hnull : volume.restrict (Icc (0 : ℝ) 0) = 0 :=
    Measure.restrict_eq_zero.mpr (Icc_self (0 : ℝ) ▸ measure_singleton 0)
  rw [heatSemigroup_zero, hnull, integral_zero_measure, add_zero]

/-! ### 2. Essential Boundedness and Continuous Version -/

private lemma localMildSolution_memLp_top {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {T : ℝ}
    {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_mild : IsLocalMildSolution T m s qPos qNeg μ f v)
    (hv_nn_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)),
      IsNonnegSeq (v p.1 p.2)) :
    MemLp (Function.uncurry v) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) := by
  let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
  let K₀ : ℝ := sSup ((fun u : ℝ ↦ u * (qPos.eval u - qNeg.eval u)) '' Ici 0)
  have hK₀_nn : 0 ≤ K₀ := by
    simpa [K₀] using le_csSup hq.bddAbove_mul_sub ⟨0, mem_Ici.mpr le_rfl, rfl⟩
  have hf_ae : ∀ᵐ y ∂volume, ‖f y‖ ≤ Mf := ae_norm_le_eLpNorm_toReal hf.memLp_top
  have hv_nn_slice :
      ∀ᵐ τ : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ᵐ y : ℝ ∂volume, IsNonnegSeq (v τ y) :=
    ae_slab_slice_of_ae hv_nn_ae
  have hg_meas :
      StronglyMeasurable (fun p : ℝ × ℝ ↦ reactionTerm s qPos qNeg μ (v p.1 p.2)) :=
    stronglyMeasurable_reactionTerm_comp hs hv_mild.stronglyMeasurable
  refine memLp_top_of_bound hv_mild.stronglyMeasurable.aestronglyMeasurable
    (Mf + T * K₀) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
    ae_fst_pos_slab T, hv_nn_ae, hv_mild.kernel_integrable_ae, hv_mild.duhamel_ae]
    with p hp hp_pos hv_p hkern hduh
  rcases p with ⟨t, x⟩
  dsimp only [Function.uncurry] at hv_p hkern hduh ⊢
  have ht_le : t ≤ T := hp.1.2
  have ht_nn : 0 ≤ t := hp.1.1
  have hpartial (J : ℕ) : ∑ k ∈ Finset.range (J + 1), v t x k ≤ Mf + T * K₀ := by
    let Φ : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ := sumRangeCLM J
    have h1 : Φ (heatSemigroup m t f x) ≤ Mf :=
      (sumRangeCLM_le_norm J _).trans (norm_heatSemigroup_le hm hp_pos hf_ae x)
    have h2 : Φ (∫ τ in Icc (0 : ℝ) t,
        heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x) ≤ T * K₀ := by
      rw [← Φ.integral_comp_comm hduh.1]
      have hslice_le : ∀ᵐ τ : ℝ ∂(volume.restrict (Icc (0 : ℝ) t)),
          Φ (heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x) ≤ K₀ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume t), hkern,
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht_le) hv_nn_slice]
          with τ hτ hτ_ne hkern_τ hnn_τ
        have htτ_pos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hτ_ne)
        have hg_τ_meas :
            AEStronglyMeasurable (fun y : ℝ ↦ reactionTerm s qPos qNeg μ (v τ y)) volume :=
          (hg_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        have hboch_τ : Integrable (fun y : ℝ ↦
            gaussianKernel m (t - τ) (x - y) • reactionTerm s qPos qNeg μ (v τ y)) volume :=
          hkern_τ.mono'
            (((continuous_gaussianKernel hm htτ_pos).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hg_τ_meas)
            (Filter.Eventually.of_forall fun y ↦ by
              rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg m (t - τ) (x - y))])
        rw [heatSemigroup_of_pos htτ_pos, ← Φ.integral_comp_comm hboch_τ]
        have hbound_y : ∀ᵐ y : ℝ ∂volume,
            Φ (gaussianKernel m (t - τ) (x - y) • reactionTerm s qPos qNeg μ (v τ y)) ≤
              gaussianKernel m (t - τ) (x - y) * K₀ := by
          filter_upwards [hnn_τ] with y hy
          rw [map_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Φ, sumRangeCLM_apply] using sum_reactionTerm_le_sSup hs hq hμ hy J)
            (gaussianKernel_nonneg m (t - τ) (x - y))
        refine (integral_mono_ae (Φ.integrable_comp hboch_τ)
          ((integrable_gaussianKernel_sub hm htτ_pos x).mul_const K₀) hbound_y).trans_eq ?_
        rw [integral_mul_const, integral_gaussianKernel_sub hm htτ_pos x, one_mul]
      refine (integral_mono_ae (Φ.integrable_comp hduh.1)
        (integrableOn_const (C := K₀) measure_Icc_lt_top.ne) hslice_le).trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht_nn]
      exact mul_le_mul_of_nonneg_right ht_le hK₀_nn
    have heval : ∑ k ∈ Finset.range (J + 1), v t x k =
        Φ (heatSemigroup m t f x) +
          Φ (∫ τ in Icc (0 : ℝ) t,
            heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x) := by
      rw [← map_add, ← hduh.2, sumRangeCLM_apply]
    linarith
  have hlim : Tendsto (fun J : ℕ ↦ ∑ k ∈ Finset.range (J + 1), v t x k)
      atTop (𝓝 (∑' k : ℕ, v t x k)) :=
    (summable_lp_one (v t x)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [hv_p.norm_eq_tsum]
  exact le_of_tendsto' hlim hpartial

private lemma strong_duhamel_of_ae_eq
    {m T : ℝ} (hm : 0 < m) {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {v vTil : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hg_meas : StronglyMeasurable
      (Function.uncurry fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)))
    (hg_top : MemLp (Function.uncurry fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y))
      ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)))
    (hvTil_def : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      vTil t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x)
    (h_ae : Function.uncurry vTil =ᵐ[volume.restrict (Icc (0 : ℝ) T ×ˢ univ)]
      Function.uncurry v) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      vTil t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (vTil τ y)) x) ∧
    (∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      vTil t x k = heatSemigroupReal m t (fun y ↦ f y k) x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroupReal m (t - τ)
            (fun y ↦ reactionTerm s qPos qNeg μ (vTil τ y) k) x) := by
  let g : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)
  have h_ae_slice :
      ∀ᵐ τ : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)), ∀ᵐ y : ℝ ∂volume, vTil τ y = v τ y :=
    ae_slab_slice_of_ae h_ae
  have hg_slice_bdd := ae_slab_slice_norm_le hg_meas hg_top
  have hcongr_slice {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
      (fun τ : ℝ ↦ heatSemigroup m (t - τ) (g τ) x) =ᵐ[volume.restrict (Icc (0 : ℝ) t)]
        fun τ : ℝ ↦ heatSemigroup m (t - τ)
          (fun y ↦ reactionTerm s qPos qNeg μ (vTil τ y)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume t),
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) h_ae_slice]
      with τ hτ hτ_ne hτ_eq
    have htτ_pos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hτ_ne)
    rw [heatSemigroup_of_pos htτ_pos, heatSemigroup_of_pos htτ_pos]
    exact integral_congr_ae (hτ_eq.mono fun y hy ↦ by simp [g, hy])
  have hvec : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      vTil t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (vTil τ y)) x := by
    intro t ht x
    rw [hvTil_def t ht x, integral_congr_ae (hcongr_slice ht x)]
  refine ⟨hvec, fun k t ht x ↦ ?_⟩
  have hint_g : IntegrableOn (fun τ : ℝ ↦ heatSemigroup m (t - τ) (g τ) x) (Icc 0 t) volume :=
    integrableOn_heatSemigroup_duhamel hm hg_meas hg_top ht x
  have hint_vTil : IntegrableOn
      (fun τ : ℝ ↦ heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (vTil τ y)) x)
      (Icc 0 t) volume :=
    hint_g.congr_fun_ae (hcongr_slice ht x)
  have hf_coord : heatSemigroup m t f x k = heatSemigroupReal m t (fun y ↦ f y k) x :=
    heatSemigroup_apply_of_integrable
      (fun ht_pos ↦ integrable_gaussianKernel_smul hm ht_pos
        hf.stronglyMeasurable.aestronglyMeasurable (ae_norm_le_eLpNorm_toReal hf.memLp_top) x) k
  have h_eq_k := congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z k) (hvec t ht x)
  simp only [lp.coeFn_add, Pi.add_apply] at h_eq_k
  rw [h_eq_k, hf_coord, integral_lp_one_apply hint_vTil k]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume t),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) h_ae_slice,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hg_slice_bdd]
    with τ hτ hτ_ne hτ_eq hτ_bdd
  have hgτ_meas : AEStronglyMeasurable (g τ) volume :=
    (hg_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hvTil_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ reactionTerm s qPos qNeg μ (vTil τ y)) volume :=
    hgτ_meas.congr (hτ_eq.mono fun y hy ↦ by simp [g, hy])
  have hvTil_bdd : ∀ᵐ y : ℝ ∂volume, ‖reactionTerm s qPos qNeg μ (vTil τ y)‖ ≤
      (eLpNorm (Function.uncurry g) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))).toReal := by
    filter_upwards [hτ_eq, hτ_bdd] with y hy hy_bdd
    simpa [g, hy] using hy_bdd
  exact heatSemigroup_apply_of_integrable
    (fun htτ_pos ↦ integrable_gaussianKernel_smul hm htτ_pos hvTil_meas hvTil_bdd x) k

/-- Any $\lambda$-a.e. non-negative local mild solution $v \in L_{4\deg q_-}([0, T] \times
\mathbb{R}, \hat{\lambda}; \ell_1)$ is essentially bounded on $[0, T] \times \mathbb{R}$ and
admits a version $\tilde{v}$ that is continuous on $(0, T] \times \mathbb{R}$, takes values in
$\ell_1^+$ on $[0, T] \times \mathbb{R}$, has uniformly bounded spatial $L_\infty$ norm across
$t \in [0, T]$, and satisfies both the coordinatewise and vector strong Duhamel identities
everywhere on $[0, T] \times \mathbb{R}$. -/
theorem localMildSolution_memLp_top_and_continuous_version
    {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T : ℝ} (hT : 0 < T) {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_lp : MemLp (Function.uncurry v) (4 * qNeg.natDegree : ℝ≥0∞) (weightedSlabMeasure T))
    (hv_mild : IsLocalMildSolution T m s qPos qNeg μ f v)
    (hv_nn : ∀ k : ℕ, ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)),
      0 ≤ v p.1 p.2 k) :
    MemLp (Function.uncurry v) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) ∧
    ∃ vTil : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      MemLp (Function.uncurry vTil) (4 * qNeg.natDegree : ℝ≥0∞) (weightedSlabMeasure T) ∧
      (Function.uncurry vTil =ᵐ[volume.restrict (Icc (0 : ℝ) T ×ˢ univ)]
        Function.uncurry v) ∧
      (∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
        vTil t x k = heatSemigroupReal m t (fun y ↦ f y k) x +
          ∫ τ in Icc (0 : ℝ) t,
            heatSemigroupReal m (t - τ)
              (fun y ↦ reactionTerm s qPos qNeg μ (vTil τ y) k) x) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
        vTil t x = heatSemigroup m t f x +
          ∫ τ in Icc (0 : ℝ) t,
            heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (vTil τ y)) x) ∧
      ContinuousOn (Function.uncurry vTil) (Ioc (0 : ℝ) T ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (vTil t x)) ∧
      (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (vTil t) ⊤ volume) < ⊤ := by
  have hv_nn_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)),
      IsNonnegSeq (v p.1 p.2) :=
    ae_all_iff.mpr hv_nn
  have hv_top : MemLp (Function.uncurry v) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) :=
    localMildSolution_memLp_top hm hs hq hμ hf hv_mild hv_nn_ae
  refine ⟨hv_top, ?_⟩
  let g : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)
  have hg_meas : StronglyMeasurable (Function.uncurry g) :=
    stronglyMeasurable_reactionTerm_comp hs hv_mild.stronglyMeasurable
  have hg_top : MemLp (Function.uncurry g) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) :=
    memLp_top_reactionTerm_comp hs hq hμ hv_mild.stronglyMeasurable hv_nn_ae hv_top
  let vTil : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t x ↦
    if t ∈ Icc (0 : ℝ) T then
      heatSemigroup m t f x + ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (g τ) x
    else 0
  have hvTil_on : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      vTil t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (g τ) x :=
    fun t ht x ↦ ite_eq_left_iff.mpr (absurd ht)
  have hvTil_zero (x : ℝ) : vTil 0 x = f x := by
    rw [hvTil_on 0 ⟨le_rfl, hT.le⟩ x, duhamel_zero_right]
  have h_ae : Function.uncurry vTil =ᵐ[volume.restrict (Icc (0 : ℝ) T ×ˢ univ)]
      Function.uncurry v := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
      hv_mild.duhamel_ae] with p hp hduh
    dsimp only [Function.uncurry]
    rw [hvTil_on p.1 hp.1 p.2, hduh.2]
  have hvTil_lp :
      MemLp (Function.uncurry vTil) (4 * qNeg.natDegree : ℝ≥0∞) (weightedSlabMeasure T) := by
    have hac : weightedSlabMeasure T ≪ volume.restrict (Icc (0 : ℝ) T ×ˢ univ) := by
      rw [weightedSlabMeasure_def]
      exact withDensity_absolutelyContinuous _ _
    exact hv_lp.ae_eq (h_ae.symm.filter_mono hac.ae_le)
  have hvTil_duh := strong_duhamel_of_ae_eq hm hf hg_meas hg_top hvTil_on h_ae
  have hvTil_cont : ContinuousOn (Function.uncurry vTil) (Ioc (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_heat_duhamel_ell1 hm hT hf.stronglyMeasurable hf.memLp_top
      hg_meas hg_top).congr fun p hp ↦ hvTil_on p.1 (Ioc_subset_Icc_self hp.1) p.2
  have hvTil_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (vTil t x) := by
    intro t ht x
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hvTil_zero x]
      exact hf.nonneg x
    · intro k
      have hcont_k : ContinuousOn (fun p : ℝ × ℝ ↦ vTil p.1 p.2 k) (Ioc (0 : ℝ) T ×ˢ univ) :=
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_continuousOn hvTil_cont
      have hae_k : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)),
          0 ≤ vTil p.1 p.2 k := by
        filter_upwards [h_ae, hv_nn k] with p hp_eq hp_nn
        have hpk : vTil p.1 p.2 k = v p.1 p.2 k := congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z k) hp_eq
        exact hpk ▸ hp_nn
      exact nonneg_on_Ioc_slab_of_continuousOn_ae hT hcont_k hae_k t ⟨ht_pos, ht.2⟩ x
  have hvTil_sup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (vTil t) ⊤ volume) < ⊤ := by
    let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
    let Mg : ℝ := (eLpNorm (Function.uncurry g) ⊤
      (volume.restrict (Icc (0 : ℝ) T ×ˢ univ))).toReal
    have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
    have hf_ae := ae_norm_le_eLpNorm_toReal hf.memLp_top
    have hg_slice := ae_slab_slice_norm_le hg_meas hg_top
    have hle_all : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (vTil t) ⊤ volume) ≤
        ENNReal.ofReal (Mf + T * Mg) := by
      refine iSup₂_le fun t ht ↦ ?_
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [show vTil 0 = f from funext hvTil_zero,
          ← ENNReal.ofReal_toReal hf.memLp_top.eLpNorm_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hT.le hMg_nn))
      · have hvTil_t_meas : AEStronglyMeasurable (vTil t) volume :=
          (hvTil_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun x ↦ ⟨⟨ht_pos, ht.2⟩, mem_univ x⟩).stronglyMeasurable.aestronglyMeasurable
        rw [eLpNorm_exponent_top hvTil_t_meas]
        refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [hvTil_on t ht x]
        have h1 : ‖heatSemigroup m t f x‖ ≤ Mf := norm_heatSemigroup_le hm ht_pos hf_ae x
        have h2 : ‖∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (g τ) x‖ ≤ T * Mg := by
          refine (norm_integral_le_of_norm_le
            (integrableOn_const (C := Mg) measure_Icc_lt_top.ne) ?_).trans ?_
          · filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae (Measure.ae_ne volume t),
              ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hg_slice]
              with τ hτ hτ_ne hτ_bdd
            exact norm_heatSemigroup_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hτ_ne)) hτ_bdd x
          · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal ht.1]
            exact mul_le_mul_of_nonneg_right ht.2 hMg_nn
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    exact hle_all.trans_lt ENNReal.ofReal_lt_top
  exact ⟨vTil, hvTil_lp, h_ae, hvTil_duh.2, hvTil_duh.1, hvTil_cont, hvTil_nn, hvTil_sup⟩

/-! ### 3. Factorial Gronwall Iteration and Uniqueness -/

private lemma norm_le_of_continuousOn_iSup_eLpNorm {T : ℝ} {w : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ioc (0 : ℝ) T ×ˢ univ))
    (hw_sup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w t) ⊤ volume) < ⊤) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
      ‖w t x‖ ≤ (⨆ s ∈ Icc (0 : ℝ) T, eLpNorm (w s) ⊤ volume).toReal := by
  let Bw : ℝ := (⨆ s ∈ Icc (0 : ℝ) T, eLpNorm (w s) ⊤ volume).toReal
  intro t ht x
  have hcont_t : Continuous (w t) :=
    hw_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hmeas_t : AEStronglyMeasurable (w t) volume :=
    hcont_t.stronglyMeasurable.aestronglyMeasurable
  have hle_sup : eLpNorm (w t) ⊤ volume ≤ ⨆ s ∈ Icc (0 : ℝ) T, eLpNorm (w s) ⊤ volume :=
    le_iSup₂_of_le t (Ioc_subset_Icc_self ht) le_rfl
  have hlt_top : eLpNorm (w t) ⊤ volume < ⊤ := hle_sup.trans_lt hw_sup
  have hae : ∀ᵐ y : ℝ ∂(volume.restrict (univ : Set ℝ)), 0 ≤ Bw - ‖w t y‖ := by
    rw [Measure.restrict_univ]
    filter_upwards [eNorm_ae_le_eLpNormEssSup (w t) volume] with y hy
    have hy' : ‖w t y‖ ≤ (eLpNorm (w t) ⊤ volume).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp
        (by rwa [← coe_nnNorm (w t y), ENNReal.ofReal_coe_nnreal, ← eNorm_eq_nnNorm,
          eLpNorm_exponent_top hmeas_t])
    exact sub_nonneg.mpr (hy'.trans (ENNReal.toReal_mono hw_sup.ne hle_sup))
  have hnn := nonneg_on_open_of_continuousOn_ae isOpen_univ
    (continuous_const.sub hcont_t.norm).continuousOn hae x (mem_univ x)
  exact sub_nonneg.mp hnn

private lemma integrableOn_duhamel_of_continuousOn_bdd
    {m T : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {w : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hw_cont : ContinuousOn (Function.uncurry w) (Ioc (0 : ℝ) T ×ˢ univ))
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (w t x))
    (hw_sup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w t) ⊤ volume) < ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
    IntegrableOn (fun τ : ℝ ↦
      heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (w τ y)) x)
      (Icc (0 : ℝ) t) volume := by
  let wPos : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ if τ ∈ Ioc (0 : ℝ) T then w τ y else 0
  have hwPos_meas : StronglyMeasurable (Function.uncurry wPos) :=
    stronglyMeasurable_ite_Ioc_of_continuousOn hw_cont
  have hwPos_nn : ∀ p : ℝ × ℝ, IsNonnegSeq (wPos p.1 p.2) := by
    rintro ⟨τ, y⟩
    dsimp [wPos]
    split_ifs with hτ
    · exact hw_nn τ (Ioc_subset_Icc_self hτ) y
    · exact isNonnegSeq_zero
  have hwPos_top : MemLp (Function.uncurry wPos) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) := by
    refine memLp_top_of_bound hwPos_meas.aestronglyMeasurable
      (⨆ s ∈ Icc (0 : ℝ) T, eLpNorm (w s) ⊤ volume).toReal
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, wPos]
    split_ifs with hp
    · exact norm_le_of_continuousOn_iSup_eLpNorm hw_cont hw_sup p.1 hp p.2
    · rw [norm_zero]
      exact ENNReal.toReal_nonneg
  let gPos : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ reactionTerm s qPos qNeg μ (wPos τ y)
  have hgPos_meas : StronglyMeasurable (Function.uncurry gPos) :=
    stronglyMeasurable_reactionTerm_comp hs hwPos_meas
  have hgPos_top : MemLp (Function.uncurry gPos) ⊤
      (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) :=
    memLp_top_reactionTerm_comp hs hq hμ hwPos_meas
      (Filter.Eventually.of_forall hwPos_nn) hwPos_top
  refine (integrableOn_heatSemigroup_duhamel hm hgPos_meas hgPos_top ht x).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hτ_ne0
  have hτ_Ioc : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 hτ_ne0.symm, hτ.2.trans ht.2⟩
  have hw_eq : (fun y : ℝ ↦ reactionTerm s qPos qNeg μ (w τ y)) = gPos τ := by
    ext y k
    dsimp only [gPos, wPos]
    rw [ite_eq_left_iff.mpr (absurd hτ_Ioc)]
  rw [hw_eq]

private lemma heatSemigroup_sub_of_bdd {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    {u₁ u₂ : ℝ → ℓ¹(ℕ, ℝ)} (hu₁ : AEStronglyMeasurable u₁ volume)
    (hu₂ : AEStronglyMeasurable u₂ volume) {M₁ M₂ : ℝ}
    (hM₁ : ∀ᵐ y ∂volume, ‖u₁ y‖ ≤ M₁) (hM₂ : ∀ᵐ y ∂volume, ‖u₂ y‖ ≤ M₂) (x : ℝ) :
    heatSemigroup m r u₁ x - heatSemigroup m r u₂ x =
      heatSemigroup m r (fun y ↦ u₁ y - u₂ y) x := by
  rw [heatSemigroup_of_pos hr, heatSemigroup_of_pos hr, heatSemigroup_of_pos hr,
    ← integral_sub (integrable_gaussianKernel_smul hm hr hu₁ hM₁ x)
      (integrable_gaussianKernel_smul hm hr hu₂ hM₂ x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)

private lemma integral_pow_Icc_gronwall_step (A L : ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in Icc (0 : ℝ) t, L * ((2 * A) * ((L * τ) ^ n / (n.factorial : ℝ)))) =
      (2 * A) * ((L * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hrew : (fun τ : ℝ ↦ L * ((2 * A) * ((L * τ) ^ n / (n.factorial : ℝ)))) =
      fun τ : ℝ ↦ ((2 * A * L ^ (n + 1)) / (n.factorial : ℝ)) * τ ^ n := by
    ext τ
    rw [mul_pow, pow_succ]
    ring
  rw [hrew, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht, integral_pow n, zero_pow (Nat.succ_ne_zero n), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hn1]

/-- Any two non-negative functions $w_1, w_2 : [0, T] \times \mathbb{R} \to \ell_1$ satisfying
the strong vector Duhamel equation on $[0, T] \times \mathbb{R}$ with initial profile $f$,
joint continuity on $(0, T] \times \mathbb{R}$, and finite uniform spatial $L_\infty$ supremum
$\sup_{t \in [0, T]} \|w_i(t, \cdot)\|_{L_\infty(\mathbb{R}; \ell_1)} < \infty$ agree everywhere
on $[0, T] \times \mathbb{R}$. -/
theorem continuousMildSolution_eq_on_slab {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} {T : ℝ} (hT : 0 < T)
    {w₁ w₂ : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hw₁_duh : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      w₁ t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (w₁ τ y)) x)
    (hw₁_cont : ContinuousOn (Function.uncurry w₁) (Ioc (0 : ℝ) T ×ˢ univ))
    (hw₁_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (w₁ t x))
    (hw₁_sup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w₁ t) ⊤ volume) < ⊤)
    (hw₂_duh : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      w₂ t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (w₂ τ y)) x)
    (hw₂_cont : ContinuousOn (Function.uncurry w₂) (Ioc (0 : ℝ) T ×ˢ univ))
    (hw₂_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (w₂ t x))
    (hw₂_sup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w₂ t) ⊤ volume) < ⊤) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, w₁ t x = w₂ t x := by
  let B₁ : ℝ := (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w₁ t) ⊤ volume).toReal
  let B₂ : ℝ := (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (w₂ t) ⊤ volume).toReal
  let A : ℝ := max (max B₁ B₂) 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw₁_bdd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖w₁ t x‖ ≤ A := fun t ht x ↦
    (norm_le_of_continuousOn_iSup_eLpNorm hw₁_cont hw₁_sup t ht x).trans
      ((le_max_left B₁ B₂).trans (le_max_left _ 1))
  have hw₂_bdd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖w₂ t x‖ ≤ A := fun t ht x ↦
    (norm_le_of_continuousOn_iSup_eLpNorm hw₂_cont hw₂_sup t ht x).trans
      ((le_max_right B₁ B₂).trans (le_max_left _ 1))
  have hw_zero_sub (x : ℝ) : w₁ 0 x - w₂ 0 x = 0 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    rw [hw₁_duh 0 h0 x, hw₂_duh 0 h0 x, duhamel_zero_right, duhamel_zero_right, sub_self]
  obtain ⟨L, hL_pos, hLip⟩ := reactionTerm_lipschitz_on_bounded hs hq hμ hA_pos
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ qPos.eval r) qPos.continuous.continuousOn
  obtain ⟨Bn, hBn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ qNeg.eval r) qNeg.continuous.continuousOn
  let MF : ℝ := A * (max Bp 0 + max Bn 0)
  have hF_bdd_of_le {z : ℓ¹(ℕ, ℝ)} (hz_nn : IsNonnegSeq z) (hz_le : ‖z‖ ≤ A) :
      ‖reactionTerm s qPos qNeg μ z‖ ≤ MF := by
    have hqp : qPos.eval ‖z‖ ≤ max Bp 0 :=
      ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBp ‖z‖ ⟨norm_nonneg _, hz_le⟩)).trans
        (le_max_left _ _)
    have hqn : qNeg.eval ‖z‖ ≤ max Bn 0 :=
      ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hBn ‖z‖ ⟨norm_nonneg _, hz_le⟩)).trans
        (le_max_left _ _)
    exact (norm_reactionTerm_le hs hq hμ hz_nn).trans
      (mul_le_mul hz_le (add_le_add hqp hqn)
        (add_nonneg (hq.eval_nonneg_pos _ (norm_nonneg _)) (hq.eval_nonneg_neg _ (norm_nonneg _)))
        hA_pos.le)
  have hiter (n : ℕ) : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      ‖w₁ t x - w₂ t x‖ ≤ (2 * A) * ((L * t) ^ n / (n.factorial : ℝ)) := by
    induction n with
    | zero =>
      intro t ht x
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [hw_zero_sub x, norm_zero]
        positivity
      · calc ‖w₁ t x - w₂ t x‖
            ≤ ‖w₁ t x‖ + ‖w₂ t x‖ := norm_sub_le _ _
          _ ≤ A + A := add_le_add (hw₁_bdd t ⟨ht_pos, ht.2⟩ x) (hw₂_bdd t ⟨ht_pos, ht.2⟩ x)
          _ = 2 * A := by ring
    | succ n ih =>
      intro t ht x
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [hw_zero_sub x, norm_zero]
        positivity
      · have hint₁ := integrableOn_duhamel_of_continuousOn_bdd hm hs hq hμ
          hw₁_cont hw₁_nn hw₁_sup ht x
        have hint₂ := integrableOn_duhamel_of_continuousOn_bdd hm hs hq hμ
          hw₂_cont hw₂_nn hw₂_sup ht x
        have hsub_eq : w₁ t x - w₂ t x =
            ∫ τ in Icc (0 : ℝ) t,
              (heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (w₁ τ y)) x -
                heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (w₂ τ y)) x) := by
          rw [hw₁_duh t ht x, hw₂_duh t ht x, add_sub_add_left_eq_sub, ← integral_sub hint₁ hint₂]
        have hmaj_int : IntegrableOn
            (fun τ : ℝ ↦ L * ((2 * A) * ((L * τ) ^ n / (n.factorial : ℝ))))
            (Icc (0 : ℝ) t) volume :=
          (continuous_const.mul (continuous_const.mul
            (((continuous_const.mul continuous_id).pow n).div_const
              _))).continuousOn.integrableOn_Icc
        rw [hsub_eq]
        refine (norm_integral_le_of_norm_le hmaj_int ?_).trans_eq
          (integral_pow_Icc_gronwall_step A L n ht.1)
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume 0),
          ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hτ_ne0 hτ_net
        have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 hτ_ne0.symm
        have htτ_pos : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hτ_net)
        have hτ_Ioc : τ ∈ Ioc (0 : ℝ) T := ⟨hτ_pos, hτ.2.trans ht.2⟩
        have hτ_Icc : τ ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self hτ_Ioc
        have hw₁τ_meas : StronglyMeasurable (w₁ τ) :=
          (hw₁_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun y ↦ ⟨hτ_Ioc, mem_univ y⟩).stronglyMeasurable
        have hw₂τ_meas : StronglyMeasurable (w₂ τ) :=
          (hw₂_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun y ↦ ⟨hτ_Ioc, mem_univ y⟩).stronglyMeasurable
        have hF₁_meas : AEStronglyMeasurable
            (fun y : ℝ ↦ reactionTerm s qPos qNeg μ (w₁ τ y)) volume :=
          (stronglyMeasurable_reactionTerm_comp hs hw₁τ_meas).aestronglyMeasurable
        have hF₂_meas : AEStronglyMeasurable
            (fun y : ℝ ↦ reactionTerm s qPos qNeg μ (w₂ τ y)) volume :=
          (stronglyMeasurable_reactionTerm_comp hs hw₂τ_meas).aestronglyMeasurable
        have hF₁_bdd : ∀ᵐ y : ℝ ∂volume, ‖reactionTerm s qPos qNeg μ (w₁ τ y)‖ ≤ MF :=
          Filter.Eventually.of_forall fun y ↦
            hF_bdd_of_le (hw₁_nn τ hτ_Icc y) (hw₁_bdd τ hτ_Ioc y)
        have hF₂_bdd : ∀ᵐ y : ℝ ∂volume, ‖reactionTerm s qPos qNeg μ (w₂ τ y)‖ ≤ MF :=
          Filter.Eventually.of_forall fun y ↦
            hF_bdd_of_le (hw₂_nn τ hτ_Icc y) (hw₂_bdd τ hτ_Ioc y)
        rw [heatSemigroup_sub_of_bdd hm htτ_pos hF₁_meas hF₂_meas hF₁_bdd hF₂_bdd x]
        refine norm_heatSemigroup_le hm htτ_pos (Filter.Eventually.of_forall fun y ↦ ?_) x
        exact (hLip (w₁ τ y) (w₂ τ y) (hw₁_nn τ hτ_Icc y) (hw₂_nn τ hτ_Icc y)
          (hw₁_bdd τ hτ_Ioc y) (hw₂_bdd τ hτ_Ioc y)).trans
          (mul_le_mul_of_nonneg_left (ih τ hτ_Icc y) hL_pos.le)
  intro t ht x
  have hlim : Tendsto (fun n : ℕ ↦ (2 * A) * ((L * t) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero
  have hle0 : ‖w₁ t x - w₂ t x‖ ≤ 0 := ge_of_tendsto' hlim fun n ↦ hiter n t ht x
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

/-- Lebesgue-almost-everywhere uniqueness on $[0, T] \times \mathbb{R}$ of $\lambda$-a.e.
non-negative local mild solutions $v_1, v_2 \in L_{4\deg q_-}([0, T] \times \mathbb{R},
\hat{\lambda}; \ell_1)$ to the spatial Muller's ratchet PDE system. -/
theorem localMildSolution_ae_eq {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T : ℝ} (hT : 0 < T) {v₁ v₂ : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv₁_lp : MemLp (Function.uncurry v₁) (4 * qNeg.natDegree : ℝ≥0∞) (weightedSlabMeasure T))
    (hv₁_mild : IsLocalMildSolution T m s qPos qNeg μ f v₁)
    (hv₁_nn : ∀ k : ℕ, ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)),
      0 ≤ v₁ p.1 p.2 k)
    (hv₂_lp : MemLp (Function.uncurry v₂) (4 * qNeg.natDegree : ℝ≥0∞) (weightedSlabMeasure T))
    (hv₂_mild : IsLocalMildSolution T m s qPos qNeg μ f v₂)
    (hv₂_nn : ∀ k : ℕ, ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (0 : ℝ) T ×ˢ univ)),
      0 ≤ v₂ p.1 p.2 k) :
    Function.uncurry v₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T ×ˢ univ)] Function.uncurry v₂ := by
  obtain ⟨_, vTil₁, _, hvTil₁_ae, _, hvTil₁_duh, hvTil₁_cont, hvTil₁_nn, hvTil₁_sup⟩ :=
    localMildSolution_memLp_top_and_continuous_version hm hs hq hμ hf hT hv₁_lp hv₁_mild hv₁_nn
  obtain ⟨_, vTil₂, _, hvTil₂_ae, _, hvTil₂_duh, hvTil₂_cont, hvTil₂_nn, hvTil₂_sup⟩ :=
    localMildSolution_memLp_top_and_continuous_version hm hs hq hμ hf hT hv₂_lp hv₂_mild hv₂_nn
  have heq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, vTil₁ t x = vTil₂ t x :=
    continuousMildSolution_eq_on_slab hm hs hq hμ hT
      hvTil₁_duh hvTil₁_cont hvTil₁_nn hvTil₁_sup
      hvTil₂_duh hvTil₂_cont hvTil₂_nn hvTil₂_sup
  have hvTil_eq_ae : Function.uncurry vTil₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T ×ˢ univ)]
      Function.uncurry vTil₂ := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    exact heq p.1 hp.1 p.2
  exact hvTil₁_ae.symm.trans (hvTil_eq_ae.trans hvTil₂_ae)

end Papers.arxiv_2607_12864
