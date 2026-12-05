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

public import Papers.arxiv_2610_29564.DegreeOrderStatistics

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.Portmanteau
import Papers.arxiv_2610_29564.WeakHubsAndComponents
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

/-!
# Extreme Weight-Degree Rank Preservation and Joint Rank Law

This module formalizes the finite-$n$ counterexample documenting Erratum 3 (showing that the top
degree $\Delta_{(1)}$ is not deterministically realized by the heaviest vertex $v_1$ for fixed
$n$), almost-sure saturation of core hubs, joint convergence in distribution of the top $m$
rescaled weights, high-probability rank preservation between extreme weights and extreme degrees,
and joint convergence in distribution of the top $k$ rescaled degrees
$(\Delta_{(1)} / n, \dots, \Delta_{(k)} / n) \xrightarrow{d} (h(Z_{(1)}), \dots, h(Z_{(k)}))$
under standard Lean axioms.

## Main declarations

- **Erratum 3 counterexample and core-hub saturation**:
  `Papers.arxiv_2610_29564.erratum_kthLargestDegree_not_always_kthLargestWeight`,
  `Papers.arxiv_2610_29564.ae_forall_mem_coreHubs_degreeRV_eq_pred`.
- **Portmanteau helper and extreme-weight convergence**:
  `Papers.arxiv_2610_29564.eventually_measureReal_closed_lt_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_kthLargestWeight_of_tendsto`.
- **High-probability rank preservation and joint degree law**:
  `Papers.arxiv_2610_29564.tendsto_prob_forall_kthLargestDegree_eq_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_prob_forall_kthLargestDegree_eq`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_kthLargestDegree_div_of_tendsto`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_kthLargestDegree_div`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 6: Lemma 6.4 (`\label{hofinitoinomi}`, lines 1910–1990).

## Formalization Notes

In `Arxiv_version_FINAL.tex`, the first sentence of Lemma 6.4
(`\label{hofinitoinomi}`, line 1911) states unconditionally for fixed $n$ and $u \in \mathbb{N}$
that the $u$-th largest degree is realized by the vertex with the $u$-th largest weight, omitting
the asymptotic qualification "with high probability as $n \to \infty$" proved in lines 1940–1985.
We document Erratum 3 via `erratum_kthLargestDegree_not_always_kthLargestWeight` on `SampleSpace 3`
(with strictly positive probability under `modelLaw 3 (1 / 2) (1 / 20)`) and formalize
high-probability rank preservation `tendsto_prob_forall_kthLargestDegree_eq_of_tendsto`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Measure ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### Common helpers -/

private lemma integrable_of_measurable_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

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

private lemma iUnion_prop_pos {α : Type*} {P : Prop} (h : P) (s : P → Set α) :
    (⋃ hp : P, s hp) = s h := by
  ext x; simp [h]

/-! ### 1. Erratum 3 counterexample and core-hub saturation (Lemma 6.4) -/

/-- **Erratum 3 counterexample** (`\label{hofinitoinomi}`, line 1911): for fixed finite $n$ (here
$n = 3$, $u = 1$), the maximum degree $\Delta_{(1)}$ is not deterministically realized by the
heaviest vertex $v_1$ on every sample realization, nor is this failure a null event under
`modelLaw 3 (1 / 2) (1 / 20)`. -/
theorem erratum_kthLargestDegree_not_always_kthLargestWeight :
    (∃ ω : SampleSpace 3,
      (∀ i : Fin 3, 1 ≤ ω.1 i) ∧
      StrictAnti ω.1 ∧
      kthLargestWeightVertex (by decide : 1 ≤ 3) 1 ω.1 = 0 ∧
      kthLargestDegree 1 ω.2 = 1 ∧
      degreeRV 3 (kthLargestWeightVertex (by decide : 1 ≤ 3) 1 ω.1) ω = 0 ∧
      kthLargestDegree 1 ω.2 ≠
        degreeRV 3 (kthLargestWeightVertex (by decide : 1 ≤ 3) 1 ω.1) ω) ∧
    0 < (modelLaw 3 (1 / 2 : ℝ) (1 / 20 : ℝ)).real
      {ω : SampleSpace 3 |
        kthLargestDegree 1 ω.2 ≠
          degreeRV 3 (kthLargestWeightVertex (by decide : 1 ≤ 3) 1 ω.1) ω} := by
  classical
  let w₀ : Fin 3 → ℝ := fun i ↦ (3 - i.1 : ℝ)
  let G₀ : SimpleGraph (Fin 3) :=
    { Adj := fun i j ↦ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨fun _ _ h ↦
        h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
  have hsort_anti (w : Fin 3 → ℝ) (hw : StrictAnti w) :
      kthLargestWeightVertex (by decide : 1 ≤ 3) 1 w = 0 := by
    rw [kthLargestWeightVertex_def]
    have hsort : Tuple.sortDesc w = Equiv.refl (Fin 3) := by
      symm; rw [Tuple.eq_sortDesc_iff]
      exact ⟨hw.antitone, fun i j _ heq_w ↦ by obtain rfl := hw.injective heq_w; exact le_rfl⟩
    rw [hsort]; rfl
  have hdeg0 (w : Fin 3 → ℝ) : degreeRV 3 0 (w, G₀) = 0 := by
    rw [degreeRV_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have h0 : G₀.neighborFinset 0 = ∅ := by ext j; fin_cases j <;> simp [G₀]
    simp [h0]
  have hdeg1 : degreeRV 3 1 (w₀, G₀) = 1 := by
    rw [degreeRV_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : G₀.neighborFinset 1 = {2} := by ext j; fin_cases j <;> simp [G₀]
    simp [h1]
  have hdeg2 : degreeRV 3 2 (w₀, G₀) = 1 := by
    rw [degreeRV_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have h2 : G₀.neighborFinset 2 = {1} := by ext j; fin_cases j <;> simp [G₀]
    simp [h2]
  have hmaxG₀ : kthLargestDegree 1 G₀ = 1 := by
    let deg : Fin 3 → ℕ := fun i ↦ degreeRV 3 i (fun _ ↦ 0, G₀)
    have hdeg_eq : deg = ![0, 1, 1] := by
      ext i; fin_cases i
      · exact hdeg0 _
      · exact hdeg1
      · exact hdeg2
    rw [kthLargestDegree_def, dite_eq_left (by decide)]
    change deg (Tuple.sortDesc deg 0) = 1
    have hge1 : 1 ≤ deg (Tuple.sortDesc deg 0) := by
      have h1 := Tuple.antitone_sortDesc deg (Fin.zero_le ((Tuple.sortDesc deg).symm 1))
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      have hdeg1' : deg 1 = 1 := by rw [hdeg_eq]; rfl
      exact hdeg1'.symm.trans_le h1
    have hle1 : deg (Tuple.sortDesc deg 0) ≤ 1 := by
      have hval : ∀ i : Fin 3, deg i ≤ 1 := fun i ↦ by fin_cases i <;> simp [hdeg_eq]
      exact hval _
    omega
  have hw₀_anti : StrictAnti w₀ := fun i j hij ↦ sub_lt_sub_left (Nat.cast_lt.mpr hij) 3
  have hv₁ := hsort_anti w₀ hw₀_anti
  refine ⟨⟨(w₀, G₀), fun i ↦ by fin_cases i <;> norm_num [w₀], hw₀_anti, hv₁, hmaxG₀,
    by rw [hv₁]; exact hdeg0 w₀, by rw [hv₁, hmaxG₀, hdeg0 w₀]; decide⟩, ?_⟩
  let Wbox : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 ↦
    if i = 0 then Set.Icc (3 : ℝ) 4
    else if i = 1 then Set.Icc (2 : ℝ) (5 / 2)
    else Set.Icc (1 : ℝ) (3 / 2)
  let Evt : Set (SampleSpace 3) := Wbox ×ˢ ({G₀} : Set (SimpleGraph (Fin 3)))
  have hWbox_meas : MeasurableSet Wbox :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> dsimp <;> exact measurableSet_Icc
  have hEvt_meas : MeasurableSet Evt := hWbox_meas.prod (Set.toFinite _).measurableSet
  have hEvt_sub :
      Evt ⊆ {ω : SampleSpace 3 |
        kthLargestDegree 1 ω.2 ≠
          degreeRV 3 (kthLargestWeightVertex (by decide : 1 ≤ 3) 1 ω.1) ω} := by
    rintro ⟨w, G⟩ ⟨hw, rfl⟩
    have hw0 : 3 ≤ w 0 ∧ w 0 ≤ 4 := by simpa [Wbox] using hw 0 (Set.mem_univ 0)
    have hw1 : 2 ≤ w 1 ∧ w 1 ≤ 5 / 2 := by simpa [Wbox] using hw 1 (Set.mem_univ 1)
    have hw2 : 1 ≤ w 2 ∧ w 2 ≤ 3 / 2 := by simpa [Wbox] using hw 2 (Set.mem_univ 2)
    have hw01 : w 1 < w 0 := by linarith [hw0.1, hw1.2]
    have hw02 : w 2 < w 0 := by linarith [hw0.1, hw2.2]
    have hw12 : w 2 < w 1 := by linarith [hw1.1, hw2.2]
    have hw_anti : StrictAnti w := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact hw01 | exact hw02 | exact hw12
    change kthLargestDegree 1 G₀ ≠
      degreeRV 3 (kthLargestWeightVertex (by decide : 1 ≤ 3) 1 w) (w, G₀)
    rw [hsort_anti w hw_anti, hmaxG₀, hdeg0 w]; omega
  refine lt_of_lt_of_le ?_ (measureReal_mono hEvt_sub)
  rw [measureReal_modelLaw_eq_integral 3 (1 / 2) (1 / 20) hEvt_meas]
  have hker_pos : ∀ w ∈ Wbox,
      (1 / 1000 : ℝ) ≤ (graphKernel 3 (1 / 20) w).real (Prod.mk w ⁻¹' Evt) := by
    intro w hw
    have hpre : Prod.mk w ⁻¹' Evt = {G₀} := by ext G; simp [Evt, hw]
    rw [hpre, graphKernel_apply, measureReal_def, SimpleGraph.inhomogeneousRandomMeasure_singleton]
    have hw0 : 3 ≤ w 0 ∧ w 0 ≤ 4 := by simpa [Wbox] using hw 0 (Set.mem_univ 0)
    have hw1 : 2 ≤ w 1 ∧ w 1 ≤ 5 / 2 := by simpa [Wbox] using hw 1 (Set.mem_univ 1)
    have hw2 : 1 ≤ w 2 ∧ w 2 ≤ 3 / 2 := by simpa [Wbox] using hw 2 (Set.mem_univ 2)
    let p := sym2EdgeProb (edgeProbUnit (1 / 20)) (edgeProbUnit_symm (1 / 20)) w
    have hp12 : (1 / 10 : ℝ) ≤ (p s(1, 2) : ℝ) := by
      change (1 / 10 : ℝ) ≤ (edgeProbUnit (1 / 20) (w 1) (w 2) : ℝ)
      rw [coe_edgeProbUnit_of_nonneg (by norm_num) (by linarith) (by linarith)]
      exact le_min (by nlinarith) (by norm_num)
    have hp01 : (1 / 2 : ℝ) ≤ 1 - (p s(0, 1) : ℝ) := by
      change (1 / 2 : ℝ) ≤ 1 - (edgeProbUnit (1 / 20) (w 0) (w 1) : ℝ)
      rw [coe_edgeProbUnit_of_nonneg (by norm_num) (by linarith) (by linarith)]
      have : min ((1 / 20 : ℝ) * w 0 * w 1) 1 ≤ 1 / 2 := (min_le_left _ _).trans (by nlinarith)
      linarith
    have hp02 : (7 / 10 : ℝ) ≤ 1 - (p s(0, 2) : ℝ) := by
      change (7 / 10 : ℝ) ≤ 1 - (edgeProbUnit (1 / 20) (w 0) (w 2) : ℝ)
      rw [coe_edgeProbUnit_of_nonneg (by norm_num) (by linarith) (by linarith)]
      have : min ((1 / 20 : ℝ) * w 0 * w 2) 1 ≤ 3 / 10 := (min_le_left _ _).trans (by nlinarith)
      linarith
    have hnd : SimpleGraph.nonDiagSym2Finset (Fin 3) = {s(0, 1), s(0, 2), s(1, 2)} := by
      ext e; induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp
    rw [SimpleGraph.inhomogeneousWeight_def, hnd]
    have hprod_eq :
        ∏ e ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))),
            (if e ∈ G₀.edgeSet then (p e : ℝ) else 1 - (p e : ℝ)) =
          (1 - (p s(0, 1) : ℝ)) * ((1 - (p s(0, 2) : ℝ)) * (p s(1, 2) : ℝ)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp [G₀]
    have hlb1 : (7 / 100 : ℝ) ≤ (1 - (p s(0, 2) : ℝ)) * (p s(1, 2) : ℝ) := by nlinarith
    have hpos2 : 0 ≤ (1 - (p s(0, 1) : ℝ)) * ((1 - (p s(0, 2) : ℝ)) * (p s(1, 2) : ℝ)) := by
      nlinarith
    rw [hprod_eq, ENNReal.toReal_ofReal hpos2]
    nlinarith
  have hIcc_pos {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
      0 < (paretoLaw (1 / 2)).real (Set.Icc a b) := by
    have hsplit : Set.Ici a = Set.Icc a b ∪ Set.Ioi b := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      exact ⟨fun h ↦ (le_or_gt x b).imp (fun hb ↦ ⟨h, hb⟩) id,
        fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ (hab.trans h').le)⟩
    have hm := measureReal_union (μ := paretoLaw (1 / 2)) (s₁ := Set.Icc a b) (s₂ := Set.Ioi b)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
      measurableSet_Ioi (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← hsplit, paretoLaw_real_Ici (by norm_num) ha,
      paretoLaw_real_Ioi (by norm_num) (ha.trans hab.le)] at hm
    have hlt : b ^ (-(1 / 2 : ℝ)) < a ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      exact inv_strictAnti₀ (by positivity) (Real.rpow_lt_rpow (by linarith) hab (by norm_num))
    linarith
  have hWbox_pos : 0 < (weightLaw 3 (1 / 2)).real Wbox := by
    rw [weightLaw_def, measureReal_def, Measure.pi_pi, Fin.prod_univ_three,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    exact mul_pos (mul_pos (hIcc_pos (by norm_num) (by norm_num))
      (hIcc_pos (by norm_num) (by norm_num))) (hIcc_pos (by norm_num) (by norm_num))
  have hint_ker :
      Integrable (fun w ↦ (graphKernel 3 (1 / 20) w).real (Prod.mk w ⁻¹' Evt))
        (weightLaw 3 (1 / 2)) :=
    integrable_of_measurable_norm_le
      (Kernel.measurable_kernel_prodMk_left
        (κ := graphKernel 3 (1 / 20)) hEvt_meas).ennreal_toReal
      (C := 1) fun w ↦ by
        rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  calc (0 : ℝ) < (1 / 1000 : ℝ) * (weightLaw 3 (1 / 2)).real Wbox := mul_pos (by norm_num) hWbox_pos
    _ = ∫ w, Wbox.indicator (fun _ : Fin 3 → ℝ ↦ (1 / 1000 : ℝ)) w ∂weightLaw 3 (1 / 2) := by
        rw [integral_indicator hWbox_meas, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ w, (graphKernel 3 (1 / 20) w).real (Prod.mk w ⁻¹' Evt) ∂weightLaw 3 (1 / 2) :=
        integral_mono ((integrable_const _).indicator hWbox_meas) hint_ker fun w ↦ by
          by_cases hw : w ∈ Wbox
          · rw [Set.indicator_of_mem hw]; exact hker_pos w hw
          · rw [Set.indicator_of_notMem hw]; exact measureReal_nonneg

/-- Almost surely under `modelLaw n α ε` (for $\varepsilon > 0$), every core hub
$i \in \mathcal{H}_\varepsilon$ is adjacent to all other $n - 1$ vertices and hence has degree
$D_n(i) = n - 1$ (Section 6, line 1953). -/
theorem ae_forall_mem_coreHubs_degreeRV_eq_pred {n : ℕ} {α ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂modelLaw n α ε, ∀ i ∈ coreHubs n ε ω, degreeRV n i ω = n - 1 := by
  classical
  have hmeas_bad :
      MeasurableSet {ω : SampleSpace n | ∃ i ∈ coreHubs n ε ω, degreeRV n i ω ≠ n - 1} := by
    rw [show {ω : SampleSpace n | ∃ i ∈ coreHubs n ε ω, degreeRV n i ω ≠ n - 1} =
        ⋃ i : Fin n, ({ω : SampleSpace n | ε⁻¹ ≤ ω.1 i} ∩
          {ω : SampleSpace n | degreeRV n i ω ≠ n - 1}) by ext ω; simp [mem_coreHubs_iff]]
    exact MeasurableSet.iUnion fun i ↦
      (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
        ((measurableSet_singleton (n - 1)).preimage (measurable_degreeRV n i)).compl
  have hzero_real :
      (modelLaw n α ε).real
          {ω : SampleSpace n | ∃ i ∈ coreHubs n ε ω, degreeRV n i ω ≠ n - 1} = 0 := by
    rw [measureReal_modelLaw_eq_integral n α ε hmeas_bad]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_forall_one_le_weightLaw n α] with w hw
    by_cases hhub : ∃ i : Fin n, ε⁻¹ ≤ w i
    · have hsubG :
          Prod.mk w ⁻¹'
            {ω : SampleSpace n | ∃ i ∈ coreHubs n ε ω, degreeRV n i ω ≠ n - 1} ⊆
          ⋃ (i : Fin n) (_ : ε⁻¹ ≤ w i) (j : Fin n) (_ : i ≠ j),
            {G : SimpleGraph (Fin n) | ¬ G.Adj i j} := by
        intro G ⟨i, hi_hub, hi_deg⟩
        have hnot_all : ¬ ∀ j : Fin n, i ≠ j → G.Adj i j := by
          intro hall; apply hi_deg
          rw [degreeRV_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          have hnbr : G.neighborFinset i = Finset.univ.erase i := by
            ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
              and_true]
            exact ⟨fun hadj ↦ hadj.ne.symm, fun hne ↦ hall j hne.symm⟩
          rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        push Not at hnot_all; obtain ⟨j, hij, hnotadj⟩ := hnot_all
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨mem_coreHubs_iff.mp hi_hub,
          Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, hnotadj⟩⟩⟩⟩
      have hzero_union :
          (graphKernel n ε w).real
              (⋃ (i : Fin n) (_ : ε⁻¹ ≤ w i) (j : Fin n) (_ : i ≠ j),
                {G : SimpleGraph (Fin n) | ¬ G.Adj i j}) = 0 := by
        refine le_antisymm
          ((measureReal_iUnion_fintype_le _).trans (Finset.sum_nonpos fun i _ ↦ ?_))
          measureReal_nonneg
        by_cases hiw : ε⁻¹ ≤ w i
        · rw [iUnion_prop_pos hiw]
          refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_nonpos fun j _ ↦ ?_)
          by_cases hij : i ≠ j
          · rw [iUnion_prop_pos hij]
            have hnd : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hij
            have hcomp : {G : SimpleGraph (Fin n) | ¬ G.Adj i j} =
                {G : SimpleGraph (Fin n) | s(i, j) ∈ G.edgeSet}ᶜ := rfl
            rw [hcomp, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
              graphKernel_apply, SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem _ hnd]
            change 1 - (edgeProbUnit ε (w i) (w j) : ℝ) ≤ 0
            rw [coe_edgeProbUnit_of_nonneg hε.le (zero_le_one.trans (hw i))
              (zero_le_one.trans (hw j))]
            have hwi1 : 1 ≤ ε * w i := by
              have := mul_le_mul_of_nonneg_left hiw hε.le
              rwa [mul_inv_cancel₀ hε.ne'] at this
            rw [min_eq_right (one_le_mul_of_one_le_of_one_le hwi1 (hw j))]; linarith
          · simp [hij]
        · simp [hiw]
      exact le_antisymm ((measureReal_mono hsubG).trans_eq hzero_union) measureReal_nonneg
    · have hemp : Prod.mk w ⁻¹'
          {ω : SampleSpace n | ∃ i ∈ coreHubs n ε ω, degreeRV n i ω ≠ n - 1} = ∅ := by
        ext G; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_coreHubs_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, hi, _⟩; exact hhub ⟨i, hi⟩
      rw [hemp, measureReal_empty]; rfl
  rw [ae_iff]
  have hmeas0 : modelLaw n α ε
      {ω : SampleSpace n | ∃ i ∈ coreHubs n ε ω, degreeRV n i ω ≠ n - 1} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hzero_real
  convert hmeas0 using 2; ext ω; simp

/-! ### 2. Portmanteau helper and joint convergence of extreme weights -/

/-- For a sequence converging in distribution $X_n \xrightarrow{d} Z$ and a closed set $F$, if
the limiting probability $\mathbb{P}(Z \in F) < c$, then eventually $\mathbb{P}(X_n \in F) < c$. -/
theorem eventually_measureReal_closed_lt_of_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hconv : TendstoInDistribution X atTop Z P P')
    {F : Set ℝ} (hF : IsClosed F) {c : ℝ} (hc : P'.real (Z ⁻¹' F) < c) :
    ∀ᶠ n in atTop, (P n).real (X n ⁻¹' F) < c := by
  have hc_pos : 0 < c := lt_of_le_of_lt measureReal_nonneg hc
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(P n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
  let μ : ProbabilityMeasure ℝ :=
    ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance⟩
  have hμ_tendsto : Tendsto μs atTop (𝓝 μ) := hconv.tendsto
  let b : ℝ≥0 := Real.toNNReal c
  have hb_real : (b : ℝ) = c := Real.coe_toNNReal c hc_pos.le
  have hμ_lt_b : (μ : Measure ℝ) F < (b : ENNReal) := by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe]
    refine NNReal.coe_lt_coe.mp ?_
    rw [hb_real, ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    change (P'.map Z).real F < c
    rwa [map_measureReal_apply hZ hF.measurableSet]
  have hnn := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ_tendsto hF
  filter_upwards [eventually_lt_of_limsup_lt (hnn.trans_lt hμ_lt_b)] with n hlt
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_lt_coe] at hlt
  have hlt_real := (NNReal.coe_lt_coe.mpr hlt).trans_eq hb_real
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn] at hlt_real
  change ((P n).map (X n)).real F < c at hlt_real
  rwa [map_measureReal_apply (hX n) hF.measurableSet] at hlt_real

/-- Joint convergence in distribution of the top $m$ rescaled weights
$(\varepsilon_n W_{(1)}, \dots, \varepsilon_n W_{(m)}) \xrightarrow{d} (Z_{(1)}, \dots, Z_{(m)})$
(Lemma 6.4, eq. (1930)). -/
theorem tendstoInDistribution_kthLargestWeight_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) (m : ℕ) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        fun r : Fin m ↦ ε n * kthLargestWeight (r.1 + 1) ω.1)
      atTop
      (fun μ : PPPSpace ↦ fun r : Fin m ↦ kthLargestAtom (r.1 + 1) μ)
      (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) := by
  let δ : ℝ := 1 / 4; have hδ0 : 0 < δ := by norm_num
  let Zcont : PPPSpace → Fin m → ℝ := fun μ r ↦ kthLargestAtomCont (r.1 + 1) μ
  let Z : PPPSpace → Fin m → ℝ := fun μ r ↦ kthLargestAtom (r.1 + 1) μ
  have hZcont_meas : Measurable Zcont :=
    measurable_pi_iff.mpr fun r ↦ measurable_kthLargestAtomCont (r.1 + 1)
  have hZ_meas : Measurable Z :=
    measurable_pi_iff.mpr fun r ↦ measurable_kthLargestAtom (r.1 + 1)
  have hZcont_ae : ∀ᵐ μ : PPPSpace ∂(pppLaw α lam : Measure PPPSpace), ContinuousAt Zcont μ := by
    filter_upwards [ae_all_iff.mpr fun r : Fin m ↦
      ae_continuousAt_kthLargestAtomCont hα0 hlam (u := r.1 + 1) (by omega)] with μ hμ
    exact continuousAt_pi.mpr hμ
  have hZ_eq_ae : Zcont =ᵐ[(pppLaw α lam : Measure PPPSpace)] Z := by
    filter_upwards [ae_isIntegerValued_pppLaw α lam] with μ hμ_int
    ext r; exact kthLargestAtomCont_eq_of_isIntegerValued (r.1 + 1) hμ_int
  have hbase := tendstoInDistribution_empiricalHubMeasure_of_tendsto (δ := δ) hα0 hlam hδ0
    hε_pos hε_lim
  have hZcont_conv := hbase.comp_of_ae_continuousAt_eval hZcont_meas hZcont_ae
  have hZ_conv :
      TendstoInDistribution (fun n ω ↦ Zcont (empiricalHubMeasure n α δ (ε n) ω)) atTop Z
        (fun n ↦ modelLaw n α (ε n)) (pppLaw α lam : Measure PPPSpace) := by
    refine ⟨hZcont_conv.forall_aemeasurable, hZ_meas.aemeasurable, ?_⟩
    have hlim_eq :
        (⟨(pppLaw α lam : Measure PPPSpace).map (Zcont ∘ id),
          (Measure.isProbabilityMeasure_map_iff
            (hZcont_meas.comp measurable_id).aemeasurable).mpr inferInstance⟩ :
            ProbabilityMeasure (Fin m → ℝ)) =
          ⟨(pppLaw α lam : Measure PPPSpace).map Z,
            (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by
        change (pppLaw α lam : Measure PPPSpace).map (Zcont ∘ id) = _
        rw [Function.comp_id]; exact Measure.map_congr hZ_eq_ae)
    rw [← hlim_eq]
    exact hZcont_conv.tendsto
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hZ_conv
    (fun n ↦ (measurable_pi_iff.mpr fun (r : Fin m) ↦
      measurable_const.mul
        ((measurable_kthLargestWeight (r.1 + 1)).comp measurable_fst)).aemeasurable)
    fun η hη ↦ ?_
  have hweak_le := tendsto_card_weakHubs_le_zero hα0 hδ0 (by norm_num : δ < 1) ε m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hweak_le
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (max 1 m), hε_pos] with n hn hεn
  have hn1 : 1 ≤ n := (le_max_left 1 m).trans hn; have hmn : m ≤ n := (le_max_right 1 m).trans hn
  let BadW : Set (SampleSpace n) :=
    {ω : SampleSpace n |
      η ≤ dist (fun r : Fin m ↦ ε n * kthLargestWeight (r.1 + 1) ω.1)
        (Zcont (empiricalHubMeasure n α δ (ε n) ω))}
  let BadCard : Set (SampleSpace n) := {ω : SampleSpace n | (weakHubs n α δ ω).card ≤ m}
  have hae_sub : ∀ᵐ ω ∂modelLaw n α (ε n), ω ∈ BadW → ω ∈ BadCard := by
    filter_upwards [ae_forall_one_le_modelLaw n α (ε n)] with ω hw1 hbad
    by_contra hnotle
    have hm_lt : m < (weakHubs n α δ ω).card := not_le.mp hnotle
    have heq_vec :
        (fun r : Fin m ↦ ε n * kthLargestWeight (r.1 + 1) ω.1) =
          Zcont (empiricalHubMeasure n α δ (ε n) ω) := by
      ext r; dsimp only [Zcont]
      rw [empiricalHubMeasure_eq_weightMeasure,
        kthLargestAtomCont_eq_of_isIntegerValued _
          (isIntegerValued_empiricalHubWeightMeasure n α δ (ε n) ω.1)]
      refine kthLargestWeight_eq_kthLargestAtom hεn hw1 (by omega) (by omega) ?_
      have hthr_m : (n : ℝ) ^ ((1 - δ) / α) < kthLargestWeight m ω.1 := by
        have hrm := r.isLt
        have hm1 : 1 ≤ m := by omega
        let r_m : Fin n := ⟨m - 1, by omega⟩
        rw [kthLargestWeight_def, dite_eq_left ⟨hm1, hmn⟩]
        by_contra hle_thr
        have hcard_le := card_le_of_lt_sortDesc ω.1 r_m (weakHubs n α δ ω) fun j hj ↦
          (not_lt.mp hle_thr).trans_lt (mem_weakHubs_iff.mp hj)
        dsimp only [r_m] at hcard_le; omega
      exact hthr_m.trans_le (kthLargestWeight_antitone (by omega) (by omega) hmn ω.1)
    change η ≤ dist (fun r : Fin m ↦ ε n * kthLargestWeight (r.1 + 1) ω.1)
      (Zcont (empiricalHubMeasure n α δ (ε n) ω)) at hbad
    rw [heq_vec, dist_self] at hbad
    exact not_lt_of_ge hbad hη
  have hnull : (modelLaw n α (ε n)) (BadW \ BadCard) = 0 := by
    rw [show BadW \ BadCard = {ω | ¬ (ω ∈ BadW → ω ∈ BadCard)} by ext ω; simp, ← ae_iff]
    exact hae_sub
  calc (modelLaw n α (ε n)).real BadW
      ≤ (modelLaw n α (ε n)).real (BadCard ∪ (BadW \ BadCard)) :=
        measureReal_mono fun ω hω ↦ if hm : ω ∈ BadCard then Or.inl hm else Or.inr ⟨hω, hm⟩
    _ ≤ (modelLaw n α (ε n)).real BadCard + (modelLaw n α (ε n)).real (BadW \ BadCard) :=
        measureReal_union_le _ _
    _ = (modelLaw n α (ε n)).real BadCard := by
        simp only [Measure.real, hnull, ENNReal.toReal_zero, add_zero]

/-! ### 3. High-probability rank preservation and joint extreme-degree law (Lemma 6.4) -/

private lemma kthLargestDegree_eq_of_ordered_top {n k : ℕ} (hkn : k ≤ n)
    {v : Fin k → Fin n} (hv_inj : Function.Injective v) {d : Fin n → ℕ}
    (hdom : ∀ r : Fin k, ∀ j : Fin n, (∀ s : Fin k, s ≤ r → j ≠ v s) → d j ≤ d (v r)) :
    ∀ r : Fin k, d (Tuple.sortDesc d ⟨r.1, by omega⟩) = d (v r) := by
  intro r
  let σ := Tuple.sortDesc d; let r₀ : Fin n := ⟨r.1, by omega⟩
  have hanti_v : ∀ s₁ s₂ : Fin k, s₁ ≤ s₂ → d (v s₂) ≤ d (v s₁) := by
    intro s₁ s₂ hs; rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · refine hdom s₁ (v s₂) fun s hs_le h_eq ↦ ?_
      have : s₂ = s := hv_inj h_eq; omega
  apply le_antisymm
  · by_cases hall_in : ∀ q : Fin n, q ≤ r₀ → ∃ s : Fin k, σ q = v s
    · let S : Finset (Fin k) := (Finset.Iic r₀).attach.image fun q ↦
        (hall_in q.1 (Finset.mem_Iic.mp q.2)).choose
      have hS_inj : Set.InjOn (fun q : {q : Fin n // q ∈ Finset.Iic r₀} ↦
          (hall_in q.1 (Finset.mem_Iic.mp q.2)).choose) (Finset.Iic r₀).attach := by
        intro q₁ _ q₂ _ hch
        have h1 := (hall_in q₁.1 (Finset.mem_Iic.mp q₁.2)).choose_spec
        have h2 := (hall_in q₂.1 (Finset.mem_Iic.mp q₂.2)).choose_spec
        dsimp only at hch; rw [hch] at h1; exact Subtype.ext (σ.injective (h1.trans h2.symm))
      have hS_card : S.card = r.1 + 1 := by
        rw [Finset.card_image_of_injOn hS_inj, Finset.card_attach, Fin.card_Iic]
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      set s_max := S.max' hS_ne with hs_max_def
      have hs_ge : r ≤ s_max := by
        have hle := Finset.card_le_card
          (fun s hs ↦ Finset.mem_Iic.mpr (Finset.le_max' S s hs) : S ⊆ Finset.Iic s_max)
        rw [hS_card, Fin.card_Iic] at hle
        exact Fin.mk_le_mk.mpr (Nat.add_le_add_iff_right.mp hle)
      obtain ⟨q, _, hqs⟩ := Finset.mem_image.mp (hs_max_def ▸ Finset.max'_mem S hS_ne)
      have hq_spec : σ q.1 = v s_max := by
        rw [← hqs]; exact (hall_in q.1 (Finset.mem_Iic.mp q.2)).choose_spec
      calc d (σ r₀) ≤ d (σ q.1) := Tuple.antitone_sortDesc d (Finset.mem_Iic.mp q.2)
        _ = d (v s_max) := by rw [hq_spec]
        _ ≤ d (v r) := hanti_v r s_max hs_ge
    · push Not at hall_in; obtain ⟨q, hqr₀, hq_out⟩ := hall_in
      exact (Tuple.antitone_sortDesc d hqr₀).trans (hdom r (σ q) fun s _ heq ↦ hq_out s heq)
  · let T : Finset (Fin n) := (Finset.Iic r).image (σ.symm ∘ v)
    have hT_card : T.card = r.1 + 1 := by
      rw [Finset.card_image_of_injective _ (σ.symm.injective.comp hv_inj), Fin.card_Iic]
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    set q_max := T.max' hT_ne with hq_max_def
    have hq_ge : r₀ ≤ q_max := by
      have hle := Finset.card_le_card
        (fun q hq ↦ Finset.mem_Iic.mpr (Finset.le_max' T q hq) : T ⊆ Finset.Iic q_max)
      rw [hT_card, Fin.card_Iic] at hle
      exact Fin.mk_le_mk.mpr (Nat.add_le_add_iff_right.mp hle)
    obtain ⟨s, hs, hsq⟩ := Finset.mem_image.mp (hq_max_def ▸ Finset.max'_mem T hT_ne)
    calc d (v r) ≤ d (v s) := hanti_v s r (Finset.mem_Iic.mp hs)
      _ = d (σ q_max) := by rw [← hsq, Function.comp_apply, σ.apply_symm_apply]
      _ ≤ d (σ r₀) := Tuple.antitone_sortDesc d hq_ge

private lemma measurableSet_rankPreservation {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MeasurableSet
      {ω : SampleSpace n |
        ∀ u ∈ Finset.Icc 1 k,
          kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn u ω.1) ω} := by
  rw [show {ω : SampleSpace n |
        ∀ u ∈ Finset.Icc 1 k,
          kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn u ω.1) ω} =
      ⋂ u ∈ Finset.Icc 1 k,
        {ω : SampleSpace n |
          kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn u ω.1) ω} by
    ext ω; simp]
  refine Finset.measurableSet_biInter (Finset.Icc 1 k) fun u _ ↦ ?_
  have heq :
      (fun ω : SampleSpace n ↦ degreeRV n (kthLargestWeightVertex hn u ω.1) ω) =
        fun ω ↦ ∑ i : Fin n,
          if kthLargestWeightVertex hn u ω.1 = i then degreeRV n i ω else 0 := by
    ext ω; rw [Finset.sum_eq_single (kthLargestWeightVertex hn u ω.1)]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine measurableSet_eq_fun ((measurable_kthLargestDegree u).comp measurable_snd) ?_
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite
      ((measurableSet_singleton i).preimage
        ((measurable_kthLargestWeightVertex hn u).comp measurable_fst))
      (measurable_degreeRV n i) measurable_const

private lemma measureReal_rankPreservation_compl {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) (k : ℕ) :
    (modelLaw n α ε).real
        {ω : SampleSpace n |
          ∃ u ∈ Finset.Icc 1 k,
            kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn u ω.1) ω} =
      1 - (modelLaw n α ε).real
        {ω : SampleSpace n |
          if hn' : 1 ≤ n then
            ∀ u ∈ Finset.Icc 1 k,
              kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn' u ω.1) ω
          else True} := by
  have hceq :
      {ω : SampleSpace n |
        if hn' : 1 ≤ n then
          ∀ u ∈ Finset.Icc 1 k,
            kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn' u ω.1) ω
        else True}ᶜ =
      {ω : SampleSpace n |
        ∃ u ∈ Finset.Icc 1 k,
          kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn u ω.1) ω} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, dite_eq_left hn, not_forall,
      ne_eq, exists_prop]
  have hmeas :
      MeasurableSet
        {ω : SampleSpace n |
          if hn' : 1 ≤ n then
            ∀ u ∈ Finset.Icc 1 k,
              kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn' u ω.1) ω
          else True} := by
    convert measurableSet_rankPreservation hn k using 1; ext ω; simp [dite_eq_left hn]
  rw [← hceq, measureReal_compl hmeas, probReal_univ]

private lemma exists_gap_bound_of_tendsto {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (r : Fin k) {η' : ℝ} (hη' : 0 < η') :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop,
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n |
            ε n * kthLargestWeight (r.1 + 1) ω.1 < 1 ∧
              degreeProfile α (ε n * kthLargestWeight (r.1 + 1) ω.1) -
                degreeProfile α (ε n * kthLargestWeight (r.1 + 2) ω.1) ≤ δ} < η' := by
  let u := r.1 + 1
  let g : ℝ × ℝ → ℝ := fun p ↦ max (p.1 - 1) (degreeProfile α p.1 - degreeProfile α p.2)
  have hg_cont : Continuous g :=
    (continuous_fst.sub continuous_const).max
      (((continuous_degreeProfile hα0 hα1).comp continuous_fst).sub
        ((continuous_degreeProfile hα0 hα1).comp continuous_snd))
  let proj : (Fin (k + 1) → ℝ) → ℝ × ℝ :=
    fun v ↦ (v ⟨r.1, by omega⟩, v ⟨r.1 + 1, by omega⟩)
  have hproj_cont : Continuous proj :=
    (continuous_apply (⟨r.1, by omega⟩ : Fin (k + 1))).prodMk
      (continuous_apply (⟨r.1 + 1, by omega⟩ : Fin (k + 1)))
  let X_g : (n : ℕ) → SampleSpace n → ℝ := fun n ω ↦
    g (ε n * kthLargestWeight u ω.1, ε n * kthLargestWeight (u + 1) ω.1)
  let Z_g : PPPSpace → ℝ := fun μ ↦ g (kthLargestAtom u μ, kthLargestAtom (u + 1) μ)
  have hconv_g :
      TendstoInDistribution X_g atTop Z_g
        (fun n ↦ modelLaw n α (ε n)) (pppLaw α lam : Measure PPPSpace) :=
    (tendstoInDistribution_kthLargestWeight_of_tendsto hα0 hlam hε_pos hε_lim
      (k + 1)).continuous_comp (hg_cont.comp hproj_cont)
  have hZ_g_meas : Measurable Z_g :=
    hg_cont.measurable.comp
      ((measurable_kthLargestAtom u).prodMk (measurable_kthLargestAtom (u + 1)))
  have hlim_seq :
      Tendsto
        (fun m : ℕ ↦
          (pppLaw α lam : Measure PPPSpace).real {μ : PPPSpace | Z_g μ ≤ ((m + 1 : ℝ))⁻¹})
        atTop (𝓝 0) := by
    have hanti : Antitone (fun m : ℕ ↦ {μ : PPPSpace | Z_g μ ≤ ((m + 1 : ℝ))⁻¹}) := by
      intro m₁ m₂ hm μ (hμ : Z_g μ ≤ ((m₂ + 1 : ℝ))⁻¹)
      have h1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
      change Z_g μ ≤ ((m₁ + 1 : ℝ))⁻¹
      linarith [inv_anti₀ (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1) h1]
    have hinter_null :
        (pppLaw α lam : Measure PPPSpace)
          (⋂ m : ℕ, {μ : PPPSpace | Z_g μ ≤ ((m + 1 : ℝ))⁻¹}) = 0 := by
      rw [show (⋂ m : ℕ, {μ : PPPSpace | Z_g μ ≤ ((m + 1 : ℝ))⁻¹}) =
          {μ : PPPSpace | ¬ ∃ m : ℕ, ((m + 1 : ℝ))⁻¹ < Z_g μ} by ext μ; simp, ← ae_iff]
      filter_upwards [ae_kthLargestAtom_strictAnti hα0 hlam (u := u) (by omega)] with μ hanti_z
      have hg_pos : 0 < Z_g μ := by
        dsimp only [Z_g, g]
        by_cases hgt1 : 1 < kthLargestAtom u μ
        · exact lt_of_lt_of_le (sub_pos.mpr hgt1) (le_max_left _ _)
        · have hle1 : kthLargestAtom u μ ≤ 1 := not_lt.mp hgt1
          have hlt_dp := strictMonoOn_degreeProfile_Icc hα0 hα1
            ⟨kthLargestAtom_nonneg (u + 1) μ, hanti_z.2.le.trans hle1⟩
            ⟨kthLargestAtom_nonneg u μ, hle1⟩ hanti_z.2
          exact lt_of_lt_of_le (sub_pos.mpr hlt_dp) (le_max_right _ _)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hg_pos
      exact ⟨m, by simpa only [one_div] using hm⟩
    have htend_m := tendsto_measure_iInter_atTop (μ := (pppLaw α lam : Measure PPPSpace))
      (s := fun m : ℕ ↦ {μ : PPPSpace | Z_g μ ≤ ((m + 1 : ℝ))⁻¹})
      (fun m ↦ (measurableSet_Iic.preimage hZ_g_meas).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter_null] at htend_m
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_m).congr
      (f₂ := fun m : ℕ ↦ (pppLaw α lam : Measure PPPSpace).real {μ | Z_g μ ≤ ((m + 1 : ℝ))⁻¹})
      fun _ ↦ rfl
    simpa only [ENNReal.toReal_zero] using h
  obtain ⟨m, hm⟩ := (hlim_seq.eventually (gt_mem_nhds (half_pos hη'))).exists
  let δ : ℝ := ((m + 1 : ℝ))⁻¹
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, ?_⟩
  have hev_g := eventually_measureReal_closed_lt_of_tendsto
    (fun n ↦ hg_cont.measurable.comp
      ((measurable_const.mul ((measurable_kthLargestWeight u).comp measurable_fst)).prodMk
        (measurable_const.mul ((measurable_kthLargestWeight (u + 1)).comp measurable_fst))))
    hZ_g_meas hconv_g isClosed_Iic (lt_trans hm (half_lt_self hη'))
  filter_upwards [hev_g] with n hn_g
  refine lt_of_le_of_lt (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ?_) hn_g
  change g (ε n * kthLargestWeight u ω.1, ε n * kthLargestWeight (u + 1) ω.1) ≤ δ
  exact max_le (by dsimp only [u]; linarith) h2

/-- **Lemma 6.4 (high-probability rank preservation)**: for $0 < \alpha < 1$, $\lambda > 0$,
$n \varepsilon_n^\alpha \to \lambda$, and fixed $k \ge 1$, the top $k$ degrees are realized by the
top $k$ heaviest vertices $v_1, \dots, v_k$ with probability tending to $1$ as $n \to \infty$
(eq. (1984)). -/
theorem tendsto_prob_forall_kthLargestDegree_eq_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω : SampleSpace n |
            if hn : 1 ≤ n then
              ∀ u ∈ Finset.Icc 1 k,
                kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn u ω.1) ω
            else True})
      atTop (𝓝 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hcompl_zero :
      Tendsto
        (fun n : ℕ ↦
          (modelLaw n α (ε n)).real
            {ω : SampleSpace n |
              if hn : 1 ≤ n then
                ∃ u ∈ Finset.Icc 1 k,
                  kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn u ω.1) ω
              else False})
        atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    let η' : ℝ := η / (2 * (k : ℝ)); have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hη' : 0 < η' := by positivity
    choose δ_fn hδ_pos hδ_ev using
      fun r : Fin k ↦ exists_gap_bound_of_tendsto hα0 hα1 hlam hε_pos hε_lim r hη'
    let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fn
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hδ_pos r
    have hconc := tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto hα0 hα1
      (hε_pos.mono fun _ h ↦ h.le) (show 0 < δ_min / 3 by positivity)
    filter_upwards [eventually_ge_atTop (max 2 (k + 1)), hε_pos, Filter.eventually_all.mpr hδ_ev,
      (Metric.tendsto_nhds.mp hconc) (η / 2) (half_pos hη)] with n hn hεn hδn hconcn
    have hn1 : 1 ≤ n := by omega
    have hkn : k ≤ n := by omega
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hconcn
    let BadConc : Set (SampleSpace n) :=
      {ω : SampleSpace n |
        ∃ i : Fin n,
          δ_min / 3 < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε n * ω.1 i)|}
    let BadGap (r : Fin k) : Set (SampleSpace n) :=
      {ω : SampleSpace n |
        ε n * kthLargestWeight (r.1 + 1) ω.1 < 1 ∧
          degreeProfile α (ε n * kthLargestWeight (r.1 + 1) ω.1) -
            degreeProfile α (ε n * kthLargestWeight (r.1 + 2) ω.1) ≤ δ_fn r}
    let BadHub : Set (SampleSpace n) :=
      {ω : SampleSpace n | ∃ i ∈ coreHubs n (ε n) ω, degreeRV n i ω ≠ n - 1}
    have hhub_zero : (modelLaw n α (ε n)).real BadHub = 0 := by
      rw [measureReal_def, show modelLaw n α (ε n) BadHub = 0 by
        rw [show BadHub = {ω : SampleSpace n | ¬ ∀ i ∈ coreHubs n (ε n) ω,
              degreeRV n i ω = n - 1} by ext ω; simp [BadHub], ← ae_iff]
        exact ae_forall_mem_coreHubs_degreeRV_eq_pred hεn, ENNReal.toReal_zero]
    have hsub_bad :
        {ω : SampleSpace n |
          if hn' : 1 ≤ n then
            ∃ u ∈ Finset.Icc 1 k,
              kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn' u ω.1) ω
          else False} ⊆ BadConc ∪ BadHub ∪ ⋃ r : Fin k, BadGap r := by
      intro ω hω
      dsimp only [Set.mem_ofPred_eq] at hω
      rw [dite_eq_left hn1] at hω
      by_cases hc : ω ∈ BadConc
      · exact Or.inl (Or.inl hc)
      · by_cases hh : ω ∈ BadHub
        · exact Or.inl (Or.inr hh)
        · by_cases hg : ∃ r : Fin k, ω ∈ BadGap r
          · exact Or.inr (Set.mem_iUnion.mpr hg)
          · exfalso
            simp only [BadConc, BadHub, BadGap, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
              not_not, not_le] at hc hh hg
            let v : Fin k → Fin n := fun r ↦ kthLargestWeightVertex hn1 (r.1 + 1) ω.1
            let d : Fin n → ℕ := fun i ↦ degreeRV n i (fun _ ↦ 0, ω.2)
            have hd_eq (i : Fin n) : degreeRV n i ω = d i := by
              dsimp only [d]; rw [degreeRV_def, degreeRV_def]
            have hv_inj : Function.Injective v := fun r₁ r₂ heq ↦ Fin.ext (by
              have h := kthLargestWeightVertex_injective hn1 ω.1
                ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq
              omega)
            have hdom : ∀ r : Fin k, ∀ j : Fin n,
                (∀ s : Fin k, s ≤ r → j ≠ v s) → d j ≤ d (v r) := by
              intro r j hj_ne
              by_cases hhub_r : 1 ≤ ε n * kthLargestWeight (r.1 + 1) ω.1
              · have hvr_mem : v r ∈ coreHubs n (ε n) ω := by
                  rw [mem_coreHubs_iff, weight_kthLargestWeightVertex hn1 (by omega) (by omega) ω.1]
                  exact coreHub_of_one_le_mul hεn hhub_r
                rw [← hd_eq (v r), hh (v r) hvr_mem, ← hd_eq j]
                exact degreeRV_le_pred j ω
              · have hgap_gt := hg r (not_le.mp hhub_r)
                have hδ_le : δ_min ≤ δ_fn r := Finset.inf'_le _ (Finset.mem_univ r)
                let σw := Tuple.sortDesc ω.1
                have hwj_le : ω.1 j ≤ kthLargestWeight (r.1 + 2) ω.1 := by
                  have hr_lt : (⟨r.1, by omega⟩ : Fin n) < σw.symm j := by
                    by_contra hle_r
                    have hle_val : (σw.symm j).1 ≤ r.1 := Fin.mk_le_mk.mp (not_lt.mp hle_r)
                    let s : Fin k := ⟨(σw.symm j).1, by omega⟩
                    have hvs : v s = j := by
                      dsimp only [v, s]; rw [kthLargestWeightVertex_def]
                      have hmin : min ((σw.symm j).1 + 1 - 1) (n - 1) = (σw.symm j).1 := by omega
                      simp only [hmin, Fin.eta, σw, Equiv.apply_symm_apply]
                    exact hj_ne s (Fin.mk_le_mk.mpr hle_val) hvs.symm
                  have hrm1 : r.1 + 1 ≤ (σw.symm j).1 := Fin.mk_lt_mk.mp hr_lt
                  have hr1_lt : r.1 + 1 < n := lt_of_le_of_lt hrm1 (σw.symm j).isLt
                  have hanti := Tuple.antitone_sortDesc ω.1
                    (Fin.mk_le_mk.mpr hrm1 : (⟨r.1 + 1, hr1_lt⟩ : Fin n) ≤ σw.symm j)
                  dsimp only [Function.comp_apply] at hanti
                  change ω.1 (σw (σw.symm j)) ≤ _ at hanti
                  rw [Equiv.apply_symm_apply] at hanti
                  rw [kthLargestWeight_def, dite_eq_left ⟨by omega, by omega⟩]
                  exact hanti
                have hdp_j := monotone_degreeProfile hα0 hα1
                  (mul_le_mul_of_nonneg_left hwj_le hεn.le)
                have hcj := abs_le.mp (hc j); have hcv := abs_le.mp (hc (v r))
                rw [weight_kthLargestWeightVertex hn1 (by omega) (by omega) ω.1] at hcv
                have hlt_div : (d j : ℝ) / (n : ℝ) < (d (v r) : ℝ) / (n : ℝ) := by
                  rw [← hd_eq j, ← hd_eq (v r)]; linarith
                exact Nat.cast_le.mp
                  ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn1)).mp hlt_div).le
            obtain ⟨u, hu_mem, hu_ne⟩ := hω
            have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_mem).1
            have huk : u ≤ k := (Finset.mem_Icc.mp hu_mem).2
            have hdeg_eq := kthLargestDegree_eq_of_ordered_top hkn hv_inj hdom ⟨u - 1, by omega⟩
            apply hu_ne; rw [kthLargestDegree_def, dite_eq_left ⟨hu1, by omega⟩]
            rw [hd_eq (kthLargestWeightVertex hn1 u ω.1)]
            simpa only [d, v, Nat.sub_add_cancel hu1] using hdeg_eq
    have hunion_gaps : (modelLaw n α (ε n)).real (⋃ r : Fin k, BadGap r) < η / 2 := by
      calc (modelLaw n α (ε n)).real (⋃ r : Fin k, BadGap r)
          ≤ ∑ r : Fin k, (modelLaw n α (ε n)).real (BadGap r) := measureReal_iUnion_fintype_le _
        _ < ∑ _r : Fin k, η' :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hδn r
        _ = η / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η']
            field_simp [hk_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    calc (modelLaw n α (ε n)).real
            {ω : SampleSpace n |
              if hn' : 1 ≤ n then
                ∃ u ∈ Finset.Icc 1 k,
                  kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn' u ω.1) ω
              else False}
        ≤ (modelLaw n α (ε n)).real (BadConc ∪ BadHub ∪ ⋃ r : Fin k, BadGap r) :=
          measureReal_mono hsub_bad
      _ ≤ ((modelLaw n α (ε n)).real BadConc + (modelLaw n α (ε n)).real BadHub) +
            (modelLaw n α (ε n)).real (⋃ r : Fin k, BadGap r) :=
          (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
      _ < (η / 2 + 0) + η / 2 := by rw [hhub_zero]; linarith
      _ = η := by ring
  have h1 :
      Tendsto
        (fun n : ℕ ↦
          1 - (modelLaw n α (ε n)).real
            {ω : SampleSpace n |
              if hn : 1 ≤ n then
                ∃ u ∈ Finset.Icc 1 k,
                  kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn u ω.1) ω
              else False})
        atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_zero
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hev_set :
      {ω : SampleSpace n |
        if hn' : 1 ≤ n then
          ∃ u ∈ Finset.Icc 1 k,
            kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn' u ω.1) ω
        else False} =
      {ω : SampleSpace n |
        ∃ u ∈ Finset.Icc 1 k,
          kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn u ω.1) ω} := by
    ext ω; simp [dite_eq_left hn]
  rw [hev_set, measureReal_rankPreservation_compl hn α (ε n) k]; ring

/-- High-probability rank preservation under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (Lemma 6.4). -/
theorem tendsto_prob_forall_kthLargestDegree_eq {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        (modelLaw n α (canonicalEps α lam n)).real
          {ω : SampleSpace n |
            if hn : 1 ≤ n then
              ∀ u ∈ Finset.Icc 1 k,
                kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn u ω.1) ω
            else True})
      atTop (𝓝 1) :=
  tendsto_prob_forall_kthLargestDegree_eq_of_tendsto hα0 hα1 hlam
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam) hk

/-- **Lemma 6.4 (joint convergence of extreme degrees)**: for $0 < \alpha < 1$, $\lambda > 0$,
$n \varepsilon_n^\alpha \to \lambda$, and $k \ge 1$,
$(\Delta_{(1)} / n, \dots, \Delta_{(k)} / n) \xrightarrow{d} (h(Z_{(1)}), \dots, h(Z_{(k)}))$
(eq. (1913)). -/
theorem tendstoInDistribution_kthLargestDegree_div_of_tendsto {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam))
    {k : ℕ} (hk : 1 ≤ k) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        fun r : Fin k ↦ (kthLargestDegree (r.1 + 1) ω.2 : ℝ) / (n : ℝ))
      atTop
      (fun μ : PPPSpace ↦ fun r : Fin k ↦ degreeProfile α (kthLargestAtom (r.1 + 1) μ))
      (fun n ↦ modelLaw n α (ε n))
      (pppLaw α lam : Measure PPPSpace) := by
  let Dvec (n : ℕ) (ω : SampleSpace n) : Fin k → ℝ :=
    fun r ↦ (kthLargestDegree (r.1 + 1) ω.2 : ℝ) / (n : ℝ)
  let Hvec (n : ℕ) (ω : SampleSpace n) : Fin k → ℝ :=
    fun r ↦ degreeProfile α (ε n * kthLargestWeight (r.1 + 1) ω.1)
  let Zvec (μ : PPPSpace) : Fin k → ℝ :=
    fun r ↦ degreeProfile α (kthLargestAtom (r.1 + 1) μ)
  have hD_meas (n : ℕ) : Measurable (Dvec n) :=
    measurable_pi_iff.mpr fun r ↦
      ((Measurable.of_discrete (f := fun G : SimpleGraph (Fin n) ↦
        (kthLargestDegree (r.1 + 1) G : ℝ))).comp measurable_snd).div_const _
  have hH_conv :
      TendstoInDistribution Hvec atTop Zvec (fun n ↦ modelLaw n α (ε n))
        (pppLaw α lam : Measure PPPSpace) :=
    (tendstoInDistribution_kthLargestWeight_of_tendsto hα0 hlam hε_pos hε_lim k).continuous_comp
      (continuous_pi fun r ↦ (continuous_degreeProfile hα0 hα1).comp (continuous_apply r))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hH_conv
    (fun n ↦ (hD_meas n).aemeasurable) fun η hη ↦ ?_
  have hconc := tendsto_prob_sup_abs_degree_div_sub_degreeProfile_gt_of_tendsto hα0 hα1
    (hε_pos.mono fun _ h ↦ h.le) (half_pos hη)
  have hrank :
      Tendsto
        (fun n : ℕ ↦
          1 - (modelLaw n α (ε n)).real
            {ω : SampleSpace n |
              if hn : 1 ≤ n then
                ∀ u ∈ Finset.Icc 1 k,
                  kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn u ω.1) ω
              else True})
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_prob_forall_kthLargestDegree_eq_of_tendsto hα0 hα1 hlam hε_pos hε_lim hk)
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          (modelLaw n α (ε n)).real
            {ω : SampleSpace n |
              ∃ i : Fin n,
                η / 2 < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε n * ω.1 i)|} +
          (1 - (modelLaw n α (ε n)).real
            {ω : SampleSpace n |
              if hn : 1 ≤ n then
                ∀ u ∈ Finset.Icc 1 k,
                  kthLargestDegree u ω.2 = degreeRV n (kthLargestWeightVertex hn u ω.1) ω
              else True}))
        atTop (𝓝 0) := by
    simpa only [add_zero] using hconc.add hrank
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop k] with n hkn
  have hn1 : 1 ≤ n := hk.trans hkn
  rw [← measureReal_rankPreservation_compl hn1 α (ε n) k]
  let BadC : Set (SampleSpace n) :=
    {ω : SampleSpace n |
      ∃ i : Fin n, η / 2 < |(degreeRV n i ω : ℝ) / (n : ℝ) - degreeProfile α (ε n * ω.1 i)|}
  let BadR : Set (SampleSpace n) :=
    {ω : SampleSpace n |
      ∃ u ∈ Finset.Icc 1 k,
        kthLargestDegree u ω.2 ≠ degreeRV n (kthLargestWeightVertex hn1 u ω.1) ω}
  have hsub : {ω : SampleSpace n | η ≤ dist (Dvec n ω) (Hvec n ω)} ⊆ BadC ∪ BadR := by
    intro ω hω
    by_cases hr : ω ∈ BadR
    · exact Or.inr hr
    · refine Or.inl ?_
      simp only [BadR, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hr
      have hnotlt : ¬ dist (Dvec n ω) (Hvec n ω) < η := not_lt_of_ge hω
      rw [dist_pi_lt_iff hη] at hnotlt; push Not at hnotlt
      obtain ⟨r, hr_ge⟩ := hnotlt
      have hgt_r : η / 2 < dist (Dvec n ω r) (Hvec n ω r) := (half_lt_self hη).trans_le hr_ge
      refine ⟨kthLargestWeightVertex hn1 (r.1 + 1) ω.1, ?_⟩
      have hdeg := hr (r.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [weight_kthLargestWeightVertex hn1 (by omega) (by omega) ω.1]
      dsimp only [Dvec, Hvec] at hgt_r; rwa [← hdeg, ← Real.dist_eq]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Joint convergence in distribution of the top $k$ rescaled degrees under canonical scaling
$\varepsilon_n = (\lambda / n)^{1 / \alpha}$ (Lemma 6.4). -/
theorem tendstoInDistribution_kthLargestDegree_div {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω : SampleSpace n ↦
        fun r : Fin k ↦ (kthLargestDegree (r.1 + 1) ω.2 : ℝ) / (n : ℝ))
      atTop
      (fun μ : PPPSpace ↦ fun r : Fin k ↦ degreeProfile α (kthLargestAtom (r.1 + 1) μ))
      (fun n ↦ modelLaw n α (canonicalEps α lam n))
      (pppLaw α lam : Measure PPPSpace) :=
  tendstoInDistribution_kthLargestDegree_div_of_tendsto hα0 hα1 hlam
    (Eventually.of_forall (canonicalEps_pos α hlam))
    (tendsto_nat_mul_canonicalEps_rpow hα0 hlam) hk

end Papers.arxiv_2610_29564
