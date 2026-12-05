module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2610_07162.EmpiricalGridRate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weighted Empirical Wasserstein Expectation and McDiarmid Concentration

This module proves stationary weighted empirical Wasserstein expectation and concentration bounds
governed by $N_{\mathrm{eff}}(w)$ on bounded subsets of `WeightedTrajectory κ lam p` for
`arXiv:2610.07162v1` under standard Lean axioms:

1. **Coupling disintegration**: $|W_p(\mu_w, P)^p - W_p(\mu_w^{(j)}, P)^p| \le w_j
   \mathrm{diam}(\Xi)^p$ and `ProbabilityTheory.HasBoundedDifferences` on `Fin N → ↥(closure Ξ)`.
2. **Expectation bound**: sorting weights, prefix empirical convex decomposition, and splitting at
   $\lfloor N_{\mathrm{eff}}(w) \rfloor$ to bound $\mathbb{E}[W_p(\mu_w, P)^p]$.
3. **McDiarmid concentration**: full concentration and simplified tail bounds via `↥(closure Ξ)`.

## Main declarations

* `Papers.arxiv_2610_07162.abs_wassersteinEDist_rpow_sub_le_of_eq_off`,
  `Papers.arxiv_2610_07162.abs_wassersteinEDist_rpow_sub_le_of_update`,
  `Papers.arxiv_2610_07162.hasBoundedDifferences_wassersteinEDist_rpow_closure`
* `Papers.arxiv_2610_07162.effSampleExpConst`,
  `Papers.arxiv_2610_07162.integral_wassersteinEDist_finiteProbMeasure_rpow_le_of_iIndepFun`,
  `Papers.arxiv_2610_07162.expectation_bound_effSampleSize`
* `Papers.arxiv_2610_07162.effSampleConcConst`,
  `Papers.arxiv_2610_07162.measureReal_wassersteinEDist_ge_le_of_iIndepFun`,
  `Papers.arxiv_2610_07162.measureReal_wassersteinEDist_ge_le_tail_of_iIndepFun`,
  `Papers.arxiv_2610_07162.concentration_bound_effSampleSize`

## Source correspondence & errata

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  `\label{eq:bounded-difference-wp}`,
  `\label{prop:concentration-bound}`. Errata: None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2610_07162

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Finite-Support Coupling Disintegration and Bounded Differences -/

section BoundedDifferences

variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma wassersteinEDist_rpow_sub_le_of_eq_off {Ξ : Set E} (hΞ : Bornology.IsBounded Ξ)
    {P : Measure E} (hP : IsProbOn Ξ P) {p : ℝ} (hp : 0 < p) {N : ℕ} {w : Fin N → ℝ}
    (hw : IsWeightVec w) {X X' : Fin N → E} (hX : ∀ i, X i ∈ closure Ξ)
    (hX' : ∀ i, X' i ∈ closure Ξ) (j : Fin N) (hoff : ∀ i, i ≠ j → X i = X' i) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure X w) P).toReal ^ p -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure X' w) P).toReal ^ p ≤
        w j * Metric.diam Ξ ^ p := by
  classical
  let μ : Measure E := finiteProbMeasure X w; let μ' : Measure E := finiteProbMeasure X' w
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_finiteProbMeasure X hw
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_finiteProbMeasure X' hw
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hm_mk (z : E) : Measurable (Prod.mk z : E → E × E) := measurable_const.prodMk measurable_id
  obtain ⟨π', hπ'_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μ' P p
  have hπ' : TauCeti.IsCoupling π' μ' P := hπ'_opt.toIsCoupling
  have hcost_μ' : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ' P ^ p =
      ∫⁻ z, edist z.1 z.2 ^ p ∂π' := by
    have htr := TauCeti.wassersteinEDist_rpow_eq_transportCost (X := E) (p := ENNReal.ofReal p)
      measurable_edist hp0 ENNReal.ofReal_ne_top μ' P
    rw [ENNReal.toReal_ofReal hp.le] at htr; exact htr.trans hπ'_opt.lintegral_eq.symm
  let ν : E → Measure E := fun z ↦ (π'.restrict ({z} ×ˢ Set.univ)).snd
  have hν_slice (z : E) : π' ({z} ×ˢ Set.univ) = μ' {z} := by
    rw [← hπ'.fst_eq, Measure.fst_apply (measurableSet_singleton z)]; congr 1; ext ⟨u, v⟩; simp
  have hν_univ (z : E) : ν z Set.univ = μ' {z} := by
    rw [Measure.snd_apply MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, hν_slice z]
  have hν_map (z : E) {S : Set (E × E)} (hS : MeasurableSet S) :
      ((ν z).map (Prod.mk z)) S = π' (S ∩ ({z} ×ˢ Set.univ)) := by
    rw [Measure.map_apply (hm_mk z) hS, Measure.snd_apply ((hm_mk z) hS),
      Measure.restrict_apply (measurable_snd ((hm_mk z) hS))]; congr 1; ext ⟨u, v⟩
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
  let γ : E → Measure E := fun z ↦ if μ' {z} = 0 then P else (μ' {z})⁻¹ • ν z
  have hγ_prob (z : E) : IsProbabilityMeasure (γ z) := by
    dsimp only [γ]; split_ifs with hz; · exact hP.1
    exact ⟨by rw [smul_apply, smul_eq_mul, hν_univ z,
      ENNReal.inv_mul_cancel hz (measure_ne_top μ' {z})]⟩
  have hγ_smul (z : E) {S : Set (E × E)} (hS : MeasurableSet S) :
      μ' {z} * ((γ z).map (Prod.mk z)) S = π' (S ∩ ({z} ×ˢ Set.univ)) := by
    dsimp only [γ]; split_ifs with hz
    · rw [hz, zero_mul, measure_mono_null inter_subset_right ((hν_slice z).trans hz)]
    · rw [Measure.map_apply (hm_mk z) hS, smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hz (measure_ne_top μ' {z}), one_mul,
        ← Measure.map_apply (hm_mk z) hS, hν_map z hS]
  let β : Fin N → Measure E := fun i ↦ γ (X' i)
  have hπ'_decomp : ∑ i : Fin N, ENNReal.ofReal (w i) • ((β i).map (Prod.mk (X' i))) = π' := by
    refine Measure.ext fun S hS ↦ ?_; simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := X') (t := Finset.univ.image X')
      (fun i _ ↦ Finset.mem_image_of_mem X' (Finset.mem_univ i))]
    have hfib : ∀ z ∈ Finset.univ.image X',
        (∑ i ∈ Finset.univ with X' i = z, ENNReal.ofReal (w i) * ((β i).map (Prod.mk (X' i))) S) =
          π' (S ∩ ({z} ×ˢ Set.univ)) := fun z _ ↦ by
      have hμ'z : μ' {z} = ∑ i ∈ Finset.univ with X' i = z, ENNReal.ofReal (w i) := by
        rw [finiteProbMeasure_apply_of_measurableSingletonClass X' w {z}, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : X' i = z <;> simp [h]
      rw [← hγ_smul z hS, hμ'z, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [β, (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hfib, ← measure_biUnion_finset
      (fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ ha hb ↦ hne (ha.2.1.symm.trans hb.2.1))
      (fun z _ ↦ hS.inter ((measurableSet_singleton z).prod MeasurableSet.univ))]
    let supp : Set E := ↑(Finset.univ.image X')
    have hm_supp : MeasurableSet supp := (Finset.univ.image X').measurableSet
    have hnull : π' (S \ (supp ×ˢ Set.univ)) = 0 :=
      measure_mono_null (t := Prod.fst ⁻¹' suppᶜ) (fun z h hu ↦ h.2 ⟨hu, trivial⟩) (by
        rw [← Measure.fst_apply hm_supp.compl, hπ'.fst_eq,
          finiteProbMeasure_apply X' w hm_supp.compl]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [supp])
    rw [show (⋃ z ∈ Finset.univ.image X', S ∩ ({z} ×ˢ Set.univ)) = S ∩ (supp ×ˢ Set.univ) by
        ext ⟨u, v⟩; simp [supp, eq_comm],
      ← measure_inter_add_sdiff S (hm_supp.prod MeasurableSet.univ), hnull, add_zero]
  let π : Measure (E × E) := ∑ i : Fin N, ENNReal.ofReal (w i) • ((β i).map (Prod.mk (X i)))
  have hπ_coup : TauCeti.IsCoupling π μ P := by
    refine ⟨Measure.ext fun A hA ↦ ?_, Measure.ext fun A hA ↦ ?_⟩
    · rw [Measure.fst_apply hA, finiteProbMeasure_apply X w hA]
      simp only [π, sum_apply, smul_apply, smul_eq_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply (hm_mk (X i)) (measurable_fst hA)]
      have : IsProbabilityMeasure (β i) := hγ_prob (X' i)
      have hpre : (Prod.mk (X i) : E → E × E) ⁻¹' (Prod.fst ⁻¹' A) =
          if X i ∈ A then Set.univ else ∅ := by ext y; by_cases hx : X i ∈ A <;> simp [hx]
      rw [hpre]; by_cases hx : X i ∈ A <;> simp [hx]
    · rw [Measure.snd_apply hA, ← hπ'.snd_eq, Measure.snd_apply hA, ← hπ'_decomp]
      simp only [π, sum_apply, smul_apply, smul_eq_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply (hm_mk (X i)) (measurable_snd hA),
        Measure.map_apply (hm_mk (X' i)) (measurable_snd hA)]; rfl
  have hl_cost (Y : Fin N → E) :
      (∫⁻ z, edist z.1 z.2 ^ p ∂(∑ i : Fin N, ENNReal.ofReal (w i) • ((β i).map (Prod.mk (Y i))))) =
        ∑ i : Fin N, ENNReal.ofReal (w i) * ∫⁻ y, edist (Y i) y ^ p ∂(β i) := by
    rw [lintegral_finsetSum_measure]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map (f := fun z : E × E ↦ edist z.1 z.2 ^ p)
      ((ENNReal.continuous_rpow_const.comp continuous_edist).measurable) (hm_mk (Y i))]
  let Δ := Metric.diam Ξ; have hj_term : ENNReal.ofReal (w j) * (∫⁻ y, edist (X j) y ^ p ∂(β j)) ≤
      ENNReal.ofReal (w j) * (∫⁻ y, edist (X' j) y ^ p ∂(β j)) + ENNReal.ofReal (w j * Δ ^ p) := by
    rcases (hw.nonneg j).eq_or_lt with hwj0 | hwj_pos; · simp [← hwj0]
    have hβj_null : β j (closure Ξ)ᶜ = 0 := by
      have hP_cl : P (closure Ξ)ᶜ = 0 := measure_compl_closure_eq_zero hP
      rw [← hπ_coup.snd_eq, Measure.snd_apply isClosed_closure.measurableSet.compl] at hP_cl
      simp only [π, sum_apply, smul_apply, smul_eq_mul] at hP_cl
      have hle : ENNReal.ofReal (w j) * β j (closure Ξ)ᶜ ≤ 0 :=
        (le_trans (by rw [Measure.map_apply (hm_mk (X j))
            (measurable_snd isClosed_closure.measurableSet.compl)]; rfl)
          (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j))).trans_eq hP_cl
      exact (mul_eq_zero.mp (le_antisymm hle zero_le)).resolve_left
        (ENNReal.ofReal_pos.mpr hwj_pos).ne'
    have : IsProbabilityMeasure (β j) := hγ_prob (X' j)
    have hae : ∀ᵐ y ∂(β j), edist (X j) y ^ p ≤ edist (X' j) y ^ p + ENNReal.ofReal (Δ ^ p) := by
      filter_upwards [mem_ae_iff.mpr hβj_null] with y hy
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg
        ((Metric.dist_le_diam_of_mem hΞ.closure (hX j) hy).trans_eq (Metric.diam_closure Ξ))
        hp.le)).trans le_add_self
    exact (mul_le_mul_of_nonneg_left (lintegral_mono_ae hae) zero_le).trans_eq (by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        mul_add, ← ENNReal.ofReal_mul hwj_pos.le])
  have hsum_le : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ P ^ p ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μ' P ^ p + ENNReal.ofReal (w j * Δ ^ p) := by
    have h1 := TauCeti.wassersteinEDist_rpow_le_lintegral (p := ENNReal.ofReal p)
      measurable_edist hp0 ENNReal.ofReal_ne_top hπ_coup
    rw [ENNReal.toReal_ofReal hp.le, hl_cost X] at h1
    rw [hcost_μ', ← hπ'_decomp, hl_cost X', show ENNReal.ofReal (w j * Δ ^ p) =
      ∑ i : Fin N, if i = j then ENNReal.ofReal (w j * Δ ^ p) else 0 by simp,
      ← Finset.sum_add_distrib]
    refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hij : i = j; · subst hij; simpa using hj_term
    simp [hij, hoff i hij]
  have hnt_μ' : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ' P ^ p ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_le_rpow (wassersteinEDist_finiteProbMeasure_le_diam hΞ hP _ hX' hw) hp.le)
  have htr := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hnt_μ', ENNReal.ofReal_ne_top⟩)
    hsum_le).trans_eq (by rw [ENNReal.toReal_add hnt_μ' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (hw.nonneg j) (Real.rpow_nonneg Metric.diam_nonneg p))])
  rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htr; linarith

/-- Single-coordinate replacement bound on `closure Ξ`: varying only the `j`-th trajectory of a
weighted empirical measure changes $W_p(\mu_w, P)^p$ by at most $w_j \mathrm{diam}(\Xi)^p$. -/
theorem abs_wassersteinEDist_rpow_sub_le_of_eq_off {Ξ : Set E} (hΞ : Bornology.IsBounded Ξ)
    {P : Measure E} (hP : IsProbOn Ξ P) {p : ℝ} (hp : 0 < p) {N : ℕ} {w : Fin N → ℝ}
    (hw : IsWeightVec w) {X X' : Fin N → E} (hX : ∀ i, X i ∈ closure Ξ)
    (hX' : ∀ i, X' i ∈ closure Ξ) (j : Fin N) (hoff : ∀ i, i ≠ j → X i = X' i) :
    |(TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure X w) P).toReal ^ p -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure X' w) P).toReal ^ p| ≤
        w j * Metric.diam Ξ ^ p :=
  abs_sub_le_iff.mpr ⟨wassersteinEDist_rpow_sub_le_of_eq_off hΞ hP hp hw hX hX' j hoff,
    wassersteinEDist_rpow_sub_le_of_eq_off hΞ hP hp hw hX' hX j fun i hi ↦ (hoff i hi).symm⟩

/-- Single-coordinate `Function.update` bounded-differences inequality on `Ξ`. -/
theorem abs_wassersteinEDist_rpow_sub_le_of_update {Ξ : Set E} (hΞ : Bornology.IsBounded Ξ)
    {P : Measure E} (hP : IsProbOn Ξ P) {p : ℝ} (hp : 0 < p) {N : ℕ} {w : Fin N → ℝ}
    (hw : IsWeightVec w) {X : Fin N → E} (hX : ∀ i, X i ∈ Ξ) (j : Fin N) {x' : E} (hx' : x' ∈ Ξ) :
    |(TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure X w) P).toReal ^ p -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (Function.update X j x') w) P).toReal ^ p| ≤
        w j * Metric.diam Ξ ^ p := by
  refine abs_wassersteinEDist_rpow_sub_le_of_eq_off hΞ hP hp hw (fun i ↦ subset_closure (hX i))
    (fun i ↦ ?_) j (fun i hi ↦ (Function.update_of_ne hi x' X).symm)
  by_cases hij : i = j; · subst hij; simpa using subset_closure hx'
  simpa [Function.update_of_ne hij] using subset_closure (hX i)

/-- `ProbabilityTheory.HasBoundedDifferences` for empirical $W_p^p$ on `Fin N → ↥(closure Ξ)` with
coordinate constants `w j * Metric.diam Ξ ^ p`. -/
theorem hasBoundedDifferences_wassersteinEDist_rpow_closure {Ξ : Set E}
    (hΞ : Bornology.IsBounded Ξ) {P : Measure E} (hP : IsProbOn Ξ P) {p : ℝ} (hp : 0 < p)
    {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w) :
    ProbabilityTheory.HasBoundedDifferences (fun y : Fin N → ↥(closure Ξ) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun i ↦ (y i : E)) w) P).toReal ^ p)
      (fun j ↦ w j * Metric.diam Ξ ^ p) := by
  rw [ProbabilityTheory.hasBoundedDifferences_iff]; intro j y y' hyy'
  exact abs_wassersteinEDist_rpow_sub_le_of_eq_off hΞ hP hp hw (fun i ↦ (y i).2)
    (fun i ↦ (y' i).2) j fun i hi ↦ congrArg Subtype.val (hyy' i hi)

/-- Measurability of the empirical $W_p^p$ observable on `Fin N → ↥Ξ`. -/
theorem measurable_wassersteinEDist_rpow_subtype (Ξ : Set E) {N : ℕ} {w : Fin N → ℝ}
    (hw : IsWeightVec w) (p : ℝ) (P : Measure E) [IsProbabilityMeasure P] :
    Measurable fun y : Fin N → ↥Ξ ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (finiteProbMeasure (fun i ↦ (y i : E)) w) P).toReal ^ p :=
  ((measurable_wassersteinEDist_finiteProbMeasure_comp
    (fun i ↦ continuous_subtype_val.comp (continuous_apply i)) hw (ENNReal.ofReal p) P)
      |>.ennreal_toReal).pow_const p

end BoundedDifferences

/-! ### 2. Expectation and Concentration Bounds with Effective Sample Size -/

/-- Explicit constant $c_0 > 0$ in the effective-sample-size expectation bound. -/
def effSampleExpConst (dim : ℕ) (p diam : ℝ) : ℝ :=
  2 * iidRateConst dim p diam * (Real.sqrt (1 / (1 - 2 * empiricalRateExp dim p)) + 1)

theorem effSampleExpConst_def (dim : ℕ) (p diam : ℝ) : effSampleExpConst dim p diam =
    2 * iidRateConst dim p diam * (Real.sqrt (1 / (1 - 2 * empiricalRateExp dim p)) + 1) := rfl

/-- Strict positivity `0 < effSampleExpConst dim p diam`. -/
theorem effSampleExpConst_pos (dim : ℕ) (p diam : ℝ) : 0 < effSampleExpConst dim p diam := by
  rw [effSampleExpConst_def]; have := iidRateConst_pos dim p diam
  have : 0 ≤ Real.sqrt (1 / (1 - 2 * empiricalRateExp dim p)) := Real.sqrt_nonneg _; positivity

/-- Explicit exponential concentration constant $c_1 = 2 \max(\mathrm{diam}, 1)^{-2p} > 0$. -/
def effSampleConcConst (p diam : ℝ) : ℝ := 2 * max diam 1 ^ (-2 * p)

theorem effSampleConcConst_def (p diam : ℝ) :
    effSampleConcConst p diam = 2 * max diam 1 ^ (-2 * p) := rfl

/-- Strict positivity `0 < effSampleConcConst p diam`. -/
theorem effSampleConcConst_pos (p diam : ℝ) : 0 < effSampleConcConst p diam := by
  rw [effSampleConcConst_def]
  have : 0 < max diam 1 := lt_of_lt_of_le zero_lt_one (le_max_right diam 1); positivity

private def weightNext {N : ℕ} (w : Fin N → ℝ) (k : Fin N) : ℝ :=
  if hk : k.val + 1 < N then w ⟨k.val + 1, hk⟩ else 0

private lemma abel_sum_fin {N : ℕ} (w : Fin N → ℝ) (g : ℕ → ℝ) (hg0 : g 0 = 0) :
    ∑ k : Fin N, g (k.val + 1) * (w k - weightNext w k) =
      ∑ k : Fin N, (g (k.val + 1) - g k.val) * w k := by
  let wExt : ℕ → ℝ := fun n ↦ if hn : n < N then w ⟨n, hn⟩ else 0
  rw [(Finset.sum_congr rfl fun k _ ↦ by simp [wExt, k.isLt, weightNext]).trans
      (Fin.sum_univ_eq_sum_range (fun n ↦ g (n + 1) * (wExt n - wExt (n + 1))) N),
    (Finset.sum_congr rfl fun k _ ↦ by simp [wExt, k.isLt]).trans
      (Fin.sum_univ_eq_sum_range (fun n ↦ (g (n + 1) - g n) * wExt n) N)]
  simp_rw [show ∀ n, g (n + 1) * (wExt n - wExt (n + 1)) =
    (g (n + 1) - g n) * wExt n - (g (n + 1) * wExt (n + 1) - g n * wExt n) from fun _ ↦ by ring]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun n ↦ g n * wExt n) N]
  have hN : wExt N = 0 := by simp [wExt]
  rw [hN, hg0]; ring

private lemma rpow_succ_sub_le {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) (k : ℕ) :
    (k + 1 : ℝ) ^ (1 - ν) - (k : ℝ) ^ (1 - ν) ≤ 2 * (k + 1 : ℝ) ^ (-ν) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [Nat.cast_zero, zero_add, Real.one_rpow, Real.one_rpow, Real.zero_rpow (by linarith)]
    linarith
  · have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - ν) (w₂ := ν)
      (p₁ := (k + 1 : ℝ) / k) (p₂ := 1) (by linarith) hν0.le (by positivity) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at hgm
    have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg hk0.le (1 - ν))
    rw [← Real.mul_rpow (by positivity) hk0.le, div_mul_cancel₀ _ hk0.ne',
      show (1 - ν) * ((k + 1 : ℝ) / k) + ν * 1 = 1 + (1 - ν) * (k : ℝ)⁻¹ by
        field_simp [hk0.ne']; ring,
      add_mul, one_mul, mul_assoc, show (k : ℝ)⁻¹ * (k : ℝ) ^ (1 - ν) = (k : ℝ) ^ (-ν) by
        rw [← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0]; congr 1; ring] at hmul
    have h1 : (k + 1 : ℝ) ^ (1 - ν) - (k : ℝ) ^ (1 - ν) ≤ (k : ℝ) ^ (-ν) := by
      nlinarith [Real.rpow_nonneg hk0.le (-ν)]
    have h2 : (k : ℝ)⁻¹ ≤ 2 * (k + 1 : ℝ)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hk0 (by positivity)]
      linarith [Nat.one_le_cast (α := ℝ).mpr hk_pos]
    refine h1.trans ((by rw [Real.rpow_neg hk0.le, Real.inv_rpow hk0.le] :
      (k : ℝ) ^ (-ν) = ((k : ℝ)⁻¹) ^ ν).trans_le ((Real.rpow_le_rpow (by positivity) h2
        hν0.le).trans ?_))
    rw [Real.mul_rpow two_pos.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith : ν ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity)

private lemma sum_range_rpow_neg_two_le {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) (m : ℕ) :
    ∑ j ∈ Finset.range m, (j + 1 : ℝ) ^ (-2 * ν) ≤ (1 / (1 - 2 * ν)) * (m : ℝ) ^ (1 - 2 * ν) := by
  let β : ℝ := 1 - 2 * ν; have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hterm (j : ℕ) : β * (j + 1 : ℝ) ^ (-2 * ν) ≤ (j + 1 : ℝ) ^ β - (j : ℝ) ^ β := by
    have hj1_pos : (0 : ℝ) < j + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted (w₁ := β)
      (w₂ := 2 * ν) (p₁ := (j : ℝ)) (p₂ := (j + 1 : ℝ)) hβ_pos.le (by positivity)
      (Nat.cast_nonneg j) hj1_pos.le (by dsimp [β]; ring)) (Real.rpow_nonneg hj1_pos.le (-2 * ν))
    have h2 : (j + 1 : ℝ) * (j + 1 : ℝ) ^ (-2 * ν) = (j + 1 : ℝ) ^ β :=
      (by rw [Real.rpow_one] : (j + 1 : ℝ) ^ (1 : ℝ) * (j + 1 : ℝ) ^ (-2 * ν) = _).symm.trans
        (by rw [← Real.rpow_add hj1_pos]; congr 1; dsimp [β]; ring)
    rw [mul_assoc, ← Real.rpow_add hj1_pos, show 2 * ν + -2 * ν = 0 by ring, Real.rpow_zero,
      mul_one, show β * (j : ℝ) + 2 * ν * (j + 1 : ℝ) = (j + 1 : ℝ) - β by dsimp [β]; ring,
      sub_mul, h2] at hmul; linarith
  have htele := Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ β) m
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.zero_rpow hβ_pos.ne', sub_zero]
    at htele
  have hsum : β * ∑ j ∈ Finset.range m, (j + 1 : ℝ) ^ (-2 * ν) ≤ (m : ℝ) ^ β := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans htele.le
  exact ((le_div_iff₀' hβ_pos).mpr hsum).trans_eq (by ring)

private lemma sum_weights_rpow_le {N : ℕ} {w : Fin N → ℝ} (hw : IsWeightVec w)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) : ∑ k : Fin N, (k.val + 1 : ℝ) ^ (-ν) * w k ≤
      (Real.sqrt (1 / (1 - 2 * ν)) + 1) * effSampleSize w ^ (-ν) := by
  classical
  let Neff := effSampleSize w; let m : ℕ := ⌊Neff⌋₊
  have hNeff_pos : 0 < Neff := zero_lt_one.trans_le (one_le_effSampleSize hw)
  have h12 : 0 < 1 - 2 * ν := by linarith
  have hm_le_N : m ≤ N := Nat.floor_le_of_le (effSampleSize_le_natCast hw)
  let S_head : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ k.val < m
  let S_tail : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ ¬k.val < m
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k.val < m)]
  have hHead : (∑ k ∈ S_head, (k.val + 1 : ℝ) ^ (-ν) * w k) ≤
      Real.sqrt (1 / (1 - 2 * ν)) * Neff ^ (-ν) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_head (fun k : Fin N ↦ (k.val + 1 : ℝ) ^ (-ν)) w
    have hf1 : (∑ k ∈ S_head, ((k.val + 1 : ℝ) ^ (-ν)) ^ 2) ≤
        (1 / (1 - 2 * ν)) * Neff ^ (1 - 2 * ν) := by
      have heq : (∑ k ∈ S_head, ((k.val + 1 : ℝ) ^ (-ν)) ^ 2) =
          ∑ j ∈ Finset.range m, (j + 1 : ℝ) ^ (-2 * ν) := by
        refine Finset.sum_bij (fun k _ ↦ k.val) (fun k hk ↦ Finset.mem_range.mpr
          (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, (Finset.mem_range.mp hj).trans_le hm_le_N⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩) fun k _ ↦ ?_
        rw [← Real.rpow_natCast ((k.val + 1 : ℝ) ^ (-ν)) 2, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      exact heq.trans_le ((sum_range_rpow_neg_two_le hν0 hν1 m).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.floor_le hNeff_pos.le) h12.le) (by positivity)))
    have hf2 : (∑ k ∈ S_head, w k ^ 2) ≤ Neff ^ (-1 : ℝ) :=
      (Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (w k)).trans_eq
        (by dsimp only [Neff]; rw [Real.rpow_neg_one, effSampleSize_def, inv_inv])
    have hprod : (∑ k ∈ S_head, (k.val + 1 : ℝ) ^ (-ν) * w k) ^ 2 ≤
        (Real.sqrt (1 / (1 - 2 * ν)) * Neff ^ (-ν)) ^ 2 := by
      refine hcs.trans ((mul_le_mul hf1 hf2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq ?_)
      rw [mul_assoc, ← Real.rpow_add hNeff_pos, show 1 - 2 * ν + (-1 : ℝ) = -2 * ν by ring,
        mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (Neff ^ (-ν)) 2,
        ← Real.rpow_mul hNeff_pos.le]; congr 2; ring
    have : 0 ≤ Real.sqrt (1 / (1 - 2 * ν)) * Neff ^ (-ν) := by positivity
    nlinarith [sq_nonneg ((∑ k ∈ S_head, (k.val + 1 : ℝ) ^ (-ν) * w k) -
      Real.sqrt (1 / (1 - 2 * ν)) * Neff ^ (-ν))]
  have hTail : (∑ k ∈ S_tail, (k.val + 1 : ℝ) ^ (-ν) * w k) ≤ Neff ^ (-ν) := by
    refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (hw.nonneg k)).trans
      ((Finset.mul_sum _ _ _).symm.trans_le ((mul_le_mul_of_nonneg_left
        ((Finset.sum_le_univ_sum_of_nonneg hw.nonneg).trans_eq hw.sum_eq_one)
        (by positivity)).trans_eq (mul_one _)))
    have hmk : (m : ℝ) + 1 ≤ (k.val : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (not_lt.mp (Finset.mem_filter.mp hk).2)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hNeff_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hNeff_pos ν)
      (Real.rpow_le_rpow hNeff_pos.le ((Nat.lt_floor_add_one Neff).le.trans hmk) hν0.le)
  change (∑ k ∈ S_head, _) + (∑ k ∈ S_tail, _) ≤ _; linarith

private lemma finiteProbMeasure_eq_sum_prefix {N : ℕ} {E : Type*} [MeasurableSpace E]
    (x : Fin N → E) {w : Fin N → ℝ} (hanti : Antitone w) (hw_nn : ∀ i, 0 ≤ w i) :
    finiteProbMeasure x w = ∑ k : Fin N, ENNReal.ofReal ((k.val + 1 : ℝ) * (w k - weightNext w k)) •
      uniformProbMeasure (fun j : Fin (k.val + 1) ↦ x (Fin.castLE k.isLt j)) := by
  have hdiff_nn (k : Fin N) : 0 ≤ w k - weightNext w k := by
    dsimp only [weightNext]; split_ifs with hk
    · exact sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
    · exact sub_nonneg.mpr (hw_nn k)
  refine Measure.ext fun A hA ↦ ?_
  rw [finiteProbMeasure_apply x w hA]; simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm (k : Fin N) : ENNReal.ofReal ((k.val + 1 : ℝ) * (w k - weightNext w k)) *
      (uniformProbMeasure (fun j : Fin (k.val + 1) ↦ x (Fin.castLE k.isLt j))) A =
      ∑ i : Fin N, ENNReal.ofReal ((if i.val ≤ k.val then 1 else 0) * (w k - weightNext w k)) *
        A.indicator 1 (x i) := by
    rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ hA, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, Finset.mul_sum]
    have hbij : (∑ j : Fin (k.val + 1), ENNReal.ofReal ((k.val + 1 : ℝ) * (w k - weightNext w k)) *
          (ENNReal.ofReal (k.val + 1 : ℝ)⁻¹ * A.indicator 1 (x (Fin.castLE k.isLt j)))) =
        ∑ i ∈ Finset.univ with (i : Fin N).val ≤ k.val,
          ENNReal.ofReal (w k - weightNext w k) * A.indicator 1 (x i) := by
      refine Finset.sum_bij (fun j _ ↦ Fin.castLE k.isLt j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective k.isLt h)
        (fun i hi ↦ ⟨⟨i.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2⟩,
          Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hdiff_nn k)),
        mul_right_comm, mul_inv_cancel₀ (by positivity : (k.val + 1 : ℝ) ≠ 0), one_mul]
    rw [hbij, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hik : i.val ≤ k.val <;> simp [hik]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
    mul_nonneg (by split_ifs <;> positivity) (hdiff_nn k))]; congr 2
  have habel := abel_sum_fin w (fun n ↦ if i.val < n then (1 : ℝ) else 0) (by simp)
  rw [← (Finset.sum_congr rfl fun k _ ↦ by congr 2; exact propext Nat.lt_succ_iff.symm :
      (∑ k : Fin N, (if i.val ≤ k.val then (1 : ℝ) else 0) * (w k - weightNext w k)) = _)] at habel
  have h2 (k : Fin N) : ((if i.val < k.val + 1 then (1 : ℝ) else 0) -
      (if i.val < k.val then 1 else 0)) * w k = if k = i then w i else 0 := by
    by_cases hki : k = i; · subst hki; simp
    have : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
    simp [hki, (by omega : (i.val < k.val + 1) ↔ (i.val < k.val))]
  simp_rw [h2] at habel; simpa using habel.symm

section FixedAmbient

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

private lemma integral_pi_rpow_le (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {P : Measure (WeightedTrajectory κ lam p)} (hP : IsProbOn Ξ P) {w : Fin N → ℝ}
    (hw : IsWeightVec w) : ∫ x : Fin N → WeightedTrajectory κ lam p,
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal ^ p
      ∂(Measure.pi fun _ : Fin N ↦ P) ≤ effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
        effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p) := by
  classical
  let E := WeightedTrajectory κ lam p; let dim : ℕ := d * (T + 1)
  let ν : ℝ := empiricalRateExp dim p; let μN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
  let wp (μ : Measure E) : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ P).toReal ^ p
  have : IsProbabilityMeasure P := hP.1; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hν0 : 0 < ν := empiricalRateExp_pos dim hp_pos
  have hν1 : ν < 1 / 2 := empiricalRateExp_lt_half dim hp_pos
  let σ : Fin N ≃ Fin N := Tuple.sortDesc w; let w' : Fin N → ℝ := w ∘ σ
  have hw' : IsWeightVec w' := ⟨fun i ↦ hw.nonneg (σ i), (Equiv.sum_comp σ w).trans hw.sum_eq_one⟩
  have hanti : Antitone w' := Tuple.antitone_sortDesc w
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ E) σ
  have hperm_int : (∫ x, wp (finiteProbMeasure x w) ∂μN) =
      ∫ y, wp (finiteProbMeasure y w') ∂μN := by
    rw [← (measurePreserving_piCongrLeft (fun _ : Fin N ↦ P) σ).integral_comp'
      (fun x : Fin N → E ↦ wp (finiteProbMeasure x w))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hmeas_eq : finiteProbMeasure (φ y) w = finiteProbMeasure y w' := by
      rw [finiteProbMeasure_def, finiteProbMeasure_def,
        ← Equiv.sum_comp σ (fun j ↦ ENNReal.ofReal (w j) • Measure.dirac (φ y j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show φ y (σ i) = y i from Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ E) σ y i]; rfl
    dsimp only; rw [hmeas_eq]
  change (∫ x, wp (finiteProbMeasure x w) ∂μN) ≤ _; rw [hperm_int, ← effSampleSize_comp_equiv w σ]
  let α : Fin N → ℝ := fun k ↦ (k.val + 1 : ℝ) * (w' k - weightNext w' k)
  have hα_nn (k : Fin N) : 0 ≤ α k := by
    refine mul_nonneg (by positivity) ?_; dsimp only [weightNext]; split_ifs with hk
    · exact sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
    · exact sub_nonneg.mpr (hw'.nonneg k)
  have hα_sum : ∑ k : Fin N, α k = 1 := by
    have h := abel_sum_fin w' (fun n ↦ (n : ℝ)) (by simp)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul] at h
    exact h.trans hw'.sum_eq_one
  let Pbar : (Fin N → E) → Fin N → Measure E := fun x k ↦
    uniformProbMeasure (fun j : Fin (k.val + 1) ↦ x (Fin.castLE k.isLt j))
  have hae_conv : ∀ᵐ y ∂μN, wp (finiteProbMeasure y w') ≤ ∑ k : Fin N, α k * wp (Pbar y k) := by
    filter_upwards [ae_forall_mem_closure_pi hP] with y hy
    have hP_sum : (∑ k : Fin N, ENNReal.ofReal (α k) • P) = P := Measure.ext fun A _ ↦ by
      simp only [sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_mul,
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hα_nn k), hα_sum, ENNReal.ofReal_one, one_mul]
    have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (X := E) (p := ENNReal.ofReal p)
      measurable_edist hp0 ENNReal.ofReal_ne_top Finset.univ (a := fun k ↦ ENNReal.ofReal (α k))
      (fun _ _ ↦ ENNReal.ofReal_ne_top) (Pbar y) (fun _ ↦ P)
    rw [← finiteProbMeasure_eq_sum_prefix y hanti hw'.nonneg, hP_sum,
      ENNReal.toReal_ofReal hp_pos.le] at hmix
    have hterm_nt (k : Fin N) :
        ENNReal.ofReal (α k) * TauCeti.wassersteinEDist (ENNReal.ofReal p) (Pbar y k) P ^ p ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
          (ENNReal.rpow_le_rpow
            (wassersteinEDist_finiteProbMeasure_le_diam hΞ hP _ (fun _ ↦ hy _) isWeightVec_uniform)
            hp_pos.le))
    have htr := (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ hterm_nt k) hmix).trans_eq
      (ENNReal.toReal_sum fun k _ ↦ hterm_nt k)
    dsimp only [wp]; rw [← ENNReal.toReal_rpow] at htr
    refine htr.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα_nn k), ← ENNReal.toReal_rpow]
  have hint_Pbar (k : Fin N) : Integrable (fun y ↦ wp (Pbar y k)) μN := by
    refine (integrable_const (Metric.diam Ξ ^ p)).mono'
      (((measurable_wassersteinEDist_finiteProbMeasure_comp
        (fun j : Fin (k.val + 1) ↦ continuous_apply (Fin.castLE k.isLt j))
        isWeightVec_uniform (ENNReal.ofReal p) P).ennreal_toReal).pow_const p).aestronglyMeasurable
      ?_
    filter_upwards [ae_forall_mem_closure_pi hP] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p)]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (wassersteinEDist_finiteProbMeasure_toReal_le_diam hΞ hP _ (fun _ ↦ hy _)
        isWeightVec_uniform) hp_pos.le
  have hint_le : (∫ y, wp (finiteProbMeasure y w') ∂μN) ≤
      ∑ k : Fin N, α k * ∫ y, wp (Pbar y k) ∂μN :=
    (integral_mono_ae
      (integrable_wassersteinEDist_finiteProbMeasure_toReal_rpow hΞ hP hw' hp_pos.le)
      (integrable_finsetSum _ fun k _ ↦ (hint_Pbar k).const_mul (α k)) hae_conv).trans_eq
      ((integral_finsetSum _ fun k _ ↦ (hint_Pbar k).const_mul (α k)).trans
        (Finset.sum_congr rfl fun k _ ↦ integral_const_mul (α k) _))
  have hprefix_rate (k : Fin N) : (∫ y, wp (Pbar y k) ∂μN) ≤
      iidRateConst dim p (Metric.diam Ξ) * (k.val + 1 : ℝ) ^ (-ν) := by
    let πk : (Fin N → E) → (Fin (k.val + 1) → E) := fun y j ↦ y (Fin.castLE k.isLt j)
    have hm_πk : Measurable πk := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hmap_πk : μN.map πk = Measure.pi (fun _ : Fin (k.val + 1) ↦ P) := by
      have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ P)
        (X := fun _ (z : E) ↦ z) (fun _ ↦ aemeasurable_id)).precomp (Fin.castLE_injective k.isLt)
      refine (hind.map_fun_eq_pi_map (fun _ ↦ (measurable_pi_apply _).aemeasurable)).trans ?_
      congr 1; ext j : 1
      exact (measurePreserving_eval (fun _ : Fin N ↦ P) (Fin.castLE k.isLt j)).map_eq
    have hf_meas : Measurable fun z : Fin (k.val + 1) → E ↦ wp (uniformProbMeasure z) := by
      simpa only [wp, uniformProbMeasure_def] using
        measurable_wassersteinEDist_finiteProbMeasure_toReal_rpow (ι := Fin (k.val + 1))
          isWeightVec_uniform p P
    rw [show (∫ y, wp (Pbar y k) ∂μN) = ∫ z, wp (uniformProbMeasure z)
        ∂(Measure.pi fun _ : Fin (k.val + 1) ↦ P) by
      rw [← hmap_πk, integral_map hm_πk.aemeasurable hf_meas.aestronglyMeasurable]]
    simpa only [wp, Nat.cast_add, Nat.cast_one] using
      integral_wassersteinEDist_uniformProbMeasure_rpow_le hp hκ hlam hΞ hP (k.val + 1)
  let C := iidRateConst dim p (Metric.diam Ξ)
  have hC_pos : 0 < C := iidRateConst_pos dim p (Metric.diam Ξ)
  calc (∫ y, wp (finiteProbMeasure y w') ∂μN) ≤ ∑ k : Fin N, α k * (C * (k.val + 1 : ℝ) ^ (-ν)) :=
        hint_le.trans (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hprefix_rate k) (hα_nn k))
    _ = C * ∑ k : Fin N, (k.val + 1 : ℝ) ^ (1 - ν) * (w' k - weightNext w' k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : (k.val + 1 : ℝ) * (k.val + 1 : ℝ) ^ (-ν) = (k.val + 1 : ℝ) ^ (1 - ν) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (k.val + 1 : ℝ)]
          rw [← Real.rpow_add (by positivity)]; congr 1
        dsimp only [α]
        rw [show (k.val + 1 : ℝ) * (w' k - weightNext w' k) * (C * (k.val + 1 : ℝ) ^ (-ν)) =
          C * (((k.val + 1 : ℝ) * (k.val + 1 : ℝ) ^ (-ν)) * (w' k - weightNext w' k)) by ring, hexp]
    _ = C * ∑ k : Fin N, ((k.val + 1 : ℝ) ^ (1 - ν) - (k.val : ℝ) ^ (1 - ν)) * w' k := by
        have habel := abel_sum_fin w' (fun n ↦ (n : ℝ) ^ (1 - ν))
          (by rw [Nat.cast_zero, Real.zero_rpow (by linarith)])
        simp only [Nat.cast_add, Nat.cast_one] at habel; rw [habel]
    _ ≤ C * ∑ k : Fin N, (2 * (k.val + 1 : ℝ) ^ (-ν)) * w' k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (rpow_succ_sub_le hν0 hν1 k.val) (hw'.nonneg k)) hC_pos.le
    _ = 2 * C * ∑ k : Fin N, (k.val + 1 : ℝ) ^ (-ν) * w' k := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    _ ≤ 2 * C * ((Real.sqrt (1 / (1 - 2 * ν)) + 1) * effSampleSize w' ^ (-ν)) :=
        mul_le_mul_of_nonneg_left (sum_weights_rpow_le hw' hν0 hν1) (by positivity)
    _ = effSampleExpConst dim p (Metric.diam Ξ) * effSampleSize w' ^ (-ν) := by
        rw [effSampleExpConst_def]; ring

/-- **Weighted empirical $W_p^p$ expectation bound for i.i.d. trajectories on `(Ω, P₀)`.** -/
theorem integral_wassersteinEDist_finiteProbMeasure_rpow_le_of_iIndepFun (hp : 1 ≤ p)
    (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    {P : Measure (WeightedTrajectory κ lam p)} (hP : IsProbOn Ξ P)
    {X : Fin N → Ω → WeightedTrajectory κ lam p} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P₀) (hX_law : ∀ n, Measure.map (X n) P₀ = P)
    {w : Fin N → ℝ} (hw : IsWeightVec w) : ∫ ω, (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun n ↦ X n ω) w) P).toReal ^ p ∂P₀ ≤
      effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
        effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p) := by
  have : IsProbabilityMeasure P := hP.1
  have hmap : P₀.map (fun ω n ↦ X n ω) = Measure.pi (fun _ : Fin N ↦ P) := by
    rw [hX_indep.map_fun_eq_pi_map (fun n ↦ (hX_meas n).aemeasurable)]; simp_rw [hX_law]
  have hf := measurable_wassersteinEDist_finiteProbMeasure_toReal_rpow (ι := Fin N) hw p P
  rw [show (∫ ω, (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun n ↦ X n ω) w) P).toReal ^ p ∂P₀) =
      ∫ x, (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal ^ p
        ∂(Measure.pi fun _ : Fin N ↦ P) by
    rw [← hmap, integral_map (measurable_pi_iff.mpr hX_meas).aemeasurable hf.aestronglyMeasurable]]
  exact integral_pi_rpow_le hp hκ hlam hΞ hP hw

private lemma measureReal_pi_ge_le (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {P : Measure (WeightedTrajectory κ lam p)} (hP : IsProbOn Ξ P) {w : Fin N → ℝ}
    (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) : (Measure.pi fun _ : Fin N ↦ P).real
        {x | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal} ≤
      Real.exp (-effSampleConcConst p (Metric.diam Ξ) * effSampleSize w *
        max (ε ^ p - effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
          effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p)) 0 ^ 2) := by
  let E := WeightedTrajectory κ lam p; let dim : ℕ := d * (T + 1)
  let ν : ℝ := empiricalRateExp dim p; let c₁ : ℝ := effSampleConcConst p (Metric.diam Ξ)
  let c₂ : ℝ := effSampleExpConst dim p (Metric.diam Ξ)
  let u : ℝ := ε ^ p - c₂ * effSampleSize w ^ (-ν)
  have : IsProbabilityMeasure P := hP.1; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases le_or_gt u 0 with hu_le | hu_pos
  · rw [max_eq_right hu_le]; exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
  · rw [max_eq_left hu_pos.le]; let S := ↥(closure Ξ); let P_S : Measure S := P.comap Subtype.val
    have hembed : MeasurableEmbedding (Subtype.val : S → E) :=
      MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet
    have hmap_PS : P_S.map Subtype.val = P :=
      (hembed.map_comap P).trans ((congrArg (Measure.restrict P) Subtype.range_coe).trans
        (Measure.restrict_eq_self_of_ae_mem (ae_mem_closure_of_isProbOn hP)))
    have : IsProbabilityMeasure P_S := ⟨by rw [← preimage_univ (f := (Subtype.val : S → E)),
      ← Measure.map_apply hembed.measurable MeasurableSet.univ, hmap_PS, measure_univ]⟩
    let μ_S : Measure (Fin N → S) := Measure.pi fun _ : Fin N ↦ P_S
    let μ_E : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ P
    let Ψ : (Fin N → S) → (Fin N → E) := fun y i ↦ (y i : E)
    have hmΨ : Measurable Ψ :=
      measurable_pi_iff.mpr fun i ↦ hembed.measurable.comp (measurable_pi_apply i)
    have hmap_Ψ : μ_S.map Ψ = μ_E := by
      have hind := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ P_S)
        (X := fun _ (s : S) ↦ (s : E)) (fun _ ↦ hembed.measurable.aemeasurable)
      refine (hind.map_fun_eq_pi_map (fun i ↦
        (hembed.measurable.comp (measurable_pi_apply i)).aemeasurable)).trans ?_
      congr 1; ext i : 1; rw [← Measure.map_map hembed.measurable (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin N ↦ P_S) i).map_eq, hmap_PS]
    let wd (x : Fin N → E) : ℝ :=
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal
    let f_E : (Fin N → E) → ℝ := fun x ↦ wd x ^ p; let f_S : (Fin N → S) → ℝ := f_E ∘ Ψ
    let D_pos : ℝ := max (Metric.diam Ξ) 1; let a : Fin N → ℝ := fun j ↦ w j * D_pos ^ p
    have hf_E : Measurable f_E := measurable_wassersteinEDist_finiteProbMeasure_toReal_rpow hw p P
    have hD_pos : 0 < D_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbd : ProbabilityTheory.HasBoundedDifferences f_S a :=
      ProbabilityTheory.hasBoundedDifferences_iff.mpr fun j y y' hyy' ↦
        (ProbabilityTheory.hasBoundedDifferences_iff.mp
          (hasBoundedDifferences_wassersteinEDist_rpow_closure hΞ hP hp_pos hw) j y y' hyy').trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow Metric.diam_nonneg (le_max_left _ 1)
            hp_pos.le) (hw.nonneg j))
    have hint_le : ∫ y, f_S y ∂μ_S ≤ c₂ * effSampleSize w ^ (-ν) := by
      rw [show ∫ y, f_S y ∂μ_S = ∫ x, f_E x ∂μ_E by
        rw [← hmap_Ψ, integral_map hmΨ.aemeasurable hf_E.aestronglyMeasurable]; exact rfl]
      exact integral_pi_rpow_le hp hκ hlam hΞ hP hw
    let M : Set (Fin N → E) := {x | ε ≤ wd x}
    have hM_meas : MeasurableSet M := measurableSet_le measurable_const
      (measurable_wassersteinEDist_finiteProbMeasure hw (ENNReal.ofReal p) P).ennreal_toReal
    have hsub : Ψ ⁻¹' M ⊆ {y : Fin N → S | u ≤ f_S y - ∫ y', f_S y' ∂μ_S} := fun y hy ↦ by
      have h1 : ε ^ p ≤ f_S y := Real.rpow_le_rpow hε hy hp_pos.le
      change ε ^ p - c₂ * effSampleSize w ^ (-ν) ≤ f_S y - ∫ y', f_S y' ∂μ_S; linarith
    have hmcd := hbd.measureReal_sub_integral_ge_le (fun _ : Fin N ↦ P_S) (hf_E.comp hmΨ) hu_pos.le
    have hexp_eq : -2 * u ^ 2 / (∑ j : Fin N, a j ^ 2) = -c₁ * effSampleSize w * u ^ 2 := by
      have hsum_w : 0 < ∑ j : Fin N, w j ^ 2 := (sum_sq_pos_of_isWeightVec hw).1
      have hsum_a : ∑ j : Fin N, a j ^ 2 = D_pos ^ (2 * p) * ∑ j : Fin N, w j ^ 2 := by
        have hpt (j : Fin N) : (w j * D_pos ^ p) ^ 2 = D_pos ^ (2 * p) * w j ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (D_pos ^ p) 2, ← Real.rpow_mul hD_pos.le]; ring_nf
        simp_rw [a, hpt, ← Finset.mul_sum]
      rw [hsum_a]; dsimp only [c₁, effSampleConcConst]
      rw [effSampleSize_def, show max (Metric.diam Ξ) 1 = D_pos from rfl,
        show (-2 * p : ℝ) = -(2 * p) by ring, Real.rpow_neg hD_pos.le]
      field_simp [(Real.rpow_pos_of_pos hD_pos (2 * p)).ne', hsum_w.ne']
    change μ_E.real M ≤ _; rw [show μ_E.real M = μ_S.real (Ψ ⁻¹' M) by
      rw [← hmap_Ψ, Measure.real, Measure.real, Measure.map_apply hmΨ hM_meas]]
    exact (measureReal_mono hsub).trans (hmcd.trans_eq (congrArg Real.exp hexp_eq))

/-- **Full weighted empirical Wasserstein concentration bound for i.i.d. samples on `(Ω, P₀)`.** -/
theorem measureReal_wassersteinEDist_ge_le_of_iIndepFun (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    {P : Measure (WeightedTrajectory κ lam p)} (hP : IsProbOn Ξ P)
    {X : Fin N → Ω → WeightedTrajectory κ lam p} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P₀) (hX_law : ∀ n, Measure.map (X n) P₀ = P)
    {w : Fin N → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) :
    P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun i ↦ X i ω) w) P).toReal} ≤
      Real.exp (-effSampleConcConst p (Metric.diam Ξ) * effSampleSize w *
        max (ε ^ p - effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
          effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p)) 0 ^ 2) := by
  have : IsProbabilityMeasure P := hP.1
  have hmap : P₀.map (fun ω n ↦ X n ω) = Measure.pi (fun _ : Fin N ↦ P) := by
    rw [hX_indep.map_fun_eq_pi_map (fun n ↦ (hX_meas n).aemeasurable)]; simp_rw [hX_law]
  let M : Set (Fin N → WeightedTrajectory κ lam p) :=
    {x | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) P).toReal}
  have hM_meas : MeasurableSet M := measurableSet_le measurable_const
    (measurable_wassersteinEDist_finiteProbMeasure hw (ENNReal.ofReal p) P).ennreal_toReal
  change P₀.real ((fun ω n ↦ X n ω) ⁻¹' M) ≤ _
  rw [show P₀.real ((fun ω n ↦ X n ω) ⁻¹' M) = (Measure.pi fun _ : Fin N ↦ P).real M by
    rw [← hmap, Measure.real, Measure.real, Measure.map_apply (measurable_pi_iff.mpr hX_meas)
      hM_meas]]
  exact measureReal_pi_ge_le hp hκ hlam hΞ hP hw hε

/-- **Simplified large-deviation tail bound for i.i.d. samples on `(Ω, P₀)`** whenever
$\varepsilon \ge 2 (c_2 N_{\mathrm{eff}}(w)^{-\nu})^{1/p}$. -/
theorem measureReal_wassersteinEDist_ge_le_tail_of_iIndepFun (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    {P : Measure (WeightedTrajectory κ lam p)} (hP : IsProbOn Ξ P)
    {X : Fin N → Ω → WeightedTrajectory κ lam p} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P₀) (hX_law : ∀ n, Measure.map (X n) P₀ = P)
    {w : Fin N → ℝ} (hw : IsWeightVec w) {ε : ℝ}
    (hε : 2 * (effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
      effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p)) ^ (1 / p) ≤ ε) :
    P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun i ↦ X i ω) w) P).toReal} ≤
      Real.exp (-(effSampleConcConst p (Metric.diam Ξ) / 4) * effSampleSize w * ε ^ (2 * p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let B : ℝ := effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
    effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p)
  have hB_pos : 0 < B := mul_pos (effSampleExpConst_pos _ p _)
    (Real.rpow_pos_of_pos (effSampleSize_pos hw) _)
  have hε_pos : 0 < ε := (mul_pos two_pos (Real.rpow_pos_of_pos hB_pos _)).trans_le hε
  refine (measureReal_wassersteinEDist_ge_le_of_iIndepFun hp hκ hlam hΞ P₀ hP hX_meas hX_indep
    hX_law hw hε_pos.le).trans (Real.exp_le_exp.mpr ?_)
  have h2B : 2 * B ≤ ε ^ p := by
    have h1 := Real.rpow_le_rpow (by positivity) hε hp_pos.le
    rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hB_pos.le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    have := (Real.rpow_one (2 : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two hp)
    nlinarith
  have hsq : (1 / 4) * ε ^ (2 * p) ≤ max (ε ^ p - B) 0 ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
      (le_trans (by linarith : (1 / 2) * ε ^ p ≤ ε ^ p - B) (le_max_left _ 0)) 2)
    rw [mul_pow, ← Real.rpow_natCast (ε ^ p) 2, ← Real.rpow_mul hε_pos.le]; ring_nf
    linarith [Real.rpow_nonneg hε_pos.le (p * 2)]
  nlinarith [mul_nonneg (effSampleConcConst_pos p (Metric.diam Ξ)).le (effSampleSize_pos hw).le]

end FixedAmbient

/-- **Expectation bound with effective sample size**: for $p \in (1, \infty)$, there exist $c_0 > 0$
and $\nu \in (0, 1/2)$ depending only on $d(T+1)$, $p$, and $\mathrm{diam}_{\kappa,\lambda}(\Xi)$
such that $\mathbb{E}[W_p(\mu_w, P)^p] \le c_0 N_{\mathrm{eff}}(w)^{-\nu}$ for all i.i.d. samples
$X_1, \dots, X_N \sim P \in \mathcal{P}(\Xi)$ and simplex weights $w \in \Delta_N$. -/
theorem expectation_bound_effSampleSize.{u} (dim : ℕ) {p : ℝ} (hp : 1 < p) (diam : ℝ) :
    ∃ c₀ > 0, ∃ ν ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ {d T : ℕ}, d * (T + 1) = dim → ∀ {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ},
        (∀ t, 0 < κ t) → (∀ i, 0 < lam i) →
        ∀ {Ξ : Set (WeightedTrajectory κ lam p)}, IsPathSpace Ξ → Metric.diam Ξ = diam →
        ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
          {P : Measure (WeightedTrajectory κ lam p)}, IsProbOn Ξ P →
        ∀ {X : Fin N → Ω → WeightedTrajectory κ lam p}, (∀ n, Measurable (X n)) →
          ProbabilityTheory.iIndepFun X P₀ → (∀ n, Measure.map (X n) P₀ = P) →
        ∀ {w : Fin N → ℝ}, IsWeightVec w → ∫ ω, (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (finiteProbMeasure (fun n ↦ X n ω) w) P).toReal ^ p ∂P₀ ≤
          c₀ * effSampleSize w ^ (-ν) := by
  refine ⟨effSampleExpConst dim p diam, effSampleExpConst_pos dim p diam,
    empiricalRateExp dim p, empiricalRateExp_mem_Ioo dim (zero_lt_one.trans hp), ?_⟩
  rintro d T rfl κ lam hκ hlam Ξ hΞ rfl N Ω _ P₀ _ P hP X hX_meas hX_indep hX_law w hw
  exact integral_wassersteinEDist_finiteProbMeasure_rpow_le_of_iIndepFun hp.le hκ hlam hΞ.bounded
    P₀ hP hX_meas hX_indep hX_law hw

/-- **Concentration bound with effective sample size**: for $p \in (1, \infty)$, there exist
$c_1 > 0$ (depending only on $p$ and $\mathrm{diam}_{\kappa,\lambda}(\Xi)$) and $c_2 > 0$
(depending only on $d(T+1)$, $p$, and $\mathrm{diam}_{\kappa,\lambda}(\Xi)$) yielding both the full
McDiarmid bound for $\varepsilon > 0$ and the simplified tail bound for
$\varepsilon \ge 2 (c_2 N_{\mathrm{eff}}(w)^{-\nu})^{1/p}$. -/
theorem concentration_bound_effSampleSize.{u} {p : ℝ} (hp : 1 < p) (diam : ℝ) :
    ∃ c₁ > 0, ∀ (dim : ℕ), ∃ c₂ > 0,
      ∀ {d T : ℕ}, d * (T + 1) = dim → ∀ {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ},
        (∀ t, 0 < κ t) → (∀ i, 0 < lam i) →
        ∀ {Ξ : Set (WeightedTrajectory κ lam p)}, Bornology.IsBounded Ξ → Metric.diam Ξ = diam →
        ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
          {P : Measure (WeightedTrajectory κ lam p)}, IsProbOn Ξ P →
        ∀ {X : Fin N → Ω → WeightedTrajectory κ lam p}, (∀ n, Measurable (X n)) →
          ProbabilityTheory.iIndepFun X P₀ → (∀ n, Measure.map (X n) P₀ = P) →
        ∀ {w : Fin N → ℝ}, IsWeightVec w →
          (∀ {ε : ℝ}, 0 < ε → P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
              (finiteProbMeasure (fun i ↦ X i ω) w) P).toReal} ≤
            Real.exp (-c₁ * effSampleSize w *
              max (ε ^ p - c₂ * effSampleSize w ^ (-empiricalRateExp dim p)) 0 ^ 2)) ∧
          (∀ {ε : ℝ}, 2 * (c₂ * effSampleSize w ^ (-empiricalRateExp dim p)) ^ (1 / p) ≤ ε →
            P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
                (finiteProbMeasure (fun i ↦ X i ω) w) P).toReal} ≤
              Real.exp (-(c₁ / 4) * effSampleSize w * ε ^ (2 * p))) := by
  refine ⟨effSampleConcConst p diam, effSampleConcConst_pos p diam, fun dim ↦
    ⟨effSampleExpConst dim p diam, effSampleExpConst_pos dim p diam, ?_⟩⟩
  rintro d T rfl κ lam hκ hlam Ξ hΞ rfl N Ω _ P₀ _ P hP X hX_meas hX_indep hX_law w hw
  exact ⟨fun hε ↦ measureReal_wassersteinEDist_ge_le_of_iIndepFun hp.le hκ hlam hΞ P₀ hP
      hX_meas hX_indep hX_law hw hε.le,
    fun hε ↦ measureReal_wassersteinEDist_ge_le_tail_of_iIndepFun hp.le hκ hlam hΞ P₀ hP
      hX_meas hX_indep hX_law hw hε⟩

end Papers.arxiv_2610_07162
