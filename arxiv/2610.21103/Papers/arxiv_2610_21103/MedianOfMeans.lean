module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Nonparametric.MedianOfMeans
public import Papers.arxiv_2610_21103.EmpiricalMean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# One-Sided Heavy-Tailed Concentration for the Median-of-Means Estimator

This module formalizes Section 3.2.2 and Appendix A.3 (`lines 1656–1886`) of
`arXiv:2610.21103` under standard Lean axioms, proving one-sided heavy-tailed deviation bounds for
the Median-of-Means (MoM) estimator under finite one-sided `p`-th moments (`1 < p ≤ 2`):

1. **Concentration around `𝔼[blockMoM]` for non-i.i.d., unequal-block samples**
   (`\label{prop:non-iid-direct-mom}`, Remark in Appendix A.3): coordinatewise `1`-Lipschitz
   bound for `ProbabilityTheory.centralSampleMedian`, `blockMoM`, `momVarianceENN` / `momVariance`,
   exponential tail and confidence bounds flattened via `finSigmaFinEquiv` and
   `MeasurableEquiv.piCurry`, and equal-block specialization on `ProbabilityTheory.medianOfMeans`.
2. **Concentration around `𝔼[X]` for i.i.d. equal-block samples**:
   exact odd-`K` median majority identity, binary relative-entropy Chernoff bound via
   `InformationTheory.binaryKL` and `(√3 / 2) ^ K` bound at `ρ = 1 / 4`, large-deviation rate,
   `1 - δ` confidence bound, and all-`t > 0` binomial union bound.

## Main declarations

* `Papers.arxiv_2610_21103.blockMoM`, `Papers.arxiv_2610_21103.momVarianceENN`,
  `Papers.arxiv_2610_21103.momVariance`
* `Papers.arxiv_2610_21103.probReal_blockMoM_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_map_blockMoM_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_blockMoM_sub_integral_le_confidence`,
  `Papers.arxiv_2610_21103.probReal_map_blockMoM_sub_integral_le_confidence`
* `Papers.arxiv_2610_21103.probReal_medianOfMeans_sub_integral_ge_le_exp`,
  `Papers.arxiv_2610_21103.probReal_map_medianOfMeans_sub_integral_ge_le_exp`
* `Papers.arxiv_2610_21103.le_centralSampleMedian_iff_card_ge`,
  `Papers.arxiv_2610_21103.momBlockTailBound`,
  `Papers.arxiv_2610_21103.probReal_medianOfMeans_iid_sub_ge_le_exp_binaryKL`,
  `Papers.arxiv_2610_21103.probReal_medianOfMeans_iid_sub_ge_le_sqrt_three_div_two_pow`
* `Papers.arxiv_2610_21103.probReal_medianOfMeans_iid_rate`,
  `Papers.arxiv_2610_21103.probReal_map_medianOfMeans_iid_rate`,
  `Papers.arxiv_2610_21103.probReal_medianOfMeans_iid_le_confidence`,
  `Papers.arxiv_2610_21103.probReal_map_medianOfMeans_iid_le_confidence`
* `Papers.arxiv_2610_21103.probReal_medianOfMeans_iid_sub_ge_le_choose_mul_pow`,
  `Papers.arxiv_2610_21103.probReal_medianOfMeans_iid_sub_ge_le_choose_mul_exp`,
  `Papers.arxiv_2610_21103.probReal_map_medianOfMeans_iid_sub_ge_le_choose_mul_pow`,
  `Papers.arxiv_2610_21103.probReal_map_medianOfMeans_iid_sub_ge_le_choose_mul_exp`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`):
  `\label{sec:mom}`, and Appendix A.3 (`lines 1656–1886`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_21103

/-! ### Unequal-Block-Size MoM, Coordinate Sensitivity, and Concentration Around Expectation -/

section UnequalBlockMoM

/-- Coordinatewise additive shift bound for `ProbabilityTheory.centralSampleMedian`: if
`y' j ≤ y j + u` for every coordinate `j`, then
`centralSampleMedian y' - centralSampleMedian y ≤ u`. -/
theorem centralSampleMedian_sub_le_of_forall_le_add {K : ℕ} [NeZero K] {y y' : Fin K → ℝ}
    {u : ℝ} (h : ∀ j, y' j ≤ y j + u) :
    centralSampleMedian y' - centralSampleMedian y ≤ u := by
  have hle : centralSampleMedian y' ≤ centralSampleMedian (fun j ↦ y j + u) :=
    centralSampleMedian_mono h
  rw [centralSampleMedian_add_const] at hle
  linarith

/-- Single-coordinate upper-perturbation `1`-Lipschitz bound for
`ProbabilityTheory.centralSampleMedian`: replacing coordinate `j₀` of `y` by `z` increases the
median by at most `max 0 (z - y j₀)`. -/
theorem centralSampleMedian_update_sub_le_max {K : ℕ} [NeZero K] (y : Fin K → ℝ) (j₀ : Fin K)
    (z : ℝ) :
    centralSampleMedian (Function.update y j₀ z) - centralSampleMedian y ≤ max 0 (z - y j₀) := by
  refine centralSampleMedian_sub_le_of_forall_le_add fun j ↦ ?_
  by_cases hj : j = j₀
  · subst hj
    simp only [Function.update_self]
    linarith [le_max_right (0 : ℝ) (z - y j)]
  · simp only [Function.update_of_ne hj]
    linarith [le_max_left (0 : ℝ) (z - y j₀)]

/-- Unequal-block-size Median-of-Means estimator of `K` blocks of sizes `m : Fin K → ℕ`, defined
as `ProbabilityTheory.centralSampleMedian` of the block sample means
`j ↦ ProbabilityTheory.sampleMean (x j)`. -/
noncomputable def blockMoM {K : ℕ} [NeZero K] (m : Fin K → ℕ)
    (x : ∀ j : Fin K, Fin (m j) → ℝ) : ℝ :=
  centralSampleMedian (fun j ↦ sampleMean (x j))

/-- Unapplied definitional unfolding of `blockMoM`. -/
theorem blockMoM_def {K : ℕ} [NeZero K] (m : Fin K → ℕ) :
    blockMoM m = fun x ↦ centralSampleMedian (fun j ↦ sampleMean (x j)) := by rfl

/-- Pointwise evaluation of `blockMoM`. -/
@[simp, grind =]
theorem blockMoM_apply {K : ℕ} [NeZero K] (m : Fin K → ℕ) (x : ∀ j : Fin K, Fin (m j) → ℝ) :
    blockMoM m x = centralSampleMedian (fun j ↦ sampleMean (x j)) := by rfl

/-- On equal block sizes `fun _ ↦ m`, `blockMoM` coincides with canonical
`ProbabilityTheory.medianOfMeans`. -/
theorem blockMoM_const_size {K m : ℕ} [NeZero K] (x : Fin K → Fin m → ℝ) :
    blockMoM (fun _ : Fin K ↦ m) x = medianOfMeans x := by
  rw [blockMoM_apply, medianOfMeans_apply]

/-- Borel measurability of `blockMoM m`. -/
theorem measurable_blockMoM {K : ℕ} [NeZero K] (m : Fin K → ℕ) :
    Measurable (blockMoM m) := by
  rw [blockMoM_def]
  exact measurable_centralSampleMedian.comp
    (measurable_pi_iff.mpr fun j ↦ measurable_sampleMean_fin.comp (measurable_pi_apply j))

/-- Extended nonnegative McDiarmid variance parameter
`∑ j, (∑ i, upperGapMomentENN (P j i) (b j i) p) / (m j) ^ p` for the unequal-block MoM
estimator. -/
noncomputable def momVarianceENN {K : ℕ} (m : Fin K → ℕ)
    (P : ∀ j : Fin K, Fin (m j) → Measure ℝ) (b : ∀ j : Fin K, Fin (m j) → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∑ j : Fin K, (∑ i : Fin (m j), upperGapMomentENN (P j i) (b j i) p) / (m j : ℝ≥0∞) ^ p

/-- Real projection `(momVarianceENN m P b p).toReal` of the MoM McDiarmid variance parameter. -/
noncomputable def momVariance {K : ℕ} (m : Fin K → ℕ)
    (P : ∀ j : Fin K, Fin (m j) → Measure ℝ) (b : ∀ j : Fin K, Fin (m j) → ℝ) (p : ℝ) : ℝ :=
  (momVarianceENN m P b p).toReal

/-- Definitional unfolding of `momVarianceENN`. -/
theorem momVarianceENN_def {K : ℕ} (m : Fin K → ℕ) (P : ∀ j : Fin K, Fin (m j) → Measure ℝ)
    (b : ∀ j : Fin K, Fin (m j) → ℝ) (p : ℝ) :
    momVarianceENN m P b p =
      ∑ j : Fin K,
        (∑ i : Fin (m j), upperGapMomentENN (P j i) (b j i) p) / (m j : ℝ≥0∞) ^ p := by rfl

/-- Definitional unfolding of `momVariance`. -/
theorem momVariance_def {K : ℕ} (m : Fin K → ℕ) (P : ∀ j : Fin K, Fin (m j) → Measure ℝ)
    (b : ∀ j : Fin K, Fin (m j) → ℝ) (p : ℝ) :
    momVariance m P b p = (momVarianceENN m P b p).toReal := by rfl

/-- Nonnegativity of `momVariance`. -/
theorem momVariance_nonneg {K : ℕ} (m : Fin K → ℕ) (P : ∀ j : Fin K, Fin (m j) → Measure ℝ)
    (b : ∀ j : Fin K, Fin (m j) → ℝ) (p : ℝ) :
    0 ≤ momVariance m P b p :=
  ENNReal.toReal_nonneg

/-- When `momVarianceENN m P b p < ⊤` (`[∀ j, NeZero (m j)]`), `momVariance m P b p` equals the
real sum `∑ j, (∑ i, upperGapMoment (P j i) (b j i) p) / (m j) ^ p`. -/
theorem momVariance_eq_sum {K : ℕ} {m : Fin K → ℕ} [∀ j, NeZero (m j)]
    {P : ∀ j : Fin K, Fin (m j) → Measure ℝ} {b : ∀ j : Fin K, Fin (m j) → ℝ} {p : ℝ}
    (hV : momVarianceENN m P b p < ⊤) :
    momVariance m P b p =
      ∑ j : Fin K, (∑ i : Fin (m j), upperGapMoment (P j i) (b j i) p) / (m j : ℝ) ^ p := by
  have hterm_lt : ∀ j : Fin K,
      (∑ i : Fin (m j), upperGapMomentENN (P j i) (b j i) p) / (m j : ℝ≥0∞) ^ p < ⊤ :=
    fun j ↦ lt_of_le_of_lt (Finset.single_le_sum
      (f := fun l ↦ (∑ i : Fin (m l), upperGapMomentENN (P l i) (b l i) p) / (m l : ℝ≥0∞) ^ p)
      (fun _ _ ↦ zero_le) (Finset.mem_univ j)) hV
  have hsum_lt : ∀ j : Fin K, (∑ i : Fin (m j), upperGapMomentENN (P j i) (b j i) p) < ⊤ := by
    intro j; by_contra! htop
    have hm_ne_top : (m j : ℝ≥0∞) ^ p ≠ ⊤ := by
      rcases le_or_gt 0 p with hp0 | _
      · exact ENNReal.rpow_ne_top_of_nonneg hp0 (ENNReal.natCast_ne_top (m j))
      · rw [show p = -(-p) by ring, ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos
          (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne (m j))))
          (ENNReal.natCast_ne_top (m j))).ne'
    have hj := hterm_lt j
    rw [top_le_iff.mp htop, div_eq_mul_inv,
      ENNReal.top_mul (ENNReal.inv_ne_zero.mpr hm_ne_top)] at hj
    exact lt_irrefl ⊤ hj
  rw [momVariance_def, momVarianceENN_def, ENNReal.toReal_sum fun j _ ↦ (hterm_lt j).ne]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfin_i : ∀ i ∈ (Finset.univ : Finset (Fin (m j))),
      upperGapMomentENN (P j i) (b j i) p ≠ ⊤ := fun i _ ↦ (lt_of_le_of_lt
    (Finset.single_le_sum (f := fun r ↦ upperGapMomentENN (P j r) (b j r) p)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)) (hsum_lt j)).ne
  rw [ENNReal.toReal_div, ENNReal.toReal_sum hfin_i, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast]
  simp_rw [← upperGapMoment_def]

private noncomputable def unflattenBlockEquiv {K : ℕ} (m : Fin K → ℕ) :
    (Fin (∑ j : Fin K, m j) → ℝ) ≃ᵐ (∀ j : Fin K, Fin (m j) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (∑ j : Fin K, m j) ↦ ℝ) finSigmaFinEquiv).symm.trans
    (MeasurableEquiv.piCurry (fun (j : Fin K) (_ : Fin (m j)) ↦ ℝ))

private lemma unflattenBlockEquiv_apply {K : ℕ} (m : Fin K → ℕ)
    (z : Fin (∑ j : Fin K, m j) → ℝ) (j : Fin K) (i : Fin (m j)) :
    unflattenBlockEquiv m z j i = z (finSigmaFinEquiv ⟨j, i⟩) := by
  rw [unflattenBlockEquiv, MeasurableEquiv.trans_apply]
  exact Equiv.piCongrLeft_symm_apply (fun _ : Fin (∑ l : Fin K, m l) ↦ ℝ)
    finSigmaFinEquiv z ⟨j, i⟩

private noncomputable def flattenMeasures {K : ℕ} (m : Fin K → ℕ)
    (P : ∀ j : Fin K, Fin (m j) → Measure ℝ) : Fin (∑ j : Fin K, m j) → Measure ℝ :=
  fun idx ↦ P (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2

private lemma measurePreserving_unflattenBlockEquiv {K : ℕ} (m : Fin K → ℕ)
    (P : ∀ j : Fin K, Fin (m j) → Measure ℝ) [∀ j i, SigmaFinite (P j i)] :
    MeasurePreserving (unflattenBlockEquiv m)
      (Measure.pi (flattenMeasures m P)) (Measure.pi fun j : Fin K ↦ Measure.pi (P j)) := by
  have : ∀ idx, SigmaFinite (flattenMeasures m P idx) :=
    fun idx ↦ inferInstanceAs (SigmaFinite (P _ _))
  have hcongr := (measurePreserving_piCongrLeft (flattenMeasures m P) finSigmaFinEquiv).symm
  have hfam : (fun p : (j : Fin K) × Fin (m j) ↦ flattenMeasures m P (finSigmaFinEquiv p)) =
      fun p ↦ P p.1 p.2 := funext fun p ↦ by
    dsimp only [flattenMeasures]; rw [finSigmaFinEquiv.symm_apply_apply]
  rw [hfam] at hcongr
  exact (TauCeti.measurePreserving_piCurry P).comp hcongr

private lemma mcdiarmidVarianceENN_flat_blockMoM_le {K : ℕ} [NeZero K]
    {m : Fin K → ℕ} [∀ j, NeZero (m j)]
    {P : ∀ j : Fin K, Fin (m j) → Measure ℝ}
    {b : ∀ j : Fin K, Fin (m j) → ℝ} (hb : ∀ j i, ∀ᵐ z ∂(P j i), z ≤ b j i)
    {p : ℝ} (hp0 : 0 ≤ p) :
    mcdiarmidVarianceENN (flattenMeasures m P)
        (fun z ↦ blockMoM m (unflattenBlockEquiv m z)) p ≤
      momVarianceENN m P b p := by
  let f : (Fin (∑ j : Fin K, m j) → ℝ) → ℝ := fun z ↦ blockMoM m (unflattenBlockEquiv m z)
  have hmeas_q : ∀ q : (j : Fin K) × Fin (m j),
      flattenMeasures m P (finSigmaFinEquiv q) = P q.1 q.2 := fun q ↦ by
    dsimp only [flattenMeasures]; rw [finSigmaFinEquiv.symm_apply_apply]
  have hcoord_gap : ∀ (q : (j : Fin K) × Fin (m j)) (z : Fin (∑ j : Fin K, m j) → ℝ),
      coordGapENN (flattenMeasures m P) f (finSigmaFinEquiv q) z ≤
        ENNReal.ofReal ((b q.1 q.2 - z (finSigmaFinEquiv q)) / (m q.1 : ℝ)) := by
    intro q z
    let idx := finSigmaFinEquiv q
    have hupd_block : ∀ v : ℝ,
        (fun j : Fin K ↦ sampleMean (unflattenBlockEquiv m (Function.update z idx v) j)) =
          Function.update (fun j : Fin K ↦ sampleMean (unflattenBlockEquiv m z j)) q.1
            (sampleMean (Function.update (unflattenBlockEquiv m z q.1) q.2 v)) := by
      intro v; ext j
      by_cases hj : j = q.1
      · subst hj
        rw [Function.update_self]; congr 1; ext i
        rw [unflattenBlockEquiv_apply]
        by_cases hi : i = q.2
        · subst hi; rw [Function.update_self, Function.update_self]
        · have hne : finSigmaFinEquiv (⟨q.1, i⟩ : (l : Fin K) × Fin (m l)) ≠ idx := fun heq ↦
            hi (eq_of_heq (Sigma.mk.inj_iff.mp (finSigmaFinEquiv.injective heq)).2)
          rw [Function.update_of_ne hne, Function.update_of_ne hi, unflattenBlockEquiv_apply]
      · rw [Function.update_of_ne hj]; congr 1; ext i
        rw [unflattenBlockEquiv_apply]
        have hne : finSigmaFinEquiv (⟨j, i⟩ : (l : Fin K) × Fin (m l)) ≠ idx := fun heq ↦
          hj (Sigma.mk.inj_iff.mp (finSigmaFinEquiv.injective heq)).1
        rw [Function.update_of_ne hne, unflattenBlockEquiv_apply]
    have hae : ∀ᵐ v ∂(flattenMeasures m P idx),
        (f (Function.update z idx v) : EReal) ≤
          ((f z + max 0 ((b q.1 q.2 - z idx) / (m q.1 : ℝ)) : ℝ) : EReal) := by
      have hbq : ∀ᵐ v ∂(flattenMeasures m P idx), v ≤ b q.1 q.2 := by
        rw [hmeas_q q]; exact hb q.1 q.2
      filter_upwards [hbq] with v hv
      rw [EReal.coe_le_coe_iff]
      have hmed : f (Function.update z idx v) - f z ≤
          max 0 (sampleMean (Function.update (unflattenBlockEquiv m z q.1) q.2 v) -
            sampleMean (unflattenBlockEquiv m z q.1)) := by
        dsimp only [f]
        rw [blockMoM_apply, blockMoM_apply, hupd_block v]
        exact centralSampleMedian_update_sub_le_max _ _ _
      have hmean_upd := sampleMean_update_sub (unflattenBlockEquiv m z q.1) q.2 v
      rw [unflattenBlockEquiv_apply] at hmean_upd
      rw [hmean_upd] at hmed
      have hdiv : (v - z idx) / (m q.1 : ℝ) ≤ (b q.1 q.2 - z idx) / (m q.1 : ℝ) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hv (z idx)) (Nat.cast_nonneg _)
      have hmax : max 0 ((v - z idx) / (m q.1 : ℝ)) ≤
          max 0 ((b q.1 q.2 - z idx) / (m q.1 : ℝ)) := max_le_max le_rfl hdiv
      linarith
    have hsub : coordEssSup (flattenMeasures m P) f idx z - (f z : EReal) ≤
        ((max 0 ((b q.1 q.2 - z idx) / (m q.1 : ℝ)) : ℝ) : EReal) := by
      calc
        coordEssSup (flattenMeasures m P) f idx z - (f z : EReal)
            ≤ ((f z + max 0 ((b q.1 q.2 - z idx) / (m q.1 : ℝ)) : ℝ) : EReal) - (f z : EReal) :=
          EReal.sub_le_sub (essSup_le_of_ae_le _ hae) le_rfl
        _ = ((max 0 ((b q.1 q.2 - z idx) / (m q.1 : ℝ)) : ℝ) : EReal) := by
          rw [← EReal.coe_sub, add_sub_cancel_left]
    have hofReal_max : ENNReal.ofReal (max 0 ((b q.1 q.2 - z idx) / (m q.1 : ℝ))) =
        ENNReal.ofReal ((b q.1 q.2 - z idx) / (m q.1 : ℝ)) := by
      rcases le_total 0 ((b q.1 q.2 - z idx) / (m q.1 : ℝ)) with hnn | hnp
      · rw [max_eq_right hnn]
      · rw [max_eq_left hnp, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr hnp]
    rw [coordGapENN_def, ← hofReal_max, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal hsub
  have hcond : ∀ (q : (j : Fin K) × Fin (m j)) (z : Fin (∑ j : Fin K, m j) → ℝ),
      condGapMomentENN (flattenMeasures m P) f p (finSigmaFinEquiv q) z ≤
        upperGapMomentENN (P q.1 q.2) (b q.1 q.2) p / (m q.1 : ℝ≥0∞) ^ p := by
    intro q z
    let idx := finSigmaFinEquiv q
    have hm_pos : (0 : ℝ) < m q.1 := Nat.cast_pos.mpr (NeZero.pos (m q.1))
    have hae : ∀ᵐ v ∂(P q.1 q.2),
        (coordGapENN (flattenMeasures m P) f idx (Function.update z idx v)) ^ p ≤
          ENNReal.ofReal ((b q.1 q.2 - v) ^ p) / (m q.1 : ℝ≥0∞) ^ p := by
      filter_upwards [hb q.1 q.2] with v hv
      have hgap := hcoord_gap q (Function.update z idx v)
      change coordGapENN (flattenMeasures m P) f idx (Function.update z idx v) ≤
        ENNReal.ofReal ((b q.1 q.2 - Function.update z idx v idx) / (m q.1 : ℝ)) at hgap
      rw [Function.update_self] at hgap
      calc
        (coordGapENN (flattenMeasures m P) f idx (Function.update z idx v)) ^ p
            ≤ (ENNReal.ofReal ((b q.1 q.2 - v) / (m q.1 : ℝ))) ^ p :=
          ENNReal.rpow_le_rpow hgap hp0
        _ = (ENNReal.ofReal (b q.1 q.2 - v) / (m q.1 : ℝ≥0∞)) ^ p := by
          rw [ENNReal.ofReal_div_of_pos hm_pos, ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal ((b q.1 q.2 - v) ^ p) / (m q.1 : ℝ≥0∞) ^ p := by
          rw [ENNReal.div_rpow_of_nonneg _ _ hp0,
            ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hv) hp0]
    rw [condGapMomentENN_def, hmeas_q q]
    refine (lintegral_mono_ae hae).trans_eq ?_
    rw [upperGapMomentENN_def]
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const _ (((measurable_const.sub measurable_id).pow_const p).ennreal_ofReal)
  rw [mcdiarmidVarianceENN_def]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ ?_)
  calc
    ∑ idx : Fin (∑ j : Fin K, m j), condGapMomentENN (flattenMeasures m P) f p idx z
        = ∑ q : (j : Fin K) × Fin (m j),
            condGapMomentENN (flattenMeasures m P) f p (finSigmaFinEquiv q) z := by
          rw [← finSigmaFinEquiv.sum_comp]
    _ ≤ ∑ q : (j : Fin K) × Fin (m j),
          upperGapMomentENN (P q.1 q.2) (b q.1 q.2) p / (m q.1 : ℝ≥0∞) ^ p :=
      Finset.sum_le_sum fun q _ ↦ hcond q z
    _ = momVarianceENN m P b p := by
      rw [Fintype.sum_sigma, momVarianceENN_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Under `1 < p` and `momVarianceENN m P b p < ⊤`, the unequal-block MoM estimator `blockMoM m`
is integrable under `Measure.pi (fun j ↦ Measure.pi (P j))`. -/
theorem integrable_blockMoM {K : ℕ} [NeZero K] {m : Fin K → ℕ} [∀ j, NeZero (m j)]
    {P : ∀ j : Fin K, Fin (m j) → Measure ℝ} [∀ j i, IsProbabilityMeasure (P j i)]
    {b : ∀ j : Fin K, Fin (m j) → ℝ} (hb : ∀ j i, ∀ᵐ z ∂(P j i), z ≤ b j i)
    {p : ℝ} (hp1 : 1 < p) (hV_top : momVarianceENN m P b p < ⊤) :
    Integrable (blockMoM m) (Measure.pi fun j : Fin K ↦ Measure.pi (P j)) := by
  have hP_flat : ∀ idx, IsProbabilityMeasure (flattenMeasures m P idx) :=
    fun idx ↦ inferInstanceAs (IsProbabilityMeasure (P _ _))
  have hf_meas : Measurable (fun z ↦ blockMoM m (unflattenBlockEquiv m z)) :=
    (measurable_blockMoM m).comp (unflattenBlockEquiv m).measurable
  have hV_le := mcdiarmidVarianceENN_flat_blockMoM_le hb (le_trans zero_le_one hp1.le)
  have hf_int := integrable_of_mcdiarmidVarianceENN_lt_top hf_meas hp1
    (lt_of_le_of_lt hV_le hV_top)
  have hmp := measurePreserving_unflattenBlockEquiv m P
  exact (hmp.integrable_comp_emb (unflattenBlockEquiv m).measurableEmbedding).mp hf_int

private lemma measure_unflattenBlock_centered_eq {K : ℕ} [NeZero K] (m : Fin K → ℕ)
    (P : ∀ j : Fin K, Fin (m j) → Measure ℝ) [∀ j i, SigmaFinite (P j i)]
    {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi fun j : Fin K ↦ Measure.pi (P j))
        {x | blockMoM m x -
          ∫ y, blockMoM m y ∂(Measure.pi fun j : Fin K ↦ Measure.pi (P j)) ∈ S} =
      (Measure.pi (flattenMeasures m P))
        {z | blockMoM m (unflattenBlockEquiv m z) -
          ∫ z', blockMoM m (unflattenBlockEquiv m z') ∂(Measure.pi (flattenMeasures m P)) ∈ S} := by
  have hmp := measurePreserving_unflattenBlockEquiv m P
  have hint_eq : ∫ y, blockMoM m y ∂(Measure.pi fun j : Fin K ↦ Measure.pi (P j)) =
      ∫ z, blockMoM m (unflattenBlockEquiv m z) ∂(Measure.pi (flattenMeasures m P)) :=
    (hmp.integral_comp (unflattenBlockEquiv m).measurableEmbedding (blockMoM m)).symm
  let E : Set (∀ j : Fin K, Fin (m j) → ℝ) :=
    {x | blockMoM m x -
      ∫ z, blockMoM m (unflattenBlockEquiv m z) ∂(Measure.pi (flattenMeasures m P)) ∈ S}
  have hE_meas : MeasurableSet E := ((measurable_blockMoM m).sub measurable_const) hS
  rw [hint_eq]
  exact (hmp.measure_preimage hE_meas.nullMeasurableSet).symm

/-- **One-sided exponential upper-tail bound for unequal-block non-i.i.d. MoM around its
expectation, product-measure form**: under `[NeZero K]`, `[∀ j, NeZero (m j)]`, `1 < p ≤ 2`,
`z ≤ b j i` a.e. under `P j i`, and `0 < momVarianceENN m P b p < ⊤`, for every `t > 0`,
`ℙ(blockMoM m X - 𝔼[blockMoM m X] ≥ t) ≤
  exp (-(p - 1) / p * (t ^ (p / (p - 1)) / momVariance m P b p ^ (1 / (p - 1))))`. -/
theorem probReal_blockMoM_sub_integral_ge_le_exp {K : ℕ} [NeZero K]
    {m : Fin K → ℕ} [∀ j, NeZero (m j)]
    {P : ∀ j : Fin K, Fin (m j) → Measure ℝ} [∀ j i, IsProbabilityMeasure (P j i)]
    {b : ∀ j : Fin K, Fin (m j) → ℝ} (hb : ∀ j i, ∀ᵐ z ∂(P j i), z ≤ b j i)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV_pos : 0 < momVarianceENN m P b p) (hV_top : momVarianceENN m P b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi fun j : Fin K ↦ Measure.pi (P j))
      {x | t ≤ blockMoM m x -
        ∫ y, blockMoM m y ∂(Measure.pi fun j : Fin K ↦ Measure.pi (P j))}).toReal ≤
      Real.exp (-(p - 1) / p *
        (t ^ (p / (p - 1)) / momVariance m P b p ^ (1 / (p - 1)))) := by
  have hP_flat : ∀ idx, IsProbabilityMeasure (flattenMeasures m P idx) :=
    fun idx ↦ inferInstanceAs (IsProbabilityMeasure (P _ _))
  change ((Measure.pi fun j : Fin K ↦ Measure.pi (P j))
    {x | blockMoM m x -
      ∫ y, blockMoM m y ∂(Measure.pi fun j : Fin K ↦ Measure.pi (P j)) ∈ Ici t}).toReal ≤ _
  rw [measure_unflattenBlock_centered_eq m P measurableSet_Ici, momVariance_def]
  exact probReal_sub_integral_ge_le_exp_of_variance_le
    ((measurable_blockMoM m).comp (unflattenBlockEquiv m).measurable) hp1 hp2
    (mcdiarmidVarianceENN_flat_blockMoM_le hb (le_trans zero_le_one hp1.le)) hV_pos hV_top ht

/-- **One-sided high-probability confidence bound for unequal-block non-i.i.d. MoM around its
expectation, product-measure form**: valid for all `momVarianceENN m P b p < ⊤` and
`δ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem probReal_blockMoM_sub_integral_le_confidence {K : ℕ} [NeZero K]
    {m : Fin K → ℕ} [∀ j, NeZero (m j)]
    {P : ∀ j : Fin K, Fin (m j) → Measure ℝ} [∀ j i, IsProbabilityMeasure (P j i)]
    {b : ∀ j : Fin K, Fin (m j) → ℝ} (hb : ∀ j i, ∀ᵐ z ∂(P j i), z ≤ b j i)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hV_top : momVarianceENN m P b p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ ((Measure.pi fun j : Fin K ↦ Measure.pi (P j))
      {x | blockMoM m x -
        ∫ y, blockMoM m y ∂(Measure.pi fun j : Fin K ↦ Measure.pi (P j)) ≤
          momVariance m P b p ^ (1 / p) *
            (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal := by
  have hP_flat : ∀ idx, IsProbabilityMeasure (flattenMeasures m P idx) :=
    fun idx ↦ inferInstanceAs (IsProbabilityMeasure (P _ _))
  rw [momVariance_def]
  let tδ := (momVarianceENN m P b p).toReal ^ (1 / p) *
    (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)
  change 1 - δ ≤ ((Measure.pi fun j : Fin K ↦ Measure.pi (P j))
    {x | blockMoM m x -
      ∫ y, blockMoM m y ∂(Measure.pi fun j : Fin K ↦ Measure.pi (P j)) ∈ Iic tδ}).toReal
  rw [measure_unflattenBlock_centered_eq m P measurableSet_Iic]
  exact probReal_sub_integral_le_confidence_of_variance_le
    ((measurable_blockMoM m).comp (unflattenBlockEquiv m).measurable) hp1 hp2
    (mcdiarmidVarianceENN_flat_blockMoM_le hb (le_trans zero_le_one hp1.le)) hV_top hδ

private lemma map_blockArray_eq_pi_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {m : Fin K → ℕ}
    {X : ∀ j : Fin K, Fin (m j) → Ω → ℝ} (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (fun q : (j : Fin K) × Fin (m j) ↦ X q.1 q.2) μ) :
    μ.map (fun ω (j : Fin K) (i : Fin (m j)) ↦ X j i ω) =
      Measure.pi fun j : Fin K ↦ Measure.pi fun i : Fin (m j) ↦ μ.map (X j i) := by
  have hprob : ∀ j i, IsProbabilityMeasure (μ.map (X j i)) := fun j i ↦ ⟨by
    rw [Measure.map_apply_of_aemeasurable (hX_meas j i).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let Xsig : Ω → ((q : (j : Fin K) × Fin (m j)) → ℝ) := fun ω q ↦ X q.1 q.2 ω
  have hXsig_meas : Measurable Xsig := Measurable.of_eval fun q ↦ hX_meas q.1 q.2
  have hmap_sig : μ.map Xsig =
      Measure.pi fun q : (j : Fin K) × Fin (m j) ↦ μ.map (X q.1 q.2) :=
    hX_indep.map_fun_eq_pi_map fun q ↦ (hX_meas q.1 q.2).aemeasurable
  have hcurry := (TauCeti.measurePreserving_piCurry fun j i ↦ μ.map (X j i)).map_eq
  have hcomp : (fun ω (j : Fin K) (i : Fin (m j)) ↦ X j i ω) =
      (MeasurableEquiv.piCurry (fun (j : Fin K) (_ : Fin (m j)) ↦ ℝ)) ∘ Xsig := rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCurry _).measurable hXsig_meas,
    hmap_sig, hcurry]

private lemma measure_blockArray_centered_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} {m : Fin K → ℕ} {X : ∀ j : Fin K, Fin (m j) → Ω → ℝ}
    (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (fun q : (j : Fin K) × Fin (m j) ↦ X q.1 q.2) μ)
    {g : (∀ j : Fin K, Fin (m j) → ℝ) → ℝ} (hg : Measurable g)
    {S : Set ℝ} (hS : MeasurableSet S) :
    μ {ω | g (fun j i ↦ X j i ω) - ∫ ω', g (fun j i ↦ X j i ω') ∂μ ∈ S} =
      (Measure.pi fun j : Fin K ↦ Measure.pi fun i : Fin (m j) ↦ μ.map (X j i))
        {x | g x - ∫ y, g y ∂(Measure.pi fun j : Fin K ↦
          Measure.pi fun i : Fin (m j) ↦ μ.map (X j i)) ∈ S} := by
  let Xarr : Ω → (∀ j : Fin K, Fin (m j) → ℝ) := fun ω j i ↦ X j i ω
  have hXarr_meas : Measurable Xarr :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ hX_meas j i
  let μP := Measure.pi fun j : Fin K ↦ Measure.pi fun i : Fin (m j) ↦ μ.map (X j i)
  have hmap_eq : μ.map Xarr = μP := map_blockArray_eq_pi_pi hX_meas hX_indep
  have hint_eq : ∫ ω', g (Xarr ω') ∂μ = ∫ y, g y ∂μP := by
    rw [← hmap_eq, integral_map hXarr_meas.aemeasurable hg.aestronglyMeasurable]
  have hE_meas : MeasurableSet {x : ∀ j : Fin K, Fin (m j) → ℝ | g x - ∫ y, g y ∂μP ∈ S} :=
    (hg.sub measurable_const) hS
  rw [hint_eq, show {ω | g (Xarr ω) - ∫ y, g y ∂μP ∈ S} =
      Xarr ⁻¹' {x | g x - ∫ y, g y ∂μP ∈ S} from rfl,
    ← Measure.map_apply hXarr_meas hE_meas, hmap_eq]

private lemma blockArray_map_marginals
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} {m : Fin K → ℕ} {X : ∀ j : Fin K, Fin (m j) → Ω → ℝ}
    (hX_meas : ∀ j i, Measurable (X j i))
    {b : ∀ j : Fin K, Fin (m j) → ℝ} (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ≤ b j i) :
    (∀ j i, IsProbabilityMeasure (μ.map (X j i))) ∧
      (∀ j i, ∀ᵐ z ∂(μ.map (X j i)), z ≤ b j i) :=
  ⟨fun j i ↦ ⟨by
      rw [Measure.map_apply_of_aemeasurable (hX_meas j i).aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩,
    fun j i ↦ (ae_map_iff (hX_meas j i).aemeasurable measurableSet_Iic).mpr (hb j i)⟩

/-- **One-sided exponential upper-tail bound for unequal-block non-i.i.d. MoM around its
expectation, random-variable form**: for mutually independent measurable observations
`X j i : Ω → ℝ` satisfying `X j i ≤ b j i` almost surely and `0 < momVarianceENN < ⊤`. -/
theorem probReal_map_blockMoM_sub_integral_ge_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} [NeZero K] {m : Fin K → ℕ} [∀ j, NeZero (m j)]
    {X : ∀ j : Fin K, Fin (m j) → Ω → ℝ} (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (fun q : (j : Fin K) × Fin (m j) ↦ X q.1 q.2) μ)
    {b : ∀ j : Fin K, Fin (m j) → ℝ} (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ≤ b j i)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV_pos : 0 < momVarianceENN m (fun j i ↦ μ.map (X j i)) b p)
    (hV_top : momVarianceENN m (fun j i ↦ μ.map (X j i)) b p < ⊤) {t : ℝ} (ht : 0 < t) :
    (μ {ω | t ≤ blockMoM m (fun j i ↦ X j i ω) -
        ∫ ω', blockMoM m (fun j i ↦ X j i ω') ∂μ}).toReal ≤
      Real.exp (-(p - 1) / p * (t ^ (p / (p - 1)) /
        momVariance m (fun j i ↦ μ.map (X j i)) b p ^ (1 / (p - 1)))) := by
  obtain ⟨hP_prob, hb_map⟩ := blockArray_map_marginals hX_meas hb
  change (μ {ω | blockMoM m (fun j i ↦ X j i ω) -
    ∫ ω', blockMoM m (fun j i ↦ X j i ω') ∂μ ∈ Ici t}).toReal ≤ _
  rw [measure_blockArray_centered_eq hX_meas hX_indep (measurable_blockMoM m) measurableSet_Ici]
  exact probReal_blockMoM_sub_integral_ge_le_exp hb_map hp1 hp2 hV_pos hV_top ht

/-- **One-sided high-probability confidence bound for unequal-block non-i.i.d. MoM around its
expectation, random-variable form**: valid for all `momVarianceENN < ⊤` and `δ ∈ Set.Ioo 0 1`. -/
theorem probReal_map_blockMoM_sub_integral_le_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} [NeZero K] {m : Fin K → ℕ} [∀ j, NeZero (m j)]
    {X : ∀ j : Fin K, Fin (m j) → Ω → ℝ} (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (fun q : (j : Fin K) × Fin (m j) ↦ X q.1 q.2) μ)
    {b : ∀ j : Fin K, Fin (m j) → ℝ} (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ≤ b j i)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hV_top : momVarianceENN m (fun j i ↦ μ.map (X j i)) b p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (μ {ω | blockMoM m (fun j i ↦ X j i ω) -
        ∫ ω', blockMoM m (fun j i ↦ X j i ω') ∂μ ≤
          momVariance m (fun j i ↦ μ.map (X j i)) b p ^ (1 / p) *
            (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)}).toReal := by
  obtain ⟨hP_prob, hb_map⟩ := blockArray_map_marginals hX_meas hb
  let tδ := momVariance m (fun j i ↦ μ.map (X j i)) b p ^ (1 / p) *
    (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)
  change 1 - δ ≤ (μ {ω | blockMoM m (fun j i ↦ X j i ω) -
    ∫ ω', blockMoM m (fun j i ↦ X j i ω') ∂μ ∈ Iic tδ}).toReal
  rw [measure_blockArray_centered_eq hX_meas hX_indep (measurable_blockMoM m) measurableSet_Iic]
  exact probReal_blockMoM_sub_integral_le_confidence hb_map hp1 hp2 hV_top hδ

end UnequalBlockMoM

/-! ### Equal-Block-Size Non-i.i.d. Specialization on `ProbabilityTheory.medianOfMeans` -/

section EqualBlockMoM

/-- Sample-averaged `ℝ≥0∞` upper-gap `p`-th moment
`(∑ j, ∑ i, upperGapMomentENN (P j i) (b j i) p) / (K * m)` across a `K × m` block array. -/
noncomputable def avgBlockUpperGapMomentENN {K m : ℕ} (P : Fin K → Fin m → Measure ℝ)
    (b : Fin K → Fin m → ℝ) (p : ℝ) : ℝ≥0∞ :=
  (∑ j : Fin K, ∑ i : Fin m, upperGapMomentENN (P j i) (b j i) p) / (K * m : ℕ)

/-- Real projection `(avgBlockUpperGapMomentENN P b p).toReal` of the `K × m` averaged upper-gap
`p`-th moment. -/
noncomputable def avgBlockUpperGapMoment {K m : ℕ} (P : Fin K → Fin m → Measure ℝ)
    (b : Fin K → Fin m → ℝ) (p : ℝ) : ℝ :=
  (avgBlockUpperGapMomentENN P b p).toReal

/-- Definitional unfolding of `avgBlockUpperGapMomentENN`. -/
theorem avgBlockUpperGapMomentENN_def {K m : ℕ} (P : Fin K → Fin m → Measure ℝ)
    (b : Fin K → Fin m → ℝ) (p : ℝ) :
    avgBlockUpperGapMomentENN P b p =
      (∑ j : Fin K, ∑ i : Fin m, upperGapMomentENN (P j i) (b j i) p) / (K * m : ℕ) := by rfl

/-- Definitional unfolding of `avgBlockUpperGapMoment`. -/
theorem avgBlockUpperGapMoment_def {K m : ℕ} (P : Fin K → Fin m → Measure ℝ)
    (b : Fin K → Fin m → ℝ) (p : ℝ) :
    avgBlockUpperGapMoment P b p = (avgBlockUpperGapMomentENN P b p).toReal := by rfl

/-- Exact `ℝ≥0∞` relation between `momVarianceENN (fun _ ↦ m)` and `avgBlockUpperGapMomentENN`. -/
theorem momVarianceENN_const_size_eq {K m : ℕ} [NeZero K] [NeZero m]
    (P : Fin K → Fin m → Measure ℝ) (b : Fin K → Fin m → ℝ) (p : ℝ) :
    momVarianceENN (fun _ : Fin K ↦ m) P b p =
      avgBlockUpperGapMomentENN P b p * (K : ℝ≥0∞) / (m : ℝ≥0∞) ^ (p - 1) := by
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have hpow : (m : ℝ≥0∞) ^ p = (m : ℝ≥0∞) * (m : ℝ≥0∞) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, ENNReal.rpow_add 1 (p - 1) hm0 hmt,
      ENNReal.rpow_one]
  rw [momVarianceENN_def, avgBlockUpperGapMomentENN_def, Nat.cast_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul, hpow,
    ENNReal.mul_inv (Or.inl hm0) (Or.inl hmt), ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hK_cancel : ((K : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹) * (K : ℝ≥0∞) = (m : ℝ≥0∞)⁻¹ := by
    rw [mul_comm (K : ℝ≥0∞)⁻¹ (m : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, mul_one]
  rw [mul_assoc _ ((K : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹) (K : ℝ≥0∞), hK_cancel, mul_assoc]

/-- Real equal-block variance identity: under `[NeZero K]` and `[NeZero m]`,
`momVariance (fun _ ↦ m) P b p = avgBlockUpperGapMoment P b p * K ^ p * (K * m) ^ (1 - p)`. -/
theorem momVariance_const_size_eq {K m : ℕ} [NeZero K] [NeZero m]
    (P : Fin K → Fin m → Measure ℝ) (b : Fin K → Fin m → ℝ) (p : ℝ) :
    momVariance (fun _ : Fin K ↦ m) P b p =
      avgBlockUpperGapMoment P b p * (K : ℝ) ^ p * ((K * m : ℕ) : ℝ) ^ (1 - p) := by
  rw [momVariance_def, momVarianceENN_const_size_eq P b p, ENNReal.toReal_div,
    ENNReal.toReal_mul, ← avgBlockUpperGapMoment_def, ← ENNReal.toReal_rpow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [Nat.cast_mul, Real.mul_rpow hK_pos.le hm_pos.le]
  have hKp : (K : ℝ) ^ p * (K : ℝ) ^ (1 - p) = (K : ℝ) := by
    rw [← Real.rpow_add hK_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
  have hmp : (m : ℝ) ^ (1 - p) = ((m : ℝ) ^ (p - 1))⁻¹ := by
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hm_pos.le]
  calc
    avgBlockUpperGapMoment P b p * (K : ℝ) / (m : ℝ) ^ (p - 1)
        = avgBlockUpperGapMoment P b p * (K : ℝ) * ((m : ℝ) ^ (p - 1))⁻¹ := div_eq_mul_inv _ _
    _ = avgBlockUpperGapMoment P b p *
          ((K : ℝ) ^ p * (K : ℝ) ^ (1 - p)) * (m : ℝ) ^ (1 - p) := by rw [hKp, hmp]
    _ = avgBlockUpperGapMoment P b p * (K : ℝ) ^ p *
          ((K : ℝ) ^ (1 - p) * (m : ℝ) ^ (1 - p)) := by ring

private lemma equal_block_mom_exponent_algebra {K m : ℕ} [NeZero K] [NeZero m]
    {p t Mbar : ℝ} (hp1 : 1 < p) (hMbar : 0 < Mbar) (ht : 0 < t) :
    t ^ (p / (p - 1)) / (Mbar * (K : ℝ) ^ p * ((K * m : ℕ) : ℝ) ^ (1 - p)) ^ (1 / (p - 1)) =
      ((K * m : ℕ) : ℝ) / Mbar ^ (1 / (p - 1)) * (t / (K : ℝ)) ^ (p / (p - 1)) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hn_pos : (0 : ℝ) < (K * m : ℕ) := by rw [Nat.cast_mul]; exact mul_pos hK_pos hm_pos
  have hKp_pos : 0 < (K : ℝ) ^ p := Real.rpow_pos_of_pos hK_pos _
  have hnp_pos : 0 < ((K * m : ℕ) : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.mul_rpow (mul_pos hMbar hKp_pos).le hnp_pos.le,
    Real.mul_rpow hMbar.le hKp_pos.le,
    ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hn_pos.le,
    show p * (1 / (p - 1)) = p / (p - 1) by ring,
    show (1 - p) * (1 / (p - 1)) = -1 by field_simp; ring,
    Real.rpow_neg_one, Real.div_rpow ht.le hK_pos.le]
  have hMpow_ne : Mbar ^ (1 / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hMbar _).ne'
  have hKpow_ne : (K : ℝ) ^ (p / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
  have hn_ne : ((K * m : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  field_simp

/-- **Equal-block-size non-i.i.d. MoM exponential tail bound around its expectation,
product-measure form**: under `[NeZero K]`, `[NeZero m]`, `1 < p ≤ 2`, `z ≤ b j i` a.e., and
`0 < avgBlockUpperGapMomentENN P b p < ⊤`, for every `t > 0`,
`ℙ(medianOfMeans X - 𝔼[medianOfMeans X] ≥ t) ≤
  exp (-(p - 1) / p * ((K * m) / avgBlockUpperGapMoment P b p ^ (1 / (p - 1)) *
    (t / K) ^ (p / (p - 1))))`. -/
theorem probReal_medianOfMeans_sub_integral_ge_le_exp {K m : ℕ} [NeZero K] [NeZero m]
    {P : Fin K → Fin m → Measure ℝ} [∀ j i, IsProbabilityMeasure (P j i)]
    {b : Fin K → Fin m → ℝ} (hb : ∀ j i, ∀ᵐ z ∂(P j i), z ≤ b j i)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < avgBlockUpperGapMomentENN P b p)
    (hM_top : avgBlockUpperGapMomentENN P b p < ⊤) {t : ℝ} (ht : 0 < t) :
    ((Measure.pi fun j : Fin K ↦ Measure.pi (P j))
      {x | t ≤ medianOfMeans x -
        ∫ y, medianOfMeans y ∂(Measure.pi fun j : Fin K ↦ Measure.pi (P j))}).toReal ≤
      Real.exp (-(p - 1) / p *
        (((K * m : ℕ) : ℝ) / avgBlockUpperGapMoment P b p ^ (1 / (p - 1)) *
          (t / (K : ℝ)) ^ (p / (p - 1)))) := by
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKt : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  have hmp_pos : 0 < (m : ℝ≥0∞) ^ (p - 1) := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hm0) hmt
  have hmp_top : (m : ℝ≥0∞) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hmt
  have hV_pos : 0 < momVarianceENN (fun _ : Fin K ↦ m) P b p := by
    rw [momVarianceENN_const_size_eq P b p]
    exact ENNReal.div_pos (ENNReal.mul_pos hM_pos.ne' hK0).ne' hmp_top
  have hV_top : momVarianceENN (fun _ : Fin K ↦ m) P b p < ⊤ := by
    rw [momVarianceENN_const_size_eq P b p]
    exact ENNReal.div_lt_top (ENNReal.mul_ne_top hM_top.ne hKt) hmp_pos.ne'
  have hbound := probReal_blockMoM_sub_integral_ge_le_exp (m := fun _ : Fin K ↦ m)
    hb hp1 hp2 hV_pos hV_top ht
  simp only [blockMoM_const_size] at hbound
  refine hbound.trans_eq ?_
  have hM_real_pos : 0 < avgBlockUpperGapMoment P b p := by
    rw [avgBlockUpperGapMoment_def]; exact ENNReal.toReal_pos hM_pos.ne' hM_top.ne
  rw [momVariance_const_size_eq P b p, equal_block_mom_exponent_algebra hp1 hM_real_pos ht]

/-- **Equal-block-size non-i.i.d. MoM exponential tail bound around its expectation,
random-variable form**: for mutually independent observations `X : Fin K → Fin m → Ω → ℝ`. -/
theorem probReal_map_medianOfMeans_sub_integral_ge_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K m : ℕ} [NeZero K] [NeZero m] {X : Fin K → Fin m → Ω → ℝ}
    (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (Function.uncurry X) μ)
    {b : Fin K → Fin m → ℝ} (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ≤ b j i)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < avgBlockUpperGapMomentENN (fun j i ↦ μ.map (X j i)) b p)
    (hM_top : avgBlockUpperGapMomentENN (fun j i ↦ μ.map (X j i)) b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | t ≤ medianOfMeans (fun j i ↦ X j i ω) -
        ∫ ω', medianOfMeans (fun j i ↦ X j i ω') ∂μ}).toReal ≤
      Real.exp (-(p - 1) / p * (((K * m : ℕ) : ℝ) /
        avgBlockUpperGapMoment (fun j i ↦ μ.map (X j i)) b p ^ (1 / (p - 1)) *
          (t / (K : ℝ)) ^ (p / (p - 1)))) := by
  obtain ⟨hP_prob, hb_map⟩ := blockArray_map_marginals (m := fun _ : Fin K ↦ m) hX_meas hb
  have hsig_indep : ProbabilityTheory.iIndepFun
      (fun q : (j : Fin K) × Fin m ↦ X q.1 q.2) μ :=
    hX_indep.precomp (Equiv.sigmaEquivProd (Fin K) (Fin m)).injective
  change (μ {ω | medianOfMeans (fun j i ↦ X j i ω) -
    ∫ ω', medianOfMeans (fun j i ↦ X j i ω') ∂μ ∈ Ici t}).toReal ≤ _
  rw [measure_blockArray_centered_eq (m := fun _ : Fin K ↦ m) hX_meas hsig_indep
    measurable_medianOfMeans measurableSet_Ici]
  exact probReal_medianOfMeans_sub_integral_ge_le_exp hb_map hp1 hp2 hM_pos hM_top ht

end EqualBlockMoM

/-! ### Exact Median Majority Identity, Binary KL Chernoff Bound, and Population Concentration -/

section PopulationMeanConcentration

/-- **Exact odd-sample median threshold characterization**: when `Odd K`,
`c ≤ centralSampleMedian y` holds if and only if at least `(K + 1) / 2` coordinates `j : Fin K`
satisfy `c ≤ y j`. -/
theorem le_centralSampleMedian_iff_card_ge {K : ℕ} [NeZero K] (hK_odd : Odd K)
    (y : Fin K → ℝ) (c : ℝ) :
    c ≤ centralSampleMedian y ↔
      (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ c ≤ y j).card := by
  rcases hK_odd with ⟨r, rfl⟩
  rw [centralSampleMedian_two_mul_add_one r y, ← not_lt, TauCeti.orderStatistic_lt_iff]
  have hcompl :
      (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ c ≤ y j).card +
        (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ y j < c).card = 2 * r + 1 := by
    have hnot : (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ y j < c) =
        Finset.univ.filter fun j : Fin (2 * r + 1) ↦ ¬ c ≤ y j := by
      ext j; simp [not_le]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * r + 1)))) (p := fun j ↦ c ≤ y j)
  change ¬ (r < (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ y j < c).card) ↔ _
  omega

/-- Event-level majority identity for `ProbabilityTheory.medianOfMeans` when `Odd K`:
`{x | t ≤ medianOfMeans x - μ₀} = {x | (K + 1) / 2 ≤ #{j | t ≤ sampleMean (x j) - μ₀}}`. -/
theorem setOf_le_medianOfMeans_sub_eq_card_ge {K m : ℕ} [NeZero K] (hK_odd : Odd K)
    (μ₀ t : ℝ) :
    {x : Fin K → Fin m → ℝ | t ≤ medianOfMeans x - μ₀} =
      {x : Fin K → Fin m → ℝ |
        (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ t ≤ sampleMean (x j) - μ₀).card} := by
  ext x; simp only [mem_ofPred_eq, medianOfMeans_apply]
  rw [show (t ≤ centralSampleMedian (fun j ↦ sampleMean (x j)) - μ₀) ↔
      (μ₀ + t ≤ centralSampleMedian (fun j ↦ sampleMean (x j))) by
    constructor <;> intro h <;> linarith, le_centralSampleMedian_iff_card_ge hK_odd]
  rw [show (Finset.univ.filter fun j : Fin K ↦ μ₀ + t ≤ sampleMean (x j)) =
      Finset.univ.filter fun j : Fin K ↦ t ≤ sampleMean (x j) - μ₀ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linarith]

/-- Exact subset-union decomposition of the MoM exceedance event when `Odd K`:
`{x | t ≤ medianOfMeans x - μ₀} = ⋃_{S : |S| = (K + 1)/2} ⋂_{j ∈ S} {x | t ≤ Y_j - μ₀}`. -/
theorem setOf_le_medianOfMeans_sub_eq_biUnion {K m : ℕ} [NeZero K] (hK_odd : Odd K)
    (μ₀ t : ℝ) :
    {x : Fin K → Fin m → ℝ | t ≤ medianOfMeans x - μ₀} =
      ⋃ s ∈ (Finset.univ : Finset (Fin K)).powersetCard ((K + 1) / 2),
        ⋂ j ∈ s, {x : Fin K → Fin m → ℝ | t ≤ sampleMean (x j) - μ₀} := by
  rw [setOf_le_medianOfMeans_sub_eq_card_ge hK_odd]
  ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
  constructor
  · intro hcard
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩,
      fun j hj ↦ (Finset.mem_filter.mp (hs_sub hj)).2⟩
  · rintro ⟨s, hs_mem, hs_all⟩
    rw [← (Finset.mem_powersetCard.mp hs_mem).2]
    exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs_all j hj⟩

/-- Probability-level majority identity for `medianOfMeans` under any measure `μ` when `Odd K`. -/
theorem probReal_medianOfMeans_sub_ge_eq_card_ge {K m : ℕ} [NeZero K] (hK_odd : Odd K)
    (μ : Measure (Fin K → Fin m → ℝ)) (μ₀ t : ℝ) :
    (μ {x | t ≤ medianOfMeans x - μ₀}).toReal =
      (μ {x | (K + 1) / 2 ≤
        (Finset.univ.filter fun j : Fin K ↦ t ≤ sampleMean (x j) - μ₀).card}).toReal := by
  rw [setOf_le_medianOfMeans_sub_eq_card_ge hK_odd]

/-- Single-block empirical-mean tail upper bound `\overline{q}_t`:
`exp (-(p - 1) / p * (m * t ^ (p / (p - 1)) / Mp ^ (1 / (p - 1))))`. -/
noncomputable def momBlockTailBound (Mp p : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(p - 1) / p * ((m : ℝ) * t ^ (p / (p - 1)) / Mp ^ (1 / (p - 1))))

/-- Definitional unfolding of `momBlockTailBound`. -/
theorem momBlockTailBound_def (Mp p : ℝ) (m : ℕ) (t : ℝ) :
    momBlockTailBound Mp p m t =
      Real.exp (-(p - 1) / p * ((m : ℝ) * t ^ (p / (p - 1)) / Mp ^ (1 / (p - 1)))) := by rfl

/-- Strict positivity of `momBlockTailBound`. -/
theorem momBlockTailBound_pos (Mp p : ℝ) (m : ℕ) (t : ℝ) :
    0 < momBlockTailBound Mp p m t :=
  Real.exp_pos _

/-- For `1 ≤ p`, `0 ≤ Mp`, and `0 ≤ t`, `momBlockTailBound Mp p m t ≤ 1`. -/
theorem momBlockTailBound_le_one {Mp p : ℝ} (hMp : 0 ≤ Mp) (hp1 : 1 ≤ p) (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    momBlockTailBound Mp p m t ≤ 1 := by
  rw [momBlockTailBound_def, Real.exp_le_one_iff]
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hneg : -(p - 1) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp0.le
  have hrhs_nn : 0 ≤ (m : ℝ) * t ^ (p / (p - 1)) / Mp ^ (1 / (p - 1)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.rpow_nonneg ht _)) (Real.rpow_nonneg hMp _)
  exact mul_nonpos_of_nonpos_of_nonneg hneg hrhs_nn

/-- Bundled `unitInterval` element `((K : ℝ) + 1) / (2 * K)` for the majority block fraction
(`K ≥ 1`). -/
noncomputable def momMajorityShare (K : ℕ) [NeZero K] : unitInterval :=
  ⟨((K : ℝ) + 1) / (2 * (K : ℝ)), by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith⟩

/-- Real coercion of `momMajorityShare K`. -/
@[simp]
theorem coe_momMajorityShare (K : ℕ) [NeZero K] :
    (momMajorityShare K : ℝ) = ((K : ℝ) + 1) / (2 * (K : ℝ)) := by rfl

/-- Bundled `unitInterval` element `momBlockTailBound Mp p m t` for `0 ≤ Mp`, `1 ≤ p`, `0 ≤ t`. -/
noncomputable def momBlockTailUnit {Mp p : ℝ} (hMp : 0 ≤ Mp) (hp1 : 1 ≤ p) (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : unitInterval :=
  ⟨momBlockTailBound Mp p m t,
    ⟨(momBlockTailBound_pos Mp p m t).le, momBlockTailBound_le_one hMp hp1 m ht⟩⟩

/-- Real coercion of `momBlockTailUnit`. -/
@[simp]
theorem coe_momBlockTailUnit {Mp p : ℝ} (hMp : 0 ≤ Mp) (hp1 : 1 ≤ p) (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (momBlockTailUnit hMp hp1 m ht : ℝ) = momBlockTailBound Mp p m t := by rfl

private lemma measure_iid_blockArray_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K m : ℕ} [NeZero K] [NeZero m] {X : Fin K → Fin m → Ω → ℝ}
    (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (Function.uncurry X) μ)
    {ν : Measure ℝ} (hX_ident : ∀ j i, μ.map (X j i) = ν)
    {S : Set (Fin K → Fin m → ℝ)} (hS : MeasurableSet S) :
    IsProbabilityMeasure ν ∧
      μ ((fun ω j i ↦ X j i ω) ⁻¹' S) =
        (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν) S := by
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [← hX_ident 0 0, Measure.map_apply_of_aemeasurable (hX_meas 0 0).aemeasurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsig_indep : ProbabilityTheory.iIndepFun
      (fun q : (j : Fin K) × Fin m ↦ X q.1 q.2) μ :=
    hX_indep.precomp (Equiv.sigmaEquivProd (Fin K) (Fin m)).injective
  let Xarr : Ω → (Fin K → Fin m → ℝ) := fun ω j i ↦ X j i ω
  have hXarr_meas : Measurable Xarr :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ hX_meas j i
  have hmap_eq : μ.map Xarr = Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν := by
    rw [map_blockArray_eq_pi_pi (m := fun _ : Fin K ↦ m) hX_meas hsig_indep]
    congr 1; funext j; congr 1; funext i; exact hX_ident j i
  exact ⟨hν_prob, by rw [← Measure.map_apply hXarr_meas hS, hmap_eq]⟩

/-- **MoM indicator Chernoff bound**: for i.i.d. observations with law `ν` (`z ≤ b` a.e.,
`0 < upperGapMomentENN ν b p < ⊤`, `1 < p ≤ 2`), odd `K`, `[NeZero m]`, `t > 0`, and any `λ > 0`,
`ℙ(medianOfMeans X - ∫ z, z ∂ν ≥ t) ≤
  exp (K * (-λ * ((K + 1) / (2 * K)) + log (1 - q̄_t + q̄_t * exp λ)))`. -/
theorem probReal_medianOfMeans_iid_sub_ge_le_exp_chernoff
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t) {lam : ℝ} (hlam : 0 < lam) :
    let qbar := momBlockTailBound (upperGapMoment ν b p) p m t
    ((Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν)
      {x | t ≤ medianOfMeans x - ∫ z, z ∂ν}).toReal ≤
      Real.exp ((K : ℝ) * (-lam * (((K : ℝ) + 1) / (2 * (K : ℝ))) +
        Real.log (1 - qbar + qbar * Real.exp lam))) := by
  intro qbar
  let Pblock : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  let μP : Measure (Fin K → Fin m → ℝ) := Measure.pi fun _ : Fin K ↦ Pblock
  let μ₀ : ℝ := ∫ z, z ∂ν
  let B : Set (Fin m → ℝ) := {w | t ≤ sampleMean w - μ₀}
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_sampleMean_fin.sub measurable_const)
  have hB_prob : (Pblock B).toReal ≤ qbar :=
    probReal_sampleMean_iid_sub_integral_ge_le_exp hb hp1 hp2 hM_pos hM_top ht
  have hq_pos : 0 < qbar := momBlockTailBound_pos _ _ _ _
  have hq_le1 : qbar ≤ 1 :=
    momBlockTailBound_le_one (upperGapMoment_nonneg ν b p) hp1.le m ht.le
  have h1q_pos : 0 < 1 - qbar + qbar * Real.exp lam := by nlinarith [Real.exp_pos lam]
  let g : (Fin m → ℝ) → ℝ := fun w ↦ Real.exp (lam * B.indicator (fun _ ↦ (1 : ℝ)) w)
  have hg_eq : g = fun w ↦ 1 + (Real.exp lam - 1) * B.indicator (fun _ ↦ (1 : ℝ)) w :=
    funext fun w ↦ by by_cases hw : w ∈ B <;> simp [g, hw]
  have hg_int : Integrable g Pblock := by
    rw [hg_eq]
    exact (integrable_const 1).add (((integrable_const (1 : ℝ)).indicator hB_meas).const_mul _)
  have hg_mgf : ∫ w, g w ∂Pblock ≤ 1 - qbar + qbar * Real.exp lam := by
    have hint_val : ∫ w, g w ∂Pblock = 1 + (Real.exp lam - 1) * (Pblock B).toReal := by
      rw [hg_eq, integral_add (integrable_const 1)
          (((integrable_const (1 : ℝ)).indicator hB_meas).const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_indicator_const _ hB_meas, Measure.real, smul_eq_mul, mul_one]
    rw [hint_val]; nlinarith [sub_nonneg.mpr (Real.one_le_exp hlam.le)]
  let E : Set (Fin K → Fin m → ℝ) := {x | t ≤ medianOfMeans x - μ₀}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_medianOfMeans.sub measurable_const)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hhalf_eq : (((K + 1) / 2 : ℕ) : ℝ) = (K : ℝ) * (((K : ℝ) + 1) / (2 * (K : ℝ))) := by
    rcases hK_odd with ⟨r, hr⟩
    rw [show (K + 1) / 2 = r + 1 by omega]
    have hKr : (K : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
    push_cast; field_simp [hK_pos.ne']; linarith
  have hind_le : ∀ x : Fin K → Fin m → ℝ,
      E.indicator (fun _ ↦ Real.exp (lam * ((K : ℝ) * (((K : ℝ) + 1) / (2 * (K : ℝ)))))) x ≤
        ∏ j : Fin K, g (x j) := fun x ↦ by
    by_cases hx : x ∈ E
    · simp only [hx, indicator_of_mem]
      have hx' : (K + 1) / 2 ≤
          (Finset.univ.filter fun j : Fin K ↦ t ≤ sampleMean (x j) - μ₀).card := by
        have hm := hx; dsimp only [E] at hm
        rwa [setOf_le_medianOfMeans_sub_eq_card_ge hK_odd] at hm
      have hcard_sum : ((Finset.univ.filter fun j : Fin K ↦ t ≤ sampleMean (x j) - μ₀).card : ℝ) =
          ∑ j : Fin K, B.indicator (fun _ ↦ (1 : ℝ)) (x j) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj'
        · rw [Nat.cast_one, indicator_of_mem hj']
        · rw [Nat.cast_zero, indicator_of_notMem hj']
      have hsum_ge : (K : ℝ) * (((K : ℝ) + 1) / (2 * (K : ℝ))) ≤
          ∑ j : Fin K, B.indicator (fun _ ↦ (1 : ℝ)) (x j) := by
        rw [← hhalf_eq, ← hcard_sum]; exact_mod_cast hx'
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_ge hlam.le)).trans_eq
        (by rw [Finset.mul_sum, Real.exp_sum])
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hmarkov : Real.exp (lam * ((K : ℝ) * (((K : ℝ) + 1) / (2 * (K : ℝ))))) * (μP E).toReal ≤
      (1 - qbar + qbar * Real.exp lam) ^ K := by
    calc
      Real.exp (lam * ((K : ℝ) * (((K : ℝ) + 1) / (2 * (K : ℝ))))) * (μP E).toReal
          = ∫ x, E.indicator (fun _ ↦
              Real.exp (lam * ((K : ℝ) * (((K : ℝ) + 1) / (2 * (K : ℝ)))))) x ∂μP := by
        rw [integral_indicator_const _ hE_meas, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, (∏ j : Fin K, g (x j)) ∂μP :=
        integral_mono ((integrable_const _).indicator hE_meas)
          (Integrable.fintype_prod fun _ ↦ hg_int) hind_le
      _ = (∫ w, g w ∂Pblock) ^ K := by
        simpa [μP, Fintype.card_fin] using integral_fintype_prod_eq_pow (ι := Fin K) g
      _ ≤ (1 - qbar + qbar * Real.exp lam) ^ K :=
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hg_mgf K
  have hrhs_eq : Real.exp (-(lam * ((K : ℝ) * (((K : ℝ) + 1) / (2 * (K : ℝ)))))) *
      (1 - qbar + qbar * Real.exp lam) ^ K =
      Real.exp ((K : ℝ) * (-lam * (((K : ℝ) + 1) / (2 * (K : ℝ))) +
        Real.log (1 - qbar + qbar * Real.exp lam))) := by
    rw [show (1 - qbar + qbar * Real.exp lam) ^ K =
        Real.exp ((K : ℝ) * Real.log (1 - qbar + qbar * Real.exp lam)) by
      rw [Real.exp_nat_mul, Real.exp_log h1q_pos], ← Real.exp_add]
    congr 1; ring
  rw [← hrhs_eq, Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hmarkov

/-- **Binary relative-entropy MoM tail bound**: for odd `K ≥ 3`, `[NeZero m]`, i.i.d. observations
with law `ν` (`z ≤ b` a.e., `0 < upperGapMomentENN ν b p < ⊤`, `1 < p ≤ 2`), and any `t > 0`
satisfying `momBlockTailBound Mp p m t < (K + 1) / (2 * K)`,
`ℙ(medianOfMeans X - ∫ z, z ∂ν ≥ t) ≤ exp (-K * (binaryKL ((K + 1) / (2 * K)) q̄_t).toReal)`. -/
theorem probReal_medianOfMeans_iid_sub_ge_le_exp_binaryKL
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) (hK3 : 3 ≤ K) [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t)
    (hq_lt : momBlockTailBound (upperGapMoment ν b p) p m t <
      ((K : ℝ) + 1) / (2 * (K : ℝ))) :
    ((Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν)
      {x | t ≤ medianOfMeans x - ∫ z, z ∂ν}).toReal ≤
      Real.exp (-(K : ℝ) * (InformationTheory.binaryKL (momMajorityShare K)
        (momBlockTailUnit (upperGapMoment_nonneg ν b p) hp1.le m ht.le)).toReal) := by
  let α : ℝ := ((K : ℝ) + 1) / (2 * (K : ℝ))
  let qbar : ℝ := momBlockTailBound (upperGapMoment ν b p) p m t
  have hK3r : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by dsimp [α]; rw [div_lt_one (by linarith)]; linarith
  have hq_pos : 0 < qbar := momBlockTailBound_pos _ _ _ _
  have hq_lt1 : qbar < 1 := hq_lt.trans hα_lt1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have h1q_pos : 0 < 1 - qbar := sub_pos.mpr hq_lt1
  let ratio : ℝ := α * (1 - qbar) / (qbar * (1 - α))
  have hratio_gt1 : 1 < ratio := by
    dsimp [ratio]; rw [one_lt_div (mul_pos hq_pos h1α_pos)]; nlinarith [hq_lt]
  let lam : ℝ := Real.log ratio
  refine (probReal_medianOfMeans_iid_sub_ge_le_exp_chernoff hK_odd hb hp1 hp2 hM_pos hM_top
    ht (Real.log_pos hratio_gt1)).trans_eq ?_
  congr 1
  have h1q_lam : 1 - qbar + qbar * Real.exp lam = (1 - qbar) / (1 - α) := by
    rw [Real.exp_log (lt_trans zero_lt_one hratio_gt1)]; dsimp [ratio]
    field_simp [hq_pos.ne', h1α_pos.ne']; ring
  let αu := momMajorityShare K
  let qu := momBlockTailUnit (upperGapMoment_nonneg ν b p) hp1.le m ht.le
  have hkl_eq := InformationTheory.binaryKL_of_pos_of_lt_one αu (q := qu)
    (show (0 : unitInterval) < qu from hq_pos) (show qu < (1 : unitInterval) from hq_lt1)
  have hpinsker := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL αu qu
  rw [hkl_eq] at hpinsker
  have hkl_real_nn : 0 ≤ (αu : ℝ) * Real.log ((αu : ℝ) / qu) +
      (1 - (αu : ℝ)) * Real.log ((1 - (αu : ℝ)) / (1 - qu)) := by
    have hpos_lhs : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * ((αu : ℝ) - qu) ^ 2) := by
      rw [ENNReal.ofReal_pos]
      have hne : (αu : ℝ) - (qu : ℝ) ≠ 0 := by
        dsimp only [αu, qu]; rw [coe_momMajorityShare, coe_momBlockTailUnit]; linarith [hq_lt]
      positivity
    exact (ENNReal.ofReal_pos.mp (lt_of_lt_of_le hpos_lhs hpinsker)).le
  have hkl_toReal : (InformationTheory.binaryKL αu qu).toReal =
      α * Real.log (α / qbar) + (1 - α) * Real.log ((1 - α) / (1 - qbar)) := by
    rw [hkl_eq, ENNReal.toReal_ofReal hkl_real_nn]; simp [αu, qu, α, qbar]
  have hlam_alg : -lam * α + Real.log (1 - qbar + qbar * Real.exp lam) =
      -(α * Real.log (α / qbar) + (1 - α) * Real.log ((1 - α) / (1 - qbar))) := by
    rw [h1q_lam]; dsimp [lam, ratio]
    rw [Real.log_div (mul_pos hα_pos h1q_pos).ne' (mul_pos hq_pos h1α_pos).ne',
      Real.log_mul hα_pos.ne' h1q_pos.ne', Real.log_mul hq_pos.ne' h1α_pos.ne',
      Real.log_div h1q_pos.ne' h1α_pos.ne', Real.log_div hα_pos.ne' hq_pos.ne',
      Real.log_div h1α_pos.ne' h1q_pos.ne']
    ring
  change (K : ℝ) * (-lam * α + Real.log (1 - qbar + qbar * Real.exp lam)) = _
  rw [hlam_alg, hkl_toReal]; ring

/-- Closed-form evaluation `binaryKL (1 / 2) (1 / 4) = ENNReal.ofReal (log (2 / √3))`. -/
theorem binaryKL_half_quarter :
    InformationTheory.binaryKL ⟨1 / 2, by norm_num⟩ ⟨1 / 4, by norm_num⟩ =
      ENNReal.ofReal (Real.log (2 / Real.sqrt 3)) := by
  rw [InformationTheory.binaryKL_of_pos_of_lt_one ⟨1 / 2, by norm_num⟩
    (q := ⟨1 / 4, by norm_num⟩) (by norm_num) (by norm_num)]
  congr 1
  change (1 / 2 : ℝ) * Real.log ((1 / 2) / (1 / 4)) +
    (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - 1 / 4)) = Real.log (2 / Real.sqrt 3)
  rw [show ((1 / 2 : ℝ) / (1 / 4)) = 2 by norm_num,
    show ((1 - 1 / 2 : ℝ) / (1 - 1 / 4)) = 2 / 3 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← mul_add, ← Real.log_mul (by norm_num) (by norm_num),
    show (2 : ℝ) * (2 / 3) = 4 / 3 by norm_num,
    ← show (2 / Real.sqrt 3) ^ 2 = (4 / 3 : ℝ) by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
    Real.log_pow]
  push_cast; ring

/-- Monotonicity of `u ↦ binaryKL u (1 / 4)` on `[1 / 2, 1]`: for `u : unitInterval` with
`1 / 2 ≤ u`, `binaryKL (1 / 2) (1 / 4) ≤ binaryKL u (1 / 4)`. -/
theorem binaryKL_quarter_mono {u : unitInterval} (hu : (1 / 2 : ℝ) ≤ (u : ℝ)) :
    InformationTheory.binaryKL ⟨1 / 2, by norm_num⟩ ⟨1 / 4, by norm_num⟩ ≤
      InformationTheory.binaryKL u ⟨1 / 4, by norm_num⟩ := by
  rcases eq_or_lt_of_le (show (u : ℝ) ≤ 1 from u.2.2) with hu1 | hu_lt1
  · rw [show u = 1 from Subtype.ext hu1, InformationTheory.binaryKL_one_left (by norm_num),
      binaryKL_half_quarter]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -Real.log ((⟨1 / 4, by norm_num⟩ : unitInterval) : ℝ) = Real.log 4 by
      change -Real.log (1 / 4) = Real.log 4; rw [one_div, Real.log_inv, neg_neg]]
    refine Real.log_le_log (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) ?_
    have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hsqrt3_gt1.le]
  · rcases eq_or_lt_of_le hu with hu_half | hu_gt
    · rw [show u = ⟨1 / 2, by norm_num⟩ from Subtype.ext hu_half.symm]
    · rw [InformationTheory.binaryKL_of_pos_of_lt_one ⟨1 / 2, by norm_num⟩
          (by norm_num) (by norm_num),
        InformationTheory.binaryKL_of_pos_of_lt_one u (by norm_num) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      let φ : ℝ → ℝ := fun x ↦
        x * Real.log (x / (1 / 4)) + (1 - x) * Real.log ((1 - x) / (1 - 1 / 4))
      let φ' : ℝ → ℝ := fun x ↦ Real.log (3 * x / (1 - x))
      change φ (1 / 2) ≤ φ (u : ℝ)
      have hcont : ContinuousOn φ (Icc (1 / 2) (u : ℝ)) :=
        (continuousOn_id.mul (ContinuousOn.log (continuousOn_id.div_const _)
          fun x hx ↦ div_ne_zero (by dsimp only [id]; linarith [hx.1]) (by norm_num))).add
          ((continuousOn_const.sub continuousOn_id).mul
            (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const _)
              fun x hx ↦ div_ne_zero (by linarith [hx.2, hu_lt1]) (by norm_num)))
      have hderiv : ∀ x ∈ Ioo (1 / 2) (u : ℝ), HasDerivAt φ (φ' x) x := fun x hx ↦ by
        have hx_pos : 0 < x := by linarith [hx.1]
        have h1x_pos : 0 < 1 - x := by linarith [hx.2, hu_lt1]
        have hq1 : HasDerivAt (fun t : ℝ ↦ t / (1 / 4)) (1 / (1 / 4)) x :=
          (hasDerivAt_id x).div_const (1 / 4)
        have h1 := (hasDerivAt_id x).mul ((Real.hasDerivAt_log (x := x / (1 / 4))
          (div_ne_zero hx_pos.ne' (by norm_num))).comp x hq1)
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hq2 : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - 1 / 4)) ((0 - 1) / (1 - 1 / 4)) x :=
          hsub.div_const (1 - 1 / 4)
        have h2 := hsub.mul ((Real.hasDerivAt_log (x := (1 - x) / (1 - 1 / 4))
          (div_ne_zero h1x_pos.ne' (by norm_num))).comp x hq2)
        refine (h1.add h2).congr_deriv ?_
        dsimp only [id, φ', Function.comp_apply]
        rw [show x / (1 / 4 : ℝ) = 4 * x by ring,
          show (1 - x) / (1 - 1 / 4 : ℝ) = 4 * (1 - x) / 3 by ring,
          show 1 * Real.log (4 * x) + x * ((4 * x)⁻¹ * (1 / (1 / 4))) +
              ((0 - 1) * Real.log (4 * (1 - x) / 3) +
                (1 - x) * ((4 * (1 - x) / 3)⁻¹ * ((0 - 1) / (1 - 1 / 4)))) =
              Real.log (4 * x) - Real.log (4 * (1 - x) / 3) by
            field_simp [hx_pos.ne', h1x_pos.ne']; ring,
          ← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [h1x_pos.ne']
      obtain ⟨c, ⟨hc_gt, hc_lt⟩, hc_slope⟩ :=
        exists_hasDerivAt_eq_slope φ φ' hu_gt hcont hderiv
      have hc1 : 0 < 1 - c := by linarith [hc_lt, hu_lt1]
      have hφ'_pos : 0 < φ' c := Real.log_pos ((one_lt_div hc1).mpr (by linarith))
      rw [eq_div_iff (sub_pos.mpr hu_gt).ne'] at hc_slope
      nlinarith [sub_pos.mpr hu_gt]

/-- **Sub-Gaussian-block MoM tail bound `(√3 / 2) ^ K` at `ρ = 1 / 4`**: for odd `K ≥ 3`,
`[NeZero m]`, and i.i.d. observations with law `ν` (`z ≤ b` a.e.,
`0 < upperGapMomentENN ν b p < ⊤`, `1 < p ≤ 2`),
`ℙ(medianOfMeans X - ∫ z, z ∂ν ≥
  Mp ^ (1 / p) * ((p * log 4 / (p - 1)) * (K / (K * m))) ^ ((p - 1) / p)) ≤ (√3 / 2) ^ K`. -/
theorem probReal_medianOfMeans_iid_sub_ge_le_sqrt_three_div_two_pow
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) (hK3 : 3 ≤ K) [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤) :
    let Mp := upperGapMoment ν b p
    let tstar := Mp ^ (1 / p) *
      (p * Real.log 4 / (p - 1) * ((K : ℝ) / ((K * m : ℕ) : ℝ))) ^ ((p - 1) / p)
    ((Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν)
      {x | tstar ≤ medianOfMeans x - ∫ z, z ∂ν}).toReal ≤
      (Real.sqrt 3 / 2) ^ K := by
  intro Mp tstar
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hMp_pos : 0 < Mp := by
    rw [show Mp = (upperGapMomentENN ν b p).toReal from upperGapMoment_def ν b p]
    exact ENNReal.toReal_pos hM_pos.ne' hM_top.ne
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hratio_eq : (K : ℝ) / ((K * m : ℕ) : ℝ) = 1 / (m : ℝ) := by
    rw [Nat.cast_mul]; field_simp [hK_pos.ne']
  have hA_pos : 0 < p * Real.log 4 / (p - 1) * ((K : ℝ) / ((K * m : ℕ) : ℝ)) := by
    rw [hratio_eq]; positivity
  have htstar_pos : 0 < tstar :=
    mul_pos (Real.rpow_pos_of_pos hMp_pos _) (Real.rpow_pos_of_pos hA_pos _)
  have hq_eq : momBlockTailBound Mp p m tstar = 1 / 4 := by
    rw [momBlockTailBound_def]
    have ht_pow : tstar ^ (p / (p - 1)) =
        Mp ^ (1 / (p - 1)) * (p * Real.log 4 / (p - 1) * (1 / (m : ℝ))) := by
      dsimp only [tstar]; rw [hratio_eq] at hA_pos ⊢
      rw [Real.mul_rpow (Real.rpow_nonneg hMp_pos.le _) (Real.rpow_nonneg hA_pos.le _),
        ← Real.rpow_mul hMp_pos.le, ← Real.rpow_mul hA_pos.le,
        show 1 / p * (p / (p - 1)) = 1 / (p - 1) by field_simp,
        show (p - 1) / p * (p / (p - 1)) = 1 by field_simp, Real.rpow_one]
    have harg : -(p - 1) / p * ((m : ℝ) * tstar ^ (p / (p - 1)) / Mp ^ (1 / (p - 1))) =
        Real.log (1 / 4) := by
      rw [ht_pow, one_div (4 : ℝ), Real.log_inv]
      field_simp [(Real.rpow_pos_of_pos hMp_pos _).ne', hm_pos.ne', hp0.ne', hp_sub.ne']
    rw [harg, Real.exp_log (by norm_num)]
  have hα_gt_half : (1 / 2 : ℝ) < ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hq_lt : momBlockTailBound Mp p m tstar < ((K : ℝ) + 1) / (2 * (K : ℝ)) := by
    rw [hq_eq]; linarith
  refine (probReal_medianOfMeans_iid_sub_ge_le_exp_binaryKL hK_odd hK3 hb hp1 hp2 hM_pos hM_top
    htstar_pos hq_lt).trans ?_
  have hkl_mono := binaryKL_quarter_mono (u := momMajorityShare K) (by
    rw [coe_momMajorityShare]; exact hα_gt_half.le)
  rw [binaryKL_half_quarter] at hkl_mono
  have hkl_toReal_ge : Real.log (2 / Real.sqrt 3) ≤
      (InformationTheory.binaryKL (momMajorityShare K)
        (momBlockTailUnit (upperGapMoment_nonneg ν b p) hp1.le m htstar_pos.le)).toReal := by
    rw [show momBlockTailUnit (upperGapMoment_nonneg ν b p) hp1.le m htstar_pos.le =
      (⟨1 / 4, by norm_num⟩ : unitInterval) from Subtype.ext hq_eq]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ (by norm_num) (by norm_num))).mp
      hkl_mono
  have hexp_le : Real.exp (-(K : ℝ) * (InformationTheory.binaryKL (momMajorityShare K)
        (momBlockTailUnit (upperGapMoment_nonneg ν b p) hp1.le m htstar_pos.le)).toReal) ≤
      Real.exp (-(K : ℝ) * Real.log (2 / Real.sqrt 3)) :=
    Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) K])
  refine hexp_le.trans_eq ?_
  have hinv_log : -Real.log (2 / Real.sqrt 3) = Real.log (Real.sqrt 3 / 2) := by
    rw [← Real.log_inv, inv_div]
  rw [show -(K : ℝ) * Real.log (2 / Real.sqrt 3) = (K : ℝ) * Real.log (Real.sqrt 3 / 2) by
      calc -(K : ℝ) * Real.log (2 / Real.sqrt 3)
          = (K : ℝ) * (-Real.log (2 / Real.sqrt 3)) := by ring
        _ = (K : ℝ) * Real.log (Real.sqrt 3 / 2) := by rw [hinv_log],
    Real.exp_nat_mul, Real.exp_log (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))]

/-- Exact threshold equivalence for `momBlockTailBound Mp p m t < (K + 1) / (2 * K)` (`t > 0`,
`K ≥ 3`, `[NeZero m]`, `1 < p`, `0 < Mp`). -/
theorem momBlockTailBound_lt_majority_iff {K m : ℕ} (hK3 : 3 ≤ K) [NeZero m]
    {Mp p t : ℝ} (hp1 : 1 < p) (hMp : 0 < Mp) (ht : 0 < t) :
    momBlockTailBound Mp p m t < ((K : ℝ) + 1) / (2 * (K : ℝ)) ↔
      (p / (p - 1)) ^ ((p - 1) / p) * Mp ^ (1 / p) *
        (1 / (m : ℝ) * Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1))) ^ ((p - 1) / p) < t := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hK3r : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hα_pos : 0 < ((K : ℝ) + 1) / (2 * (K : ℝ)) := by positivity
  have hlog_pos : 0 < Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hMpow_pos : 0 < Mp ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hMp _
  let A : ℝ := (p - 1) * (m : ℝ) / (p * Mp ^ (1 / (p - 1)))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let L : ℝ := p / (p - 1) * Mp ^ (1 / (p - 1)) *
    (1 / (m : ℝ) * Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1)))
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hstep1 : momBlockTailBound Mp p m t < ((K : ℝ) + 1) / (2 * (K : ℝ)) ↔
      L < t ^ (p / (p - 1)) := by
    rw [momBlockTailBound_def, ← Real.exp_log hα_pos, Real.exp_lt_exp,
      show Real.log (((K : ℝ) + 1) / (2 * (K : ℝ))) =
        -Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1)) by rw [← Real.log_inv, inv_div],
      show -(p - 1) / p * ((m : ℝ) * t ^ (p / (p - 1)) / Mp ^ (1 / (p - 1))) =
        -(t ^ (p / (p - 1)) * A) by dsimp [A]; ring,
      neg_lt_neg_iff, ← div_lt_iff₀ hA_pos,
      show Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1)) / A = L by
        dsimp [A, L]; field_simp [hp0.ne', hp_sub.ne', hm_pos.ne', hMpow_pos.ne']]
  rw [hstep1, ← Real.rpow_lt_rpow_iff hL_pos.le (Real.rpow_nonneg ht.le _) (div_pos hp_sub hp0),
    ← Real.rpow_mul ht.le, show p / (p - 1) * ((p - 1) / p) = 1 by field_simp, Real.rpow_one]
  have hc1 : 0 ≤ p / (p - 1) := (div_pos hp0 hp_sub).le
  have hc2 : 0 ≤ 1 / (m : ℝ) * Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1)) := by positivity
  dsimp [L]
  rw [Real.mul_rpow (mul_nonneg hc1 hMpow_pos.le) hc2, Real.mul_rpow hc1 hMpow_pos.le,
    ← Real.rpow_mul hMp.le, show 1 / (p - 1) * ((p - 1) / p) = 1 / p by field_simp]

/-- Nonnegativity of `t` whenever `t` exceeds the MoM majority-rate threshold (`3 ≤ K`,
`0 ≤ Mp`, `1 < p`). -/
theorem nonneg_of_mom_rate_gt {K m : ℕ} (hK3 : 3 ≤ K) {Mp p t : ℝ}
    (hMp : 0 ≤ Mp) (hp1 : 1 < p)
    (ht_gt : (p / (p - 1)) ^ ((p - 1) / p) * Mp ^ (1 / p) *
      (1 / (m : ℝ) * Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1))) ^ ((p - 1) / p) < t) :
    0 ≤ t := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hK3r : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hlog : 0 ≤ Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1)) :=
    (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))).le
  exact (lt_of_le_of_lt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hp0 hp_sub).le _)
    (Real.rpow_nonneg hMp _)) (Real.rpow_nonneg (mul_nonneg (by positivity) hlog) _)) ht_gt).le

/-- **Population-mean MoM relative-entropy tail rate, product-measure form**: for odd `K ≥ 3`,
`[NeZero m]`, i.i.d. law `ν` (`z ≤ b` a.e., `0 < upperGapMomentENN ν b p < ⊤`, `1 < p ≤ 2`), and
`t > (p / (p - 1)) ^ ((p - 1) / p) * Mp ^ (1 / p) * ((1 / m) * log (2K / (K + 1))) ^ ((p - 1) / p)`,
`ℙ(medianOfMeans X - ∫ z, z ∂ν ≥ t) ≤ exp (-K * (binaryKL ((K + 1) / (2K)) q̄_t).toReal)`. -/
theorem probReal_medianOfMeans_iid_rate
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) (hK3 : 3 ≤ K) [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht_gt : (p / (p - 1)) ^ ((p - 1) / p) * upperGapMoment ν b p ^ (1 / p) *
      (1 / (m : ℝ) * Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1))) ^ ((p - 1) / p) < t) :
    ((Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν)
      {x | t ≤ medianOfMeans x - ∫ z, z ∂ν}).toReal ≤
      Real.exp (-(K : ℝ) * (InformationTheory.binaryKL (momMajorityShare K)
        (momBlockTailUnit (upperGapMoment_nonneg ν b p) hp1.le m
          (nonneg_of_mom_rate_gt hK3 (upperGapMoment_nonneg ν b p) hp1 ht_gt))).toReal) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hK3r : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hlog : 0 < Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  have hMp : 0 < upperGapMoment ν b p := by
    rw [upperGapMoment_def]; exact ENNReal.toReal_pos hM_pos.ne' hM_top.ne
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (mul_pos
    (Real.rpow_pos_of_pos (div_pos hp0 hp_sub) _) (Real.rpow_pos_of_pos hMp _))
    (Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr hm_pos) hlog) _)) ht_gt.le
  exact probReal_medianOfMeans_iid_sub_ge_le_exp_binaryKL hK_odd hK3 hb hp1 hp2 hM_pos hM_top
    ht_pos ((momBlockTailBound_lt_majority_iff hK3 hp1 hMp ht_pos).mpr ht_gt)

/-- **Population-mean MoM relative-entropy tail rate, random-variable form**: for mutually
independent observations `X : Fin K → Fin m → Ω → ℝ` with common law `ν`. -/
theorem probReal_map_medianOfMeans_iid_rate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) (hK3 : 3 ≤ K) [NeZero m]
    {X : Fin K → Fin m → Ω → ℝ} (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (Function.uncurry X) μ)
    {ν : Measure ℝ} (hX_ident : ∀ j i, μ.map (X j i) = ν)
    {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht_gt : (p / (p - 1)) ^ ((p - 1) / p) * upperGapMoment ν b p ^ (1 / p) *
      (1 / (m : ℝ) * Real.log ((2 * (K : ℝ)) / ((K : ℝ) + 1))) ^ ((p - 1) / p) < t) :
    (μ {ω | t ≤ medianOfMeans (fun j i ↦ X j i ω) - ∫ z, z ∂ν}).toReal ≤
      Real.exp (-(K : ℝ) * (InformationTheory.binaryKL (momMajorityShare K)
        (momBlockTailUnit (upperGapMoment_nonneg ν b p) hp1.le m
          (nonneg_of_mom_rate_gt hK3 (upperGapMoment_nonneg ν b p) hp1 ht_gt))).toReal) := by
  obtain ⟨_, hprob_eq⟩ := measure_iid_blockArray_eq
    (S := {x | t ≤ medianOfMeans x - ∫ z, z ∂ν}) hX_meas hX_indep hX_ident
    (measurableSet_le measurable_const (measurable_medianOfMeans.sub measurable_const))
  rw [show {ω | t ≤ medianOfMeans (fun j i ↦ X j i ω) - ∫ z, z ∂ν} =
    (fun ω j i ↦ X j i ω) ⁻¹' {x | t ≤ medianOfMeans x - ∫ z, z ∂ν} from rfl, hprob_eq]
  exact probReal_medianOfMeans_iid_rate hK_odd hK3 hb hp1 hp2 hM_pos hM_top ht_gt

/-- Block-count threshold equivalence: for `δ ∈ Set.Ioo (0 : ℝ) 1`,
`(√3 / 2) ^ K ≤ δ ↔ log (1 / δ) / log (2 / √3) ≤ K`. -/
theorem sqrt_three_div_two_pow_le_iff (K : ℕ) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    (Real.sqrt 3 / 2) ^ K ≤ δ ↔ Real.log (1 / δ) / Real.log (2 / Real.sqrt 3) ≤ (K : ℝ) := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlog_pos : 0 < Real.log (2 / Real.sqrt 3) :=
    Real.log_pos ((one_lt_div hsqrt3_pos).mpr hsqrt3_lt2)
  have hneg_log : Real.log (Real.sqrt 3 / 2) = -Real.log (2 / Real.sqrt 3) := by
    rw [← Real.log_inv, inv_div]
  rw [← Real.log_le_log_iff (pow_pos (div_pos hsqrt3_pos (by norm_num)) K) hδ.1,
    Real.log_pow, hneg_log, div_le_iff₀ hlog_pos, one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

/-- **Population-mean MoM high-probability confidence bound, product-measure form**: for odd
`K ≥ 3`, `[NeZero m]`, i.i.d. law `ν` (`z ≤ b` a.e., `0 < upperGapMomentENN ν b p < ⊤`,
`1 < p ≤ 2`), `δ ∈ Set.Ioo (0 : ℝ) 1`, and `log (1 / δ) / log (2 / √3) ≤ K`, with probability at
least `1 - δ`,
`medianOfMeans X - ∫ z, z ∂ν ≤
  Mp ^ (1 / p) * ((p * log 4 / (p - 1)) * (K / (K * m))) ^ ((p - 1) / p)`. -/
theorem probReal_medianOfMeans_iid_le_confidence
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) (hK3 : 3 ≤ K) [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hK_ge : Real.log (1 / δ) / Real.log (2 / Real.sqrt 3) ≤ (K : ℝ)) :
    1 - δ ≤ ((Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν)
      {x | medianOfMeans x - ∫ z, z ∂ν ≤
        upperGapMoment ν b p ^ (1 / p) *
          (p * Real.log 4 / (p - 1) * ((K : ℝ) / ((K * m : ℕ) : ℝ))) ^ ((p - 1) / p)}).toReal := by
  let μP := Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν
  let μ₀ := ∫ z, z ∂ν
  let tstar := upperGapMoment ν b p ^ (1 / p) *
    (p * Real.log 4 / (p - 1) * ((K : ℝ) / ((K * m : ℕ) : ℝ))) ^ ((p - 1) / p)
  have hS_meas : MeasurableSet {x : Fin K → Fin m → ℝ | medianOfMeans x - μ₀ ≤ tstar} :=
    measurableSet_le (measurable_medianOfMeans.sub measurable_const) measurable_const
  have hcompl : {x : Fin K → Fin m → ℝ | tstar < medianOfMeans x - μ₀} =
      {x | medianOfMeans x - μ₀ ≤ tstar}ᶜ := by
    ext x; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  have hc : (μP {x | tstar < medianOfMeans x - μ₀}).toReal =
      1 - (μP {x | medianOfMeans x - μ₀ ≤ tstar}).toReal := by
    rw [hcompl, prob_compl_eq_one_sub hS_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hsub : {x : Fin K → Fin m → ℝ | tstar < medianOfMeans x - μ₀} ⊆
      {x | tstar ≤ medianOfMeans x - μ₀} := fun _ (h : tstar < _) ↦ le_of_lt h
  have htail_le : (μP {x | tstar < medianOfMeans x - μ₀}).toReal ≤ δ :=
    ((ENNReal.toReal_mono (measure_ne_top μP _) (measure_mono hsub)).trans
      (probReal_medianOfMeans_iid_sub_ge_le_sqrt_three_div_two_pow
        hK_odd hK3 hb hp1 hp2 hM_pos hM_top)).trans
      ((sqrt_three_div_two_pow_le_iff K hδ).mpr hK_ge)
  change 1 - δ ≤ (μP {x | medianOfMeans x - μ₀ ≤ tstar}).toReal
  linarith

/-- **Population-mean MoM high-probability confidence bound, random-variable form**: for mutually
independent observations `X : Fin K → Fin m → Ω → ℝ` with common law `ν`. -/
theorem probReal_map_medianOfMeans_iid_le_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) (hK3 : 3 ≤ K) [NeZero m]
    {X : Fin K → Fin m → Ω → ℝ} (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (Function.uncurry X) μ)
    {ν : Measure ℝ} (hX_ident : ∀ j i, μ.map (X j i) = ν)
    {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hK_ge : Real.log (1 / δ) / Real.log (2 / Real.sqrt 3) ≤ (K : ℝ)) :
    1 - δ ≤ (μ {ω | medianOfMeans (fun j i ↦ X j i ω) - ∫ z, z ∂ν ≤
      upperGapMoment ν b p ^ (1 / p) *
        (p * Real.log 4 / (p - 1) * ((K : ℝ) / ((K * m : ℕ) : ℝ))) ^ ((p - 1) / p)}).toReal := by
  let tstar := upperGapMoment ν b p ^ (1 / p) *
    (p * Real.log 4 / (p - 1) * ((K : ℝ) / ((K * m : ℕ) : ℝ))) ^ ((p - 1) / p)
  obtain ⟨_, hprob_eq⟩ := measure_iid_blockArray_eq
    (S := {x | medianOfMeans x - ∫ z, z ∂ν ≤ tstar}) hX_meas hX_indep hX_ident
    (measurableSet_le (measurable_medianOfMeans.sub measurable_const) measurable_const)
  rw [show {ω | medianOfMeans (fun j i ↦ X j i ω) - ∫ z, z ∂ν ≤ tstar} =
    (fun ω j i ↦ X j i ω) ⁻¹' {x | medianOfMeans x - ∫ z, z ∂ν ≤ tstar} from rfl, hprob_eq]
  exact probReal_medianOfMeans_iid_le_confidence hK_odd hK3 hb hp1 hp2 hM_pos hM_top hδ hK_ge

/-- Algebraic identity for the all-`t > 0` binomial union bound when `Odd K`:
`choose K ((K + 1) / 2) * q̄_t ^ ((K + 1) / 2) =
  choose K ((K + 1) / 2) * exp (-((p - 1) * (K + 1)) / (2 * p * K * Mp ^ (1 / (p - 1))) *
    (K * m) * t ^ (p / (p - 1)))`. -/
theorem choose_mul_momBlockTailBound_pow_eq_exp {K m : ℕ} (hK_odd : Odd K) (Mp p t : ℝ) :
    (Nat.choose K ((K + 1) / 2) : ℝ) * momBlockTailBound Mp p m t ^ ((K + 1) / 2) =
      (Nat.choose K ((K + 1) / 2) : ℝ) *
        Real.exp (-((p - 1) * ((K : ℝ) + 1)) / (2 * p * (K : ℝ) * Mp ^ (1 / (p - 1))) *
          ((K * m : ℕ) : ℝ) * t ^ (p / (p - 1))) := by
  congr 1; rw [momBlockTailBound_def, ← Real.exp_nat_mul]; congr 1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_odd.pos
  have hhalf : (((K + 1) / 2 : ℕ) : ℝ) = ((K : ℝ) + 1) / 2 := by
    rcases hK_odd with ⟨r, hr⟩
    rw [show (K + 1) / 2 = r + 1 by omega]
    have hKr : (K : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
    push_cast; linarith
  rw [hhalf, Nat.cast_mul]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hMp0 : Mp ^ (1 / (p - 1)) = 0
    · rw [hMp0]; simp
    · field_simp [hK_pos.ne', hp0, hMp0]

/-- **All-`t > 0` binomial union bound for i.i.d. MoM around the population mean, product-measure
form**: under `[NeZero K]`, `Odd K`, `[NeZero m]`, `1 < p ≤ 2`, `z ≤ b` a.e. under `ν`, and
`0 < upperGapMomentENN ν b p < ⊤`, for every `t > 0`,
`ℙ(medianOfMeans X - ∫ z, z ∂ν ≥ t) ≤ choose K ((K + 1) / 2) * q̄_t ^ ((K + 1) / 2)`. -/
theorem probReal_medianOfMeans_iid_sub_ge_le_choose_mul_pow
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν)
      {x | t ≤ medianOfMeans x - ∫ z, z ∂ν}).toReal ≤
      (Nat.choose K ((K + 1) / 2) : ℝ) *
        momBlockTailBound (upperGapMoment ν b p) p m t ^ ((K + 1) / 2) := by
  let Pblock : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ ν
  let μP : Measure (Fin K → Fin m → ℝ) := Measure.pi fun _ : Fin K ↦ Pblock
  let μ₀ : ℝ := ∫ z, z ∂ν
  let qbar : ℝ := momBlockTailBound (upperGapMoment ν b p) p m t
  let E : Fin K → Set (Fin K → Fin m → ℝ) := fun j ↦ {x | t ≤ sampleMean (x j) - μ₀}
  let k : ℕ := (K + 1) / 2
  let families : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard k
  have hY_indep : ProbabilityTheory.iIndepFun
      (fun (j : Fin K) (x : Fin K → Fin m → ℝ) ↦ sampleMean (x j)) μP :=
    (ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id).sampleMean
  have hIndepSets : ProbabilityTheory.iIndepSets
      (fun j ↦ {s | MeasurableSet[MeasurableSpace.comap
        (fun x : Fin K → Fin m → ℝ ↦ sampleMean (x j)) inferInstance] s}) μP :=
    hY_indep.iIndepSets'
  have hE_mem : ∀ j : Fin K, MeasurableSet[MeasurableSpace.comap
      (fun x : Fin K → Fin m → ℝ ↦ sampleMean (x j)) inferInstance] (E j) :=
    fun _ ↦ ⟨{y : ℝ | t ≤ y - μ₀},
      measurableSet_le measurable_const (measurable_id.sub measurable_const), rfl⟩
  have hE_prob : ∀ j : Fin K, μP.real (E j) ≤ qbar := fun j ↦ by
    have hmp_eval := measurePreserving_eval (fun _ : Fin K ↦ Pblock) j
    have hB_meas : MeasurableSet {w : Fin m → ℝ | t ≤ sampleMean w - μ₀} :=
      measurableSet_le measurable_const (measurable_sampleMean_fin.sub measurable_const)
    rw [measureReal_def, show E j = (Function.eval j) ⁻¹' {w | t ≤ sampleMean w - μ₀} from rfl,
      hmp_eval.measure_preimage hB_meas.nullMeasurableSet]
    exact probReal_sampleMean_iid_sub_integral_ge_le_exp hb hp1 hp2 hM_pos hM_top ht
  have hinter_bound : ∀ s ∈ families, μP.real (⋂ j ∈ s, E j) ≤ qbar ^ k := fun s hs ↦ by
    have hs_card : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hmeas_inter : μP (⋂ j ∈ s, E j) = ∏ j ∈ s, μP (E j) :=
      hIndepSets.meas_biInter s fun j _ ↦ hE_mem j
    rw [measureReal_def, hmeas_inter, ENNReal.toReal_prod s fun j ↦ μP (E j)]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun j _ ↦ hE_prob j).trans_eq
      (by simp [hs_card])
  change μP.real {x | t ≤ medianOfMeans x - μ₀} ≤ _
  rw [setOf_le_medianOfMeans_sub_eq_biUnion hK_odd μ₀ t]
  exact (measureReal_biUnion_finset_le families fun s ↦ ⋂ j ∈ s, E j).trans
    ((Finset.sum_le_sum hinter_bound).trans_eq
      (by simp [families, k, qbar, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]))

/-- **All-`t > 0` binomial union bound in expanded exponential form, product-measure form**. -/
theorem probReal_medianOfMeans_iid_sub_ge_le_choose_mul_exp
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) [NeZero m]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    ((Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ ν)
      {x | t ≤ medianOfMeans x - ∫ z, z ∂ν}).toReal ≤
      (Nat.choose K ((K + 1) / 2) : ℝ) *
        Real.exp (-((p - 1) * ((K : ℝ) + 1)) /
          (2 * p * (K : ℝ) * upperGapMoment ν b p ^ (1 / (p - 1))) *
          ((K * m : ℕ) : ℝ) * t ^ (p / (p - 1))) := by
  rw [← choose_mul_momBlockTailBound_pow_eq_exp hK_odd]
  exact probReal_medianOfMeans_iid_sub_ge_le_choose_mul_pow hK_odd hb hp1 hp2 hM_pos hM_top ht

/-- **All-`t > 0` binomial union bound for i.i.d. MoM, random-variable form**. -/
theorem probReal_map_medianOfMeans_iid_sub_ge_le_choose_mul_pow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) [NeZero m]
    {X : Fin K → Fin m → Ω → ℝ} (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (Function.uncurry X) μ)
    {ν : Measure ℝ} (hX_ident : ∀ j i, μ.map (X j i) = ν)
    {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | t ≤ medianOfMeans (fun j i ↦ X j i ω) - ∫ z, z ∂ν}).toReal ≤
      (Nat.choose K ((K + 1) / 2) : ℝ) *
        momBlockTailBound (upperGapMoment ν b p) p m t ^ ((K + 1) / 2) := by
  obtain ⟨_, hprob_eq⟩ := measure_iid_blockArray_eq
    (S := {x | t ≤ medianOfMeans x - ∫ z, z ∂ν}) hX_meas hX_indep hX_ident
    (measurableSet_le measurable_const (measurable_medianOfMeans.sub measurable_const))
  rw [show {ω | t ≤ medianOfMeans (fun j i ↦ X j i ω) - ∫ z, z ∂ν} =
    (fun ω j i ↦ X j i ω) ⁻¹' {x | t ≤ medianOfMeans x - ∫ z, z ∂ν} from rfl, hprob_eq]
  exact probReal_medianOfMeans_iid_sub_ge_le_choose_mul_pow hK_odd hb hp1 hp2 hM_pos hM_top ht

/-- **All-`t > 0` binomial union bound in expanded exponential form, random-variable form**. -/
theorem probReal_map_medianOfMeans_iid_sub_ge_le_choose_mul_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K m : ℕ} [NeZero K] (hK_odd : Odd K) [NeZero m]
    {X : Fin K → Fin m → Ω → ℝ} (hX_meas : ∀ j i, Measurable (X j i))
    (hX_indep : ProbabilityTheory.iIndepFun (Function.uncurry X) μ)
    {ν : Measure ℝ} (hX_ident : ∀ j i, μ.map (X j i) = ν)
    {b : ℝ} (hb : ∀ᵐ z ∂ν, z ≤ b) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hM_pos : 0 < upperGapMomentENN ν b p) (hM_top : upperGapMomentENN ν b p < ⊤)
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | t ≤ medianOfMeans (fun j i ↦ X j i ω) - ∫ z, z ∂ν}).toReal ≤
      (Nat.choose K ((K + 1) / 2) : ℝ) *
        Real.exp (-((p - 1) * ((K : ℝ) + 1)) /
          (2 * p * (K : ℝ) * upperGapMoment ν b p ^ (1 / (p - 1))) *
          ((K * m : ℕ) : ℝ) * t ^ (p / (p - 1))) := by
  rw [← choose_mul_momBlockTailBound_pow_eq_exp hK_odd]
  exact probReal_map_medianOfMeans_iid_sub_ge_le_choose_mul_pow hK_odd hX_meas hX_indep hX_ident
    hb hp1 hp2 hM_pos hM_top ht

end PopulationMeanConcentration

end Papers.arxiv_2610_21103
