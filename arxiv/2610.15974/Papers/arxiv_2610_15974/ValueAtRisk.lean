module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2610_15974.Defs

import Papers.arxiv_2610_15974.MoMProcess
import Papers.arxiv_2610_15974.SingleBlockBounds

/-!
# Robust Median-of-Means Value-at-Risk Estimation

Formalizes empirical block CDFs (`blockEmpCdf`), the Median-of-Means distribution function
(`momCdf`), the MoM Value-at-Risk estimator (`momVaR`), and both Rio-type exponential and
Chebyshev-type finite-sample deviation bounds (`arXiv:2610.15974v1`, Theorem 5.1).

## Main declarations

* `Papers.«arxiv-2610.15974».blockEmpCdf`, `Papers.«arxiv-2610.15974».momCdf`,
  `Papers.«arxiv-2610.15974».isCdf_momCdf`, `Papers.«arxiv-2610.15974».momVaR`
* `Papers.«arxiv-2610.15974».measureReal_momVaR_sub_gt_le_rio`
* `Papers.«arxiv-2610.15974».measureReal_momVaR_sub_gt_le_chebyshev`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 5.1
(`\label{thm:VaR}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section EmpiricalMoMVaR

/-- Empirical cumulative distribution function
$F_l(t)(\omega) = B^{-1} \sum_{j=1}^B \mathbf{1}_{(-\infty, t]}(X_{lB+j}(\omega))$ of the `l`-th
block of size `B`. -/
noncomputable def blockEmpCdf {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) (l : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X (l * B + j) ω)

/-- Definitional equality for `Papers.«arxiv-2610.15974».blockEmpCdf`. -/
lemma blockEmpCdf_def {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) :
    blockEmpCdf B X = fun l t ω ↦ (B : ℝ)⁻¹ *
      ∑ j ∈ Finset.Icc 1 B, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X (l * B + j) ω) :=
  rfl

@[simp, grind =]
lemma blockEmpCdf_apply {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) (l : ℕ) (t : ℝ) (ω : Ω) :
    blockEmpCdf B X l t ω = (B : ℝ)⁻¹ *
      ∑ j ∈ Finset.Icc 1 B, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X (l * B + j) ω) :=
  rfl

/-- Median-of-Means cumulative distribution function
$\hat{F}(t)(\omega) = \mathrm{med}(F_0(t)(\omega), \dots, F_{K-1}(t)(\omega))$ computed with the
lower sample median across `K` blocks of size `B`. -/
noncomputable def momCdf {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (X : ℕ → Ω → ℝ) (t : ℝ)
    (ω : Ω) : ℝ :=
  lowerSampleMedian (fun l : Fin K ↦ blockEmpCdf B X l.1 t ω)

/-- Definitional equality for `Papers.«arxiv-2610.15974».momCdf`. -/
lemma momCdf_def {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (X : ℕ → Ω → ℝ) :
    momCdf K B X = fun t ω ↦ lowerSampleMedian (fun l : Fin K ↦ blockEmpCdf B X l.1 t ω) :=
  rfl

@[simp, grind =]
lemma momCdf_apply {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    momCdf K B X t ω = lowerSampleMedian (fun l : Fin K ↦ blockEmpCdf B X l.1 t ω) :=
  rfl

private lemma continuousWithinAt_Ici_indicator_Iic (x t : ℝ) :
    ContinuousWithinAt (fun s : ℝ ↦ (Set.Iic s).indicator (fun _ : ℝ ↦ (1 : ℝ)) x)
      (Set.Ici t) t := by
  by_cases hxt : x ≤ t
  · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_
      (Set.indicator_of_mem (Set.mem_Iic.mpr hxt) _)
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    exact Set.indicator_of_mem (Set.mem_Iic.mpr (hxt.trans hs)) _
  · push Not at hxt
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
      (Set.indicator_of_notMem (show x ∉ Set.Iic t from not_le.mpr hxt) _)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hxt)] with s (hs : s < x)
    exact Set.indicator_of_notMem (show x ∉ Set.Iic s from not_le.mpr hs) _

private lemma continuousWithinAt_finset_sum_real {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} {t : ℝ} (hf : ∀ i ∈ S, ContinuousWithinAt (f i) s t) :
    ContinuousWithinAt (fun x ↦ ∑ i ∈ S, f i x) s t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Monotonicity of each empirical block distribution function `t ↦ blockEmpCdf B X l t ω`. -/
theorem monotone_blockEmpCdf {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    Monotone (fun t ↦ blockEmpCdf B X l t ω) := by
  intro t₁ t₂ ht
  simp only [blockEmpCdf_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr ht) (fun _ ↦ zero_le_one) _

/-- Right-continuity of each empirical block distribution function `t ↦ blockEmpCdf B X l t ω`. -/
theorem continuousWithinAt_Ici_blockEmpCdf {Ω : Type*} (B : ℕ) (X : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω)
    (t : ℝ) :
    ContinuousWithinAt (fun s ↦ blockEmpCdf B X l s ω) (Set.Ici t) t := by
  simp only [blockEmpCdf_apply]
  exact continuousWithinAt_const.mul
    (continuousWithinAt_finset_sum_real (Finset.Icc 1 B) fun j _ ↦
      continuousWithinAt_Ici_indicator_Iic (X (l * B + j) ω) t)

/-- Monotonicity of the Median-of-Means empirical distribution function
`t ↦ momCdf K B X t ω`. -/
theorem monotone_momCdf {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun t ↦ momCdf K B X t ω) := fun _ _ ht ↦
  lowerSampleMedian_mono fun l ↦ monotone_blockEmpCdf B X l.1 ω ht

/-- Right-continuity of the Median-of-Means empirical distribution function
`t ↦ momCdf K B X t ω`. -/
theorem continuousWithinAt_Ici_momCdf {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (X : ℕ → Ω → ℝ)
    (ω : Ω) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ momCdf K B X s ω) (Set.Ici t) t := by
  have hvec : ContinuousWithinAt (fun s : ℝ ↦ fun l : Fin K ↦ blockEmpCdf B X l.1 s ω)
      (Set.Ici t) t :=
    continuousWithinAt_pi.mpr fun l ↦ continuousWithinAt_Ici_blockEmpCdf B X l.1 ω t
  exact (continuous_lowerSampleMedian.continuousAt.comp_continuousWithinAt hvec)

/-- Strictly to the left of all observations in the `K` blocks of size `B`, `momCdf K B X t ω`
vanishes. -/
theorem momCdf_eq_zero_of_forall_lt {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (X : ℕ → Ω → ℝ)
    (ω : Ω) {t : ℝ} (ht : ∀ l : Fin K, ∀ j ∈ Finset.Icc 1 B, t < X (l.1 * B + j) ω) :
    momCdf K B X t ω = 0 := by
  rw [momCdf_apply]
  have hzero : (fun l : Fin K ↦ blockEmpCdf B X l.1 t ω) = fun _ ↦ 0 := by
    ext l
    rw [blockEmpCdf_apply, Finset.sum_eq_zero fun j hj ↦
      Set.indicator_of_notMem (not_le.mpr (ht l j hj)) _, mul_zero]
  rw [hzero, lowerSampleMedian_const]

/-- To the right of all observations in the `K` blocks of size `B` (for `[NeZero B]`),
`momCdf K B X t ω` equals `1`. -/
theorem momCdf_eq_one_of_forall_le {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) [NeZero B]
    (X : ℕ → Ω → ℝ) (ω : Ω) {t : ℝ}
    (ht : ∀ l : Fin K, ∀ j ∈ Finset.Icc 1 B, X (l.1 * B + j) ω ≤ t) :
    momCdf K B X t ω = 1 := by
  have hB : 0 < B := NeZero.pos B
  have hB_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  rw [momCdf_apply]
  have hone : (fun l : Fin K ↦ blockEmpCdf B X l.1 t ω) = fun _ ↦ 1 := by
    ext l
    rw [blockEmpCdf_apply]
    have hsum : (∑ j ∈ Finset.Icc 1 B,
        (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X (l.1 * B + j) ω)) = (B : ℝ) := by
      trans ∑ _j ∈ Finset.Icc 1 B, (1 : ℝ)
      · refine Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (ht l j hj) _
      · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, show B + 1 - 1 = B by omega]
    rw [hsum, inv_mul_cancel₀ hB_real.ne']
  rw [hone, lowerSampleMedian_const]

private noncomputable def blockSampleFinset {Ω : Type*} (K B : ℕ) (X : ℕ → Ω → ℝ)
    (ω : Ω) : Finset ℝ :=
  (Finset.univ.product (Finset.Icc 1 B)).image fun p : Fin K × ℕ ↦ X (p.1.1 * B + p.2) ω

private lemma blockSampleFinset_nonempty {Ω : Type*} (K B : ℕ) [NeZero K] [NeZero B]
    (X : ℕ → Ω → ℝ) (ω : Ω) : (blockSampleFinset K B X ω).Nonempty := by
  have hK : 0 < K := NeZero.pos K
  have hB : 0 < B := NeZero.pos B
  exact ⟨X (0 * B + 1) ω, Finset.mem_image.mpr
    ⟨(⟨0, hK⟩, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, hB⟩⟩,
      rfl⟩⟩

private lemma momCdf_eq_zero_of_lt_min' {Ω : Type*} (K B : ℕ) [NeZero K] [NeZero B]
    (X : ℕ → Ω → ℝ) (ω : Ω) {t : ℝ}
    (ht : t < (blockSampleFinset K B X ω).min' (blockSampleFinset_nonempty K B X ω)) :
    momCdf K B X t ω = 0 := by
  refine momCdf_eq_zero_of_forall_lt K B X ω fun l j hj ↦ ht.trans_le ?_
  refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(l, j), ?_, rfl⟩)
  exact Finset.mem_product.mpr ⟨Finset.mem_univ l, hj⟩

private lemma momCdf_eq_one_of_max'_le {Ω : Type*} (K B : ℕ) [NeZero K] [NeZero B]
    (X : ℕ → Ω → ℝ) (ω : Ω) {t : ℝ}
    (ht : (blockSampleFinset K B X ω).max' (blockSampleFinset_nonempty K B X ω) ≤ t) :
    momCdf K B X t ω = 1 := by
  refine momCdf_eq_one_of_forall_le K B X ω fun l j hj ↦ ?_
  refine (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨(l, j), ?_, rfl⟩)).trans ht
  exact Finset.mem_product.mpr ⟨Finset.mem_univ l, hj⟩

/-- For every `[NeZero K]`, `[NeZero B]`, process `X : ℕ → Ω → ℝ`, and sample point `ω : Ω`,
`t ↦ momCdf K B X t ω` is a genuine cumulative distribution function (`ProbabilityTheory.IsCdf`). -/
instance instIsCdfMomCdf {Ω : Type*} (K B : ℕ) [NeZero K] [NeZero B]
    (X : ℕ → Ω → ℝ) (ω : Ω) : IsCdf (fun t ↦ momCdf K B X t ω) where
  monotone := monotone_momCdf K B X ω
  continuousWithinAt_Ici := continuousWithinAt_Ici_momCdf K B X ω
  tendsto_atBot := by
    let m := (blockSampleFinset K B X ω).min' (blockSampleFinset_nonempty K B X ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot m] with t ht
    exact (momCdf_eq_zero_of_lt_min' K B X ω ht).symm
  tendsto_atTop := by
    let M := (blockSampleFinset K B X ω).max' (blockSampleFinset_nonempty K B X ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M] with t ht
    exact (momCdf_eq_one_of_max'_le K B X ω ht).symm

/-- Explicit `ProbabilityTheory.IsCdf` theorem witness for `t ↦ momCdf K B X t ω`. -/
theorem isCdf_momCdf {Ω : Type*} (K B : ℕ) [NeZero K] [NeZero B] (X : ℕ → Ω → ℝ) (ω : Ω) :
    IsCdf (fun t ↦ momCdf K B X t ω) :=
  inferInstance

/-- Median-of-Means Value-at-Risk estimator
$\widehat{\mathrm{VaR}}_\alpha(\omega) = \inf \{t \in \mathbb{R} : \hat{F}(t)(\omega) \ge \alpha\}$,
defined as the lower generalized inverse `genInvCdf (fun t ↦ momCdf K B X t ω) α`. -/
noncomputable def momVaR {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  genInvCdf (fun t ↦ momCdf K B X t ω) α

/-- Definitional equality for `Papers.«arxiv-2610.15974».momVaR`. -/
lemma momVaR_def {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ) :
    momVaR K B α X = fun ω ↦ genInvCdf (fun t ↦ momCdf K B X t ω) α :=
  rfl

@[simp, grind =]
lemma momVaR_apply {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    momVaR K B α X ω = genInvCdf (fun t ↦ momCdf K B X t ω) α :=
  rfl

/-- Explicit superlevel infimum representation
`momVaR K B α X ω = sInf {t : ℝ | α ≤ momCdf K B X t ω}`. -/
theorem momVaR_eq_sInf {Ω : Type*} (K : ℕ) [NeZero K] (B : ℕ) (α : ℝ) (X : ℕ → Ω → ℝ)
    (ω : Ω) :
    momVaR K B α X ω = sInf {t : ℝ | α ≤ momCdf K B X t ω} := by
  rw [momVaR_apply, genInvCdf_apply]

/-- Automatic strict quantile lower-gap inequality: for any Borel measure `μ` on `Ω`, real-valued
function `Y : Ω → ℝ`, interior confidence level `α ∈ (0, 1)`, and tolerance `ε > 0`,
`cdf (μ.map Y) (rvValueAtRisk μ α Y - ε) < α`. -/
theorem cdf_rvValueAtRisk_sub_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    cdf (μ.map Y) (rvValueAtRisk μ α Y - ε) < α := by
  rw [rvValueAtRisk_apply, valueAtRisk_apply, ← genInvCdf_cdf,
    ← (isCdf_cdf (μ.map Y)).lt_genInvCdf_iff hα.1 hα.2]
  linarith

/-- Single-block variance-and-mixing error bound
$\varepsilon = \frac{p(1 - p) + 2 \sum_{k=1}^B \min\{\alpha^X(k), p(1 - p)\}}{B \eta^2}$ appearing
in Median-of-Means Value-at-Risk concentration. -/
noncomputable def varBlockBound {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (B : ℕ) (p η : ℝ) : ℝ :=
  (p * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 B, min (natProcessAlphaMixing X μ k) (p * (1 - p))) /
    ((B : ℝ) * η ^ 2)

/-- Definitional equality for `Papers.«arxiv-2610.15974».varBlockBound`. -/
lemma varBlockBound_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (B : ℕ) :
    varBlockBound X μ B = fun p η ↦
      (p * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 B, min (natProcessAlphaMixing X μ k) (p * (1 - p))) /
        ((B : ℝ) * η ^ 2) :=
  rfl

@[simp, grind =]
lemma varBlockBound_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (B : ℕ) (p η : ℝ) :
    varBlockBound X μ B p η =
      (p * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 B, min (natProcessAlphaMixing X μ k) (p * (1 - p))) /
        ((B : ℝ) * η ^ 2) :=
  rfl

private lemma momVaR_quantile_inversion_measureReal_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {K B : ℕ} [NeZero K] (hB : 1 ≤ B)
    (X X_corr : ℕ → Ω → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ε : ℝ) :
    μ.real {ω | ε < |momVaR K B α X_corr ω - rvValueAtRisk μ α (X 0)|} ≤
      μ.real {ω | cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α ≤
          |momCdf K B X_corr (rvValueAtRisk μ α (X 0) + ε) ω -
            cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε)|} +
        μ.real {ω | α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε) ≤
          |momCdf K B X_corr (rvValueAtRisk μ α (X 0) - ε) ω -
            cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε)|} := by
  have _ : NeZero B := ⟨by omega⟩
  set q_α := rvValueAtRisk μ α (X 0)
  set p_plus := cdf (μ.map (X 0)) (q_α + ε)
  set p_minus := cdf (μ.map (X 0)) (q_α - ε)
  have hincl : {ω | ε < |momVaR K B α X_corr ω - q_α|} ⊆
      {ω | p_plus - α ≤ |momCdf K B X_corr (q_α + ε) ω - p_plus|} ∪
        {ω | α - p_minus ≤ |momCdf K B X_corr (q_α - ε) ω - p_minus|} := by
    intro ω hω
    have hF_cdf := isCdf_momCdf K B X_corr ω
    rw [Set.mem_ofPred_eq, lt_abs] at hω
    rcases hω with hgt | hlt
    · left
      have hvar_gt : q_α + ε < momVaR K B α X_corr ω := by linarith
      rw [momVaR_apply, hF_cdf.lt_genInvCdf_iff hα.1 hα.2] at hvar_gt
      exact (by linarith : p_plus - α ≤ -(momCdf K B X_corr (q_α + ε) ω - p_plus)).trans
        (neg_le_abs _)
    · right
      have hle_var : momVaR K B α X_corr ω ≤ q_α - ε := by linarith
      rw [momVaR_apply, hF_cdf.genInvCdf_le_iff hα.1 hα.2] at hle_var
      exact (by linarith : α - p_minus ≤ momCdf K B X_corr (q_α - ε) ω - p_minus).trans
        (le_abs_self _)
  exact (measureReal_mono hincl).trans (measureReal_union_le _ _)

private lemma momCdf_sub_cdf_eq_corrupted_median {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B : ℕ} [NeZero K]
    {X X_corr : ℕ → Ω → ℝ} (hX0 : Measurable (X 0)) (t : ℝ) (ω : Ω) :
    momCdf K B X_corr t ω - cdf (μ.map (X 0)) t =
      lowerSampleMedian (fun l : Fin K ↦
        corruptedBlockMean B X X_corr μ ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ))) l.1 ω) := by
  have hint_eq : ∫ ω', (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω') ∂μ =
      cdf (μ.map (X 0)) t := by
    have hpre : (fun ω' ↦ (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (X 0 ω')) =
        (X 0 ⁻¹' Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases h : X 0 ω' ≤ t <;> simp [h]
    rw [hpre, integral_indicator (measurableSet_Iic.preimage hX0), setIntegral_const,
      smul_eq_mul, mul_one, Measure.cdf_map μ (X 0) hX0.aemeasurable t]
  rw [momCdf_apply, ← lowerSampleMedian_sub_const]
  congr 1; ext l
  rw [corruptedBlockMean_apply, blockEmpCdf_apply, hint_eq]

private lemma momCdf_singleton_class_props {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    let g : ℝ → ℝ := (Set.Iic t).indicator (fun _ ↦ (1 : ℝ))
    let C : Set (ℝ → ℝ) := {g}
    let hat_μ : (ℝ → ℝ) → Ω → ℝ := fun f ω ↦
      lowerSampleMedian (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ f l.1 ω)
    (∀ f ∈ C, Measurable f) ∧
      SatisfiesSeparabilityCond (X 0) μ C ∧
      (∀ l < K, μ.real {ω | ENNReal.ofReal η ≤ blockSupDiscrepancy B X μ C l ω} ≤
        varBlockBound X μ B (cdf (μ.map (X 0)) t) η) ∧
      (∀ f ∈ C, ∀ ω,
        IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ f l.1 ω) (hat_μ f ω)) ∧
      {ω | η ≤ |momCdf K B X_corr t ω - cdf (μ.map (X 0)) t|} =
        {ω | ENNReal.ofReal η ≤ ⨆ f ∈ C, ENNReal.ofReal |hat_μ f ω|} := by
  intro g C hat_μ
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  have hp_eq : μ.real (X 0 ⁻¹' Set.Iic t) = cdf (μ.map (X 0)) t :=
    (Measure.cdf_map μ (X 0) (hX_meas 0).aemeasurable t).symm
  refine ⟨fun f hf ↦ by rwa [Set.mem_singleton_iff.mp hf],
    satisfiesSeparabilityCond_of_countable (Set.countable_singleton g),
    fun l _ ↦ ?_, fun _ _ _ ↦ isSampleMedian_lowerSampleMedian _, ?_⟩
  · have hset : {ω | ENNReal.ofReal η ≤ blockSupDiscrepancy B X μ C l ω} =
        {ω | η ≤ |centeredBlockMean B X μ g l ω|} := by
      ext ω
      simp only [C, blockSupDiscrepancy_apply, _root_.iSup_singleton, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp h,
        fun h ↦ ENNReal.ofReal_le_ofReal h⟩
    rw [hset, varBlockBound_apply, ← hp_eq]
    exact measureReal_centeredBlockMean_indicator_ge_le hX_meas hX_id hB measurableSet_Iic l hη
  · ext ω
    simp only [C, _root_.iSup_singleton, Set.mem_ofPred_eq, hat_μ,
      momCdf_sub_cdf_eq_corrupted_median (hX_meas 0) t ω, g]
    exact ⟨fun h ↦ ENNReal.ofReal_le_ofReal h,
      fun h ↦ (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp h⟩

private lemma measureReal_momCdf_sub_ge_le_rio_at {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr) (t : ℝ) {η : ℝ} (hη : 0 < η)
    {q : ℕ} (hq1 : 1 < q)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - varBlockBound X μ B (cdf (μ.map (X 0)) t) η)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) - varBlockBound X μ B (cdf (μ.map (X 0)) t) η)) :
    μ.real {ω | η ≤ |momCdf K B X_corr t ω - cdf (μ.map (X 0)) t|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - varBlockBound X μ B (cdf (μ.map (X 0)) t) η)
        (natProcessAlphaMixing X μ (q * B)) := by
  obtain ⟨hf_meas, hS, hblock, hmed, hevent⟩ :=
    momCdf_singleton_class_props (K := K) (X_corr := X_corr) hB hX_meas hX_id t hη
  rw [hevent]
  exact measureReal_iSup_corrupted_median_ge_le_rio hB hX_meas hf_meas hS hblock hcorr hmed
    hΔ hq1 hqK

private lemma measureReal_momCdf_sub_ge_le_chebyshev_at {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_id : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr) (t : ℝ) {η : ℝ} (hη : 0 < η)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - varBlockBound X μ B (cdf (μ.map (X 0)) t) η) :
    μ.real {ω | η ≤ |momCdf K B X_corr t ω - cdf (μ.map (X 0)) t|} ≤
      ((1 / 4 : ℝ) + 2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing X μ (k * B + 1)) /
        ((K : ℝ) *
          (1 / 2 - (n_o : ℝ) / (K : ℝ) - varBlockBound X μ B (cdf (μ.map (X 0)) t) η) ^ 2) := by
  obtain ⟨hf_meas, hS, hblock, hmed, hevent⟩ :=
    momCdf_singleton_class_props (K := K) (X_corr := X_corr) hB hX_meas hX_id t hη
  rw [hevent]
  exact measureReal_iSup_corrupted_median_ge_le_chebyshev hB hX_meas hf_meas hS hblock hcorr
    hmed hΔ

/-- Non-asymptotic Rio concentration inequality for the Median-of-Means Value-at-Risk estimator
under $\alpha$-mixing and adversarial contamination of at most `n_o` blocks, requiring zero moment
assumptions on `X 0`. -/
theorem measureReal_momVaR_sub_gt_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hF_plus : α < cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ_plus : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
        (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α))
    (hΔ_minus : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
        (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε)))
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      min (1 / 2 - (n_o : ℝ) / (K : ℝ) -
          varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
            (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α))
        (1 / 2 - (n_o : ℝ) / (K : ℝ) -
          varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
            (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε)))) :
    μ.real {ω | ε < |momVaR K B α X_corr ω - rvValueAtRisk μ α (X 0)|} ≤
      rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
              (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α))
          (natProcessAlphaMixing X μ (q * B)) +
        rioBound K q
          (1 / 2 - (n_o : ℝ) / (K : ℝ) -
            varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
              (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε)))
          (natProcessAlphaMixing X μ (q * B)) := by
  have hη_plus : 0 < cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α := sub_pos.mpr hF_plus
  have hη_minus : 0 < α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε) :=
    sub_pos.mpr (cdf_rvValueAtRisk_sub_lt μ (X 0) hα hε)
  have hq_plus := hqK.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hq_minus := hqK.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  exact (momVaR_quantile_inversion_measureReal_le μ hB X X_corr hα ε).trans <|
    add_le_add
      (measureReal_momCdf_sub_ge_le_rio_at hB hX_meas hX_id hcorr _ hη_plus hq1 hΔ_plus hq_plus)
      (measureReal_momCdf_sub_ge_le_rio_at hB hX_meas hX_id hcorr _ hη_minus hq1 hΔ_minus hq_minus)

/-- Elementary Chebyshev polynomial tail bound for the Median-of-Means Value-at-Risk estimator
under $\alpha$-mixing and adversarial contamination of at most `n_o` blocks (without Rio's
inequality or moment assumptions). -/
theorem measureReal_momVaR_sub_gt_le_chebyshev {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {X X_corr : ℕ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hF_plus : α < cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ_plus : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
        (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α))
    (hΔ_minus : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
        (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))) :
    μ.real {ω | ε < |momVaR K B α X_corr ω - rvValueAtRisk μ α (X 0)|} ≤
      ((1 / 4 : ℝ) + 2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing X μ (k * B + 1)) /
          ((K : ℝ) *
            (1 / 2 - (n_o : ℝ) / (K : ℝ) -
              varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε))
                (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α)) ^ 2) +
        ((1 / 4 : ℝ) + 2 * ∑ k ∈ Finset.range K, natProcessAlphaMixing X μ (k * B + 1)) /
          ((K : ℝ) *
            (1 / 2 - (n_o : ℝ) / (K : ℝ) -
              varBlockBound X μ B (cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))
                (α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε))) ^ 2) := by
  have hη_plus : 0 < cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) + ε) - α := sub_pos.mpr hF_plus
  have hη_minus : 0 < α - cdf (μ.map (X 0)) (rvValueAtRisk μ α (X 0) - ε) :=
    sub_pos.mpr (cdf_rvValueAtRisk_sub_lt μ (X 0) hα hε)
  exact (momVaR_quantile_inversion_measureReal_le μ hB X X_corr hα ε).trans <|
    add_le_add
      (measureReal_momCdf_sub_ge_le_chebyshev_at hB hX_meas hX_id hcorr _ hη_plus hΔ_plus)
      (measureReal_momCdf_sub_ge_le_chebyshev_at hB hX_meas hX_id hcorr _ hη_minus hΔ_minus)

end EmpiricalMoMVaR

end Papers.arxiv_2610_15974
