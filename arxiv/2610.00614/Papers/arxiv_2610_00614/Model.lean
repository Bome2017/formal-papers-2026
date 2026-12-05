module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Gałązka and Hanna Wdowicka, "Total Path
   Length in Power-Weight Recursive Trees: Martingale Limits and Global Fluctuations",
   arXiv:2610.00614 (v1), https://arxiv.org/abs/2610.00614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.GeneratingFunction
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weighted Recursive Trees, Insertion-Depth Laws, and Parameter Asymptotics

This module formalizes the weighted recursive tree probability model, power-weight specialization,
finite parent-choice prefixes, insertion-depth Bernoulli representation, power-weight
attachment-probability asymptotics, and root-traversal pointer chasing from Sections 2, 3, and 9 of
Gałązka and Wdowicka, *Total Path Length in Power-Weight Recursive Trees: Martingale Limits and
Global Fluctuations* (`arXiv:2610.00614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.00614».cumulativeWeight`, `Papers.«arxiv-2610.00614».attachmentProb`:
  deterministic cumulative weights $W_n = \sum_{i=1}^n w_i$ and Bernoulli parameters
  $p_j = w_j / W_j$.
* `Papers.«arxiv-2610.00614».powerWeight`, `Papers.«arxiv-2610.00614».powerCumulativeWeight`,
  `Papers.«arxiv-2610.00614».powerAttachmentProb`: power-weight specialization $w_i = i^\alpha$.
* `Papers.«arxiv-2610.00614».secondHarmonic`, `Papers.«arxiv-2610.00614».riemannZeta_two_re`,
  `Papers.«arxiv-2610.00614».riemannZeta_neg_re_eq_tsum`: second-order harmonic numbers $H_n^{(2)}$
  and real Riemann zeta evaluations.
* `Papers.«arxiv-2610.00614».TreeSampleSpace`, `Papers.«arxiv-2610.00614».treeMeasure`,
  `Papers.«arxiv-2610.00614».parentChoice`, `Papers.«arxiv-2610.00614».vertexDepth`,
  `Papers.«arxiv-2610.00614».traceToRoot`, `Papers.«arxiv-2610.00614».totalPathLength`,
  `Papers.«arxiv-2610.00614».treePrefix`:
  coupled infinite-tree probability space, parent choices $K_n$, vertex depths $D_n$, pointer
  traversal cost, total path length $T_n$, and finite parent-choice prefix $(K_2, \ldots, K_{m+1})$.
* `Papers.«arxiv-2610.00614».integral_zpow_vertexDepth`,
  `Papers.«arxiv-2610.00614».map_vertexDepth_eq_map_sum_bernoulli`,
  `Papers.«arxiv-2610.00614».integral_vertexDepth_eq`,
  `Papers.«arxiv-2610.00614».variance_vertexDepth_eq`:
  insertion-depth probability-generating function, Bernoulli sum representation, mean, and variance.
* `Papers.«arxiv-2610.00614».exists_powerAttachmentProb_sub_isBigO`,
  `Papers.«arxiv-2610.00614».powerAttachmentProb_neg_one`,
  `Papers.«arxiv-2610.00614».powerAttachmentProb_isEquivalent_of_lt_neg_one`:
  asymptotic regimes of $p_n$ for $\alpha > -1$, $\alpha = -1$, and $\alpha < -1$.
* `Papers.«arxiv-2610.00614».powerCumulativeWeight_one`,
  `Papers.«arxiv-2610.00614».powerAttachmentProb_one`,
  `Papers.«arxiv-2610.00614».measureReal_youngAge_parentChoice`:
  exact young-age ($\alpha = 1$) cumulative weights, Bernoulli parameters, and parent-selection law.

## Source correspondence

* Section 2.1 (`eq:parent-law`, `eq:depth-rec`, `eq:pj`, `eq:Tn`): `cumulativeWeight`,
  `attachmentProb`, `powerAttachmentProb`, `treeMeasure`, `parentChoice`, `vertexDepth`,
  `totalPathLength`, `treePrefix`.
* Section 2.2, Proposition 2.1 (`prop:bernoulli`, `eq:depth-pgf`, `eq:ED`, `eq:VD`):
  `integral_zpow_vertexDepth`, `map_vertexDepth_eq_map_sum_bernoulli`, `integral_vertexDepth_eq`,
  `variance_vertexDepth_eq`.
* Section 2.2, Lemma 2.3 (`lem:p-asym`, `eq:p-supercrit`, `eq:p-critical`, `eq:p-old`):
  `exists_powerAttachmentProb_sub_isBigO`, `summable_abs_powerAttachmentProb_sub`,
  `powerAttachmentProb_neg_one`, `powerAttachmentProb_isEquivalent_of_lt_neg_one`,
  `summable_powerAttachmentProb_of_lt_neg_one`.
* Section 3 (`eq:young-parent`): `powerCumulativeWeight_one`, `powerAttachmentProb_one`,
  `measureReal_youngAge_parentChoice`.
* Section 9 (`TRACE-TO-ROOT`): `traceToRoot`, `traceToRoot_eq_vertexDepth`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology Asymptotics

namespace Papers.arxiv_2610_00614

private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) := by
  have h : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]

/-! ### Deterministic Positive Weights and Harmonic/Zeta Helpers -/

/-- Cumulative attachment weight $W_n = \sum_{i=1}^n w_i$ of the first $n$ vertices. -/
def cumulativeWeight (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, w i

/-- Unfolding identity for `cumulativeWeight`. -/
theorem cumulativeWeight_def (w : ℕ → ℝ) (n : ℕ) :
    cumulativeWeight w n = ∑ i ∈ Finset.Icc 1 n, w i := by rfl

/-- At index zero the cumulative weight sum is empty. -/
@[simp]
theorem cumulativeWeight_zero (w : ℕ → ℝ) : cumulativeWeight w 0 = 0 := by simp [cumulativeWeight]

/-- At index one the cumulative weight equals $w_1$. -/
@[simp]
theorem cumulativeWeight_one (w : ℕ → ℝ) : cumulativeWeight w 1 = w 1 := by simp [cumulativeWeight]

/-- Stepwise recurrence $W_{n+1} = W_n + w_{n+1}$ for cumulative weights. -/
theorem cumulativeWeight_succ (w : ℕ → ℝ) (n : ℕ) :
    cumulativeWeight w (n + 1) = cumulativeWeight w n + w (n + 1) := by
  simpa [cumulativeWeight] using Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) w

/-- Positive deterministic weights have strictly positive cumulative sums $W_n > 0$ for
$n \ge 1$. -/
theorem cumulativeWeight_pos {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ} (hn : 1 ≤ n) :
    0 < cumulativeWeight w n :=
  Finset.sum_pos (fun i hi ↦ hw i (Finset.mem_Icc.mp hi).1) (Finset.nonempty_Icc.mpr hn)

/-- Bernoulli attachment parameter $p_j = w_j / W_j$ at index $j$. -/
noncomputable def attachmentProb (w : ℕ → ℝ) (j : ℕ) : ℝ := w j / cumulativeWeight w j

/-- Unfolding identity for `attachmentProb`. -/
theorem attachmentProb_def (w : ℕ → ℝ) (j : ℕ) :
    attachmentProb w j = w j / cumulativeWeight w j := by rfl

/-- For any nonzero initial weight $w_1 \ne 0$, the first attachment parameter is $p_1 = 1$. -/
theorem attachmentProb_one {w : ℕ → ℝ} (hw1 : w 1 ≠ 0) : attachmentProb w 1 = 1 := by
  rw [attachmentProb_def, cumulativeWeight_one, div_self hw1]

/-- For positive weights and $j \ge 1$, the parameter $p_j$ is strictly positive. -/
theorem attachmentProb_pos {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {j : ℕ} (hj : 1 ≤ j) :
    0 < attachmentProb w j :=
  div_pos (hw j hj) (cumulativeWeight_pos hw hj)

/-- Complementary attachment probability $1 - p_j = W_{j-1} / W_j$ for $j \ge 2$. -/
theorem one_sub_attachmentProb {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {j : ℕ} (hj : 2 ≤ j) :
    1 - attachmentProb w j = cumulativeWeight w (j - 1) / cumulativeWeight w j := by
  have hpos : cumulativeWeight w j ≠ 0 := (cumulativeWeight_pos hw (by omega)).ne'
  have hrec : cumulativeWeight w j = cumulativeWeight w (j - 1) + w j := by
    conv_lhs => rw [show j = j - 1 + 1 by omega]
    simpa [show j - 1 + 1 = j by omega] using cumulativeWeight_succ w (j - 1)
  rw [attachmentProb_def, one_sub_div hpos, hrec, add_sub_cancel_right]

/-- For positive weights and $j \ge 2$, the parameter $p_j$ is strictly less than $1$. -/
theorem attachmentProb_lt_one {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {j : ℕ} (hj : 2 ≤ j) :
    attachmentProb w j < 1 := by
  have hsub : 0 < 1 - attachmentProb w j := by
    rw [one_sub_attachmentProb hw hj]
    exact div_pos (cumulativeWeight_pos hw (by omega)) (cumulativeWeight_pos hw (by omega))
  linarith

/-- For positive weights and $j \ge 1$, the parameter $p_j$ is at most $1$. -/
theorem attachmentProb_le_one {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {j : ℕ} (hj : 1 ≤ j) :
    attachmentProb w j ≤ 1 := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [attachmentProb_one (hw 1 le_rfl).ne']
  · exact (attachmentProb_lt_one hw hj2).le

/-- Power weight $w_i = i^\alpha$ for real exponent $\alpha \in \mathbb{R}$. -/
noncomputable def powerWeight (α : ℝ) (i : ℕ) : ℝ := (i : ℝ) ^ α

/-- Unfolding identity for `powerWeight`. -/
theorem powerWeight_def (α : ℝ) (i : ℕ) : powerWeight α i = (i : ℝ) ^ α := by rfl

/-- Power weights $w_i = i^\alpha$ are strictly positive for all $i \ge 1$ and real $\alpha$. -/
theorem powerWeight_pos (α : ℝ) : ∀ i, 1 ≤ i → 0 < powerWeight α i :=
  fun _ hi ↦ Real.rpow_pos_of_pos (by exact_mod_cast hi) α

/-- Cumulative power weight $W_n^{(\alpha)} = \sum_{i=1}^n i^\alpha$. -/
noncomputable def powerCumulativeWeight (α : ℝ) (n : ℕ) : ℝ := cumulativeWeight (powerWeight α) n

/-- Unfolding identity for `powerCumulativeWeight`. -/
theorem powerCumulativeWeight_def (α : ℝ) (n : ℕ) :
    powerCumulativeWeight α n = cumulativeWeight (powerWeight α) n := by rfl

/-- Power-weight Bernoulli parameter $p_j = j^\alpha / \sum_{i=1}^j i^\alpha$. -/
noncomputable def powerAttachmentProb (α : ℝ) (j : ℕ) : ℝ := attachmentProb (powerWeight α) j

/-- Unfolding identity for `powerAttachmentProb`. -/
theorem powerAttachmentProb_def (α : ℝ) (j : ℕ) :
    powerAttachmentProb α j = attachmentProb (powerWeight α) j := by rfl

/-- Second-order harmonic number $H_n^{(2)} = \sum_{k=1}^n 1 / k^2$. -/
noncomputable def secondHarmonic (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2

/-- Unfolding identity for `secondHarmonic`. -/
theorem secondHarmonic_def (n : ℕ) : secondHarmonic n = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ 2 := by
  rfl

/-- At index zero the second-order harmonic sum vanishes. -/
@[simp]
theorem secondHarmonic_zero : secondHarmonic 0 = 0 := by simp [secondHarmonic]

/-- Stepwise recurrence $H_{n+1}^{(2)} = H_n^{(2)} + 1 / (n + 1)^2$. -/
theorem secondHarmonic_succ (n : ℕ) :
    secondHarmonic (n + 1) = secondHarmonic n + 1 / (n + 1 : ℝ) ^ 2 := by
  have h := Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)
  simpa [secondHarmonic, Nat.cast_add, Nat.cast_one] using h

/-- Convergence of the second-order harmonic numbers $H_n^{(2)} \to \pi^2 / 6$. -/
theorem tendsto_secondHarmonic :
    Filter.Tendsto secondHarmonic Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
  refine (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp only [Function.comp_apply, secondHarmonic_def, sum_Icc_one_eq_sum_range]
  rw [Finset.sum_range_succ']
  simp

/-- Real part of $\zeta(2)$ equals $\pi^2 / 6$. -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h := congrArg Complex.re riemannZeta_two
  have hcast : ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; rfl
  rwa [hcast, Complex.ofReal_re] at h

/-- For $\alpha < -1$, $\mathrm{Re}\,\zeta(-\alpha) = \sum_{k=0}^\infty (k + 1)^\alpha$. -/
theorem riemannZeta_neg_re_eq_tsum {α : ℝ} (hα : α < -1) :
    (riemannZeta (-(α : ℂ))).re = ∑' k : ℕ, ((k + 1 : ℝ) ^ α) := by
  have hre : 1 < (-(α : ℂ)).re := by simp only [Complex.neg_re, Complex.ofReal_re]; linarith
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hterm : ∀ k : ℕ, (1 / (k + 1 : ℂ) ^ (-(α : ℂ))) = ((((k : ℝ) + 1) ^ α : ℝ) : ℂ) := by
    intro k
    have hk0 : 0 ≤ (k : ℝ) + 1 := by positivity
    have hc : (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    have ha : -(α : ℂ) = (((-α : ℝ) : ℂ)) := by push_cast; rfl
    rw [hc, ha, ← Complex.ofReal_cpow hk0, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hk0,
      neg_neg]
  simp_rw [hterm] at hzeta
  rw [← Complex.ofReal_tsum] at hzeta
  simpa using congrArg Complex.re hzeta

/-- For $\alpha < -1$, $\mathrm{Re}\,\zeta(-\alpha)$ is strictly positive. -/
theorem riemannZeta_neg_re_pos {α : ℝ} (hα : α < -1) : 0 < (riemannZeta (-(α : ℂ))).re := by
  rw [riemannZeta_neg_re_eq_tsum hα]
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ α) := by
    have hs : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ α) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hα)
    simpa [Nat.cast_add, Nat.cast_one] using hs
  have hle := hsum.le_tsum 0 fun k _ ↦ by positivity
  have hone : (((0 : ℕ) : ℝ) + 1) ^ α = 1 := by simp
  linarith

/-- In the summable regime $\alpha < -1$, cumulative power weights converge to $\zeta(-\alpha)$. -/
theorem tendsto_powerCumulativeWeight_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Filter.Tendsto (powerCumulativeWeight α) Filter.atTop (nhds (riemannZeta (-(α : ℂ))).re) := by
  rw [riemannZeta_neg_re_eq_tsum hα]
  have hsum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ α) := by
    have hs : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ α) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hα)
    simpa [Nat.cast_add, Nat.cast_one] using hs
  refine hsum.hasSum.tendsto_sum_nat.congr fun n ↦ ?_
  rw [powerCumulativeWeight_def, cumulativeWeight_def, sum_Icc_one_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [powerWeight_def]

/-! ### Coupled Infinite-Tree Probability Space -/

/-- Canonical coupled sample space $\prod_{m=0}^\infty \mathrm{Fin}(m + 1)$ of 0-indexed parent
selections for an infinite recursive tree. -/
abbrev TreeSampleSpace : Type := ∀ m : ℕ, Fin (m + 1)

private theorem sum_stepPMF_aux (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (m : ℕ) :
    ∑ c : Fin (m + 1), ENNReal.ofReal (w (c.val + 1) / cumulativeWeight w (m + 1)) = 1 := by
  have hW : 0 < cumulativeWeight w (m + 1) := cumulativeWeight_pos hw (Nat.le_add_left 1 m)
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦
    div_nonneg (hw (c.val + 1) (Nat.le_add_left 1 c.val)).le hW.le]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k ↦ w (k + 1)) (m + 1),
    ← sum_Icc_one_eq_sum_range, ← cumulativeWeight_def, div_self hW.ne', ENNReal.ofReal_one]

/-- Single-step probability mass function on $\mathrm{Fin}(m + 1)$ assigning probability
$w_{c+1} / W_{m+1}$ to choice $c$ when vertex $m + 2$ attaches to $\{1, \ldots, m + 1\}$. -/
noncomputable def stepPMF (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (m : ℕ) : PMF (Fin (m + 1)) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (w (c.val + 1) / cumulativeWeight w (m + 1)))
    (sum_stepPMF_aux w hw m)

/-- Pointwise mass formula for `stepPMF`. -/
@[simp]
theorem stepPMF_apply (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (m : ℕ) (c : Fin (m + 1)) :
    stepPMF w hw m c = ENNReal.ofReal (w (c.val + 1) / cumulativeWeight w (m + 1)) :=
  PMF.ofFintype_apply _ c

/-- Product probability measure on `TreeSampleSpace` coupling all weighted recursive trees for a
positive deterministic weight sequence $w$. -/
noncomputable def treeMeasure (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    MeasureTheory.Measure TreeSampleSpace :=
  MeasureTheory.Measure.infinitePi (fun m ↦ (stepPMF w hw m).toMeasure)

/-- Unfolding identity for `treeMeasure`. -/
theorem treeMeasure_def (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    treeMeasure w hw = MeasureTheory.Measure.infinitePi (fun m ↦ (stepPMF w hw m).toMeasure) := by
  rfl

/-- `treeMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTreeMeasure (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    MeasureTheory.IsProbabilityMeasure (treeMeasure w hw) := by
  rw [treeMeasure_def]; infer_instance

/-- Coupled infinite-tree probability measure specialized to power weights $w_i = i^\alpha$. -/
noncomputable def powerTreeMeasure (α : ℝ) : MeasureTheory.Measure TreeSampleSpace :=
  treeMeasure (powerWeight α) (powerWeight_pos α)

/-- Unfolding identity for `powerTreeMeasure`. -/
theorem powerTreeMeasure_def (α : ℝ) :
    powerTreeMeasure α = treeMeasure (powerWeight α) (powerWeight_pos α) := by rfl

/-- `powerTreeMeasure` is a probability measure for every real $\alpha$. -/
instance instIsProbabilityMeasurePowerTreeMeasure (α : ℝ) :
    MeasureTheory.IsProbabilityMeasure (powerTreeMeasure α) :=
  instIsProbabilityMeasureTreeMeasure (powerWeight α) (powerWeight_pos α)

/-- 1-indexed parent $K_n(\omega) \in \{1, \ldots, n - 1\}$ chosen by vertex $n \ge 2$ (taking value
$0$ for $n < 2$). -/
def parentChoice (n : ℕ) (ω : TreeSampleSpace) : ℕ :=
  if n < 2 then 0 else (ω (n - 2)).val + 1

/-- Unfolding identity for `parentChoice`. -/
theorem parentChoice_def (n : ℕ) (ω : TreeSampleSpace) :
    parentChoice n ω = if n < 2 then 0 else (ω (n - 2)).val + 1 := by rfl

/-- For $n \ge 2$, `parentChoice n ω` reads coordinate $n - 2$ shifted by $1$. -/
theorem parentChoice_of_ge_two {n : ℕ} (hn : 2 ≤ n) (ω : TreeSampleSpace) :
    parentChoice n ω = (ω (n - 2)).val + 1 := by
  rw [parentChoice_def, ite_eq_right_iff]; omega

/-- Every vertex $n \ge 2$ attaches to a strictly earlier vertex $1 \le K_n(\omega) < n$. -/
theorem parentChoice_mem_Ico {n : ℕ} (hn : 2 ≤ n) (ω : TreeSampleSpace) :
    1 ≤ parentChoice n ω ∧ parentChoice n ω < n := by
  rw [parentChoice_of_ge_two hn]; have hlt := (ω (n - 2)).isLt; omega

/-- `parentChoice n` is measurable on `TreeSampleSpace`. -/
theorem measurable_parentChoice (n : ℕ) : Measurable (parentChoice n) := by
  by_cases hn : n < 2
  · have heq : parentChoice n = fun _ ↦ 0 := by ext ω; simp [parentChoice, hn]
    rw [heq]; exact measurable_const
  · have heq : parentChoice n = (fun c : Fin (n - 2 + 1) ↦ c.val + 1) ∘ fun ω ↦ ω (n - 2) := by
      ext ω; simp [parentChoice, hn]
    rw [heq]; exact Measurable.of_discrete.comp (measurable_pi_apply (n - 2))

/-- The parent choices $(K_{m+2})_{m \ge 0}$ are mutually independent under `treeMeasure`. -/
theorem iIndepFun_parentChoice (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    ProbabilityTheory.iIndepFun (fun m ω ↦ parentChoice (m + 2) ω) (treeMeasure w hw) := by
  have heq : (fun m (ω : TreeSampleSpace) ↦ parentChoice (m + 2) ω) =
      fun m (ω : TreeSampleSpace) ↦ (ω m).val + 1 := by
    ext m ω; rw [parentChoice_of_ge_two (Nat.le_add_left 2 m)]; rfl
  rw [heq, treeMeasure_def]
  exact iIndepFun_infinitePi (X := fun m (c : Fin (m + 1)) ↦ c.val + 1)
    fun _ ↦ Measurable.of_discrete

/-- Exact parent-selection law $\mathbb{P}(K_n = i) = w_i / W_{n-1}$ for $2 \le n$ and
$1 \le i < n$. -/
theorem measureReal_parentChoice_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n i : ℕ}
    (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    (treeMeasure w hw).real {ω | parentChoice n ω = i} = w i / cumulativeWeight w (n - 1) := by
  let m : ℕ := n - 2
  let c : Fin (m + 1) := ⟨i - 1, by omega⟩
  have hset : {ω : TreeSampleSpace | parentChoice n ω = i} = (fun ω ↦ ω m) ⁻¹' {c} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, parentChoice_of_ge_two hn,
      Fin.ext_iff]
    dsimp [m, c]; omega
  have hc1 : c.val + 1 = i := by dsimp [c]; omega
  have hm1 : m + 1 = n - 1 := by dsimp [m]; omega
  have hmeas : treeMeasure w hw {ω | parentChoice n ω = i} =
      ENNReal.ofReal (w i / cumulativeWeight w (n - 1)) := by
    rw [hset, treeMeasure_def,
      ← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton c),
      Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ c (measurableSet_singleton c),
      stepPMF_apply, hc1, hm1]
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal]
  exact div_nonneg (hw i hi1).le (cumulativeWeight_pos hw (by omega)).le

/-- Insertion depth $D_n(\omega)$ of vertex $n$, with $D_0 = D_1 = 0$ and
$D_n = 1 + D_{K_n}$ for $n \ge 2$. -/
def vertexDepth : ℕ → TreeSampleSpace → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, ω =>
    have : (ω m).val + 1 < m + 2 := by have h := (ω m).isLt; omega
    1 + vertexDepth ((ω m).val + 1) ω

/-- At index zero `vertexDepth` is zero. -/
@[simp]
theorem vertexDepth_zero (ω : TreeSampleSpace) : vertexDepth 0 ω = 0 := by simp [vertexDepth]

/-- Root vertex $1$ has depth $D_1 = 0$. -/
@[simp]
theorem vertexDepth_one (ω : TreeSampleSpace) : vertexDepth 1 ω = 0 := by simp [vertexDepth]

/-- Recursive depth identity $D_n = 1 + D_{K_n}$ for $n \ge 2$. -/
theorem vertexDepth_eq_one_add {n : ℕ} (hn : 2 ≤ n) (ω : TreeSampleSpace) :
    vertexDepth n ω = 1 + vertexDepth (parentChoice n ω) ω := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [vertexDepth, parentChoice_of_ge_two (Nat.le_add_left 2 m)]
  rfl

/-- Vertex $2$ always attaches to the root and has depth $D_2 = 1$. -/
@[simp]
theorem vertexDepth_two (ω : TreeSampleSpace) : vertexDepth 2 ω = 1 := by
  have hp : parentChoice 2 ω = 1 := by
    rw [parentChoice_of_ge_two le_rfl]; have h0 := (ω 0).isLt; omega
  rw [vertexDepth_eq_one_add le_rfl, hp, vertexDepth_one]

/-- Deterministic upper bound $D_n(\omega) \le n - 1$ for all $n$ and $\omega$. -/
theorem vertexDepth_le_sub_one (n : ℕ) (ω : TreeSampleSpace) : vertexDepth n ω ≤ n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · rw [vertexDepth_eq_one_add hn]
      have hmem := parentChoice_mem_Ico hn ω
      have hrec := ih (parentChoice n ω) hmem.2
      omega

/-- `vertexDepth n` depends only on the parent coordinates below $n - 1$. -/
theorem vertexDepth_congr_of_lt {n : ℕ} {ω₁ ω₂ : TreeSampleSpace}
    (h : ∀ m < n - 1, ω₁ m = ω₂ m) : vertexDepth n ω₁ = vertexDepth n ω₂ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · have hp : parentChoice n ω₁ = parentChoice n ω₂ := by
        rw [parentChoice_of_ge_two hn, parentChoice_of_ge_two hn, h (n - 2) (by omega)]
      rw [vertexDepth_eq_one_add hn, vertexDepth_eq_one_add hn, hp]
      have hmem := parentChoice_mem_Ico hn ω₂
      exact congrArg (1 + ·) (ih (parentChoice n ω₂) hmem.2 fun m hm ↦ h m (by omega))

/-- `vertexDepth n` is measurable with respect to the block $\sigma$-algebra of coordinates below
$n - 1$. -/
private theorem measurable_blockSigma_vertexDepth (n : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun m (ω : TreeSampleSpace) ↦ ω m)
      (Set.Iio (n - 1))] (vertexDepth n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let mσ := TauCeti.Probability.blockSigma (fun m (ω : TreeSampleSpace) ↦ ω m)
      (Set.Iio (n - 1))
    rcases lt_or_ge n 2 with hn | hn
    · have hconst : vertexDepth n = fun _ ↦ 0 := by ext ω; interval_cases n <;> simp
      rw [hconst]; exact @measurable_const ℕ TreeSampleSpace _ mσ 0
    · have hm_coord : Measurable[mσ] (fun ω : TreeSampleSpace ↦ ω (n - 2)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun m (ω : TreeSampleSpace) ↦ ω m) (S := Set.Iio (n - 1))
          (show n - 2 ∈ Set.Iio (n - 1) by simp only [Set.mem_Iio]; omega)
      have hm_parent : Measurable[mσ] (parentChoice n) := by
        have heq : parentChoice n = (fun c : Fin (n - 2 + 1) ↦ c.val + 1) ∘
            fun ω ↦ ω (n - 2) := by ext ω; exact parentChoice_of_ge_two hn ω
        rw [heq]; exact Measurable.of_discrete.comp hm_coord
      have hdecomp : vertexDepth n = fun ω ↦ ∑ i ∈ Finset.Ico 1 n,
          if parentChoice n ω = i then 1 + vertexDepth i ω else 0 := by
        ext ω; have hmem := parentChoice_mem_Ico hn ω
        rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hnot ↦
          (hnot (Finset.mem_Ico.mpr hmem)).elim, vertexDepth_eq_one_add hn]
      rw [hdecomp]; refine Finset.measurable_sum (Finset.Ico 1 n) fun i hi ↦ ?_
      have hi_lt : i < n := (Finset.mem_Ico.mp hi).2
      have hmono : TauCeti.Probability.blockSigma (fun m (ω : TreeSampleSpace) ↦ ω m)
          (Set.Iio (i - 1)) ≤ mσ :=
        TauCeti.Probability.blockSigma_mono fun k hk ↦ by simp only [Set.mem_Iio] at hk ⊢; omega
      exact Measurable.ite (hm_parent (measurableSet_singleton i))
        (Measurable.of_discrete.comp ((ih i hi_lt).mono hmono le_rfl))
        (@measurable_const ℕ TreeSampleSpace _ mσ 0)

/-- `vertexDepth n` is measurable on `TreeSampleSpace`. -/
theorem measurable_vertexDepth (n : ℕ) : Measurable (vertexDepth n) :=
  (measurable_blockSigma_vertexDepth n).mono
    (TauCeti.Probability.blockSigma_le _ fun m _ ↦ measurable_pi_apply m) le_rfl

/-- For any $i < n$ with $n \ge 2$, the depth $D_i$ is independent of the parent choice $K_n$. -/
theorem indepFun_vertexDepth_parentChoice {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {i n : ℕ}
    (hn : 2 ≤ n) (hin : i < n) :
    ProbabilityTheory.IndepFun (vertexDepth i) (parentChoice n) (treeMeasure w hw) := by
  rw [treeMeasure_def]
  have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun m ↦ (stepPMF w hw m).toMeasure) (S := Set.Iio (n - 2)) (T := {n - 2})
    (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
  have hm_left : Measurable[TauCeti.Probability.blockSigma (fun m (ω : TreeSampleSpace) ↦ ω m)
      (Set.Iio (n - 2))] (vertexDepth i) :=
    (measurable_blockSigma_vertexDepth i).mono
      (TauCeti.Probability.blockSigma_mono fun k hk ↦ by
        simp only [Set.mem_Iio] at hk ⊢; omega) le_rfl
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict] at hm_left
  obtain ⟨f, hf_meas, hf_eq⟩ := hm_left.exists_eq_measurable_comp
  let idx : ({n - 2} : Set ℕ) := ⟨n - 2, rfl⟩
  let g : (∀ m : ({n - 2} : Set ℕ), Fin (m.1 + 1)) → ℕ :=
    (fun c : Fin (idx.1 + 1) ↦ c.val + 1) ∘ fun y ↦ y idx
  have hg_meas : Measurable g :=
    (Measurable.of_discrete (f := fun c : Fin (idx.1 + 1) ↦ c.val + 1)).comp
      (measurable_pi_apply idx)
  have hcomp := hind.comp hf_meas hg_meas
  have hL : (f ∘ fun x : TreeSampleSpace ↦ (Set.Iio (n - 2)).domRestrict x) = vertexDepth i :=
    hf_eq.symm
  have hR : (g ∘ fun x : TreeSampleSpace ↦ ({n - 2} : Set ℕ).domRestrict x) = parentChoice n := by
    ext ω; simp [g, idx, Set.domRestrict, parentChoice_of_ge_two hn]
  rwa [hL, hR] at hcomp

/-- Every real-cast depth $D_n$ belongs to $L^p$ for all $p \in [0, \infty]$ because $D_n$ is
bounded by $n - 1$. -/
theorem memLp_vertexDepth (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ) (p : ℝ≥0∞) :
    MeasureTheory.MemLp (fun ω ↦ (vertexDepth n ω : ℝ)) p (treeMeasure w hw) := by
  refine MemLp.of_bound
    ((measurable_from_nat.comp (measurable_vertexDepth n)).aestronglyMeasurable)
    ((n - 1 : ℕ) : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast vertexDepth_le_sub_one n ω

/-- Pointer-chasing traversal cost (`TRACE-TO-ROOT`) counting parent hops from $v$ until reaching
the root $1$. -/
def traceToRoot (ω : TreeSampleSpace) (v : ℕ) : ℕ :=
  if hv : v ≤ 1 then 0
  else
    have : parentChoice v ω < v := (parentChoice_mem_Ico (by omega) ω).2
    traceToRoot ω (parentChoice v ω) + 1
termination_by v

/-- Unfolding recurrence for `traceToRoot`. -/
theorem traceToRoot_eq_ite (ω : TreeSampleSpace) (v : ℕ) :
    traceToRoot ω v = if v ≤ 1 then 0 else traceToRoot ω (parentChoice v ω) + 1 := by
  rw [traceToRoot]; split_ifs <;> rfl

/-- Pointer chasing from any vertex $v \ge 1$ performs exactly $D_v(\omega)$ traversals. -/
theorem traceToRoot_eq_vertexDepth {v : ℕ} (hv : 1 ≤ v) (ω : TreeSampleSpace) :
    traceToRoot ω v = vertexDepth v ω := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [traceToRoot_eq_ite]
    split_ifs with hv1
    · rw [Nat.le_antisymm hv1 hv, vertexDepth_one]
    · have hv2 : 2 ≤ v := by omega
      have hmem := parentChoice_mem_Ico hv2 ω
      rw [ih (parentChoice v ω) hmem.2 hmem.1, vertexDepth_eq_one_add hv2, add_comm]

/-- Total path length $T_n(\omega) = \sum_{i=1}^n D_i(\omega)$ of the tree on $\{1, \ldots, n\}$. -/
def totalPathLength (n : ℕ) (ω : TreeSampleSpace) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (vertexDepth i ω : ℝ)

/-- Unfolding identity for `totalPathLength`. -/
theorem totalPathLength_def (n : ℕ) (ω : TreeSampleSpace) :
    totalPathLength n ω = ∑ i ∈ Finset.Icc 1 n, (vertexDepth i ω : ℝ) := by rfl

/-- At $n = 0$ the total path length is zero. -/
@[simp]
theorem totalPathLength_zero (ω : TreeSampleSpace) : totalPathLength 0 ω = 0 := by
  simp [totalPathLength]

/-- At $n = 1$ the total path length is $D_1 = 0$. -/
@[simp]
theorem totalPathLength_one (ω : TreeSampleSpace) : totalPathLength 1 ω = 0 := by
  simp [totalPathLength]

/-- Stepwise recurrence $T_{n+1} = T_n + D_{n+1}$ for total path length. -/
theorem totalPathLength_succ (n : ℕ) (ω : TreeSampleSpace) :
    totalPathLength (n + 1) ω = totalPathLength n ω + (vertexDepth (n + 1) ω : ℝ) := by
  simpa [totalPathLength] using
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 n) (fun i ↦ (vertexDepth i ω : ℝ))

/-- `totalPathLength n` is measurable on `TreeSampleSpace`. -/
theorem measurable_totalPathLength (n : ℕ) : Measurable (totalPathLength n) :=
  Finset.measurable_sum (Finset.Icc 1 n) fun i _ ↦
    measurable_from_nat.comp (measurable_vertexDepth i)

/-- `totalPathLength n` belongs to $L^p$ for all $p \in [0, \infty]$. -/
theorem memLp_totalPathLength (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ) (p : ℝ≥0∞) :
    MeasureTheory.MemLp (totalPathLength n) p (treeMeasure w hw) :=
  memLp_finsetSum (Finset.Icc 1 n) fun i _ ↦ memLp_vertexDepth w hw i p

/-- Finite prefix $(\omega_0, \ldots, \omega_{m-1})$ of the coupled parent-choice sample $\omega$,
recording the first $m$ parent selections $(K_2, \ldots, K_{m+1})$. -/
def treePrefix (m : ℕ) (ω : TreeSampleSpace) : ∀ k : Fin m, Fin (k.val + 1) :=
  fun k ↦ ω k.val

/-- Unfolding identity for `treePrefix`. -/
theorem treePrefix_def (m : ℕ) (ω : TreeSampleSpace) :
    treePrefix m ω = fun k : Fin m ↦ ω k.val := by rfl

/-- Coordinate evaluation of `treePrefix`. -/
@[simp, grind =]
theorem treePrefix_apply (m : ℕ) (ω : TreeSampleSpace) (k : Fin m) :
    treePrefix m ω k = ω k.val := by rfl

/-- `treePrefix m` is measurable on `TreeSampleSpace`. -/
theorem measurable_treePrefix (m : ℕ) : Measurable (treePrefix m) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val

/-- `totalPathLength n` depends only on the finite $n$-vertex tree prefix `treePrefix (n - 1)`. -/
theorem totalPathLength_congr_of_treePrefix {n : ℕ} {ω₁ ω₂ : TreeSampleSpace}
    (h : treePrefix (n - 1) ω₁ = treePrefix (n - 1) ω₂) :
    totalPathLength n ω₁ = totalPathLength n ω₂ := by
  rw [totalPathLength_def, totalPathLength_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  refine vertexDepth_congr_of_lt fun m hm ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  simpa using congr_fun h ⟨m, by omega⟩

private def extendTreePrefix (m : ℕ) (x : ∀ k : Fin m, Fin (k.val + 1)) : TreeSampleSpace :=
  fun j ↦ if hj : j < m then x ⟨j, hj⟩ else 0

private theorem treePrefix_extendTreePrefix (m : ℕ) (x : ∀ k : Fin m, Fin (k.val + 1)) :
    treePrefix m (extendTreePrefix m x) = x := by
  ext k
  simp [extendTreePrefix, k.isLt]

private theorem measurableSet_prefixSpace {m : ℕ} (s : Set (∀ k : Fin m, Fin (k.val + 1))) :
    MeasurableSet s := by
  have hsingle : ∀ x : ∀ k : Fin m, Fin (k.val + 1), MeasurableSet ({x} : Set _) := by
    intro x
    have hpi : ({x} : Set (∀ k : Fin m, Fin (k.val + 1))) =
        (Set.univ : Set (Fin m)).pi (fun k ↦ {x k}) := by
      ext y; simp [funext_iff]
    rw [hpi]
    exact MeasurableSet.univ_pi fun k ↦ measurableSet_singleton (x k)
  have hunion : s = ⋃ x ∈ s, ({x} : Set (∀ k : Fin m, Fin (k.val + 1))) := by
    ext y; simp
  rw [hunion]
  exact s.toFinite.measurableSet_biUnion fun x _ ↦ hsingle x

/-- Any observable on `TreeSampleSpace` depending only on `treePrefix m` is measurable with respect
to `MeasurableSpace.comap (treePrefix m) inferInstance`. -/
theorem measurable_comap_treePrefix_of_congr {β : Type*} [MeasurableSpace β] {m : ℕ}
    {h : TreeSampleSpace → β}
    (hcongr : ∀ ω₁ ω₂ : TreeSampleSpace, treePrefix m ω₁ = treePrefix m ω₂ → h ω₁ = h ω₂) :
    Measurable[MeasurableSpace.comap (treePrefix m) inferInstance] h := by
  let H : (∀ k : Fin m, Fin (k.val + 1)) → β := fun x ↦ h (extendTreePrefix m x)
  have hH : Measurable H := fun s _ ↦ measurableSet_prefixSpace (H ⁻¹' s)
  have heq : h = H ∘ treePrefix m := by
    ext ω
    exact hcongr ω (extendTreePrefix m (treePrefix m ω))
      (treePrefix_extendTreePrefix m (treePrefix m ω)).symm
  rw [heq]
  exact hH.comp (comap_measurable (treePrefix m))

/-- `totalPathLength n` is measurable with respect to the $\sigma$-algebra generated by the finite
$n$-vertex tree `treePrefix (n - 1)`. -/
theorem measurable_comap_treePrefix_totalPathLength (n : ℕ) :
    Measurable[MeasurableSpace.comap (treePrefix (n - 1)) inferInstance] (totalPathLength n) :=
  measurable_comap_treePrefix_of_congr fun _ _ ↦ totalPathLength_congr_of_treePrefix

/-! ### Insertion-Depth Generating Function and Bernoulli Representation -/

private theorem integrable_zpow_vertexDepth (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (n : ℕ)
    (z : ℝ) : Integrable (fun ω ↦ z ^ vertexDepth n ω) (treeMeasure w hw) := by
  let M : ℝ := ∑ k ∈ Finset.range (n + 1), |z| ^ k
  refine Integrable.of_bound
    (((measurable_id.const_pow z).comp (measurable_vertexDepth n)).aestronglyMeasurable) M
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hmem : vertexDepth n ω ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]; have hle := vertexDepth_le_sub_one n ω; omega
  exact Finset.single_le_sum (fun k _ ↦ by positivity) hmem

/-- Conditioning recurrence $F_n(z) = z \sum_{i=1}^{n-1} (w_i / W_{n-1}) F_i(z)$ for the
insertion-depth generating function $F_n(z) = \mathbb{E}[z^{D_n}]$. -/
private theorem integral_zpow_vertexDepth_step {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ}
    (hn : 2 ≤ n) (z : ℝ) :
    (∫ ω, z ^ vertexDepth n ω ∂treeMeasure w hw) =
      z * (∑ i ∈ Finset.Icc 1 (n - 1),
        w i * ∫ ω, z ^ vertexDepth i ω ∂treeMeasure w hw) / cumulativeWeight w (n - 1) := by
  let μ := treeMeasure w hw
  let indNat (i k : ℕ) : ℝ := if k = i then 1 else 0
  let ind (i : ℕ) (ω : TreeSampleSpace) : ℝ := indNat i (parentChoice n ω)
  have hpoint : (fun ω ↦ z ^ vertexDepth n ω) = fun ω ↦ ∑ i ∈ Finset.Icc 1 (n - 1),
      z * (z ^ vertexDepth i ω * ind i ω) := by
    ext ω
    have hmem := parentChoice_mem_Ico hn ω
    have hmem' : parentChoice n ω ∈ Finset.Icc 1 (n - 1) := by rw [Finset.mem_Icc]; omega
    have hsum_eq : (∑ i ∈ Finset.Icc 1 (n - 1), z * (z ^ vertexDepth i ω * ind i ω)) =
        z * z ^ vertexDepth (parentChoice n ω) ω := by
      rw [Finset.sum_eq_single_of_mem (parentChoice n ω) hmem' fun i _ hne ↦ by
        simp [ind, indNat, hne.symm]]
      simp [ind, indNat]
    rw [hsum_eq, vertexDepth_eq_one_add hn, pow_add, pow_one]
  have hint_ind : ∀ i : ℕ, Integrable (ind i) μ := fun i ↦ by
    have heq : ind i = Set.indicator {ω | parentChoice n ω = i} (1 : TreeSampleSpace → ℝ) := by
      ext ω; simp [ind, indNat, Set.indicator]
    rw [heq]
    exact (integrable_const 1).indicator (measurable_parentChoice n (measurableSet_singleton i))
  have hind_pair : ∀ i : ℕ, i < n → IndepFun (fun ω ↦ z ^ vertexDepth i ω) (ind i) μ :=
    fun i hi_lt ↦ (indepFun_vertexDepth_parentChoice hw hn hi_lt).comp
      (measurable_id.const_pow z) (Measurable.of_discrete (f := indNat i))
  have hint_term : ∀ i ∈ Finset.Icc 1 (n - 1), Integrable
      (fun ω ↦ z * (z ^ vertexDepth i ω * ind i ω)) μ := fun i hi ↦
    ((hind_pair i (by have := (Finset.mem_Icc.mp hi).2; omega)).integrable_mul
      (integrable_zpow_vertexDepth w hw i z) (hint_ind i)).const_mul z
  rw [hpoint, integral_finsetSum (Finset.Icc 1 (n - 1)) hint_term]
  have hterm_eq : ∀ i ∈ Finset.Icc 1 (n - 1),
      (∫ ω, z * (z ^ vertexDepth i ω * ind i ω) ∂μ) =
        z * (w i * ∫ ω, z ^ vertexDepth i ω ∂μ) / cumulativeWeight w (n - 1) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hi_lt : i < n := by omega
    have hind_int : (∫ ω, ind i ω ∂μ) = w i / cumulativeWeight w (n - 1) := by
      let ev : Set TreeSampleSpace := {ω | parentChoice n ω = i}
      have hev : MeasurableSet ev := measurable_parentChoice n (measurableSet_singleton i)
      have heq : ind i = Set.indicator ev (1 : TreeSampleSpace → ℝ) := by
        ext ω; simp [ind, indNat, ev, Set.indicator]
      rw [heq, integral_indicator_one hev]
      exact measureReal_parentChoice_eq hw hn hi1 hi_lt
    have hmul_int : (∫ ω, z ^ vertexDepth i ω * ind i ω ∂μ) =
        (∫ ω, z ^ vertexDepth i ω ∂μ) * (∫ ω, ind i ω ∂μ) :=
      (hind_pair i hi_lt).integral_fun_mul_eq_mul_integral
        (integrable_zpow_vertexDepth w hw i z).aestronglyMeasurable
        (hint_ind i).aestronglyMeasurable
    rw [integral_const_mul, hmul_int, hind_int]
    ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, ← Finset.mul_sum]

/-- Probability-generating function of insertion depth: for every $n \ge 1$ and $z \in \mathbb{R}$,
$\mathbb{E}[z^{D_n}] = \prod_{j=1}^{n-1} (1 - p_j + p_j z)$. -/
theorem integral_zpow_vertexDepth {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ} (hn : 1 ≤ n)
    (z : ℝ) :
    (∫ ω, z ^ vertexDepth n ω ∂treeMeasure w hw) =
      ∏ j ∈ Finset.Icc 1 (n - 1), (1 - attachmentProb w j + attachmentProb w j * z) := by
  let F : ℕ → ℝ := fun k ↦ ∫ ω, z ^ vertexDepth k ω ∂treeMeasure w hw
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.Icc 1 m, w i * F i
  have hS : ∀ m : ℕ, 1 ≤ m →
      S m / cumulativeWeight w m =
        ∏ j ∈ Finset.Icc 2 m, (1 - attachmentProb w j + attachmentProb w j * z) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hF1 : F 1 = 1 := by simp [F]
      simp [S, hF1, (hw 1 le_rfl).ne']
    | succ m hm ih =>
      have hstep : F (m + 1) = z * S m / cumulativeWeight w m := by
        simpa [F, S] using integral_zpow_vertexDepth_step hw (by omega : 2 ≤ m + 1) z
      have hSm1 : S (m + 1) = S m + w (m + 1) * F (m + 1) := by
        simpa [S] using Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun i ↦ w i * F i)
      have hWm : cumulativeWeight w m ≠ 0 := (cumulativeWeight_pos hw hm).ne'
      have hWm1 : cumulativeWeight w (m + 1) ≠ 0 :=
        (cumulativeWeight_pos hw (Nat.le_add_left 1 m)).ne'
      have hratio : (cumulativeWeight w m + w (m + 1) * z) / cumulativeWeight w (m + 1) =
          1 - attachmentProb w (m + 1) + attachmentProb w (m + 1) * z := by
        rw [one_sub_attachmentProb hw (by omega : 2 ≤ m + 1), attachmentProb_def]
        simp only [Nat.add_sub_cancel]; ring
      have halg : S (m + 1) / cumulativeWeight w (m + 1) =
          (S m / cumulativeWeight w m) *
            ((cumulativeWeight w m + w (m + 1) * z) / cumulativeWeight w (m + 1)) := by
        rw [hSm1, hstep]; field_simp [hWm, hWm1]
      rw [halg, ih, hratio, Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1)]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hFn : F n = z * (S (n - 1) / cumulativeWeight w (n - 1)) := by
      simpa [F, S, mul_div_assoc] using integral_zpow_vertexDepth_step hw hn2 z
    change F n = _
    rw [hFn, hS (n - 1) (by omega)]
    have hp1 : 1 - attachmentProb w 1 + attachmentProb w 1 * z = z := by
      rw [attachmentProb_one (hw 1 le_rfl).ne']; ring
    have hicc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hicc, Finset.prod_insert (by simp), hp1]

/-- Bernoulli representation of insertion depth: on any probability space carrying independent
$\{0, 1\}$-valued random variables $B_j$ with $\mathbb{P}(B_j = 1) = p_j$ for
$1 \le j \le n - 1$, the depth $D_n$ has the same law as $\sum_{j=1}^{n-1} B_j$. -/
theorem map_vertexDepth_eq_map_sum_bernoulli
    {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ} (hn : 1 ≤ n)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure P']
    (B : ℕ → Ω' → ℕ) (hB_meas : ∀ j, Measurable (B j))
    (hB_indep : ProbabilityTheory.iIndepFun B P')
    (hB_bern : ∀ j ∈ Finset.Icc 1 (n - 1),
      (∀ ω', B j ω' = 0 ∨ B j ω' = 1) ∧ P'.real {ω' | B j ω' = 1} = attachmentProb w j) :
    MeasureTheory.Measure.map (vertexDepth n) (treeMeasure w hw) =
      MeasureTheory.Measure.map (fun ω' ↦ ∑ j ∈ Finset.Icc 1 (n - 1), B j ω') P' := by
  have hsum_meas : Measurable (fun ω' ↦ ∑ j ∈ Finset.Icc 1 (n - 1), B j ω') :=
    Finset.measurable_sum (Finset.Icc 1 (n - 1)) fun j _ ↦ hB_meas j
  let _ : IsFiniteMeasure ((treeMeasure w hw).map (vertexDepth n)) :=
    (treeMeasure w hw).isFiniteMeasure_map (vertexDepth n)
  let _ : IsFiniteMeasure (P'.map (fun ω' ↦ ∑ j ∈ Finset.Icc 1 (n - 1), B j ω')) :=
    P'.isFiniteMeasure_map _
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn
  intro z hz
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  rw [TauCeti.Probability.pgf_map (measurable_vertexDepth n).aemeasurable,
    TauCeti.Probability.pgf_map hsum_meas.aemeasurable,
    TauCeti.Probability.pgf_def, integral_zpow_vertexDepth hw hn z]
  have hsum_fn : (fun ω' ↦ ∑ j ∈ Finset.Icc 1 (n - 1), B j ω') =
      ∑ j ∈ Finset.Icc 1 (n - 1), B j := by ext ω'; simp
  rw [hsum_fn, TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hB_indep (Finset.Icc 1 (n - 1))
    (fun j _ ↦ (hB_meas j).aemeasurable) hz_abs]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  obtain ⟨h01, hprob⟩ := hB_bern j hj
  rw [TauCeti.Probability.pgf_def]
  let ev : Set Ω' := {ω'' | B j ω'' = 1}
  have hev : MeasurableSet ev := hB_meas j (measurableSet_singleton 1)
  have hbj : (fun ω' ↦ z ^ B j ω') = fun ω' ↦
      (1 : ℝ) + (z - 1) * Set.indicator ev (1 : Ω' → ℝ) ω' := by
    ext ω'; rcases h01 ω' with h0 | h1 <;> [simp [ev, Set.indicator, h0];
      simp [ev, Set.indicator, h1]]
  have hint1 : Integrable (Set.indicator ev (1 : Ω' → ℝ)) P' := (integrable_const 1).indicator hev
  have hind_int : (∫ ω', Set.indicator ev (1 : Ω' → ℝ) ω' ∂P') = attachmentProb w j := by
    rw [integral_indicator_one hev]; exact hprob
  rw [hbj, integral_add (integrable_const 1) (hint1.const_mul (z - 1)), integral_const,
    probReal_univ, one_smul, integral_const_mul, hind_int]
  ring

/-- Canonical Bernoulli coordinate probability mass function on $\mathrm{Fin}\,2$ with success
probability $p_j$ for $j \ge 1$ (and $0$ at $j = 0$). -/
noncomputable def bernoulliStepPMF (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (j : ℕ) :
    PMF (Fin 2) :=
  let p : ℝ := if 1 ≤ j then attachmentProb w j else 0
  have hp0 : 0 ≤ p := by
    dsimp [p]; split_ifs with hj
    · exact (attachmentProb_pos hw hj).le
    · exact le_rfl
  have hp1 : p ≤ 1 := by
    dsimp [p]; split_ifs with hj
    · exact attachmentProb_le_one hw hj
    · norm_num
  PMF.ofFintype (fun b : Fin 2 ↦ if b.val = 1 then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, zero_ne_one, ite_false, Fin.val_one, ite_true]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one])

/-- Pointwise mass formula for `bernoulliStepPMF`. -/
@[simp]
theorem bernoulliStepPMF_apply (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (j : ℕ) (b : Fin 2) :
    bernoulliStepPMF w hw j b =
      if b.val = 1 then ENNReal.ofReal (if 1 ≤ j then attachmentProb w j else 0)
      else ENNReal.ofReal (1 - if 1 ≤ j then attachmentProb w j else 0) :=
  PMF.ofFintype_apply _ b

/-- Product probability measure on $\mathbb{N} \to \mathrm{Fin}\,2$ realizing an explicit sequence
of independent Bernoulli($p_j$) variables. -/
noncomputable def bernoulliSampleMeasure (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    MeasureTheory.Measure (ℕ → Fin 2) :=
  MeasureTheory.Measure.infinitePi (fun j ↦ (bernoulliStepPMF w hw j).toMeasure)

/-- Unfolding identity for `bernoulliSampleMeasure`. -/
theorem bernoulliSampleMeasure_def (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    bernoulliSampleMeasure w hw =
      MeasureTheory.Measure.infinitePi (fun j ↦ (bernoulliStepPMF w hw j).toMeasure) := by
  rfl

/-- `bernoulliSampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliSampleMeasure (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    MeasureTheory.IsProbabilityMeasure (bernoulliSampleMeasure w hw) := by
  rw [bernoulliSampleMeasure_def]; infer_instance

/-- Canonical $\{0, 1\}$-valued $j$th coordinate variable on $\mathbb{N} \to \mathrm{Fin}\,2$. -/
def bernoulliCoord (j : ℕ) (η : ℕ → Fin 2) : ℕ := (η j).val

/-- Unfolding identity for `bernoulliCoord`. -/
theorem bernoulliCoord_def (j : ℕ) :
    bernoulliCoord j = fun η : ℕ → Fin 2 ↦ (η j).val := by
  rfl

/-- Coordinate evaluation of `bernoulliCoord`. -/
@[simp, grind =]
theorem bernoulliCoord_apply (j : ℕ) (η : ℕ → Fin 2) :
    bernoulliCoord j η = (η j).val := by
  rfl

/-- The canonical Bernoulli coordinates are measurable, mutually independent, and satisfy
$\mathbb{P}(B_j = 1) = p_j$ for every $j \ge 1$. -/
theorem bernoulliCoord_properties (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) :
    (∀ j, Measurable (bernoulliCoord j)) ∧
    ProbabilityTheory.iIndepFun bernoulliCoord (bernoulliSampleMeasure w hw) ∧
    ∀ j, 1 ≤ j → (∀ η, bernoulliCoord j η = 0 ∨ bernoulliCoord j η = 1) ∧
      (bernoulliSampleMeasure w hw).real {η | bernoulliCoord j η = 1} = attachmentProb w j := by
  refine ⟨fun j ↦ Measurable.of_discrete.comp (measurable_pi_apply j), ?_, ?_⟩
  · unfold bernoulliCoord bernoulliSampleMeasure
    exact iIndepFun_infinitePi (X := fun _ (b : Fin 2) ↦ b.val) fun _ ↦ Measurable.of_discrete
  · intro j hj
    refine ⟨fun η ↦ by have := (η j).isLt; unfold bernoulliCoord; omega, ?_⟩
    have hset : {η : ℕ → Fin 2 | bernoulliCoord j η = 1} = (fun η ↦ η j) ⁻¹' {(1 : Fin 2)} := by
      ext η; simp [bernoulliCoord, Fin.ext_iff]
    rw [measureReal_def, hset, bernoulliSampleMeasure,
      ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 1),
      Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ 1 (measurableSet_singleton 1)]
    simp only [bernoulliStepPMF, PMF.ofFintype_apply, Fin.val_one, ite_true, ite_eq_left_iff.mpr
      fun h : ¬ 1 ≤ j ↦ (h hj).elim]
    exact ENNReal.toReal_ofReal (attachmentProb_pos hw hj).le

/-- Non-vacuous specialization of `map_vertexDepth_eq_map_sum_bernoulli` to the canonical
Bernoulli product measure `bernoulliSampleMeasure`. -/
theorem map_vertexDepth_eq_bernoulliSampleMeasure {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.Measure.map (vertexDepth n) (treeMeasure w hw) =
      MeasureTheory.Measure.map (fun η ↦ ∑ j ∈ Finset.Icc 1 (n - 1), bernoulliCoord j η)
        (bernoulliSampleMeasure w hw) := by
  obtain ⟨hm, hind, hb⟩ := bernoulliCoord_properties w hw
  exact map_vertexDepth_eq_map_sum_bernoulli hw hn (bernoulliSampleMeasure w hw) bernoulliCoord
    hm hind fun j hj ↦ hb j (Finset.mem_Icc.mp hj).1

private theorem map_natCast_vertexDepth_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i)
    {n : ℕ} (hn : 1 ≤ n) :
    (treeMeasure w hw).map (fun ω ↦ (vertexDepth n ω : ℝ)) = (bernoulliSampleMeasure w hw).map
      (fun η ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (bernoulliCoord j η : ℝ)) := by
  have hm := (bernoulliCoord_properties w hw).1
  have h1 : (treeMeasure w hw).map (fun ω ↦ (vertexDepth n ω : ℝ)) =
      ((treeMeasure w hw).map (vertexDepth n)).map (Nat.cast : ℕ → ℝ) :=
    (Measure.map_map measurable_from_nat (measurable_vertexDepth n)).symm
  have h2 : (bernoulliSampleMeasure w hw).map
        (fun η ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (bernoulliCoord j η : ℝ)) =
      ((bernoulliSampleMeasure w hw).map
        (fun η ↦ ∑ j ∈ Finset.Icc 1 (n - 1), bernoulliCoord j η)).map (Nat.cast : ℕ → ℝ) := by
    rw [Measure.map_map measurable_from_nat
      (Finset.measurable_sum (Finset.Icc 1 (n - 1)) fun j _ ↦ hm j)]; congr 1; ext η; simp
  rw [h1, map_vertexDepth_eq_bernoulliSampleMeasure hw hn, h2]

private theorem integral_bernoulliCoord {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {j : ℕ}
    (hj : 1 ≤ j) :
    (∫ η, (bernoulliCoord j η : ℝ) ∂bernoulliSampleMeasure w hw) = attachmentProb w j := by
  obtain ⟨hm, _, hb⟩ := bernoulliCoord_properties w hw
  obtain ⟨_, hprob⟩ := hb j hj
  let ev : Set (ℕ → Fin 2) := {η | bernoulliCoord j η = 1}
  have hev : MeasurableSet ev := hm j (measurableSet_singleton 1)
  have heq : (fun η ↦ (bernoulliCoord j η : ℝ)) = Set.indicator ev (1 : (ℕ → Fin 2) → ℝ) := by
    ext η; rcases hη : η j with ⟨b, hb'⟩; interval_cases b <;> simp [ev, Set.indicator, hη]
  rw [heq, integral_indicator_one hev, hprob]

private theorem memLp_bernoulliCoord (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ i → 0 < w i) (j : ℕ) :
    MemLp (fun η ↦ (bernoulliCoord j η : ℝ)) 2 (bernoulliSampleMeasure w hw) := by
  refine MemLp.of_bound
    ((measurable_from_nat.comp ((bernoulliCoord_properties w hw).1 j)).aestronglyMeasurable) 1
    (Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hlt := (η j).isLt; unfold bernoulliCoord; exact_mod_cast Nat.le_of_lt_succ hlt

private theorem variance_bernoulliCoord {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {j : ℕ}
    (hj : 1 ≤ j) :
    ProbabilityTheory.variance (fun η ↦ (bernoulliCoord j η : ℝ)) (bernoulliSampleMeasure w hw) =
      attachmentProb w j * (1 - attachmentProb w j) := by
  rw [variance_eq_sub (memLp_bernoulliCoord w hw j)]
  have hsq : (fun η ↦ (bernoulliCoord j η : ℝ)) ^ 2 = fun η ↦ (bernoulliCoord j η : ℝ) := by
    ext η; simp only [Pi.pow_apply]; rcases hη : η j with ⟨b, hb'⟩; interval_cases b <;> simp [hη]
  rw [hsq, integral_bernoulliCoord hw hj]; ring

/-- Exact expected insertion depth $\mathbb{E}[D_n] = \sum_{j=1}^{n-1} p_j$ for every $n \ge 1$. -/
theorem integral_vertexDepth_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, (vertexDepth n ω : ℝ) ∂treeMeasure w hw) =
      ∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb w j := by
  have hm := (bernoulliCoord_properties w hw).1
  have hX : Measurable (fun ω ↦ (vertexDepth n ω : ℝ)) :=
    measurable_from_nat.comp (measurable_vertexDepth n)
  have hY : Measurable (fun η ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (bernoulliCoord j η : ℝ)) :=
    Finset.measurable_sum (Finset.Icc 1 (n - 1)) fun j _ ↦ measurable_from_nat.comp (hm j)
  calc
    (∫ ω, (vertexDepth n ω : ℝ) ∂treeMeasure w hw)
      = ∫ x : ℝ, x ∂((treeMeasure w hw).map (fun ω ↦ (vertexDepth n ω : ℝ))) :=
        (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ η, (∑ j ∈ Finset.Icc 1 (n - 1), (bernoulliCoord j η : ℝ))
          ∂bernoulliSampleMeasure w hw := by
        rw [map_natCast_vertexDepth_eq hw hn]
        exact integral_map hY.aemeasurable aestronglyMeasurable_id
    _ = ∑ j ∈ Finset.Icc 1 (n - 1), ∫ η, (bernoulliCoord j η : ℝ) ∂bernoulliSampleMeasure w hw :=
        integral_finsetSum _ fun j _ ↦ (memLp_bernoulliCoord w hw j).integrable one_le_two
    _ = ∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb w j :=
        Finset.sum_congr rfl fun j hj ↦ integral_bernoulliCoord hw (Finset.mem_Icc.mp hj).1

/-- Exact insertion-depth variance $\mathrm{Var}(D_n) = \sum_{j=1}^{n-1} p_j (1 - p_j)$ for every
$n \ge 1$. -/
theorem variance_vertexDepth_eq {w : ℕ → ℝ} (hw : ∀ i, 1 ≤ i → 0 < w i) {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.variance (fun ω ↦ (vertexDepth n ω : ℝ)) (treeMeasure w hw) =
      ∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb w j * (1 - attachmentProb w j) := by
  obtain ⟨hm, hind, _⟩ := bernoulliCoord_properties w hw
  have hX : Measurable (fun ω ↦ (vertexDepth n ω : ℝ)) :=
    measurable_from_nat.comp (measurable_vertexDepth n)
  have hY : Measurable (fun η ↦ ∑ j ∈ Finset.Icc 1 (n - 1), (bernoulliCoord j η : ℝ)) :=
    Finset.measurable_sum (Finset.Icc 1 (n - 1)) fun j _ ↦ measurable_from_nat.comp (hm j)
  have hindR : iIndepFun (fun j η ↦ (bernoulliCoord j η : ℝ)) (bernoulliSampleMeasure w hw) :=
    hind.comp (fun _ (k : ℕ) ↦ (k : ℝ)) fun _ ↦ measurable_from_nat
  calc
    ProbabilityTheory.variance (fun ω ↦ (vertexDepth n ω : ℝ)) (treeMeasure w hw)
      = ProbabilityTheory.variance id ((treeMeasure w hw).map (fun ω ↦ (vertexDepth n ω : ℝ))) :=
        (variance_id_map hX.aemeasurable).symm
    _ = ProbabilityTheory.variance (∑ j ∈ Finset.Icc 1 (n - 1), fun η ↦ (bernoulliCoord j η : ℝ))
          (bernoulliSampleMeasure w hw) := by
        rw [map_natCast_vertexDepth_eq hw hn, variance_id_map hY.aemeasurable]
        congr 1; ext η; simp
    _ = ∑ j ∈ Finset.Icc 1 (n - 1), ProbabilityTheory.variance
          (fun η ↦ (bernoulliCoord j η : ℝ)) (bernoulliSampleMeasure w hw) :=
        IndepFun.variance_sum (fun j _ ↦ memLp_bernoulliCoord w hw j)
          fun i _ j _ hij ↦ hindR.indepFun hij
    _ = ∑ j ∈ Finset.Icc 1 (n - 1), attachmentProb w j * (1 - attachmentProb w j) :=
        Finset.sum_congr rfl fun j hj ↦ variance_bernoulliCoord hw (Finset.mem_Icc.mp hj).1

/-! ### Asymptotics of Power-Weight Bernoulli Parameters -/

private theorem integral_rpow_one_to_nat {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x : ℝ in ((1 : ℕ) : ℝ)..(n : ℝ), x ^ α) = ((n : ℝ) ^ (α + 1) - 1) / (α + 1) := by
  have hne : α ≠ -1 := by linarith
  simp only [Nat.cast_one]
  rw [integral_rpow (Or.inr ⟨hne, ?_⟩), Real.one_rpow]
  rw [Set.uIcc_of_le (by exact_mod_cast hn)]
  simp only [Set.mem_Icc, not_and_or, not_le]; left; norm_num

/-- Explicit error estimate for $|p_n - (\alpha + 1) / n|$ when $\alpha > -1$ and $n \ge 1$. -/
private theorem abs_powerAttachmentProb_sub_le {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) :
    |powerAttachmentProb α n - (α + 1) / (n : ℝ)| ≤
      max ((α + 1) ^ 2) 1 * (n : ℝ) ^ (-1 - min 1 (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hWn_pos : 0 < powerCumulativeWeight α n := cumulativeWeight_pos (powerWeight_pos α) hn
  have hident : powerAttachmentProb α n - (α + 1) / (n : ℝ) =
      -((α + 1) * (powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1))) /
        ((n : ℝ) * powerCumulativeWeight α n) := by
    rw [powerAttachmentProb_def, attachmentProb_def, ← powerCumulativeWeight_def, powerWeight_def]
    have hpow : (n : ℝ) ^ (α + 1) = (n : ℝ) ^ α * (n : ℝ) := Real.rpow_add_one hn_pos.ne' α
    field_simp [hn_pos.ne', hWn_pos.ne', hα1.ne']; linarith
  have hsplit_top : powerCumulativeWeight α n =
      (∑ i ∈ Finset.Ico 1 n, (i : ℝ) ^ α) + (n : ℝ) ^ α := by
    rw [powerCumulativeWeight_def, cumulativeWeight_def, ← Finset.insert_right_Ico hn,
      Finset.sum_insert Finset.right_notMem_Ico, add_comm]
    rfl
  have hsplit_bot : powerCumulativeWeight α n =
      (∑ i ∈ Finset.Ico 1 n, ((i + 1 : ℕ) : ℝ) ^ α) + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [powerCumulativeWeight_def, cumulativeWeight_def, sum_Icc_one_eq_sum_range,
      Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [zero_add, powerWeight_def, Nat.cast_one, Real.one_rpow]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ by congr 2; omega)
  rcases le_or_gt 0 α with hα0 | hα0
  · have hmono : MonotoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx y _ hxy; simp only [Nat.cast_one, Set.mem_Icc] at hx
      exact Real.rpow_le_rpow (by linarith [hx.1]) hxy hα0
    have hub : powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1) ≤ (n : ℝ) ^ α := by
      have h1 := hmono.sum_le_integral_Ico hn
      rw [integral_rpow_one_to_nat hα hn, sub_div] at h1
      linarith [hsplit_top, show 0 ≤ 1 / (α + 1) by positivity]
    have hlb : 0 ≤ powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1) := by
      have h2 := hmono.integral_le_sum_Ico hn
      rw [integral_rpow_one_to_nat hα hn, sub_div] at h2
      linarith [hsplit_bot, (div_le_one hα1).mpr (show 1 ≤ α + 1 by linarith)]
    have hW_ge : (n : ℝ) ^ (α + 1) / (α + 1) ≤ powerCumulativeWeight α n := by linarith
    have hmin : min 1 (α + 1) = 1 := min_eq_left (by linarith)
    rw [hident, abs_div, abs_neg, abs_mul, abs_of_pos hα1, abs_of_nonneg hlb,
      abs_of_pos (mul_pos hn_pos hWn_pos), hmin]
    calc
      (α + 1) * (powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1)) /
          ((n : ℝ) * powerCumulativeWeight α n)
        ≤ (α + 1) * (n : ℝ) ^ α / ((n : ℝ) * ((n : ℝ) ^ (α + 1) / (α + 1))) := by gcongr
      _ = (α + 1) ^ 2 * (n : ℝ) ^ (-1 - (1 : ℝ)) := by
          have hp1 : (n : ℝ) ^ (α + 1) = (n : ℝ) ^ α * (n : ℝ) := Real.rpow_add_one hn_pos.ne' α
          have hp2 : (n : ℝ) ^ (-1 - (1 : ℝ)) = ((n : ℝ) * (n : ℝ))⁻¹ := by
            rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_two,
              sq]
          have hna_ne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
          rw [hp1, hp2]; field_simp [hn_pos.ne', hα1.ne', hna_ne]
      _ ≤ max ((α + 1) ^ 2) 1 * (n : ℝ) ^ (-1 - (1 : ℝ)) := by gcongr; exact le_max_left _ _
  · have hanti : AntitoneOn (fun x : ℝ ↦ x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx y _ hxy; simp only [Nat.cast_one, Set.mem_Icc] at hx
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy hα0.le
    have hub : powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1) ≤ 0 := by
      have h1 := hanti.sum_le_integral_Ico hn
      rw [integral_rpow_one_to_nat hα hn, sub_div] at h1
      linarith [hsplit_bot, (one_le_div hα1).mpr (show α + 1 ≤ 1 by linarith)]
    have hlb : -(1 / (α + 1)) ≤ powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1) := by
      have h2 := hanti.integral_le_sum_Ico hn
      rw [integral_rpow_one_to_nat hα hn, sub_div] at h2
      linarith [hsplit_top, show 0 ≤ (n : ℝ) ^ α by positivity]
    have habs_diff : |powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1)| ≤ 1 / (α + 1) :=
      abs_le.mpr ⟨hlb, by linarith [show 0 ≤ 1 / (α + 1) by positivity]⟩
    have hW_ge : (n : ℝ) ^ (α + 1) ≤ powerCumulativeWeight α n := by
      rw [powerCumulativeWeight_def, cumulativeWeight_def]
      calc
        (n : ℝ) ^ (α + 1) = (n : ℝ) * (n : ℝ) ^ α := by
          rw [Real.rpow_add_one hn_pos.ne' α, mul_comm]
        _ = ∑ _i ∈ Finset.Icc 1 n, (n : ℝ) ^ α := by simp [Nat.card_Icc]
        _ ≤ ∑ i ∈ Finset.Icc 1 n, powerWeight α i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
          exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hi1) (by exact_mod_cast hin) hα0.le
    have hmin : min 1 (α + 1) = α + 1 := min_eq_right (by linarith)
    rw [hident, abs_div, abs_neg, abs_mul, abs_of_pos hα1,
      abs_of_pos (mul_pos hn_pos hWn_pos), hmin]
    calc
      (α + 1) * |powerCumulativeWeight α n - (n : ℝ) ^ (α + 1) / (α + 1)| /
          ((n : ℝ) * powerCumulativeWeight α n)
        ≤ (α + 1) * (1 / (α + 1)) / ((n : ℝ) * (n : ℝ) ^ (α + 1)) := by gcongr
      _ = 1 * (n : ℝ) ^ (-1 - (α + 1)) := by
          rw [mul_one_div_cancel hα1.ne', one_mul]
          have hexp : (n : ℝ) * (n : ℝ) ^ (α + 1) = (n : ℝ) ^ (1 + (α + 1)) := by
            rw [Real.rpow_add hn_pos 1 (α + 1), Real.rpow_one]
          rw [hexp, one_div, ← Real.rpow_neg hn_pos.le]; congr 1; ring
      _ ≤ max ((α + 1) ^ 2) 1 * (n : ℝ) ^ (-1 - (α + 1)) := by gcongr; exact le_max_right _ _

/-- Supercritical Bernoulli-parameter asymptotic: for $\alpha > -1$, there exists $\delta > 0$ such
that $p_n - (\alpha + 1) / n = O(n^{-1 - \delta})$. -/
theorem exists_powerAttachmentProb_sub_isBigO {α : ℝ} (hα : -1 < α) :
    ∃ δ > (0 : ℝ),
      (fun n : ℕ ↦ powerAttachmentProb α n - (α + 1) / (n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 - δ)) := by
  refine ⟨min 1 (α + 1), lt_min zero_lt_one (by linarith), ?_⟩
  refine Asymptotics.IsBigO.of_bound (max ((α + 1) ^ 2) 1) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact abs_powerAttachmentProb_sub_le hα hn

/-- For $\alpha > -1$, the error series $\sum_{n \ge 1} |p_n - (\alpha + 1) / n|$ is summable. -/
theorem summable_abs_powerAttachmentProb_sub {α : ℝ} (hα : -1 < α) :
    Summable (fun n : ℕ ↦ |powerAttachmentProb α (n + 1) - (α + 1) / (n + 1 : ℝ)|) := by
  let δ : ℝ := min 1 (α + 1)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hbase : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 - δ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (hbase.mul_left (max ((α + 1) ^ 2) 1))
  simpa [δ, Nat.cast_add, Nat.cast_one] using
    abs_powerAttachmentProb_sub_le hα (Nat.le_add_left 1 n)

/-- At the critical exponent $\alpha = -1$, the cumulative power weight equals the harmonic number
$H_n$. -/
theorem powerCumulativeWeight_neg_one (n : ℕ) :
    powerCumulativeWeight (-1) n = (harmonic n : ℝ) := by
  rw [powerCumulativeWeight_def, cumulativeWeight_def, sum_Icc_one_eq_sum_range, harmonic,
    Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [powerWeight_def, Real.rpow_neg_one, Rat.cast_inv, Rat.cast_natCast]

/-- Critical Bernoulli parameter formula $p_n = 1 / (n H_n)$ at $\alpha = -1$ for $n \ge 1$. -/
theorem powerAttachmentProb_neg_one {n : ℕ} (hn : 1 ≤ n) :
    powerAttachmentProb (-1) n = 1 / ((n : ℝ) * (harmonic n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [powerAttachmentProb_def, attachmentProb_def, ← powerCumulativeWeight_def,
    powerCumulativeWeight_neg_one, powerWeight_def, Real.rpow_neg_one]
  field_simp [hn0]

/-- In the summable regime $\alpha < -1$, $p_n \sim n^\alpha / \zeta(-\alpha)$ as $n \to \infty$. -/
theorem powerAttachmentProb_isEquivalent_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    (fun n : ℕ ↦ powerAttachmentProb α n) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ α / (riemannZeta (-(α : ℂ))).re) := by
  have hζ : 0 < (riemannZeta (-(α : ℂ))).re := riemannZeta_neg_re_pos hα
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim0 := (tendsto_const_nhds (x := (riemannZeta (-(α : ℂ))).re)).div
      (tendsto_powerCumulativeWeight_of_lt_neg_one hα) hζ.ne'
    rw [div_self hζ.ne'] at hlim0
    refine hlim0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hna : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast hn) α).ne'
    have hWn : powerCumulativeWeight α n ≠ 0 :=
      (cumulativeWeight_pos (powerWeight_pos α) hn).ne'
    simp only [Pi.div_apply, powerAttachmentProb_def, attachmentProb_def,
      ← powerCumulativeWeight_def, powerWeight_def]
    field_simp [hna, hWn, hζ.ne']
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero (Real.rpow_pos_of_pos (by exact_mod_cast hn) α).ne' hζ.ne'

/-- In the summable regime $\alpha < -1$, $\sum_{n \ge 1} p_n < \infty$. -/
theorem summable_powerAttachmentProb_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun n : ℕ ↦ powerAttachmentProb α (n + 1)) := by
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ α) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hα)
  refine Summable.of_nonneg_of_le
    (fun n ↦ (attachmentProb_pos (powerWeight_pos α) (Nat.le_add_left 1 n)).le) (fun n ↦ ?_) hsum
  rw [powerAttachmentProb_def, attachmentProb_def, powerWeight_def]
  have hmem : 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 n⟩
  have hW1 : 1 ≤ cumulativeWeight (powerWeight α) (n + 1) := by
    simpa [cumulativeWeight_def, powerWeight_def] using Finset.single_le_sum
      (fun i hi ↦ (powerWeight_pos α i (Finset.mem_Icc.mp hi).1).le) hmem
  exact div_le_self (by positivity) hW1

/-! ### Young-Age ($\alpha = 1$) Weights and Parent Law -/

/-- For linear weights ($\alpha = 1$), $W_n^{(1)} = n (n + 1) / 2$. -/
theorem powerCumulativeWeight_one (n : ℕ) :
    powerCumulativeWeight 1 n = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp [powerCumulativeWeight]
  | succ n ih =>
    rw [powerCumulativeWeight_def, cumulativeWeight_succ, ← powerCumulativeWeight_def, ih,
      powerWeight_def, Real.rpow_one]
    push_cast; ring

/-- For linear weights ($\alpha = 1$) and $j \ge 1$, $p_j = 2 / (j + 1)$. -/
theorem powerAttachmentProb_one {j : ℕ} (hj : 1 ≤ j) :
    powerAttachmentProb 1 j = 2 / (j + 1 : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [powerAttachmentProb_def, attachmentProb_def, ← powerCumulativeWeight_def,
    powerCumulativeWeight_one, powerWeight_def, Real.rpow_one]
  field_simp [hj0, hj1]

/-- Young-age parent selection law $\mathbb{P}(K_n = i) = 2 i / (n (n - 1))$ for $n \ge 2$ and
$1 \le i < n$. -/
theorem measureReal_youngAge_parentChoice {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    (powerTreeMeasure 1).real {ω | parentChoice n ω = i} =
      2 * (i : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) := by
  rw [powerTreeMeasure_def, measureReal_parentChoice_eq (powerWeight_pos 1) hn hi1 hin,
    ← powerCumulativeWeight_def, powerCumulativeWeight_one, powerWeight_def, Real.rpow_one]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne1 : (n : ℝ) ≠ 0 := by positivity
  have hne2 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [hn1]; field_simp [hne1, hne2]; ring

end Papers.arxiv_2610_00614
