module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28808.CellMergingDefs
public import Papers.arxiv_2607_28808.MusclScheme

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Operators, 2D Spectral Threshold, and Mass Conservation (`arXiv:2607.28808`, Section 10)

This module formalizes the assembled spectral-threshold definitions of Section 10.3 and the
multi-cut periodic advection benchmark operators, weighted state redistribution comparators, exact
discrete mass conservation identities, discrete error functionals, step-size rounding bounds, and
rational parameter evaluations of Section 10.4 of Justo E. Karell, *"Spectral Analysis and
Redistribution Thresholds for Cut-Cell Finite-Volume Methods"* (`arXiv:2607.28808`), in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.blendedPairOperator`,
  `Papers.arxiv_2607_28808.cutCellOutflowCFL`,
  `Papers.arxiv_2607_28808.assembledSpectralThreshold`: assembled pairwise-blending operator
  `A_s`, outflow CFL deficit ratio `L_def`, and spectral threshold `s_2D` (`\eqref{eq:2d-blend}`,
  `\eqref{eq:2d-Ldef}`, `\eqref{eq:s2d}`).
* `Papers.arxiv_2607_28808.IsSeparatedCutSet`, `Papers.arxiv_2607_28808.benchmarkCellWidth`,
  `Papers.arxiv_2607_28808.benchmarkMeshScale`, `Papers.arxiv_2607_28808.evenCutCellIndex`,
  `Papers.arxiv_2607_28808.benchmarkStepCount`, `Papers.arxiv_2607_28808.benchmarkActualCFL`:
  separated multi-cut periodic mesh geometry, evenly spaced cut-cell layout formula, and
  one-period integer step count `n_step` with actual CFL `lam_act ≤ lam_0`.
* `Papers.arxiv_2607_28808.multiCellMerge`, `Papers.arxiv_2607_28808.bg24Operator`,
  `Papers.arxiv_2607_28808.alphaBetaZeroOperator`: conservative multi-cell merging and the
  specialized Berger–Giuliani and zero-slope `α`–`β` weighted redistribution comparators, together
  with exact discrete mass conservation (`sum_mul_multiCellMerge`, `sum_mul_bg24Operator`,
  `sum_mul_alphaBetaZeroOperator`, `sum_mul_blendedPeriodicMusclEuler`, `sum_mul_ssprk2Map`).
* `Papers.arxiv_2607_28808.discreteL1Error`, `Papers.arxiv_2607_28808.discreteLInfError`,
  `Papers.arxiv_2607_28808.discreteMassDrift`,
  `Papers.arxiv_2607_28808.relativeErrorReduction`: discrete benchmark error functionals, exact
  zero mass drift under conservative iteration, and rational benchmark evaluations of
  `leadingThreshold` and `musclLocalThreshold`.

## Source correspondence

* Section 10.3 (`\eqref{eq:2d-blend}`, `\eqref{eq:2d-Ldef}`, `\eqref{eq:s2d}`):
  `blendedPairOperator`, `blendedPairOperator_eq_blendedCellMergingMatrix`, `cutCellOutflowCFL`,
  `assembledSpectralThreshold`, `assembledSpectralThreshold_mem_Icc`.
* Section 10.4 (`\eqref{eq:Es-benchmark}`, `\eqref{eq:ssprk2}`, `\eqref{eq:benchmark-errors}`,
  `\eqref{eq:mass-drift}`, `\eqref{eq:calG1}`): `IsSeparatedCutSet`, `benchmarkCellWidth`,
  `benchmarkMeshScale`, `evenCutCellIndex`, `benchmarkStepCount`, `benchmarkStepDt`,
  `benchmarkActualCFL`, `benchmarkActualCFLRatio`, `benchmarkActualCFL_le_nominal`,
  `multiCellMerge`, `bg24Operator`, `alphaBetaZeroOperator`, `sum_mul_multiCellMerge`,
  `sum_mul_bg24Operator`, `sum_mul_alphaBetaZeroOperator`, `sum_mul_blendedPeriodicMusclEuler`,
  `sum_mul_ssprk2Map`, `discreteL1Error`, `discreteLInfError`, `discreteMassDrift`,
  `relativeErrorReduction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_28808

section BenchmarkOperatorsAndConservation

/-- Separation predicate for a cut-cell index set $J \subseteq \mathrm{Fin}\,N$. -/
def IsSeparatedCutSet {N : ℕ} (J : Finset (Fin N)) : Prop := ∀ c ∈ J, prevIdx c ∉ J

/-- Cell width $h_i$ on the multi-cut periodic benchmark mesh with cut-cell set $J$. -/
noncomputable def benchmarkCellWidth (N : ℕ) (J : Finset (Fin N)) (alpha h : ℝ) (i : Fin N) : ℝ :=
  if i ∈ J then alpha * h else h

/-- Regular cell width $h = (N - m + m\alpha)^{-1}$ on the unit periodic domain. -/
noncomputable def benchmarkMeshScale (N : ℕ) (J : Finset (Fin N)) (alpha : ℝ) : ℝ :=
  1 / ((N : ℝ) - (J.card : ℝ) + (J.card : ℝ) * alpha)

theorem benchmarkCellWidth_pos {N : ℕ} (J : Finset (Fin N)) {alpha h : ℝ}
    (hα : 0 < alpha) (hh : 0 < h) (i : Fin N) :
    0 < benchmarkCellWidth N J alpha h i := by unfold benchmarkCellWidth; split_ifs <;> positivity

theorem sum_benchmarkCellWidth_unit {N : ℕ} (J : Finset (Fin N)) (alpha : ℝ)
    (hlen : (N : ℝ) - (J.card : ℝ) + (J.card : ℝ) * alpha ≠ 0) :
    ∑ i : Fin N, benchmarkCellWidth N J alpha (benchmarkMeshScale N J alpha) i = 1 := by
  set h := benchmarkMeshScale N J alpha
  rw [Finset.sum_congr rfl (fun i _ ↦ show benchmarkCellWidth N J alpha h i =
      (if i ∈ J then alpha * h else 0) + (if i ∉ J then h else 0) by
      unfold benchmarkCellWidth; split_ifs <;> ring),
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    show Finset.univ.filter (fun i : Fin N ↦ i ∈ J) = J by ext; simp,
    show Finset.univ.filter (fun i : Fin N ↦ i ∉ J) = Finset.univ \ J by ext; simp,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (by simpa using Finset.card_le_univ J)]
  dsimp [h, benchmarkMeshScale]; field_simp; ring

/-- Generic separated two-cell neighborhood redistribution template on `Fin N`. -/
noncomputable def separatedTwoCellRedist (N : ℕ) (J : Finset (Fin N)) (fCut fLeft : ℝ → ℝ → ℝ)
    (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ J then fCut (U (prevIdx i)) (U i)
  else if nextIdx i ∈ J then fLeft (U i) (U (nextIdx i)) else U i

/-- Conservative multi-cell merging operator $\mathcal R$ on separated cut cells $J$. -/
noncomputable def multiCellMerge (N : ℕ) (J : Finset (Fin N)) (alpha : ℝ)
    (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  separatedTwoCellRedist N J
    (fun uLeft uCut ↦ (uLeft + alpha * uCut) / (1 + alpha))
    (fun uLeft uCut ↦ (uLeft + alpha * uCut) / (1 + alpha)) U i

/-- Merged neighborhood value $Q_c^{\mathrm{BG24}}$ for the Berger--Giuliani comparator. -/
noncomputable def bg24MergedState (alpha uLeft uCut : ℝ) : ℝ :=
  (alpha * uCut + (1 - 2 * alpha) * uLeft) / (1 - alpha)

/-- Specialized Berger--Giuliani weighted state redistribution operator
$\mathcal R_{\mathrm{BG24}}$. -/
noncomputable def bg24Operator (N : ℕ) (J : Finset (Fin N)) (alpha : ℝ)
    (U : Fin N → ℝ) (i : Fin N) : ℝ :=
  separatedTwoCellRedist N J
    (fun uLeft uCut ↦ bg24MergedState alpha uLeft uCut)
    (fun uLeft uCut ↦ (1 - 2 * alpha) * bg24MergedState alpha uLeft uCut + 2 * alpha * uLeft) U i

/-- Merged neighborhood value $Q_c^{\alpha\beta}$ with $\beta_c = \frac{1}{2} - \alpha$. -/
noncomputable def alphaBetaZeroMergedState (alpha uLeft uCut : ℝ) : ℝ :=
  let beta := (1 / 2 : ℝ) - alpha
  (alpha * uCut + (beta / 2) * uLeft) / (alpha + beta / 2)

/-- Zero-slope Giuliani et al. weighted state redistribution comparator
$\mathcal R_{\alpha\beta}^{(0)}$. -/
noncomputable def alphaBetaZeroOperator (N : ℕ) (J : Finset (Fin N)) (alpha : ℝ) (U : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  let beta := (1 / 2 : ℝ) - alpha
  separatedTwoCellRedist N J
    (fun uLeft uCut ↦ alphaBetaZeroMergedState alpha uLeft uCut)
    (fun uLeft uCut ↦
      (1 - beta / 2) * uLeft + (beta / 2) * alphaBetaZeroMergedState alpha uLeft uCut) U i

private lemma sum_mul_separatedTwoCellRedist {N : ℕ} (J : Finset (Fin N))
    (hJ : IsSeparatedCutSet J) (alpha h : ℝ) (fCut fLeft : ℝ → ℝ → ℝ)
    (hf : ∀ uLeft uCut, alpha * fCut uLeft uCut + fLeft uLeft uCut = alpha * uCut + uLeft)
    (U : Fin N → ℝ) :
    ∑ i : Fin N, benchmarkCellWidth N J alpha h i *
        separatedTwoCellRedist N J fCut fLeft U i =
      ∑ i : Fin N, benchmarkCellWidth N J alpha h i * U i := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun i _ ↦ show benchmarkCellWidth N J alpha h i *
      separatedTwoCellRedist N J fCut fLeft U i - benchmarkCellWidth N J alpha h i * U i =
      (if i ∈ J then h * (alpha * fCut (U (prevIdx i)) (U i) - alpha * U i) else 0) +
        (if nextIdx i ∈ J then h * (fLeft (U i) (U (nextIdx i)) - U i) else 0) by
      unfold benchmarkCellWidth separatedTwoCellRedist
      by_cases hi : i ∈ J <;> by_cases hnext : nextIdx i ∈ J <;> first
        | exact False.elim (hJ (nextIdx i) hnext (by rw [prevIdx_nextIdx]; exact hi))
        | (simp only [hi, ↓reduceIte, hnext]; ring)),
    Finset.sum_add_distrib, show (∑ i : Fin N, if nextIdx i ∈ J then
      h * (fLeft (U i) (U (nextIdx i)) - U i) else 0) = ∑ c : Fin N, if c ∈ J then
      h * (fLeft (U (prevIdx c)) (U c) - U (prevIdx c)) else 0 by
      rw [← sum_comp_prevIdx]; exact Finset.sum_congr rfl fun c _ ↦ by rw [nextIdx_prevIdx],
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs <;> [linear_combination h * hf (U (prevIdx c)) (U c); ring]

theorem sum_mul_multiCellMerge {N : ℕ} (J : Finset (Fin N)) (hJ : IsSeparatedCutSet J)
    {alpha : ℝ} (hα : 1 + alpha ≠ 0) (h : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N, benchmarkCellWidth N J alpha h i * multiCellMerge N J alpha U i =
      ∑ i : Fin N, benchmarkCellWidth N J alpha h i * U i :=
  sum_mul_separatedTwoCellRedist J hJ alpha h _ _ (fun _ _ ↦ by field_simp; ring) U

theorem sum_mul_bg24Operator {N : ℕ} (J : Finset (Fin N)) (hJ : IsSeparatedCutSet J)
    {alpha : ℝ} (hα : alpha ∈ Set.Ioo (0 : ℝ) 1) (h : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N, benchmarkCellWidth N J alpha h i * bg24Operator N J alpha U i =
      ∑ i : Fin N, benchmarkCellWidth N J alpha h i * U i :=
  sum_mul_separatedTwoCellRedist J hJ alpha h _ _ (fun uLeft uCut ↦ by
    have : 1 - alpha ≠ 0 := by linarith [hα.2]
    dsimp [bg24MergedState]; field_simp; ring) U

theorem sum_mul_alphaBetaZeroOperator {N : ℕ} (J : Finset (Fin N)) (hJ : IsSeparatedCutSet J)
    {alpha : ℝ} (hα : alpha ∈ Set.Ioo (0 : ℝ) (1 / 2)) (h : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N, benchmarkCellWidth N J alpha h i * alphaBetaZeroOperator N J alpha U i =
      ∑ i : Fin N, benchmarkCellWidth N J alpha h i * U i := by
  have h12α : 1 + alpha * 2 ≠ 0 := by linarith [hα.1]
  unfold alphaBetaZeroOperator
  refine sum_mul_separatedTwoCellRedist J hJ alpha h _ _ (fun uLeft uCut ↦ ?_) U
  rw [show alphaBetaZeroMergedState alpha uLeft uCut =
      (4 * alpha * uCut + (1 - 2 * alpha) * uLeft) / (1 + alpha * 2) by
      dsimp [alphaBetaZeroMergedState]
      rw [show alpha + ((1 / 2 : ℝ) - alpha) / 2 = (1 + alpha * 2) / 4 by ring,
        show alpha * uCut + (((1 / 2 : ℝ) - alpha) / 2) * uLeft =
          (4 * alpha * uCut + (1 - 2 * alpha) * uLeft) / 4 by ring,
        div_div_div_cancel_right₀ four_ne_zero]]
  field_simp; ring

theorem sum_mul_periodicMusclEuler {N : ℕ} {alpha h : ℝ} (hα : alpha ≠ 0) (hh : h ≠ 0)
    (dt : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N, oneCutCellWidth N alpha h i * periodicMusclEuler N alpha h dt U i =
      ∑ i : Fin N, oneCutCellWidth N alpha h i * U i := by
  rw [Finset.sum_congr rfl (fun i _ ↦ show oneCutCellWidth N alpha h i *
      periodicMusclEuler N alpha h dt U i = oneCutCellWidth N alpha h i * U i -
      dt * (periodicMusclFlux N alpha h U i - periodicMusclFlux N alpha h U (prevIdx i)) by
      have hw : oneCutCellWidth N alpha h i ≠ 0 := by
        rw [oneCutCellWidth_def]; split_ifs <;> [exact mul_ne_zero hα hh; exact hh]
      rw [periodicMusclEuler_def]; field_simp),
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_comp_prevIdx,
    sub_self, mul_zero, sub_zero]

theorem sum_mul_twoCellMerge {N : ℕ} (hN : 2 ≤ N) {alpha : ℝ} (h1α : 1 + alpha ≠ 0)
    (h : ℝ) (U : Fin N → ℝ) :
    ∑ i : Fin N, oneCutCellWidth N alpha h i * twoCellMerge N alpha U i =
      ∑ i : Fin N, oneCutCellWidth N alpha h i * U i := by
  set J : Finset (Fin N) := {⟨0, by omega⟩}
  simp_rw [show ∀ i, oneCutCellWidth N alpha h i = benchmarkCellWidth N J alpha h i from fun i ↦ by
      rw [oneCutCellWidth_def]; unfold benchmarkCellWidth; simp [J, Fin.ext_iff],
    show ∀ i, twoCellMerge N alpha U i = multiCellMerge N J alpha U i from fun i ↦ by
      have ⟨hmem0, hmemN⟩ : (i ∈ J ↔ i.val = 0) ∧ (nextIdx i ∈ J ↔ i.val = N - 1) :=
        ⟨by simp [J, Fin.ext_iff], by
          simp only [J, Finset.mem_singleton, Fin.ext_iff]
          change (i.val + 1) % N = 0 ↔ i.val = N - 1
          exact ⟨fun h ↦ by by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at h; omega,
            fun h ↦ by rw [h, show N - 1 + 1 = N by omega, Nat.mod_self]⟩⟩
      rw [twoCellMerge_def]
      simp only [multiCellMerge, separatedTwoCellRedist, hmem0, hmemN]
      by_cases h0 : i.val = 0
      · simp only [h0, true_or, ↓reduceIte]
        rw [show i = ⟨0, Fin.pos i⟩ from Fin.ext h0, prevIdx_zero hN]
      · by_cases hLast : i.val = N - 1
        · simp only [hLast, or_true, ↓reduceIte]
          rw [show i = ⟨N - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩ from Fin.ext hLast,
            nextIdx_last hN]; split_ifs <;> [omega; rfl]
        · simp only [h0, hLast, or_self, ↓reduceIte]]
  exact sum_mul_multiCellMerge J (fun c hc ↦ by
    rw [Finset.mem_singleton] at hc ⊢; rw [hc, prevIdx_zero hN]
    intro hmem; have hv : N - 1 = 0 := congrArg Fin.val hmem; omega) h1α h U

theorem sum_mul_blendedPeriodicMusclEuler {N : ℕ} (hN : 2 ≤ N) {alpha h : ℝ}
    (hα : 0 < alpha) (hh : h ≠ 0) (dt s : ℝ) (V : Fin N → ℝ) :
    ∑ i : Fin N, oneCutCellWidth N alpha h i * blendedPeriodicMusclEuler N alpha h dt s V i =
      ∑ i : Fin N, oneCutCellWidth N alpha h i * V i := by
  have h1α : 1 + alpha ≠ 0 := by linarith
  rw [Finset.sum_congr rfl (fun i _ ↦ show oneCutCellWidth N alpha h i *
      blendedPeriodicMusclEuler N alpha h dt s V i =
      (1 - s) * (oneCutCellWidth N alpha h i * periodicMusclEuler N alpha h dt V i) +
        s * (oneCutCellWidth N alpha h i *
          twoCellMerge N alpha (periodicMusclEuler N alpha h dt V) i) by
      rw [blendedPeriodicMusclEuler_def]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_mul_twoCellMerge hN h1α, sum_mul_periodicMusclEuler hα.ne' hh]; ring

theorem sum_mul_ssprk2Map {N : ℕ} (w : Fin N → ℝ) (E : (Fin N → ℝ) → (Fin N → ℝ))
    (hE : ∀ U, ∑ i : Fin N, w i * E U i = ∑ i : Fin N, w i * U i) (V : Fin N → ℝ) :
    ∑ i : Fin N, w i * ssprk2Map E V i = ∑ i : Fin N, w i * V i := by
  rw [ssprk2Map_def]
  rw [Finset.sum_congr rfl (fun i _ ↦ show w i * ((1 / 2 : ℝ) • V + (1 / 2 : ℝ) • E (E V)) i =
      (1 / 2 : ℝ) * (w i * V i) + (1 / 2 : ℝ) * (w i * E (E V) i) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hE (E V), hE V]; ring

/-- Volume-weighted discrete $L^1$ error $E_{1,h} = \sum_{i=0}^{N-1} h_i |U_i - \overline u_i|$. -/
def discreteL1Error {N : ℕ} (w U Uref : Fin N → ℝ) : ℝ := ∑ i : Fin N, w i * |U i - Uref i|

/-- Discrete $L^\infty$ error $E_{\infty,h} = \max_i |U_i - \overline u_i|$. -/
def discreteLInfError {N : ℕ} (U Uref : Fin N → ℝ) : ℝ :=
  if h : 0 < N then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ |U i - Uref i|) else 0

/-- Discrete mass drift $E_{M,h} = \left|\sum_{i=0}^{N-1} h_i U_i -
\sum_{i=0}^{N-1} h_i U_{0,i}\right|$. -/
def discreteMassDrift {N : ℕ} (w U U₀ : Fin N → ℝ) : ℝ :=
  |∑ i : Fin N, w i * U i - ∑ i : Fin N, w i * U₀ i|

/-- Relative $L^1$ error reduction $\mathcal G_1 = 100\,\frac{E_{1,h}^{(1)} - E_{1,h}^{(s)}}
{E_{1,h}^{(1)}}$. -/
noncomputable def relativeErrorReduction (errBlend errFull : ℝ) : ℝ :=
  100 * (errFull - errBlend) / errFull

theorem discreteL1Error_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (U Uref : Fin N → ℝ) :
    0 ≤ discreteL1Error w U Uref := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _)

@[simp, grind =]
theorem discreteL1Error_self {N : ℕ} (w U : Fin N → ℝ) : discreteL1Error w U U = 0 := by
  simp [discreteL1Error]

theorem abs_sub_le_discreteLInfError {N : ℕ} (U Uref : Fin N → ℝ) (i : Fin N) :
    |U i - Uref i| ≤ discreteLInfError U Uref := by
  simp only [discreteLInfError, Fin.pos i, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |U j - Uref j|) (Finset.mem_univ i)

theorem discreteLInfError_nonneg {N : ℕ} (U Uref : Fin N → ℝ) : 0 ≤ discreteLInfError U Uref :=
  Nat.eq_zero_or_pos N |>.elim (fun h ↦ by subst h; simp [discreteLInfError])
    (fun h ↦ le_trans (abs_nonneg _) (abs_sub_le_discreteLInfError U Uref ⟨0, h⟩))

@[simp, grind =]
theorem discreteLInfError_self {N : ℕ} (U : Fin N → ℝ) : discreteLInfError U U = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [discreteLInfError]
  · refine le_antisymm ?_ (discreteLInfError_nonneg U U)
    simp only [discreteLInfError, hN, ↓reduceDIte]; exact Finset.sup'_le _ _ fun i _ ↦ by simp

theorem discreteL1Error_le_discreteLInfError {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i : Fin N, w i = 1) (U Uref : Fin N → ℝ) :
    discreteL1Error w U Uref ≤ discreteLInfError U Uref := le_trans (Finset.sum_le_sum fun i _ ↦
  mul_le_mul_of_nonneg_left (abs_sub_le_discreteLInfError U Uref i) (hw i)) (by
  rw [← Finset.sum_mul, hsum, one_mul])

theorem discreteMassDrift_nonneg {N : ℕ} (w U U₀ : Fin N → ℝ) :
    0 ≤ discreteMassDrift w U U₀ := abs_nonneg _

@[simp, grind =]
theorem discreteMassDrift_self {N : ℕ} (w U : Fin N → ℝ) : discreteMassDrift w U U = 0 := by
  simp [discreteMassDrift]

theorem discreteMassDrift_eq_zero_of_conserves {N : ℕ} (w : Fin N → ℝ)
    (T : (Fin N → ℝ) → (Fin N → ℝ)) (hT : ∀ U, ∑ i : Fin N, w i * T U i = ∑ i : Fin N, w i * U i)
    (U₀ : Fin N → ℝ) (n : ℕ) : discreteMassDrift w (T^[n] U₀) U₀ = 0 := by
  simp [discreteMassDrift, (Nat.rec rfl (fun k ih ↦ by rw [Function.iterate_succ_apply', hT, ih])
    n : ∑ i : Fin N, w i * (T^[n] U₀) i = ∑ i : Fin N, w i * U₀ i)]

theorem zero_le_relativeErrorReduction_iff {errBlend errFull : ℝ} (h : 0 < errFull) :
    0 ≤ relativeErrorReduction errBlend errFull ↔ errBlend ≤ errFull := by
  unfold relativeErrorReduction; rw [le_div_iff₀ h, zero_mul]; constructor <;> intro h <;> linarith

theorem zero_lt_relativeErrorReduction_iff {errBlend errFull : ℝ} (h : 0 < errFull) :
    0 < relativeErrorReduction errBlend errFull ↔ errBlend < errFull := by
  unfold relativeErrorReduction; rw [lt_div_iff₀ h, zero_mul]; constructor <;> intro h <;> linarith

theorem leadingThreshold_four : leadingThreshold 4 = 2 / 3 := by
  rw [leadingThreshold_def]; norm_num

theorem leadingThreshold_eight_thirds : leadingThreshold (8 / 3) = 2 / 5 := by
  rw [leadingThreshold_def]; norm_num

theorem musclLocalThreshold_benchmark_alpha_one_tenth :
    musclLocalThreshold (1 / 10) 4 = 77 / 122 := by
  rw [musclLocalThreshold_def, musclLocalDenom_def]; norm_num

theorem musclLocalThreshold_benchmark_alpha_three_twentieths :
    musclLocalThreshold (3 / 20) (8 / 3) = 161 / 446 := by
  rw [musclLocalThreshold_def, musclLocalDenom_def]; norm_num

theorem musclLocalThreshold_four_alpha_three_twentieths :
    musclLocalThreshold (3 / 20) 4 = 253 / 423 := by
  rw [musclLocalThreshold_def, musclLocalDenom_def]; norm_num

theorem musclLocalThreshold_benchmark_lt_leading : musclLocalThreshold (1 / 10) 4 <
    leadingThreshold 4 ∧ musclLocalThreshold (3 / 20) (8 / 3) < leadingThreshold (8 / 3) := by
  rw [leadingThreshold_def, leadingThreshold_def, musclLocalThreshold_def, musclLocalDenom_def,
    musclLocalThreshold_def, musclLocalDenom_def]
  norm_num

theorem isSeparatedCutSet_singleton {N : ℕ} (hN : 2 ≤ N) (c : Fin N) :
    IsSeparatedCutSet ({c} : Finset (Fin N)) := by
  simp only [IsSeparatedCutSet, Finset.mem_singleton]; rintro c rfl; exact prevIdx_ne_self hN c

end BenchmarkOperatorsAndConservation

section AssembledSpectralThresholdAndStepCounts

/-- Blended pairwise-redistribution matrix $A_s = [(1 - s) I + s \mathcal R] A$
(`\eqref{eq:2d-blend}`). -/
def blendedPairOperator {ι : Type*} [Fintype ι] [DecidableEq ι] (A R : Matrix ι ι ℝ)
    (s : ℝ) : Matrix ι ι ℝ :=
  ((1 - s) • (1 : Matrix ι ι ℝ) + s • R) * A

theorem blendedPairOperator_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A R : Matrix ι ι ℝ)
    (s : ℝ) :
    blendedPairOperator A R s = (1 - s) • A + s • (R * A) := by
  simp [blendedPairOperator, Matrix.add_mul]

@[simp]
theorem blendedPairOperator_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A R : Matrix ι ι ℝ) :
    blendedPairOperator A R 0 = A := by
  simp [blendedPairOperator_eq]

@[simp]
theorem blendedPairOperator_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A R : Matrix ι ι ℝ) :
    blendedPairOperator A R 1 = R * A := by
  simp [blendedPairOperator_eq]

theorem blendedPairOperator_eq_blendedCellMergingMatrix {N : ℕ} [NeZero N] (c : Fin N)
    (alpha lam s : ℝ) :
    blendedPairOperator (cutCellUpwindMatrix N c alpha lam) (mergeMatrix N c alpha) s =
      blendedCellMergingMatrix N c alpha lam s := by
  rw [blendedPairOperator_eq, blendedCellMergingMatrix_def, cellMergingMatrix_def]

/-- Outflow CFL deficit ratio
$L_{\mathrm{def}} = \frac{\Delta t}{|C_c|} \sum_{f,\;\mathbf a\cdot n_f > 0}
(\mathbf a\cdot n_f)|f|$ (`\eqref{eq:2d-Ldef}`). -/
noncomputable def cutCellOutflowCFL {F : Type*} (faces : Finset F) (dt cellVol : ℝ)
    (normalVel faceSize : F → ℝ) : ℝ :=
  (dt / cellVol) * ∑ f ∈ faces, if 0 < normalVel f then normalVel f * faceSize f else 0

theorem cutCellOutflowCFL_nonneg {F : Type*} (faces : Finset F) {dt cellVol : ℝ}
    (hdt : 0 ≤ dt) (hvol : 0 ≤ cellVol) {normalVel faceSize : F → ℝ}
    (hsz : ∀ f ∈ faces, 0 ≤ faceSize f) :
    0 ≤ cutCellOutflowCFL faces dt cellVol normalVel faceSize := by
  refine mul_nonneg (div_nonneg hdt hvol) (Finset.sum_nonneg fun f hf ↦ ?_)
  split_ifs with hvel
  · exact mul_nonneg hvel.le (hsz f hf)
  · exact le_rfl

/-- Assembled spectral threshold $s_{\mathrm{2D}} := \inf \{s \in [0, 1] : \rho(A_s) \le 1\}$
(`\eqref{eq:s2d}`). -/
noncomputable def assembledSpectralThreshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) : ℝ :=
  sInf {s ∈ Set.Icc (0 : ℝ) 1 |
    ∀ μ ∈ spectrum ℂ ((A s).map Complex.ofReal), ‖μ‖ ≤ 1}

theorem assembledSpectralThreshold_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (hspec : ∀ μ ∈ spectrum ℂ ((A s₀).map Complex.ofReal), ‖μ‖ ≤ 1) :
    assembledSpectralThreshold A ≤ s₀ :=
  csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨hs₀, hspec⟩

theorem assembledSpectralThreshold_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (hspec : ∀ μ ∈ spectrum ℂ ((A s₀).map Complex.ofReal), ‖μ‖ ≤ 1) :
    assembledSpectralThreshold A ∈ Set.Icc 0 1 :=
  ⟨le_csInf ⟨s₀, hs₀, hspec⟩ fun _ h ↦ h.1.1,
    (assembledSpectralThreshold_le A hs₀ hspec).trans hs₀.2⟩

/-- One-period integer time-step count $n_{\mathrm{step}} = \lceil T / (\lambda_0 h)\rceil$
(Section 10.4). -/
noncomputable def benchmarkStepCount (T lam₀ h : ℝ) : ℕ := Nat.ceil (T / (lam₀ * h))

/-- Adjusted one-period time step $\Delta t = T / n_{\mathrm{step}}$. -/
noncomputable def benchmarkStepDt (T lam₀ h : ℝ) : ℝ := T / benchmarkStepCount T lam₀ h

/-- Actual one-period CFL number $\lambda_{\mathrm{act}} = \Delta t / h$. -/
noncomputable def benchmarkActualCFL (T lam₀ h : ℝ) : ℝ := benchmarkStepDt T lam₀ h / h

/-- Actual cut-cell CFL ratio $L_{\mathrm{act}} = \lambda_{\mathrm{act}} / \alpha$. -/
noncomputable def benchmarkActualCFLRatio (T lam₀ h alpha : ℝ) : ℝ :=
  benchmarkActualCFL T lam₀ h / alpha

theorem benchmarkActualCFL_le_nominal {T lam₀ h : ℝ} (hT : 0 < T) (hlam : 0 < lam₀)
    (hh : 0 < h) :
    0 < benchmarkActualCFL T lam₀ h ∧ benchmarkActualCFL T lam₀ h ≤ lam₀ := by
  have hpos_den : 0 < lam₀ * h := mul_pos hlam hh
  have hn_pos : 0 < (benchmarkStepCount T lam₀ h : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos hT hpos_den)
  have hceil : T / (lam₀ * h) ≤ benchmarkStepCount T lam₀ h := Nat.le_ceil _
  refine ⟨div_pos (div_pos hT hn_pos) hh, ?_⟩
  rw [benchmarkActualCFL, benchmarkStepDt, div_div, mul_comm _ h,
    div_le_iff₀ (mul_pos hh hn_pos)]
  have hmul : T ≤ (benchmarkStepCount T lam₀ h : ℝ) * (lam₀ * h) :=
    (div_le_iff₀ hpos_den).mp hceil
  linarith

/-- Evenly spaced cut-cell index $c_j = \lfloor 5 + \frac{j}{m - 1}(N - 11)\rfloor$
(Section 10.4). -/
noncomputable def evenCutCellIndex (N m j : ℕ) : ℕ :=
  if m ≤ 1 then 5 else Nat.floor (5 + (j : ℝ) / ((m : ℝ) - 1) * ((N : ℝ) - 11))

theorem evenCutCellIndex_eq_natDiv {N m : ℕ} (hN : 11 ≤ N) (hm : 2 ≤ m) (j : ℕ) :
    evenCutCellIndex N m j = 5 + j * (N - 11) / (m - 1) := by
  simp only [evenCutCellIndex, show ¬(m ≤ 1) by omega, ↓reduceIte]
  have h5 : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  have hcast_m : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcast_N : ((N : ℝ) - 11) = ((N - 11 : ℕ) : ℝ) := by rw [Nat.cast_sub hN]; norm_num
  rw [h5, hcast_m, hcast_N, div_mul_eq_mul_div, ← Nat.cast_mul, add_comm ((5 : ℕ) : ℝ),
    Nat.floor_add_natCast (by positivity), Nat.floor_div_eq_div]
  ring

theorem evenCutCellIndex_separated {N m : ℕ} (hN : 11 ≤ N) (hm : 2 ≤ m)
    (hstep : 2 * (m - 1) ≤ N - 11) {j k : ℕ} (hjk : j < k) (hk : k < m) :
    evenCutCellIndex N m j + 2 ≤ evenCutCellIndex N m k ∧ evenCutCellIndex N m k ≤ N - 6 := by
  rw [evenCutCellIndex_eq_natDiv hN hm j, evenCutCellIndex_eq_natDiv hN hm k]
  have hm1 : 0 < m - 1 := by omega
  have hkj : 1 ≤ k - j := by omega
  have hdiff_mul : j * (N - 11) + 2 * (m - 1) ≤ k * (N - 11) := by
    calc j * (N - 11) + 2 * (m - 1)
        ≤ j * (N - 11) + (N - 11) := Nat.add_le_add_left hstep _
      _ ≤ j * (N - 11) + (k - j) * (N - 11) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hkj) _
      _ = k * (N - 11) := by rw [← Nat.add_mul, Nat.add_sub_cancel' hjk.le]
  have hdiv_sep : j * (N - 11) / (m - 1) + 2 ≤ k * (N - 11) / (m - 1) := by
    rw [← Nat.add_mul_div_right _ _ hm1]
    exact Nat.div_le_div_right hdiff_mul
  have hk_le : k * (N - 11) / (m - 1) ≤ N - 11 :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right (N - 11) (by omega))
  omega

end AssembledSpectralThresholdAndStepCounts

end Papers.arxiv_2607_28808
