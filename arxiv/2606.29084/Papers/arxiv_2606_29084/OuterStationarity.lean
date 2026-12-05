module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki, Zohre
   Aminifard, "An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for
   Derivative-Free Nonsmooth Optimization Problems", arXiv:2606.29084,
   https://arxiv.org/abs/2606.29084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29084.ClarkeConvergence
public import Papers.arxiv_2606_29084.DiscreteGradient
public import Papers.arxiv_2606_29084.MatrixDirection
public import Papers.arxiv_2606_29084.TwoPointLineSearch

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Computation of an Approximate Goldstein Stationary Point (`DG-MatCSG`)

Formalization under standard Lean axioms of the discrete-gradient descent method with matrix
conjugate subgradient directions (`DG-MatCSG`), its stopping-stationarity bridge, algorithmic lower
displacement, serious-step finiteness, and finite-termination theory from Morteza Kimiaei, Saman
Babaie-Kafaki, and Zohre Aminifard, *"An Approximate Conjugate Subgradient Algorithm with Matrix
Parameter for Derivative-Free Nonsmooth Optimization Problems"*, `arXiv:2606.29084v1`.

## Main declarations

- **Base discrete gradient vs. minimal-norm residual & stopping stationarity**:
  `norm_minNormElem_le_base`, `lt_norm_base_of_gt_minNormElem`,
  `isModelGoldsteinStationary_of_minNormElem_le`, `dgMatCSG_stop_goldstein_stationarity`.
- **Algorithm 2 (`DG-MatCSG`) step operators & algorithmic lower displacement**:
  `dgMatCSGStepDir`, `norm_and_inner_dgMatCSGStepDir_true`, `dgMatCSGSafeguardedStepDir`,
  `norm_and_inner_dgMatCSGSafeguardedStepDir_true`, `dgMatCSGNextPoint`, `dgMatCSGNextSample`,
  `dgMatCSGNextBase`, `nonempty_dgMatCSGNextSample`, `dgMatCSGNextBase_mem_dgMatCSGNextSample`,
  `mul_norm_ge_of_unit_step`, `norm_dgMatCSGNextPoint_sub_ge_of_dgTplisOutput`.
- **Finiteness of successful iterations in `DG-MatCSG`**:
  `serious_step_decrease_le`, `antitone_obj_of_dgMatCSG`, `mem_initialLevelSet_of_dgMatCSG`,
  `tendsto_obj_atBot_of_infinite_seriousSteps`, `finite_seriousSteps_dgMatCSG`.
- **Enrichment-tail recurrence & finite termination of `DG-MatCSG`**:
  `strictMono_enrichment_inner_tail`, `tendsto_enrichment_inner_tail_zero`,
  `tendsto_enrichment_base_norm_zero`, `exists_dgMatCSG_termination`,
  `dgMatCSGStopIndex`, `dgMatCSGReturn`, `dgMatCSGReturn_spec`.

## Source correspondence

Anchored to `MatrixCG.tex` (`arXiv:2606.29084v1`):

- Section 5 (`\label{sec_stationarity_algorithm}`, lines 2285–2354):
  `norm_minNormElem_le_base`, `lt_norm_base_of_gt_minNormElem`,
  `dgMatCSG_stop_goldstein_stationarity`.
- Section 5, Algorithm 2 (`\label{alg:DG-MatCSG}`, lines 2355–2409):
  `dgMatCSGStepDir`, `dgMatCSGSafeguardedStepDir`, `dgMatCSGNextPoint`, `dgMatCSGNextSample`,
  `dgMatCSGNextBase`, `norm_dgMatCSGNextPoint_sub_ge_of_dgTplisOutput`.
- Section 5, Lemma 2 (`\label{lem:A_finite_matcsg_strong}`, lines 2412–2457):
  `serious_step_decrease_le`, `antitone_obj_of_dgMatCSG`, `mem_initialLevelSet_of_dgMatCSG`,
  `finite_seriousSteps_dgMatCSG`.
- Section 5, Theorem 3 (`\label{thm:finite_termination_matcsg_final}`, lines 2462–2528):
  `strictMono_enrichment_inner_tail`, `tendsto_enrichment_inner_tail_zero`,
  `exists_dgMatCSG_termination`, `dgMatCSGStopIndex`, `dgMatCSGReturn`, `dgMatCSGReturn_spec`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2606_29084

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Base Discrete Gradient vs. Minimal-Norm Residual and Stopping Stationarity -/

section BaseVsMinNorm

/-- Because the base discrete gradient `vHat` belongs to `V ⊆ convexHull ℝ V`, the minimal-norm
element `minNormElem V hV` satisfies `‖minNormElem V hV‖ ≤ ‖vHat‖`. -/
theorem norm_minNormElem_le_base {n : ℕ} {V : Finset (Euc n)} (hV : V.Nonempty)
    {vHat : Euc n} (hmem : vHat ∈ V) :
    ‖minNormElem V hV‖ ≤ ‖vHat‖ :=
  norm_minNormElem_le_of_mem V hV vHat hmem

/-- Whenever the stopping test fails (`δ < ‖minNormElem V hV‖`) with `0 ≤ δ` and `vHat ∈ V`, the
base discrete gradient satisfies `δ < ‖vHat‖` and is nonzero. -/
theorem lt_norm_base_of_gt_minNormElem {n : ℕ} {V : Finset (Euc n)} (hV : V.Nonempty)
    {vHat : Euc n} (hmem : vHat ∈ V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgt : δ < ‖minNormElem V hV‖) :
    δ < ‖vHat‖ ∧ vHat ≠ 0 := by
  have hlt : δ < ‖vHat‖ := hgt.trans_le (norm_minNormElem_le_base hV hmem)
  exact ⟨hlt, norm_pos_iff.1 (hδ.trans_lt hlt)⟩

/-- Stopping-test stationarity: if `‖minNormElem V hV‖ ≤ δ`, then `(δ, V)` model Goldstein
stationarity holds. -/
theorem isModelGoldsteinStationary_of_minNormElem_le {n : ℕ} {V : Finset (Euc n)}
    (hV : V.Nonempty) {δ : ℝ} (hstop : ‖minNormElem V hV‖ ≤ δ) :
    IsModelGoldsteinStationary δ (V : Set (Euc n)) :=
  (isModelGoldsteinStationary_iff_norm_minNormElem_le V hV).2 hstop

/-- Full stopping-stationarity guarantee of `DG-MatCSG`: when `‖minNormElem V hV‖ ≤ δ`, `V`
satisfies `IsModelGoldsteinStationary δ (V : Set (Euc n))`, and under the Goldstein covering
inclusions with errors `δk` and `ηk`, both `IsModelGoldsteinStationary (δ + δk + ηk) G` and the
true Goldstein residual bound `Metric.infDist 0 (goldsteinSubdiff f ε x) ≤ δ + δk` hold. -/
theorem dgMatCSG_stop_goldstein_stationarity {n : ℕ} {f : Euc n → ℝ} {ε δ δk ηk : ℝ}
    {x : Euc n} {V G : Finset (Euc n)} (hV : V.Nonempty)
    (hstop : ‖minNormElem V hV‖ ≤ δ)
    (hcovV : convexHull ℝ (V : Set (Euc n)) ⊆
      NonsmoothOptimization.goldsteinSubdiff f ε x + Metric.closedBall 0 δk)
    (hcovG : NonsmoothOptimization.goldsteinSubdiff f ε x ⊆
      convexHull ℝ (G : Set (Euc n)) + Metric.closedBall 0 ηk) :
    IsModelGoldsteinStationary δ (V : Set (Euc n)) ∧
      IsModelGoldsteinStationary (δ + δk + ηk) (G : Set (Euc n)) ∧
      Metric.infDist 0 (NonsmoothOptimization.goldsteinSubdiff f ε x) ≤ δ + δk := by
  have hstatV : IsModelGoldsteinStationary δ (V : Set (Euc n)) :=
    isModelGoldsteinStationary_of_minNormElem_le hV hstop
  have hstatG : IsModelGoldsteinStationary (δ + δk + ηk) (G : Set (Euc n)) :=
    isModelGoldsteinStationary_of_dg_covering hcovV hcovG hstatV
  have hinf : Metric.infDist 0 (NonsmoothOptimization.goldsteinSubdiff f ε x) ≤ δ + δk :=
    (infDist_zero_goldsteinSubdiff_le_add_error hcovV (minNormElem_mem V hV)).trans
      (add_le_add_left hstop δk)
  exact ⟨hstatV, hstatG, hinf⟩

end BaseVsMinNorm

/-! ### Algorithm 2 (`DG-MatCSG`) Step Operators and Algorithmic Lower Displacement -/

section StepOperators

/-- Search-direction operator of `DG-MatCSG`: recomputes the unit-normalized steepest-fallback
safeguarded `MatCSG` direction relative to the base vector `vHat` when `recompute = true` (`k = 0`
or `I_{k-1} = 1`), and reuses `dPrev` during enrichment iterations (`recompute = false`). -/
noncomputable def dgMatCSGStepDir {n : ℕ} (ϱ : ℝ) (vHat dRaw dPrev : Euc n)
    (recompute : Bool) : Euc n :=
  if recompute then normalizeDir (fallbackMatCSGDir ϱ vHat dRaw) else dPrev

/-- Definitional unfolding of `dgMatCSGStepDir`. -/
theorem dgMatCSGStepDir_def {n : ℕ} (ϱ : ℝ) (vHat dRaw dPrev : Euc n) (recompute : Bool) :
    dgMatCSGStepDir ϱ vHat dRaw dPrev recompute =
      if recompute then normalizeDir (fallbackMatCSGDir ϱ vHat dRaw) else dPrev := rfl

/-- Evaluation of `dgMatCSGStepDir` on a recomputation step (`recompute = true`). -/
@[simp, grind =] theorem dgMatCSGStepDir_true {n : ℕ} (ϱ : ℝ) (vHat dRaw dPrev : Euc n) :
    dgMatCSGStepDir ϱ vHat dRaw dPrev true = normalizeDir (fallbackMatCSGDir ϱ vHat dRaw) := rfl

/-- Evaluation of `dgMatCSGStepDir` on an enrichment direction-reuse step (`recompute = false`). -/
@[simp, grind =] theorem dgMatCSGStepDir_false {n : ℕ} (ϱ : ℝ) (vHat dRaw dPrev : Euc n) :
    dgMatCSGStepDir ϱ vHat dRaw dPrev false = dPrev := rfl

/-- On any recomputation step (`recompute = true`) with `ϱ ∈ (0, 1)`, `vHat ≠ 0`, and `dRaw ≠ 0`,
`dgMatCSGStepDir` produces a unit vector satisfying the bounded-angle descent inequality relative
to `vHat`. -/
theorem norm_and_inner_dgMatCSGStepDir_true {n : ℕ} {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    {vHat dRaw : Euc n} (hv : vHat ≠ 0) (hd : dRaw ≠ 0) (dPrev : Euc n) :
    ‖dgMatCSGStepDir ϱ vHat dRaw dPrev true‖ = 1 ∧
      ⟪vHat, dgMatCSGStepDir ϱ vHat dRaw dPrev true⟫_ℝ ≤ -ϱ * ‖vHat‖ := by
  rw [dgMatCSGStepDir_true]
  obtain ⟨hfb_ne, hfb_angle⟩ := bounded_angle_fallbackMatCSGDir hϱ hv hd
  exact ⟨norm_normalizeDir hfb_ne, inner_normalizeDir_le hfb_ne hfb_angle⟩

/-- Companion `DG-MatCSG` direction operator using `safeguardedMatCSGDir` directly without fallback
in the non-collinear regime `angleCosine vHat dRaw < 1`. -/
noncomputable def dgMatCSGSafeguardedStepDir {n : ℕ} (ϱ : ℝ) (vHat dRaw dPrev : Euc n)
    (recompute : Bool) : Euc n :=
  if recompute then normalizeDir (safeguardedMatCSGDir ϱ vHat dRaw) else dPrev

/-- Definitional unfolding of `dgMatCSGSafeguardedStepDir`. -/
theorem dgMatCSGSafeguardedStepDir_def {n : ℕ} (ϱ : ℝ) (vHat dRaw dPrev : Euc n)
    (recompute : Bool) :
    dgMatCSGSafeguardedStepDir ϱ vHat dRaw dPrev recompute =
      if recompute then normalizeDir (safeguardedMatCSGDir ϱ vHat dRaw) else dPrev := rfl

/-- Evaluation of `dgMatCSGSafeguardedStepDir` at `recompute = true`. -/
@[simp, grind =] theorem dgMatCSGSafeguardedStepDir_true {n : ℕ} (ϱ : ℝ)
    (vHat dRaw dPrev : Euc n) :
    dgMatCSGSafeguardedStepDir ϱ vHat dRaw dPrev true =
      normalizeDir (safeguardedMatCSGDir ϱ vHat dRaw) := rfl

/-- Evaluation of `dgMatCSGSafeguardedStepDir` at `recompute = false`. -/
@[simp, grind =] theorem dgMatCSGSafeguardedStepDir_false {n : ℕ} (ϱ : ℝ)
    (vHat dRaw dPrev : Euc n) :
    dgMatCSGSafeguardedStepDir ϱ vHat dRaw dPrev false = dPrev := rfl

/-- Under `ϱ ∈ (0, 1)`, `vHat ≠ 0`, `dRaw ≠ 0`, and non-collinearity `angleCosine vHat dRaw < 1`,
`dgMatCSGSafeguardedStepDir` at `recompute = true` has unit norm and satisfies
`⟪vHat, d⟫_ℝ ≤ -ϱ * ‖vHat‖`. -/
theorem norm_and_inner_dgMatCSGSafeguardedStepDir_true {n : ℕ} {ϱ : ℝ}
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) {vHat dRaw : Euc n} (hv : vHat ≠ 0) (hd : dRaw ≠ 0)
    (hc : angleCosine vHat dRaw < 1) (dPrev : Euc n) :
    ‖dgMatCSGSafeguardedStepDir ϱ vHat dRaw dPrev true‖ = 1 ∧
      ⟪vHat, dgMatCSGSafeguardedStepDir ϱ vHat dRaw dPrev true⟫_ℝ ≤ -ϱ * ‖vHat‖ := by
  rw [dgMatCSGSafeguardedStepDir_true]
  obtain ⟨hs_ne, hs_angle⟩ := bounded_angle_safeguardedMatCSGDir hϱ hv hd hc
  exact ⟨norm_normalizeDir hs_ne, inner_normalizeDir_le hs_ne hs_angle⟩

/-- Iterate update rule of `DG-MatCSG`: moves to `s` on a serious step (`isSerious = true`) and
keeps `x` fixed during enrichment (`isSerious = false`). -/
def dgMatCSGNextPoint {n : ℕ} (x s : Euc n) (isSerious : Bool) : Euc n :=
  if isSerious then s else x

/-- Definitional unfolding of `dgMatCSGNextPoint`. -/
theorem dgMatCSGNextPoint_def {n : ℕ} (x s : Euc n) (isSerious : Bool) :
    dgMatCSGNextPoint x s isSerious = if isSerious then s else x := rfl

/-- Serious-step evaluation of `dgMatCSGNextPoint`. -/
@[simp, grind =] theorem dgMatCSGNextPoint_true {n : ℕ} (x s : Euc n) :
    dgMatCSGNextPoint x s true = s := rfl

/-- Enrichment-step evaluation of `dgMatCSGNextPoint`. -/
@[simp, grind =] theorem dgMatCSGNextPoint_false {n : ℕ} (x s : Euc n) :
    dgMatCSGNextPoint x s false = x := rfl

/-- Sample-set update rule of `DG-MatCSG`: resets to the singleton `{vHatFresh}` at the new iterate
when `isSerious = true`, and adjoins the returned enrichment vector `s` to `V` when
`isSerious = false`. -/
noncomputable def dgMatCSGNextSample {n : ℕ} (V : Finset (Euc n)) (s vHatFresh : Euc n)
    (isSerious : Bool) : Finset (Euc n) :=
  if isSerious then {vHatFresh} else insert s V

/-- Definitional unfolding of `dgMatCSGNextSample`. -/
theorem dgMatCSGNextSample_def {n : ℕ} (V : Finset (Euc n)) (s vHatFresh : Euc n)
    (isSerious : Bool) :
    dgMatCSGNextSample V s vHatFresh isSerious =
      if isSerious then {vHatFresh} else insert s V := rfl

/-- Serious-step evaluation of `dgMatCSGNextSample`. -/
@[simp, grind =] theorem dgMatCSGNextSample_true {n : ℕ} (V : Finset (Euc n))
    (s vHatFresh : Euc n) :
    dgMatCSGNextSample V s vHatFresh true = {vHatFresh} := rfl

/-- Enrichment-step evaluation of `dgMatCSGNextSample`. -/
@[simp, grind =] theorem dgMatCSGNextSample_false {n : ℕ} (V : Finset (Euc n))
    (s vHatFresh : Euc n) :
    dgMatCSGNextSample V s vHatFresh false = insert s V := rfl

/-- Base discrete-gradient update rule of `DG-MatCSG`: selects `vHatFresh` at the new point when
`isSerious = true`, and adopts the enrichment vector `s` when `isSerious = false`. -/
def dgMatCSGNextBase {n : ℕ} (s vHatFresh : Euc n) (isSerious : Bool) : Euc n :=
  if isSerious then vHatFresh else s

/-- Definitional unfolding of `dgMatCSGNextBase`. -/
theorem dgMatCSGNextBase_def {n : ℕ} (s vHatFresh : Euc n) (isSerious : Bool) :
    dgMatCSGNextBase s vHatFresh isSerious = if isSerious then vHatFresh else s := rfl

/-- Serious-step evaluation of `dgMatCSGNextBase`. -/
@[simp, grind =] theorem dgMatCSGNextBase_true {n : ℕ} (s vHatFresh : Euc n) :
    dgMatCSGNextBase s vHatFresh true = vHatFresh := rfl

/-- Enrichment-step evaluation of `dgMatCSGNextBase`. -/
@[simp, grind =] theorem dgMatCSGNextBase_false {n : ℕ} (s vHatFresh : Euc n) :
    dgMatCSGNextBase s vHatFresh false = s := rfl

/-- `dgMatCSGNextSample V s vHatFresh isSerious` is always nonempty. -/
theorem nonempty_dgMatCSGNextSample {n : ℕ} (V : Finset (Euc n)) (s vHatFresh : Euc n)
    (isSerious : Bool) :
    (dgMatCSGNextSample V s vHatFresh isSerious).Nonempty := by
  cases isSerious <;> simp

/-- The updated base discrete gradient `dgMatCSGNextBase s vHatFresh isSerious` always belongs to
`dgMatCSGNextSample V s vHatFresh isSerious`. -/
theorem dgMatCSGNextBase_mem_dgMatCSGNextSample {n : ℕ} (V : Finset (Euc n))
    (s vHatFresh : Euc n) (isSerious : Bool) :
    dgMatCSGNextBase s vHatFresh isSerious ∈
      dgMatCSGNextSample V s vHatFresh isSerious := by
  cases isSerious <;> simp

/-- Algorithmic lower displacement under unit normalization: when `‖d‖ = 1` and `0 ≤ tLow ≤ t`,
both `tLow ≤ t * ‖d‖` and `tLow ≤ ‖(x + t • d) - x‖` hold. -/
theorem mul_norm_ge_of_unit_step {n : ℕ} (x : Euc n) {d : Euc n} {tLow t : ℝ}
    (hd : ‖d‖ = 1) (htLow : 0 ≤ tLow) (ht : tLow ≤ t) :
    tLow ≤ t * ‖d‖ ∧ tLow ≤ ‖(x + t • d) - x‖ := by
  refine ⟨by simpa [hd] using ht, ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (htLow.trans ht), hd, mul_one]
  exact ht

/-- Algorithmic lower displacement for `DG-MatCSG` coupled with `dgTplisOutput`: whenever
`out = dgTplisOutput f x vHat d t₀ tLow μ₁ μ₂ p g hTerm` returns a serious step (`out.2 = true`)
along a unit direction `‖d‖ = 1` with `0 ≤ tLow`, the accepted displacement satisfies
`tLow ≤ ‖dgMatCSGNextPoint x out.1 out.2 - x‖` together with sufficient decrease. -/
theorem norm_dgMatCSGNextPoint_sub_ge_of_dgTplisOutput {n : ℕ} {f : Euc n → ℝ}
    {x vHat d : Euc n} {t₀ tLow μ₁ μ₂ : ℝ} {p : ℕ} {g : ℕ → Euc n}
    (hTerm : ∃ i, DGTPLiSTerminatesAt f x vHat d t₀ tLow μ₁ μ₂ p g i)
    (hser : (dgTplisOutput f x vHat d t₀ tLow μ₁ μ₂ p g hTerm).2 = true)
    (hd : ‖d‖ = 1) (htLow : 0 ≤ tLow) :
    let out := dgTplisOutput f x vHat d t₀ tLow μ₁ μ₂ p g hTerm
    let i := dgTplisFirstStep f x vHat d t₀ tLow μ₁ μ₂ p g hTerm
    tLow ≤ ‖dgMatCSGNextPoint x out.1 out.2 - x‖ ∧
      f (dgMatCSGNextPoint x out.1 out.2) - f x ≤ μ₁ * dgTplisAuxStep t₀ p i * ⟪vHat, d⟫_ℝ := by
  dsimp only
  rcases dgTplisOutput_spec f x vHat d t₀ tLow μ₁ μ₂ p g hTerm with
    ⟨hout2, hout1, hdec, ht_ge⟩ | ⟨hout2, _, _⟩
  · rw [hout2, dgMatCSGNextPoint_true]
    rw [hout1] at hdec ⊢
    exact ⟨(mul_norm_ge_of_unit_step x hd htLow ht_ge).2, hdec⟩
  · exact Bool.noConfusion (hser.symm.trans hout2)

end StepOperators

/-! ### Finiteness of Successful Iterations in `DG-MatCSG` -/

section SeriousStepFiniteness

/-- Uniform per-step objective decrease at any non-terminating serious iteration of `DG-MatCSG`:
under `vHat ∈ V`, `δ < ‖minNormElem V hV‖`, `0 < δ`, `0 < ϱ`, `0 < μ₁`, `0 < tLow`, `‖d‖ = 1`,
`tLow ≤ t`, `⟪vHat, d⟫_ℝ ≤ -ϱ * ‖vHat‖ * ‖d‖`, and `f xNext - f x ≤ μ₁ * t * ⟪vHat, d⟫_ℝ`,
the objective decreases by at least `μ₁ * ϱ * tLow * δ > 0`. -/
theorem serious_step_decrease_le {n : ℕ} {f : Euc n → ℝ} {x xNext vHat d : Euc n}
    {V : Finset (Euc n)} (hV : V.Nonempty) {δ ϱ μ₁ tLow t : ℝ}
    (hmem : vHat ∈ V) (hgt : δ < ‖minNormElem V hV‖)
    (hδ : 0 < δ) (hϱ : 0 < ϱ) (hμ₁ : 0 < μ₁) (htLow : 0 < tLow)
    (hd : ‖d‖ = 1) (ht : tLow ≤ t)
    (hangle : ⟪vHat, d⟫_ℝ ≤ -ϱ * ‖vHat‖ * ‖d‖)
    (hdec : f xNext - f x ≤ μ₁ * t * ⟪vHat, d⟫_ℝ) :
    f xNext - f x ≤ -μ₁ * ϱ * tLow * δ := by
  have hv_gt : δ < ‖vHat‖ := (lt_norm_base_of_gt_minNormElem hV hmem hδ.le hgt).1
  have hangle_unit : ⟪vHat, d⟫_ℝ ≤ -ϱ * ‖vHat‖ := by simpa [hd] using hangle
  have hinner_lt : ⟪vHat, d⟫_ℝ < -ϱ * δ :=
    hangle_unit.trans_lt (by nlinarith [hϱ, hv_gt])
  have hinner_neg : ⟪vHat, d⟫_ℝ < 0 := by linarith [mul_pos hϱ hδ]
  have ht_step : μ₁ * t * ⟪vHat, d⟫_ℝ ≤ μ₁ * tLow * ⟪vHat, d⟫_ℝ := by
    have hμt : μ₁ * tLow ≤ μ₁ * t := mul_le_mul_of_nonneg_left ht hμ₁.le
    exact mul_le_mul_of_nonpos_right hμt hinner_neg.le
  have hstrict : μ₁ * tLow * ⟪vHat, d⟫_ℝ < -μ₁ * ϱ * tLow * δ := by
    have hprod_pos : 0 < μ₁ * tLow := mul_pos hμ₁ htLow
    have hmul := mul_lt_mul_of_pos_left hinner_lt hprod_pos
    linarith
  exact (hdec.trans ht_step).trans hstrict.le

/-- Monotone non-increase of objective values along a `DG-MatCSG` trajectory where serious steps do
not increase `f` and enrichment steps leave `x` fixed. -/
theorem antitone_obj_of_dgMatCSG {n : ℕ} {f : Euc n → ℝ} {x : ℕ → Euc n} {isSerious : ℕ → Bool}
    (hser_le : ∀ k, isSerious k = true → f (x (k + 1)) ≤ f (x k))
    (henr_eq : ∀ k, isSerious k = false → x (k + 1) = x k) :
    Antitone (fun k ↦ f (x k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    cases h : isSerious k
    · rw [henr_eq k h]
    · exact hser_le k h

/-- Invariance of the initial sublevel set `initialLevelSet f (x 0)` along a `DG-MatCSG`
trajectory. -/
theorem mem_initialLevelSet_of_dgMatCSG {n : ℕ} {f : Euc n → ℝ} {x : ℕ → Euc n}
    {isSerious : ℕ → Bool}
    (hser_le : ∀ k, isSerious k = true → f (x (k + 1)) ≤ f (x k))
    (henr_eq : ∀ k, isSerious k = false → x (k + 1) = x k) (k : ℕ) :
    x k ∈ initialLevelSet f (x 0) :=
  mem_initialLevelSet_iff.2 ((antitone_obj_of_dgMatCSG hser_le henr_eq) (Nat.zero_le k))

private lemma obj_le_init_sub_card_mul {n : ℕ} {f : Euc n → ℝ} {x : ℕ → Euc n}
    {isSerious : ℕ → Bool} {c : ℝ}
    (hser_dec : ∀ k, isSerious k = true → f (x (k + 1)) - f (x k) ≤ -c)
    (henr_eq : ∀ k, isSerious k = false → x (k + 1) = x k) :
    ∀ N : ℕ, f (x N) ≤
      f (x 0) - (((Finset.range N).filter (fun k ↦ isSerious k = true)).card : ℝ) * c
  | 0 => by simp
  | N + 1 => by
    have hih := obj_le_init_sub_card_mul hser_dec henr_eq N
    rw [Finset.range_add_one, Finset.filter_insert]
    cases hs : isSerious N
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [henr_eq N hs]
      exact hih
    · simp only [↓reduceIte]
      have hnotMem : N ∉ (Finset.range N).filter (fun k ↦ isSerious k = true) := by
        simp
      rw [Finset.card_insert_of_notMem hnotMem, Nat.cast_add, Nat.cast_one]
      have hstep := hser_dec N hs
      linarith

/-- Divergence `f (x k) → -∞` whenever infinitely many iterations decrease `f` by at least `c > 0`
and all remaining iterations keep `x` unchanged. -/
theorem tendsto_obj_atBot_of_infinite_seriousSteps {n : ℕ} {f : Euc n → ℝ} {x : ℕ → Euc n}
    {isSerious : ℕ → Bool} {c : ℝ} (hc : 0 < c)
    (hser_dec : ∀ k, isSerious k = true → f (x (k + 1)) - f (x k) ≤ -c)
    (henr_eq : ∀ k, isSerious k = false → x (k + 1) = x k)
    (hinf : {k : ℕ | isSerious k = true}.Infinite) :
    Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((f (x 0) - B) / c)
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq m
  let N : ℕ := S.sup id + 1
  have hS_range : S ⊆ (Finset.range N).filter (fun k ↦ isSerious k = true) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hk), hS_sub hk⟩
  have hcard_ge : (m : ℝ) ≤
      (((Finset.range N).filter (fun k ↦ isSerious k = true)).card : ℝ) := by
    rw [← hS_card]
    exact Nat.cast_le.2 (Finset.card_le_card hS_range)
  refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
  have hanti : Antitone (fun j ↦ f (x j)) :=
    antitone_obj_of_dgMatCSG
      (fun j hj ↦ by linarith [hser_dec j hj]) henr_eq
  have hfk_le : f (x k) ≤ f (x N) := hanti hk
  have hfN_le := obj_le_init_sub_card_mul hser_dec henr_eq N
  have hmc : f (x 0) - B < (m : ℝ) * c := (div_lt_iff₀ hc).1 hm_gt
  have hcard_mul : (m : ℝ) * c ≤
      (((Finset.range N).filter (fun j ↦ isSerious j = true)).card : ℝ) * c :=
    mul_le_mul_of_nonneg_right hcard_ge hc.le
  linarith

/-- Under local Lipschitz continuity of `f` and boundedness of `initialLevelSet f (x 0)`, if
`DG-MatCSG` uses unit directions, accepted serious steps satisfy sufficient decrease with
`t k ≥ tLow > 0` and bounded angle `⟪vHat k, d k⟫_ℝ ≤ -ϱ * ‖vHat k‖ * ‖d k‖` (`0 < ϱ`),
enrichment steps keep `x` unchanged, and the algorithm never terminates
(`∀ k, δ < ‖minNormElem (V k) (hV k)‖` with `0 < δ`), then the set
`{k : ℕ | isSerious k = true}` of successful iterations is finite. -/
theorem finite_seriousSteps_dgMatCSG {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {x vHat d : ℕ → Euc n} {V : ℕ → Finset (Euc n)} (hV : ∀ k, (V k).Nonempty)
    {t : ℕ → ℝ} {isSerious : ℕ → Bool} {δ ϱ μ₁ tLow : ℝ}
    (hbd : Bornology.IsBounded (initialLevelSet f (x 0)))
    (hBase : ∀ k, vHat k ∈ V k)
    (hδ : 0 < δ) (hϱ : 0 < ϱ) (hμ₁ : 0 < μ₁) (htLow : 0 < tLow)
    (hd : ∀ k, isSerious k = true → ‖d k‖ = 1)
    (ht : ∀ k, isSerious k = true → tLow ≤ t k)
    (hangle : ∀ k, isSerious k = true → ⟪vHat k, d k⟫_ℝ ≤ -ϱ * ‖vHat k‖ * ‖d k‖)
    (hser : ∀ k, isSerious k = true → f (x (k + 1)) - f (x k) ≤ μ₁ * t k * ⟪vHat k, d k⟫_ℝ)
    (henr : ∀ k, isSerious k = false → x (k + 1) = x k)
    (hnonterm : ∀ k, δ < ‖minNormElem (V k) (hV k)‖) :
    {k : ℕ | isSerious k = true}.Finite := by
  set c : ℝ := μ₁ * ϱ * tLow * δ
  have hc_pos : 0 < c := mul_pos (mul_pos (mul_pos hμ₁ hϱ) htLow) hδ
  have hser_dec : ∀ k, isSerious k = true → f (x (k + 1)) - f (x k) ≤ -c := fun k hk ↦ by
    have h := serious_step_decrease_le (hV k) (hBase k) (hnonterm k) hδ hϱ hμ₁ htLow
      (hd k hk) (ht k hk) (hangle k hk) (hser k hk)
    dsimp [c]; linarith
  have hlev : ∀ k, x k ∈ initialLevelSet f (x 0) :=
    mem_initialLevelSet_of_dgMatCSG
      (fun k hk ↦ by linarith [hser_dec k hk]) henr
  have hcpt : IsCompact (initialLevelSet f (x 0)) :=
    isCompact_initialLevelSet_of_locallyLipschitz hf hbd
  obtain ⟨xMin, _, hxMin⟩ := hcpt.exists_isMinOn ⟨x 0, self_mem_initialLevelSet f (x 0)⟩
    hf.continuous.continuousOn
  by_contra hinf
  rw [Set.not_finite] at hinf
  have hatBot := tendsto_obj_atBot_of_infinite_seriousSteps hc_pos hser_dec henr hinf
  obtain ⟨k, hk_lt⟩ := (Filter.tendsto_atBot.1 hatBot (f xMin - 1)).exists
  have hge : f xMin ≤ f (x k) := hxMin (hlev k)
  linarith

end SeriousStepFiniteness

/-! ### Enrichment-Tail Recurrence and Finite Termination of `DG-MatCSG` -/

section FiniteTermination

private lemma eq_kBar_of_enrichment_tail {α : Type*} {u : ℕ → α} {isSerious : ℕ → Bool}
    {kBar : ℕ} (htail : ∀ k ≥ kBar, isSerious k = false)
    (hstep : ∀ k, isSerious k = false → u (k + 1) = u k) :
    ∀ m : ℕ, u (kBar + m) = u kBar
  | 0 => rfl
  | m + 1 => by
    rw [← Nat.add_assoc, hstep (kBar + m) (htail (kBar + m) (Nat.le_add_right kBar m)),
      eq_kBar_of_enrichment_tail htail hstep m]

/-- Strict monotonicity of the enrichment inner-product tail
`m ↦ ⟪vHat (kBar + m), d kBar⟫_ℝ` when `μ₂ ∈ (0, 1)`, every term is strictly negative, and
`μ₂ * a_m ≤ a_{m + 1}` holds for all `m`. -/
theorem strictMono_enrichment_inner_tail {n : ℕ} {vHat d : ℕ → Euc n} {μ₂ : ℝ} {kBar : ℕ}
    (hμ₂ : μ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_neg : ∀ m : ℕ, ⟪vHat (kBar + m), d kBar⟫_ℝ < 0)
    (hrec : ∀ m : ℕ, μ₂ * ⟪vHat (kBar + m), d kBar⟫_ℝ ≤ ⟪vHat (kBar + (m + 1)), d kBar⟫_ℝ) :
    StrictMono (fun m : ℕ ↦ ⟪vHat (kBar + m), d kBar⟫_ℝ) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    have hlt : ⟪vHat (kBar + m), d kBar⟫_ℝ < μ₂ * ⟪vHat (kBar + m), d kBar⟫_ℝ := by
      nlinarith [hμ₂.2, ha_neg m]
    exact hlt.trans_le (hrec m)

/-- Convergence to `0` of the strictly negative enrichment inner-product tail
`m ↦ ⟪vHat (kBar + m), d kBar⟫_ℝ` under `μ₂ ∈ (0, 1)` and `μ₂ * a_m ≤ a_{m + 1}`. -/
theorem tendsto_enrichment_inner_tail_zero {n : ℕ} {vHat d : ℕ → Euc n} {μ₂ : ℝ} {kBar : ℕ}
    (hμ₂ : μ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_neg : ∀ m : ℕ, ⟪vHat (kBar + m), d kBar⟫_ℝ < 0)
    (hrec : ∀ m : ℕ, μ₂ * ⟪vHat (kBar + m), d kBar⟫_ℝ ≤ ⟪vHat (kBar + (m + 1)), d kBar⟫_ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ ⟪vHat (kBar + m), d kBar⟫_ℝ) Filter.atTop (nhds 0) := by
  set a : ℕ → ℝ := fun m ↦ ⟪vHat (kBar + m), d kBar⟫_ℝ
  have hmono : Monotone a := (strictMono_enrichment_inner_tail hμ₂ ha_neg hrec).monotone
  have hbdd : BddAbove (Set.range a) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (ha_neg m).le⟩
  set ℓ : ℝ := ⨆ m, a m
  have hlim : Filter.Tendsto a Filter.atTop (nhds ℓ) := tendsto_atTop_ciSup hmono hbdd
  have hℓ_le : ℓ ≤ 0 := le_of_tendsto' hlim fun m ↦ (ha_neg m).le
  have hlim_succ : Filter.Tendsto (fun m ↦ a (m + 1)) Filter.atTop (nhds ℓ) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hlim
  have hlim_mul : Filter.Tendsto (fun m ↦ μ₂ * a m) Filter.atTop (nhds (μ₂ * ℓ)) :=
    hlim.const_mul μ₂
  have hμℓ : μ₂ * ℓ ≤ ℓ := le_of_tendsto_of_tendsto hlim_mul hlim_succ (.of_forall hrec)
  have hℓ0 : ℓ = 0 := by nlinarith [hμ₂.2, hℓ_le, hμℓ]
  rwa [hℓ0] at hlim

/-- Along an enrichment tail with `0 < ϱ`, `‖d kBar‖ = 1`, preserved bounded angle
`⟪vHat (kBar + m), d kBar⟫_ℝ ≤ -ϱ * ‖vHat (kBar + m)‖ * ‖d kBar‖`, and vanishing inner products
`⟪vHat (kBar + m), d kBar⟫_ℝ → 0`, the base discrete-gradient norms satisfy
`‖vHat (kBar + m)‖ → 0`. -/
theorem tendsto_enrichment_base_norm_zero {n : ℕ} {vHat d : ℕ → Euc n} {ϱ : ℝ} {kBar : ℕ}
    (hϱ : 0 < ϱ) (hd : ‖d kBar‖ = 1)
    (hangle : ∀ m : ℕ, ⟪vHat (kBar + m), d kBar⟫_ℝ ≤ -ϱ * ‖vHat (kBar + m)‖ * ‖d kBar‖)
    (hlim : Filter.Tendsto (fun m : ℕ ↦ ⟪vHat (kBar + m), d kBar⟫_ℝ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ ‖vHat (kBar + m)‖) Filter.atTop (nhds 0) := by
  have hub_lim : Filter.Tendsto
      (fun m : ℕ ↦ (-⟪vHat (kBar + m), d kBar⟫_ℝ) / ϱ) Filter.atTop (nhds 0) := by
    simpa using hlim.neg.div_const ϱ
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hub_lim
  have hm := hangle m
  rw [hd, mul_one] at hm
  exact (le_div_iff₀ hϱ).2 (by linarith)

/-- Finite termination of `DG-MatCSG` under local Lipschitz continuity of `f`, boundedness of
`initialLevelSet f (x 0)`, unit search directions, serious-step sufficient decrease with positive
step lower bound `tLow > 0` and bounded angle, enrichment iterate invariance and direction reuse,
enrichment inner-product recurrence with `μ₂ ∈ (0, 1)`, and preservation of the bounded-angle
inequality along consecutive enrichment tails. -/
theorem exists_dgMatCSG_termination {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {x vHat d : ℕ → Euc n} {V : ℕ → Finset (Euc n)} (hV : ∀ k, (V k).Nonempty)
    {t : ℕ → ℝ} {isSerious : ℕ → Bool} {δ ϱ μ₁ μ₂ tLow : ℝ}
    (hbd : Bornology.IsBounded (initialLevelSet f (x 0)))
    (hBase : ∀ k, vHat k ∈ V k)
    (hδ : 0 < δ) (hϱ : 0 < ϱ) (hμ₁ : 0 < μ₁)
    (hμ₂ : μ₂ ∈ Set.Ioo (0 : ℝ) 1) (htLow : 0 < tLow)
    (hd : ∀ k, ‖d k‖ = 1)
    (ht : ∀ k, isSerious k = true → tLow ≤ t k)
    (hangle_ser : ∀ k, isSerious k = true → ⟪vHat k, d k⟫_ℝ ≤ -ϱ * ‖vHat k‖ * ‖d k‖)
    (hser : ∀ k, isSerious k = true → f (x (k + 1)) - f (x k) ≤ μ₁ * t k * ⟪vHat k, d k⟫_ℝ)
    (henr_x : ∀ k, isSerious k = false → x (k + 1) = x k)
    (henr_d : ∀ k, isSerious k = false → d (k + 1) = d k)
    (henr_inner : ∀ k, isSerious k = false → μ₂ * ⟪vHat k, d k⟫_ℝ ≤ ⟪vHat (k + 1), d k⟫_ℝ)
    (henr_angle : ∀ kBar, (∀ k ≥ kBar, isSerious k = false) →
      ∀ k ≥ kBar, ⟪vHat k, d kBar⟫_ℝ ≤ -ϱ * ‖vHat k‖ * ‖d kBar‖) :
    ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ := by
  by_contra hno
  push Not at hno
  have hfin : {k : ℕ | isSerious k = true}.Finite :=
    finite_seriousSteps_dgMatCSG hf hV hbd hBase hδ hϱ hμ₁ htLow
      (fun k _ ↦ hd k) ht hangle_ser hser henr_x hno
  set kBar : ℕ := hfin.toFinset.sup id + 1
  have htail : ∀ k ≥ kBar, isSerious k = false := by
    intro k hk
    cases hs : isSerious k
    · rfl
    · have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.2 hs
      have hle : k ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
  have hd_const : ∀ m : ℕ, d (kBar + m) = d kBar :=
    eq_kBar_of_enrichment_tail htail henr_d
  have hangle_tail : ∀ m : ℕ,
      ⟪vHat (kBar + m), d kBar⟫_ℝ ≤ -ϱ * ‖vHat (kBar + m)‖ * ‖d kBar‖ :=
    fun m ↦ henr_angle kBar htail (kBar + m) (Nat.le_add_right kBar m)
  have ha_neg : ∀ m : ℕ, ⟪vHat (kBar + m), d kBar⟫_ℝ < 0 := fun m ↦ by
    have hv_gt : δ < ‖vHat (kBar + m)‖ :=
      (lt_norm_base_of_gt_minNormElem (hV (kBar + m)) (hBase (kBar + m)) hδ.le
        (hno (kBar + m))).1
    have hm := hangle_tail m
    rw [hd kBar, mul_one] at hm
    have hpos : 0 < ϱ * ‖vHat (kBar + m)‖ := mul_pos hϱ (hδ.trans hv_gt)
    linarith
  have hrec : ∀ m : ℕ,
      μ₂ * ⟪vHat (kBar + m), d kBar⟫_ℝ ≤ ⟪vHat (kBar + (m + 1)), d kBar⟫_ℝ := fun m ↦ by
    have hstep := henr_inner (kBar + m) (htail (kBar + m) (Nat.le_add_right kBar m))
    have hadd : kBar + m + 1 = kBar + (m + 1) := Nat.add_assoc kBar m 1
    rwa [hd_const m, hadd] at hstep
  have ha_zero : Filter.Tendsto (fun m : ℕ ↦ ⟪vHat (kBar + m), d kBar⟫_ℝ) Filter.atTop (nhds 0) :=
    tendsto_enrichment_inner_tail_zero hμ₂ ha_neg hrec
  have hvHat_zero : Filter.Tendsto (fun m : ℕ ↦ ‖vHat (kBar + m)‖) Filter.atTop (nhds 0) :=
    tendsto_enrichment_base_norm_zero hϱ (hd kBar) hangle_tail ha_zero
  have hv_zero : Filter.Tendsto
      (fun m : ℕ ↦ ‖minNormElem (V (kBar + m)) (hV (kBar + m))‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_minNormElem_le_base (hV (kBar + m)) (hBase (kBar + m))) hvHat_zero
  obtain ⟨m, hm_le⟩ := (hv_zero.eventually (Iic_mem_nhds hδ)).exists
  exact not_lt_of_ge hm_le (hno (kBar + m))

/-- First iteration index `k` at which `DG-MatCSG` satisfies the stopping condition
`‖minNormElem (V k) (hV k)‖ ≤ δ`. -/
noncomputable def dgMatCSGStopIndex {n : ℕ} (V : ℕ → Finset (Euc n))
    (hV : ∀ k, (V k).Nonempty) (δ : ℝ)
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ) : ℕ :=
  @Nat.find (fun k ↦ ‖minNormElem (V k) (hV k)‖ ≤ δ) (Classical.decPred _) hTerm

/-- Definitional unfolding of `dgMatCSGStopIndex`. -/
theorem dgMatCSGStopIndex_def {n : ℕ} (V : ℕ → Finset (Euc n))
    (hV : ∀ k, (V k).Nonempty) (δ : ℝ)
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ) :
    dgMatCSGStopIndex V hV δ hTerm =
      @Nat.find (fun k ↦ ‖minNormElem (V k) (hV k)‖ ≤ δ) (Classical.decPred _) hTerm := rfl

/-- `dgMatCSGStopIndex` satisfies `‖minNormElem (V kStop) (hV kStop)‖ ≤ δ`. -/
theorem dgMatCSGStopIndex_spec {n : ℕ} (V : ℕ → Finset (Euc n))
    (hV : ∀ k, (V k).Nonempty) (δ : ℝ)
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ) :
    ‖minNormElem (V (dgMatCSGStopIndex V hV δ hTerm))
      (hV (dgMatCSGStopIndex V hV δ hTerm))‖ ≤ δ :=
  @Nat.find_spec (fun k ↦ ‖minNormElem (V k) (hV k)‖ ≤ δ) (Classical.decPred _) hTerm

/-- Minimality of `dgMatCSGStopIndex`: every stopping index is at least `dgMatCSGStopIndex`. -/
theorem dgMatCSGStopIndex_le {n : ℕ} (V : ℕ → Finset (Euc n))
    (hV : ∀ k, (V k).Nonempty) (δ : ℝ)
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ)
    {k : ℕ} (hk : ‖minNormElem (V k) (hV k)‖ ≤ δ) :
    dgMatCSGStopIndex V hV δ hTerm ≤ k :=
  @Nat.find_min' (fun j ↦ ‖minNormElem (V j) (hV j)‖ ≤ δ) (Classical.decPred _) hTerm k hk

/-- Strictly before `dgMatCSGStopIndex`, the minimal-norm residual exceeds `δ`. -/
theorem gt_of_lt_dgMatCSGStopIndex {n : ℕ} (V : ℕ → Finset (Euc n))
    (hV : ∀ k, (V k).Nonempty) (δ : ℝ)
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ)
    {k : ℕ} (hk : k < dgMatCSGStopIndex V hV δ hTerm) :
    δ < ‖minNormElem (V k) (hV k)‖ :=
  lt_of_not_ge <|
    @Nat.find_min (fun j ↦ ‖minNormElem (V j) (hV j)‖ ≤ δ) (Classical.decPred _) hTerm k hk

/-- Returned approximate Goldstein stationary iterate `x (dgMatCSGStopIndex V hV δ hTerm)` of
`DG-MatCSG`. -/
noncomputable def dgMatCSGReturn {n : ℕ} (x : ℕ → Euc n) (V : ℕ → Finset (Euc n))
    (hV : ∀ k, (V k).Nonempty) (δ : ℝ)
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ) : Euc n :=
  x (dgMatCSGStopIndex V hV δ hTerm)

/-- Definitional unfolding of `dgMatCSGReturn`. -/
theorem dgMatCSGReturn_def {n : ℕ} (x : ℕ → Euc n) (V : ℕ → Finset (Euc n))
    (hV : ∀ k, (V k).Nonempty) (δ : ℝ)
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ) :
    dgMatCSGReturn x V hV δ hTerm = x (dgMatCSGStopIndex V hV δ hTerm) := rfl

/-- Specification of `dgMatCSGReturn`: at `kStop = dgMatCSGStopIndex V hV δ hTerm`, the minimal-norm
residual is at most `δ`, `IsModelGoldsteinStationary δ (V kStop : Set (Euc n))` holds, and
`dgMatCSGReturn x V hV δ hTerm` lies in `initialLevelSet f (x 0)`. -/
theorem dgMatCSGReturn_spec {n : ℕ} {f : Euc n → ℝ} {x : ℕ → Euc n}
    {V : ℕ → Finset (Euc n)} (hV : ∀ k, (V k).Nonempty) {isSerious : ℕ → Bool} {δ : ℝ}
    (hTerm : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ)
    (hser_le : ∀ k < dgMatCSGStopIndex V hV δ hTerm,
      isSerious k = true → f (x (k + 1)) ≤ f (x k))
    (henr_eq : ∀ k < dgMatCSGStopIndex V hV δ hTerm,
      isSerious k = false → x (k + 1) = x k) :
    let kStop := dgMatCSGStopIndex V hV δ hTerm
    ‖minNormElem (V kStop) (hV kStop)‖ ≤ δ ∧
      IsModelGoldsteinStationary δ (V kStop : Set (Euc n)) ∧
      dgMatCSGReturn x V hV δ hTerm ∈ initialLevelSet f (x 0) := by
  dsimp only
  set kStop := dgMatCSGStopIndex V hV δ hTerm
  have hstop := dgMatCSGStopIndex_spec V hV δ hTerm
  have hlev : ∀ j ≤ kStop, f (x j) ≤ f (x 0) := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ m ih =>
      have hm_lt : m < kStop := Nat.lt_of_succ_le hj
      have hstep : f (x (m + 1)) ≤ f (x m) := by
        cases hs : isSerious m
        · rw [henr_eq m hm_lt hs]
        · exact hser_le m hm_lt hs
      exact hstep.trans (ih hm_lt.le)
  exact ⟨hstop, isModelGoldsteinStationary_of_minNormElem_le (hV kStop) hstop,
    mem_initialLevelSet_iff.2 (hlev kStop le_rfl)⟩

end FiniteTermination

end Papers.arxiv_2606_29084
