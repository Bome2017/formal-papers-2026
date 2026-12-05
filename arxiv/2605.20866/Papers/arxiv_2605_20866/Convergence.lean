module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20866.Disagreement
public import Papers.arxiv_2605_20866.OneRoundDescent

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Convergence Guarantee, Specializations, and Joint Non-Vacuity for LOSCAR-SGD

Formalizes the zero-overlap merge equivalence (`draft.tex:603-605`, `726`), the main non-convex
stationarity convergence guarantee, the classical
minibatch SGD and homogeneous local SGD specializations (`draft.tex:739-757`), and a concrete
heterogeneous multi-worker, partial-compression, nonzero-overlap joint non-vacuity witness
simultaneously satisfying all hypotheses of Theorem 4.1 (`arXiv:2605.20866v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Zero-overlap equivalence**: `xRound_zero_overlap_merge_eq_overwrite`,
  `xRound_succ_zero_overlap`.
- **Main convergence theorem (`thm:main`)**: `main_convergence_rate`,
  `main_convergence_rate_of_const_init`.
- **Specializations**: `minibatch_sgd_rate`, `homogeneous_local_sgd_rate`.
- **Heterogeneous joint non-vacuity**: `exists_nontrivial_loscar_convergence_witness`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`):
- Zero-overlap equivalence (`draft.tex:603-605`, `726`):
  `xRound_zero_overlap_merge_eq_overwrite`, `xRound_succ_zero_overlap`.
- Theorem 4.1 (`\label{thm:main}`, `draft.tex:663-707`, `2020-2181`):
  `main_convergence_rate`, `main_convergence_rate_of_const_init`.
- Special cases (`draft.tex:739-757`): `minibatch_sgd_rate`, `homogeneous_local_sgd_rate`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Zero-overlap merge equivalence -/

section ZeroOverlap

/-- When the overlap duration vanishes (`ζ = 0`), every worker executes `Q_i = 0` overlap steps,
so `z_i^r = y_i^r` and the delay-corrected merge agrees identically with the naive overwrite
merge (`draft.tex:603-605`, `726`). -/
theorem xRound_zero_overlap_merge_eq_overwrite {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ)
    (M : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    delayCorrectedMerge (S r ω)
        (serverMessage (S r ω) (yRound τWorker M 0 g ξ S η xInit r ω))
        (yRound τWorker M 0 g ξ S η xInit r ω i)
        (zRound τWorker M 0 g ξ S η xInit r ω i) =
      overwriteMerge (S r ω)
        (serverMessage (S r ω) (yRound τWorker M 0 g ξ S η xInit r ω))
        (yRound τWorker M 0 g ξ S η xInit r ω i) := by
  have hz_eq : zRound τWorker M 0 g ξ S η xInit r ω i =
      yRound τWorker M 0 g ξ S η xInit r ω i := by
    rw [zRound_apply, yRound_apply, totalLocalSteps_apply, overlapSteps_def, Nat.zero_div,
      add_zero]
  rw [hz_eq]
  exact delayCorrectedMerge_eq_overwriteMerge_of_eq _ _ _

/-- Under zero overlap (`ζ = 0`), the round update `xRound ... (r + 1)` reduces directly to the
naive overwrite merge applied to the pre-communication models `yRound ... r`. -/
theorem xRound_succ_zero_overlap {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    xRound τWorker M 0 g ξ S η xInit (r + 1) ω i =
      overwriteMerge (S r ω)
        (serverMessage (S r ω) (yRound τWorker M 0 g ξ S η xInit r ω))
        (yRound τWorker M 0 g ξ S η xInit r ω i) := by
  rw [xRound_succ, xRound_zero_overlap_merge_eq_overwrite]

end ZeroOverlap

/-! ### Theorem 4.1: Main non-convex convergence rate -/

section MainTheorem

/-- Theorem 4.1: Under standing assumptions 2.1–2.7,
synchronized initialization $x_i^0 = x^0$, constant stepsize
$0 < \eta \le \frac{1}{8 L H_{\max}}$, and Young parameters $\alpha, \beta > 0$ satisfying
$c = q(1 + \alpha)(1 + \beta) < 1$, for every $R \ge 1$ the average iterate $\bar x^r$ satisfies
the four-term expected squared-gradient-norm bound. -/
theorem main_convergence_rate {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    {fStar L σ G : ℝ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (hf_lb : IsLowerBoundedBy f fStar) (hL : IsLSmooth f L)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P hKd S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hmom : HasBoundedSecondMoment P g ξ G)
    (x0 : EuclideanSpace ℝ (Fin d)) (ηConst α β : ℝ)
    (hη_pos : 0 < ηConst)
    (hη_le : ηConst ≤ 1 / (8 * L * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)))
    (hα : 0 < α) (hβ : 0 < β) (hc : disagreementDecay d K α β < 1)
    (R : ℕ) (hR : 1 ≤ R) :
    let H := totalLocalSteps τWorker M ζ
    (1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
        ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
      4 * (f x0 - fStar) / (ηConst * avgSteps H * (R : ℝ)) +
        4 * L * ηConst * σ ^ 2 / (n : ℝ) +
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * psiDrift H / ((n : ℝ) * avgSteps H) +
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * (maxSteps H : ℝ) / ((n : ℝ) * avgSteps H) *
          ((preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
            overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
           (1 - disagreementDecay d K α β)) := by
  intro H
  have hn : 1 ≤ n := (isWorkerTiming_iff.mp ht).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hHbar_pos : 0 < avgSteps H := ht.avgSteps_pos
  have hHmax_pos : (0 : ℝ) < (maxSteps H : ℝ) := Nat.cast_pos.mpr ht.one_le_maxSteps
  have hL_pos : 0 < L := (isLSmooth_iff.mp hL).1
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have h1c_pos : 0 < 1 - disagreementDecay d K α β := sub_pos.mpr hc
  have h8_pos : 0 < 8 * L * (maxSteps H : ℝ) := by positivity
  have h8_le : 8 * L * ηConst * (maxSteps H : ℝ) ≤ 1 := by
    have hmul := (le_div_iff₀ h8_pos).mp hη_le
    linarith
  have h4_le : 4 * L * ηConst * (maxSteps H : ℝ) ≤ 1 / 2 := by linarith
  have hfactor_le : 1 + 4 * L * ηConst * (maxSteps H : ℝ) ≤ 3 / 2 := by linarith
  have hgrad_coeff_ge :
      ηConst * (avgSteps H / 2 - 2 * L * ηConst * avgSteps H * (maxSteps H : ℝ)) ≥
        ηConst * avgSteps H / 4 := by
    have hinner :
        avgSteps H / 4 ≤ avgSteps H / 2 - 2 * L * ηConst * avgSteps H * (maxSteps H : ℝ) := by
      have hsub : 2 * L * ηConst * (maxSteps H : ℝ) ≤ 1 / 4 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub hHbar_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hη_pos.le
    linarith
  have hpsi_nn : 0 ≤ psiDrift H := psiDrift_nonneg H
  have hone_round : ∀ r : ℕ,
      (ηConst * avgSteps H / 4) *
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
        (∫ ω, f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω) ∂P -
          ∫ ω, f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) (r + 1) ω) ∂P) +
        ((3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) *
          ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P +
        (L * ηConst ^ 2 * avgSteps H * σ ^ 2 / (n : ℝ) +
          (3 / 2 : ℝ) * L ^ 2 * ηConst ^ 3 * G ^ 2 * psiDrift H / (n : ℝ)) := by
    intro r
    have hdesc := integral_f_xAvg_succ_le hn hL hindep hunb hvar hmom τWorker M ζ
      (fun _ ↦ ηConst) (fun _ ↦ x0) r hη_pos.le
    have hg_nn : 0 ≤
        ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hX_nn :
        0 ≤ ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P :=
      integral_nonneg fun ω ↦ by rw [disagreementX_def]; exact disagreementVec_nonneg _
    have hterm_g :
        (ηConst * avgSteps H / 4) *
            ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
          ηConst * (avgSteps H / 2 - 2 * L * ηConst * avgSteps H * (maxSteps H : ℝ)) *
            ∫ ω,
              ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P :=
      mul_le_mul_of_nonneg_right hgrad_coeff_ge hg_nn
    have hterm_X :
        ηConst * (L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) *
            (1 + 4 * L * ηConst * (maxSteps H : ℝ)) *
            ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P ≤
          ((3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) *
            ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P := by
      have hcX_le :
          ηConst * (L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) *
              (1 + 4 * L * ηConst * (maxSteps H : ℝ)) ≤
            (3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hfactor_le
          (by positivity : 0 ≤ ηConst * (L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)))
        linarith [show ηConst * (L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) * (3 / 2 : ℝ) =
          (3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hcX_le hX_nn
    have hterm_psi :
        L ^ 2 * ηConst ^ 3 * G ^ 2 * (psiDrift H / (n : ℝ)) *
            (1 + 4 * L * ηConst * (maxSteps H : ℝ)) ≤
          (3 / 2 : ℝ) * L ^ 2 * ηConst ^ 3 * G ^ 2 * psiDrift H / (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hfactor_le
        (by positivity : 0 ≤ L ^ 2 * ηConst ^ 3 * G ^ 2 * (psiDrift H / (n : ℝ)))
      linarith [show L ^ 2 * ηConst ^ 3 * G ^ 2 * (psiDrift H / (n : ℝ)) * (3 / 2 : ℝ) =
        (3 / 2 : ℝ) * L ^ 2 * ηConst ^ 3 * G ^ 2 * psiDrift H / (n : ℝ) by ring]
    have hV_eq : L * ηConst ^ 2 * avgSteps H * (σ ^ 2 / (n : ℝ)) =
        L * ηConst ^ 2 * avgSteps H * σ ^ 2 / (n : ℝ) := by ring
    dsimp only [H] at hdesc hterm_g hterm_X hterm_psi hV_eq ⊢
    linarith
  have hsum_rounds :
      (ηConst * avgSteps H / 4) * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
        (∫ ω, f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) 0 ω) ∂P -
          ∫ ω, f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) R ω) ∂P) +
        ((3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) *
          ∑ r ∈ Finset.range R,
            ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P +
        (R : ℝ) * (L * ηConst ^ 2 * avgSteps H * σ ^ 2 / (n : ℝ) +
          (3 / 2 : ℝ) * L ^ 2 * ηConst ^ 3 * G ^ 2 * psiDrift H / (n : ℝ)) := by
    have hsum := Finset.sum_le_sum (s := Finset.range R) fun r _ ↦ hone_round r
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub'
        (fun r ↦ ∫ ω, f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω) ∂P) R,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum
  have hf0 : ∫ ω, f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) 0 ω) ∂P = f x0 := by
    have hx0 : ∀ ω, xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) 0 ω = x0 := by
      intro ω
      rw [xAvg_def, xRound_zero, workerAvg_const hn]
    simp_rw [hx0]
    rw [integral_const, probReal_univ, one_smul]
  have hfR : fStar ≤ ∫ ω, f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) R ω) ∂P := by
    have hint_fR := integrable_f_xAvg hindep hmom τWorker M ζ (fun _ ↦ ηConst) (fun _ ↦ x0) hL R
    have hmono := integral_mono (integrable_const fStar) hint_fR
      fun ω ↦ isLowerBoundedBy_iff.mp hf_lb _
    rwa [integral_const, probReal_univ, one_smul] at hmono
  have hsum_X := sum_integral_disagreementX_le hn hK_pos hKd hα hβ hc hindep hmask hmom
    τWorker M ζ ηConst x0 R
  have hsum_X_mul := mul_le_mul_of_nonneg_left hsum_X
    (by positivity : 0 ≤ (3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ))
  have hbefore_div :
      (ηConst * avgSteps H / 4) * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
        (f x0 - fStar) +
        ((3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) *
          ((R : ℝ) * (ηConst ^ 2 * G ^ 2 *
            (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
              overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
            (1 - disagreementDecay d K α β))) +
        (R : ℝ) * (L * ηConst ^ 2 * avgSteps H * σ ^ 2 / (n : ℝ) +
          (3 / 2 : ℝ) * L ^ 2 * ηConst ^ 3 * G ^ 2 * psiDrift H / (n : ℝ)) := by
    linarith
  have hden_pos : 0 < (R : ℝ) * (ηConst * avgSteps H / 4) := by positivity
  have hdiv := div_le_div_of_nonneg_right hbefore_div hden_pos.le
  have hlhs_eq :
      (1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P =
        ((ηConst * avgSteps H / 4) * ∑ r ∈ Finset.range R,
          ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P) /
          ((R : ℝ) * (ηConst * avgSteps H / 4)) := by
    field_simp [hR_pos.ne', hη_pos.ne', hHbar_pos.ne']
  have hrhs_eq :
      ((f x0 - fStar) +
        ((3 / 2 : ℝ) * ηConst * L ^ 2 * (maxSteps H : ℝ) / (n : ℝ)) *
          ((R : ℝ) * (ηConst ^ 2 * G ^ 2 *
            (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
              overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
            (1 - disagreementDecay d K α β))) +
        (R : ℝ) * (L * ηConst ^ 2 * avgSteps H * σ ^ 2 / (n : ℝ) +
          (3 / 2 : ℝ) * L ^ 2 * ηConst ^ 3 * G ^ 2 * psiDrift H / (n : ℝ))) /
          ((R : ℝ) * (ηConst * avgSteps H / 4)) =
      4 * (f x0 - fStar) / (ηConst * avgSteps H * (R : ℝ)) +
        4 * L * ηConst * σ ^ 2 / (n : ℝ) +
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * psiDrift H / ((n : ℝ) * avgSteps H) +
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * (maxSteps H : ℝ) / ((n : ℝ) * avgSteps H) *
          ((preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
            overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
           (1 - disagreementDecay d K α β)) := by
    field_simp [hR_pos.ne', hη_pos.ne', hHbar_pos.ne', hn_pos.ne', h1c_pos.ne']
    ring
  exact (hlhs_eq.trans_le hdiv).trans_eq hrhs_eq

/-- Corollary of Theorem 4.1 accepting an arbitrary initial worker tuple `xInit` equal
coordinatewise to `x0`. -/
theorem main_convergence_rate_of_const_init {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    {fStar L σ G : ℝ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (hf_lb : IsLowerBoundedBy f fStar) (hL : IsLSmooth f L)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P hKd S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hmom : HasBoundedSecondMoment P g ξ G)
    (x0 : EuclideanSpace ℝ (Fin d)) (xInit : Fin n → EuclideanSpace ℝ (Fin d))
    (hxInit : ∀ i, xInit i = x0) (ηConst α β : ℝ)
    (hη_pos : 0 < ηConst)
    (hη_le : ηConst ≤ 1 / (8 * L * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)))
    (hα : 0 < α) (hβ : 0 < β) (hc : disagreementDecay d K α β < 1)
    (R : ℕ) (hR : 1 ≤ R) :
    let H := totalLocalSteps τWorker M ζ
    (1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
        ∫ ω, ‖gradient f (xAvg τWorker M ζ g ξ S (fun _ ↦ ηConst) xInit r ω)‖ ^ 2 ∂P ≤
      4 * (f x0 - fStar) / (ηConst * avgSteps H * (R : ℝ)) +
        4 * L * ηConst * σ ^ 2 / (n : ℝ) +
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * psiDrift H / ((n : ℝ) * avgSteps H) +
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * (maxSteps H : ℝ) / ((n : ℝ) * avgSteps H) *
          ((preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
            overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
           (1 - disagreementDecay d K α β)) := by
  have hxInit_eq : xInit = fun _ ↦ x0 := funext hxInit
  rw [hxInit_eq]
  exact main_convergence_rate ht hK_pos hKd hf_lb hL hindep hmask hunb hvar hmom
    x0 ηConst α β hη_pos hη_le hα hβ hc R hR

end MainTheorem

/-! ### Special cases: Minibatch SGD and homogeneous Local SGD -/

section SpecialCases

private lemma tauLcm_const {n : ℕ} (hn : 1 ≤ n) (τ : ℕ) :
    tauLcm (fun _ : Fin n ↦ τ) = τ := by
  have i0 : Fin n := ⟨0, hn⟩
  exact Nat.dvd_antisymm
    (by rw [tauLcm_def]; exact Finset.lcm_dvd fun _ _ ↦ dvd_rfl)
    (dvd_tauLcm _ i0)

private lemma isWorkerTiming_const {n : ℕ} (hn : 1 ≤ n) {τ M : ℕ} (hτ : 0 < τ) (hM : 1 ≤ M) :
    IsWorkerTiming (fun _ : Fin n ↦ τ) M 0 := by
  rw [isWorkerTiming_iff]
  exact ⟨hn, fun _ ↦ hτ, hM, dvd_zero _⟩

private lemma totalLocalSteps_const_zero {n : ℕ} (hn : 1 ≤ n) {τ : ℕ} (hτ : 0 < τ) (M : ℕ) :
    totalLocalSteps (fun _ : Fin n ↦ τ) M 0 = fun _ : Fin n ↦ M := by
  funext i
  rw [totalLocalSteps_apply, preCommSteps_def, overlapSteps_def, tauLcm_const hn, Nat.zero_div,
    add_zero, Nat.mul_div_cancel _ hτ]

private lemma avgSteps_const_nat {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    avgSteps (fun _ : Fin n ↦ M) = (M : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgSteps_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn_ne]

private lemma maxSteps_const_nat {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    maxSteps (fun _ : Fin n ↦ M) = M := by
  have i0 : Fin n := ⟨0, hn⟩
  exact le_antisymm (by rw [maxSteps_def]; exact Finset.sup_le fun _ _ ↦ le_rfl)
    (le_maxSteps (fun _ : Fin n ↦ M) i0)

private lemma psiDrift_const_one (n : ℕ) : psiDrift (fun _ : Fin n ↦ 1) = 0 := by
  rw [psiDrift_def]
  simp

private lemma complementFraction_self {d : ℕ} (hd : 1 ≤ d) :
    complementFraction d d = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [complementFraction_def, sparsityFraction_def, div_self hd_ne, sub_self]

/-- Special case (`draft.tex:739-751`): Classical non-convex minibatch SGD is recovered by taking
equal worker compute times `τWorker := fun _ ↦ τ` (`0 < τ`), `M = 1` local step, zero overlap
`ζ = 0`, and full synchronization `K = d`. -/
theorem minibatch_sgd_rate {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    {fStar L σ G : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (τ : ℕ) (hτ : 0 < τ)
    (hf_lb : IsLowerBoundedBy f fStar) (hL : IsLSmooth f L)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P (le_refl d) S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hmom : HasBoundedSecondMoment P g ξ G)
    (x0 : EuclideanSpace ℝ (Fin d)) (ηConst : ℝ)
    (hη_pos : 0 < ηConst) (hη_le : ηConst ≤ 1 / (8 * L))
    (R : ℕ) (hR : 1 ≤ R) :
    (1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
        ∫ ω, ‖gradient f (xAvg (fun _ ↦ τ) 1 0 g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
      4 * (f x0 - fStar) / (ηConst * (R : ℝ)) + 4 * L * ηConst * σ ^ 2 / (n : ℝ) := by
  have ht := isWorkerTiming_const hn hτ (le_refl 1)
  have hH : totalLocalSteps (fun _ : Fin n ↦ τ) 1 0 = fun _ ↦ 1 :=
    totalLocalSteps_const_zero hn hτ 1
  have hHbar : avgSteps (totalLocalSteps (fun _ : Fin n ↦ τ) 1 0) = 1 := by
    rw [hH, avgSteps_const_nat hn 1, Nat.cast_one]
  have hHmax : maxSteps (totalLocalSteps (fun _ : Fin n ↦ τ) 1 0) = 1 := by
    rw [hH, maxSteps_const_nat hn 1]
  have hpsi : psiDrift (totalLocalSteps (fun _ : Fin n ↦ τ) 1 0) = 0 := by
    rw [hH, psiDrift_const_one]
  have hq : complementFraction d d = 0 := complementFraction_self hd
  have hc : disagreementDecay d d 1 1 < 1 := by
    rw [disagreementDecay_def, hq]
    norm_num
  have hB : preCommCoeff d d 1 1 = 0 := by
    rw [preCommCoeff_def, hq]
    norm_num
  have hSQ : sumSqSteps (overlapSteps (fun _ : Fin n ↦ τ) 0) = 0 := by
    rw [sumSqSteps_def]
    simp [overlapSteps_def]
  have hη_le' :
      ηConst ≤ 1 / (8 * L * (maxSteps (totalLocalSteps (fun _ : Fin n ↦ τ) 1 0) : ℝ)) := by
    rwa [hHmax, Nat.cast_one, mul_one]
  have hmain := main_convergence_rate ht hd (le_refl d) hf_lb hL hindep hmask hunb hvar hmom
    x0 ηConst 1 1 hη_pos hη_le' one_pos one_pos hc R hR
  dsimp only at hmain
  rw [hHbar, hHmax, hpsi, hB, hSQ] at hmain
  simpa using hmain

/-- Special case (`draft.tex:753-757`): Homogeneous non-convex local SGD with `M` local steps per
round is recovered by taking equal worker compute times `τWorker := fun _ ↦ τ` (`0 < τ`),
`1 ≤ M`, zero overlap `ζ = 0`, and full synchronization `K = d`. -/
theorem homogeneous_local_sgd_rate {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)}
    {fStar L σ G : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (τ : ℕ) (hτ : 0 < τ) (M : ℕ) (hM : 1 ≤ M)
    (hf_lb : IsLowerBoundedBy f fStar) (hL : IsLSmooth f L)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P (le_refl d) S)
    (hunb : IsUnbiasedGrad P f g ξ) (hvar : HasBoundedVariance P f g ξ σ)
    (hmom : HasBoundedSecondMoment P g ξ G)
    (x0 : EuclideanSpace ℝ (Fin d)) (ηConst : ℝ)
    (hη_pos : 0 < ηConst) (hη_le : ηConst ≤ 1 / (8 * L * (M : ℝ)))
    (R : ℕ) (hR : 1 ≤ R) :
    (1 / (R : ℝ)) * ∑ r ∈ Finset.range R,
        ∫ ω, ‖gradient f (xAvg (fun _ ↦ τ) M 0 g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω)‖ ^ 2 ∂P ≤
      4 * (f x0 - fStar) / (ηConst * (M : ℝ) * (R : ℝ)) +
        4 * L * ηConst * σ ^ 2 / (n : ℝ) +
        6 * L ^ 2 * ηConst ^ 2 * G ^ 2 * psiDrift (fun _ : Fin n ↦ M) / ((n : ℝ) * (M : ℝ)) := by
  have ht := isWorkerTiming_const hn hτ hM
  have hH : totalLocalSteps (fun _ : Fin n ↦ τ) M 0 = fun _ ↦ M :=
    totalLocalSteps_const_zero hn hτ M
  have hHbar : avgSteps (totalLocalSteps (fun _ : Fin n ↦ τ) M 0) = (M : ℝ) := by
    rw [hH, avgSteps_const_nat hn M]
  have hHmax : maxSteps (totalLocalSteps (fun _ : Fin n ↦ τ) M 0) = M := by
    rw [hH, maxSteps_const_nat hn M]
  have hq : complementFraction d d = 0 := complementFraction_self hd
  have hc : disagreementDecay d d 1 1 < 1 := by
    rw [disagreementDecay_def, hq]
    norm_num
  have hB : preCommCoeff d d 1 1 = 0 := by
    rw [preCommCoeff_def, hq]
    norm_num
  have hSQ : sumSqSteps (overlapSteps (fun _ : Fin n ↦ τ) 0) = 0 := by
    rw [sumSqSteps_def]
    simp [overlapSteps_def]
  have hη_le' :
      ηConst ≤ 1 / (8 * L * (maxSteps (totalLocalSteps (fun _ : Fin n ↦ τ) M 0) : ℝ)) := by
    rwa [hHmax]
  have hmain := main_convergence_rate ht hd (le_refl d) hf_lb hL hindep hmask hunb hvar hmom
    x0 ηConst 1 1 hη_pos hη_le' one_pos one_pos hc R hR
  dsimp only at hmain
  rw [hHbar, hHmax, hH, hB, hSQ] at hmain
  simpa using hmain

end SpecialCases

/-! ### Non-degenerate heterogeneous joint non-vacuity witness -/

section JointNonVacuity

private def witnessTau : Fin 2 → ℕ := ![1, 2]

private def witnessF (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

private def witnessG (_ : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  gradient witnessF x + (1 / 2 : ℝ) • WithLp.toLp 2 ![z, 0]

private def witnessX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma witnessF_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessF ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hpos : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hsqrt : HasFDerivAt witnessF
      ((1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt x hnorm
  convert hsqrt using 1
  ext y
  have ha_ne : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [ha_ne]

private lemma witnessF_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessF x = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x :=
  (witnessF_hasGradientAt x).gradient

private lemma witnessF_isLSmooth : IsLSmooth witnessF 1 := by
  rw [isLSmooth_iff]
  refine ⟨one_pos, fun x ↦ (witnessF_hasGradientAt x).differentiableAt, fun x y ↦ ?_⟩
  rw [witnessF_gradient, witnessF_gradient, one_mul]
  set a : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)
  set b : ℝ := Real.sqrt (1 + ‖y‖ ^ 2)
  set c : ℝ := ⟪x, y⟫ + 1
  have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hb1 : 1 ≤ b := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have ha2 : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hxy_le : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have h1xy_le_ab : 1 + ‖x‖ * ‖y‖ ≤ a * b := by
    have hsq : (1 + ‖x‖ * ‖y‖) ^ 2 ≤ (a * b) ^ 2 := by
      have hdiff : (a * b) ^ 2 - (1 + ‖x‖ * ‖y‖) ^ 2 = (‖x‖ - ‖y‖) ^ 2 := by
        rw [mul_pow, ha2, hb2]
        ring
      linarith [sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [norm_nonneg x, norm_nonneg y, mul_pos ha_pos hb_pos]
  have hc_le : c ≤ a * b := by dsimp [c]; linarith
  have hnorm_eq :
      ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 = 2 - (a⁻¹ - b⁻¹) ^ 2 - 2 * c * (a * b)⁻¹ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), real_inner_smul_left, real_inner_smul_right]
    have hx2 : ‖x‖ ^ 2 = a ^ 2 - 1 := by linarith
    have hy2 : ‖y‖ ^ 2 = b ^ 2 - 1 := by linarith
    have hinner : ⟪x, y⟫ = c - 1 := by dsimp [c]; ring
    rw [mul_pow, mul_pow, hx2, hy2, hinner]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  have hstep1 : ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 ≤ 2 - 2 * c * (a * b)⁻¹ := by
    linarith [sq_nonneg (a⁻¹ - b⁻¹)]
  have hstep2 : 2 - 2 * c * (a * b)⁻¹ ≤ a ^ 2 + b ^ 2 - 2 * c := by
    have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
    have hprod : 0 ≤ (a ^ 2 + b ^ 2 - 2 * c) * (a * b) - (2 - 2 * c * (a * b)⁻¹) * (a * b) := by
      have hid :
          (a ^ 2 + b ^ 2 - 2 * c) * (a * b) - (2 - 2 * c * (a * b)⁻¹) * (a * b) =
            2 * (a * b - 1) * (a * b - c) + a * b * (a - b) ^ 2 := by
        field_simp [hab_pos.ne']
        ring
      rw [hid]
      have h1 : 0 ≤ a * b - 1 := by nlinarith
      have h2 : 0 ≤ a * b - c := by linarith
      positivity
    have hmul_le : (2 - 2 * c * (a * b)⁻¹) * (a * b) ≤ (a ^ 2 + b ^ 2 - 2 * c) * (a * b) := by
      linarith
    exact le_of_mul_le_mul_right hmul_le hab_pos
  have hrhs_eq : a ^ 2 + b ^ 2 - 2 * c = ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, ha2, hb2]
    dsimp [c]
    ring
  have hsq_le : ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (a⁻¹ • x - b⁻¹ • y), norm_nonneg (x - y)]

private lemma witnessF_grad_norm_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient witnessF x‖ ≤ 1 := by
  rw [witnessF_gradient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hle : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have ha_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [inv_mul_le_one₀ ha_pos]
  exact hle

private lemma witnessG_measurable (i : Fin 2) : Measurable (Function.uncurry (witnessG i)) := by
  have hcont_grad : Continuous (gradient witnessF) :=
    witnessF_isLSmooth.hasLipschitzGrad.continuous_grad
  have hcont : Continuous (Function.uncurry (witnessG i)) := by
    change Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ witnessG i p.1 p.2)
    have hfun : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ witnessG i p.1 p.2) =
        fun p ↦ gradient witnessF p.1 + (1 / 2 : ℝ) • WithLp.toLp 2 ![p.2, 0] := rfl
    rw [hfun]
    refine (hcont_grad.comp continuous_fst).add ?_
    refine Continuous.const_smul ?_ (1 / 2 : ℝ)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact continuous_snd
    · exact continuous_const
  exact hcont.measurable

private lemma witness_tauLcm_eq : tauLcm witnessTau = 2 := by
  have hdvd1 : 2 ∣ tauLcm witnessTau := by
    simpa [witnessTau] using dvd_tauLcm witnessTau 1
  have hdvd2 : tauLcm witnessTau ∣ 2 := by
    rw [tauLcm_def]
    refine Finset.lcm_dvd fun i _ ↦ ?_
    fin_cases i <;> decide
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Non-degenerate heterogeneous joint non-vacuity witness (`n = 2`, `d = 2`, `K = 1`,
`τWorker = ![1, 2]`, `M = 1`, `ζ = 2`, `x0 = ![1, 0]`, `f(x) = √(1 + ‖x‖^2)`, `σ = 1/2`,
`G = 3/2`, `η = 1/32`, `α = β = 1/3`, `R = 2`) simultaneously satisfying every assumption of
Theorem 4.1 (`main_convergence_rate`) with heterogeneous worker speeds, strict compression,
nonzero overlap, positive within-round drift, non-zero stochastic variance, and non-trivial
initial suboptimality. -/
theorem exists_nontrivial_loscar_convergence_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ξ : Type) (_ : MeasurableSpace Ξ)
      (n d K M ζ : ℕ) (τWorker : Fin n → ℕ)
      (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L : ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
      (σ G : ℝ) (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d))
      (x0 : EuclideanSpace ℝ (Fin d)) (ηConst α β : ℝ) (R : ℕ) (hKd : K ≤ d),
      IsWorkerTiming τWorker M ζ ∧ 1 ≤ K ∧
      IsLowerBoundedBy f fStar ∧ IsLSmooth f L ∧
      AreSamplesAndMasksIndep P ξ S ∧ IsRandKMaskSeq P hKd S ∧
      IsUnbiasedGrad P f g ξ ∧ 0 < σ ∧ HasBoundedVariance P f g ξ σ ∧
      HasBoundedSecondMoment P g ξ G ∧
      0 < ηConst ∧ ηConst ≤ 1 / (8 * L * (maxSteps (totalLocalSteps τWorker M ζ) : ℝ)) ∧
      0 < α ∧ 0 < β ∧ disagreementDecay d K α β < 1 ∧ 1 ≤ R ∧
      1 < n ∧ 1 < d ∧ K < d ∧ 1 ≤ ζ ∧ 2 ≤ R ∧
      (∃ i j : Fin n, τWorker i ≠ τWorker j) ∧
      0 < sumSqSteps (preCommSteps τWorker M) ∧
      0 < sumSqSteps (overlapSteps τWorker ζ) ∧
      0 < psiDrift (totalLocalSteps τWorker M ζ) ∧
      x0 ≠ 0 ∧ fStar < f x0 := by
  let ι : Type := (ℕ × Fin 2 × ℕ) ⊕ ℕ
  let X : ι → Type := Sum.elim (fun _ ↦ ℝ) (fun _ ↦ Finset (Fin 2))
  let instM : ∀ k : ι, MeasurableSpace (X k) :=
    Sum.rec (fun _ ↦ (inferInstance : MeasurableSpace ℝ))
      (fun _ ↦ (inferInstance : MeasurableSpace (Finset (Fin 2))))
  let _ : ∀ k : ι, MeasurableSpace (X k) := instM
  let μ : ∀ k : ι, Measure (X k) :=
    Sum.rec (fun _ ↦ TauCeti.Probability.rademacherMeasure)
      (fun _ ↦ Optimization.randKMeasure (Fin 2) (k := 1) (by decide))
  let instProb : ∀ k : ι, IsProbabilityMeasure (μ k) := fun k ↦ by
    cases k with
    | inl _ =>
      exact (inferInstance : IsProbabilityMeasure TauCeti.Probability.rademacherMeasure)
    | inr _ =>
      exact (inferInstance : IsProbabilityMeasure
        (Optimization.randKMeasure (Fin 2) (k := 1) (by decide)))
  let _ : ∀ k : ι, IsProbabilityMeasure (μ k) := instProb
  let Ω : Type := ∀ k : ι, X k
  let P : Measure Ω := Measure.infinitePi μ
  let hP_prob : IsProbabilityMeasure P :=
    @Measure.instIsProbabilityMeasureForallInfinitePi ι X instM μ instProb
  let ξ : ℕ → Fin 2 → ℕ → Ω → ℝ := fun r i t ω ↦ ω (Sum.inl (r, i, t))
  let S : ℕ → Ω → Finset (Fin 2) := fun r ω ↦ ω (Sum.inr r)
  have hτLcm : tauLcm witnessTau = 2 := witness_tauLcm_eq
  have ht : IsWorkerTiming witnessTau 1 2 := by
    rw [isWorkerTiming_iff]
    refine ⟨by decide, fun i ↦ ?_, le_rfl, ?_⟩
    · fin_cases i <;> decide
    · rw [hτLcm]
  have hN0 : preCommSteps witnessTau 1 0 = 2 := by
    rw [preCommSteps_def, hτLcm]; decide
  have hN1 : preCommSteps witnessTau 1 1 = 1 := by
    rw [preCommSteps_def, hτLcm]; decide
  have hQ0 : overlapSteps witnessTau 2 0 = 2 := by
    rw [overlapSteps_def]; decide
  have hQ1 : overlapSteps witnessTau 2 1 = 1 := by
    rw [overlapSteps_def]; decide
  have hH0 : totalLocalSteps witnessTau 1 2 0 = 4 := by
    rw [totalLocalSteps_apply, hN0, hQ0]
  have hH1 : totalLocalSteps witnessTau 1 2 1 = 2 := by
    rw [totalLocalSteps_apply, hN1, hQ1]
  have hHmax : maxSteps (totalLocalSteps witnessTau 1 2) = 4 := by
    have hle4 : 4 ≤ maxSteps (totalLocalSteps witnessTau 1 2) := by
      have h := le_maxSteps (totalLocalSteps witnessTau 1 2) 0
      rwa [hH0] at h
    refine le_antisymm ?_ hle4
    rw [maxSteps_def]
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i
    · change totalLocalSteps witnessTau 1 2 0 ≤ 4
      exact hH0.le
    · change totalLocalSteps witnessTau 1 2 1 ≤ 4
      rw [hH1]
      decide
  have hmap_xi : ∀ r i t, P.map (ξ r i t) = TauCeti.Probability.rademacherMeasure :=
    fun r i t ↦ @Measure.infinitePi_map_eval ι X instM μ instProb (Sum.inl (r, i, t))
  have hmap_S : ∀ r, P.map (S r) =
      Optimization.randKMeasure (Fin 2) (k := 1) (by decide) :=
    fun r ↦ @Measure.infinitePi_map_eval ι X instM μ instProb (Sum.inr r)
  have hmeas_xi : ∀ r i t, Measurable (ξ r i t) :=
    fun r i t ↦ measurable_pi_apply (Sum.inl (r, i, t))
  have hmeas_S : ∀ r, Measurable (S r) :=
    fun r ↦ measurable_pi_apply (Sum.inr r)
  have hindep : AreSamplesAndMasksIndep P ξ S := by
    rw [areSamplesAndMasksIndep_iff]
    refine ⟨hmeas_xi, hmeas_S, ?_⟩
    have hi : iIndepFun (fun k (ω : Ω) ↦ ω k) P :=
      @iIndepFun_infinitePi ι X instM X instM μ instProb (fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hid := hi.iIndep
    have hsigma :
        Sum.elim
          (fun p : ℕ × Fin 2 × ℕ ↦
            MeasurableSpace.comap (ξ p.1 p.2.1 p.2.2) inferInstance)
          (fun r : ℕ ↦ MeasurableSpace.comap (S r) inferInstance) =
        fun k : ι ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance := by
      funext k
      cases k <;> rfl
    rwa [hsigma]
  have hmask : IsRandKMaskSeq P (by decide : 1 ≤ 2) S := by
    rw [isRandKMaskSeq_iff]
    exact ⟨hmeas_S, hmap_S⟩
  have hlb : IsLowerBoundedBy witnessF 1 := by
    rw [isLowerBoundedBy_iff]
    intro x
    rw [witnessF]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hunb : IsUnbiasedGrad P witnessF witnessG ξ := by
    rw [isUnbiasedGrad_iff]
    refine ⟨witnessG_measurable, fun r i t x ↦ ?_, fun r i t x ↦ ?_⟩
    · rw [hmap_xi]
      exact TauCeti.Probability.integrable_rademacherMeasure _
    · rw [hmap_xi, TauCeti.Probability.integral_rademacherMeasure]
      ext j
      fin_cases j <;> simp [witnessG] <;> ring
  have hvar : HasBoundedVariance P witnessF witnessG ξ (1 / 2) := by
    rw [hasBoundedVariance_iff]
    refine ⟨witnessG_measurable, fun r i t x ↦ ?_, fun r i t x ↦ ?_⟩
    · rw [hmap_xi]
      exact TauCeti.Probability.integrable_rademacherMeasure _
    · rw [hmap_xi, TauCeti.Probability.integral_rademacherMeasure]
      have hnorm : ∀ z : ℝ, ‖witnessG i x z - gradient witnessF x‖ ^ 2 = (1 / 4 : ℝ) * z ^ 2 := by
        intro z
        have hvec : witnessG i x z - gradient witnessF x =
            (1 / 2 : ℝ) • WithLp.toLp 2 ![z, 0] := by
          rw [witnessG]; abel
        rw [hvec, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        ring
      simp_rw [hnorm]
      norm_num
  have hmom : HasBoundedSecondMoment P witnessG ξ (3 / 2) := by
    rw [hasBoundedSecondMoment_iff]
    refine ⟨by norm_num, witnessG_measurable, fun r i t x ↦ ?_, fun r i t x ↦ ?_⟩
    · rw [hmap_xi]
      exact TauCeti.Probability.integrable_rademacherMeasure _
    · rw [hmap_xi, TauCeti.Probability.integral_rademacherMeasure]
      have hpm : ∀ z : ℝ, z ^ 2 = 1 → ‖witnessG i x z‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        intro z hz
        have hv : ‖WithLp.toLp 2 ![z, 0]‖ = 1 := by
          have hsq : ‖WithLp.toLp 2 ![z, 0]‖ ^ 2 = 1 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
            simp [hz]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![z, 0])]
        have htri : ‖witnessG i x z‖ ≤ 3 / 2 := by
          rw [witnessG]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hv]
          linarith [witnessF_grad_norm_le_one x]
        nlinarith [norm_nonneg (witnessG i x z)]
      have hm1 := hpm (-1) (by norm_num)
      have hp1 := hpm 1 (by norm_num)
      simp only [smul_eq_mul]
      linarith
  have hSN : 0 < sumSqSteps (preCommSteps witnessTau 1) := by
    rw [sumSqSteps_def, Fin.sum_univ_two, hN0, hN1]
    norm_num
  have hSQ : 0 < sumSqSteps (overlapSteps witnessTau 2) := by
    rw [sumSqSteps_def, Fin.sum_univ_two, hQ0, hQ1]
    norm_num
  have hpsi : 0 < psiDrift (totalLocalSteps witnessTau 1 2) := by
    rw [psiDrift_eq_closed_form, Fin.sum_univ_two, hH0, hH1]
    norm_num
  have hx0_ne : witnessX0 ≠ 0 := by
    intro h0
    have h00 : witnessX0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h0
    simp [witnessX0] at h00
  have hf_gap : (1 : ℝ) < witnessF witnessX0 := by
    rw [witnessF, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [witnessX0, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨Ω, inferInstance, P, hP_prob, ℝ, inferInstance,
    2, 2, 1, 1, 2, witnessTau, witnessF, 1, 1, witnessG, 1 / 2, 3 / 2, ξ, S,
    witnessX0, 1 / 32, 1 / 3, 1 / 3, 2, by decide, ?_⟩
  refine ⟨ht, le_rfl, hlb, witnessF_isLSmooth, hindep, hmask, hunb, by norm_num, hvar, hmom,
    by norm_num, ?_, by norm_num, by norm_num, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, ⟨0, 1, by simp [witnessTau]⟩, hSN, hSQ, hpsi, hx0_ne, hf_gap⟩
  · rw [hHmax]
    norm_num
  · rw [disagreementDecay_def, complementFraction_def, sparsityFraction_def]
    norm_num

end JointNonVacuity

end Papers.arxiv_2605_20866
