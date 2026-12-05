module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabenge Hamiss, Mohammed Alshahrani,
   Mujahid N. Syed, "Spectral conjugate gradient projection methods for large-scale monotone
   equations without Lipschitz continuity", arXiv:2605.15570, https://arxiv.org/abs/2605.15570v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Spectral Conjugate Gradient Projection Methods (GMOPCGM and GCGPM)

This module formalizes the two derivative-free spectral conjugate gradient projection algorithms
introduced in Section 3 of `arXiv:2605.15570` (`GMOPCGM` and `GCGPM`), together with their
sufficient descent inequalities, backtracking line-search termination and maximality,
Solodov–Svaiter hyperplane separation mechanics, iterative trajectory structures, and concrete
non-degenerate constrained witnesses under standard Lean axioms.

## Main declarations

- `spectralClamp`, `stepDiff`, `gradDiff`, `regGradDiff`
- `gmopLambda`, `gmopTStar`, `gmopTheta`, `gmopM`, `gmopStepDir`, `gmopDir`, `inner_gmopStepDir`,
  `descent_gmopDir_succ`, `descent_gmopDir`, `descent_gmopDir_min`,
  `not_descent_gmopDir_zero_counterexample`
- `gcgpmDaiLiaoT`, `gcgpmR`, `gcgpmW`, `gcgpmA`, `gcgpmLambda`, `gcgpmTheta`, `gcgpmStepDir`,
  `gcgpmDir`, `gcgpmDescentConst`, `gcgpmDescentConst_pos`, `inner_gcgpmStepDir_le`,
  `descent_gcgpmDir_succ`, `descent_gcgpmDir`, `descent_gcgpmDir_min`,
  `not_descent_gcgpmDir_zero_counterexample`
- `SatisfiesLineSearch`, `exists_backtracking_step`, `armijoStep`,
  `not_satisfiesLineSearch_div_rho`, `solodovMu`, `solodovPoint`, `IsAlgProjSequence`,
  `IsGMOPCGMRun`, `IsGCGPMRun`

## Source correspondence

Anchored to `main.tex` (`arXiv:2605.15570`, Section 3 & Section 5):
- `\label{eq:notation}`: `stepDiff`, `gradDiff`, `regGradDiff`.
- `\label{eq:lambdak}`–`\label{eq:tstarv}`, `\label{alg:GMOPCGM}`:
  `spectralClamp`, `gmopLambda`, `gmopTStar`, `gmopTheta`, `gmopM`, `gmopStepDir`, `gmopDir`,
  `inner_gmopStepDir`, `descent_gmopDir_succ`, `descent_gmopDir`, `descent_gmopDir_min`,
  `SatisfiesLineSearch`, `armijoStep`, `solodovMu`, `solodovPoint`, `gmopcgmState`,
  `IsGMOPCGMRun`.
- `\label{eq:newtk}`–`\label{eq:thetaC}`, `\label{alg:GCGPM}` (and
  Section 5, line 556): `gcgpmDaiLiaoT`, `gcgpmR`, `gcgpmW`, `gcgpmA`, `gcgpmLambda`,
  `gcgpmTheta`, `gcgpmStepDir`, `gcgpmDir`, `gcgpmDescentConst`, `gcgpmDescentConst_pos`,
  `inner_gcgpmStepDir_le`, `descent_gcgpmDir_succ`, `descent_gcgpmDir`, `descent_gcgpmDir_min`,
  `IsAlgProjSequence`, `gcgpmState`, `IsGCGPMRun`.

## Formalization Notes

1. **Initial step `k = 0` in Lemma 5 (`\label{lem:descentGMOP}`, `arXiv:2605.15570`, lines
   268–284)**: Algorithm 1 permits `0 < α_{\min} ≤ α_{\max}` (line 293), while `p_0 = -G_0` gives
   `G_0^T p_0 = -‖G_0‖^2`, failing `-‖G_0‖^2 ≤ -α_{\min} ‖G_0‖^2` when `α_{\min} > 1` and
   `G_0 ≠ 0` (`not_descent_gmopDir_zero_counterexample`); we prove `k ≥ 1` (`descent_gmopDir_succ`),
   all `k` under `α_{\min} ≤ 1` (`descent_gmopDir`), and all `k` with `min 1 α_{\min}`
   (`descent_gmopDir_min`).
2. **Initial step `k = 0` in Lemma 6 (`\label{lem:descentGCGPM}`, `arXiv:2605.15570`, lines
   338–345)**: At `τ = 0, α_{\min} = 2 > (1 + τ) / 2`, the constant `c = 15 / 8 > 1` fails at
   `k = 0` (`not_descent_gcgpmDir_zero_counterexample`); we prove `k ≥ 1`
   (`descent_gcgpmDir_succ`), all `k` when `c ≤ 1` (`descent_gcgpmDir`, verified on Table 1 in
   `gcgpmDescentConst_table1_bounds`), and all `k` with `min 1 c` (`descent_gcgpmDir_min`).
3. **Clamping factor in line 434 (`arXiv:2605.15570`)**: Line 434 omits `\Pi_{[\zeta_1, \zeta_2]}`
   from `\label{eq:linesearch1}`; we prove `mul_spectralClamp_le_inner_sub_of_satisfiesLineSearch`
   and `mul_zeta_one_le_inner_sub_of_satisfiesLineSearch`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_15570

variable {n : ℕ}

/-! ### Spectral Interval Clamping and Difference Vectors -/

/-- Clamping projection `max αMin (min x αMax)` of a scalar `x` onto `[αMin, αMax]`. -/
def spectralClamp (αMin αMax x : ℝ) : ℝ := max αMin (min x αMax)

/-- Functional definitional unfolding of `spectralClamp`. -/
theorem spectralClamp_def (αMin αMax : ℝ) :
    spectralClamp αMin αMax = fun x ↦ max αMin (min x αMax) := rfl

/-- Pointwise evaluation formula for `spectralClamp`. -/
@[simp, grind =]
theorem spectralClamp_apply (αMin αMax x : ℝ) :
    spectralClamp αMin αMax x = max αMin (min x αMax) := rfl

/-- Lower bound `αMin ≤ spectralClamp αMin αMax x`. -/
theorem le_spectralClamp (αMin αMax x : ℝ) : αMin ≤ spectralClamp αMin αMax x := le_max_left _ _

/-- Upper bound `spectralClamp αMin αMax x ≤ αMax` whenever `αMin ≤ αMax`. -/
theorem spectralClamp_le {αMin αMax : ℝ} (h : αMin ≤ αMax) (x : ℝ) :
    spectralClamp αMin αMax x ≤ αMax := max_le h (min_le_right _ _)

/-- Whenever `αMin ≤ αMax`, `spectralClamp αMin αMax x` belongs to `Set.Icc αMin αMax`. -/
theorem spectralClamp_mem_Icc {αMin αMax : ℝ} (h : αMin ≤ αMax) (x : ℝ) :
    spectralClamp αMin αMax x ∈ Icc αMin αMax :=
  ⟨le_spectralClamp αMin αMax x, spectralClamp_le h x⟩

/-- Strict positivity of `spectralClamp αMin αMax x` when `0 < αMin`. -/
theorem spectralClamp_pos {αMin : ℝ} (hpos : 0 < αMin) (αMax x : ℝ) :
    0 < spectralClamp αMin αMax x := lt_of_lt_of_le hpos (le_spectralClamp αMin αMax x)

/-- Nonnegativity of `spectralClamp αMin αMax x` when `0 ≤ αMin`. -/
theorem spectralClamp_nonneg {αMin : ℝ} (hnonneg : 0 ≤ αMin) (αMax x : ℝ) :
    0 ≤ spectralClamp αMin αMax x := le_trans hnonneg (le_spectralClamp αMin αMax x)

/-- Degenerate interval specialization `spectralClamp α α x = α`. -/
theorem spectralClamp_same (α x : ℝ) : spectralClamp α α x = α :=
  le_antisymm (spectralClamp_le le_rfl x) (le_spectralClamp α α x)

/-- Whenever `x ≤ αMax`, `x` is bounded above by `spectralClamp αMin αMax x`. -/
theorem self_le_spectralClamp_of_le (αMin : ℝ) {αMax x : ℝ} (hx : x ≤ αMax) :
    x ≤ spectralClamp αMin αMax x := by
  rw [spectralClamp_apply, min_eq_left hx]; exact le_max_right αMin x

/-- Continuity of `x ↦ spectralClamp αMin αMax x`. -/
theorem continuous_spectralClamp (αMin αMax : ℝ) : Continuous (spectralClamp αMin αMax) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Trial-step displacement vector `zPrev - xPrev` between trial point and previous iterate. -/
def stepDiff (zPrev xPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := zPrev - xPrev

/-- Definitional unfolding of `stepDiff`. -/
theorem stepDiff_def (zPrev xPrev : EuclideanSpace ℝ (Fin n)) :
    stepDiff zPrev xPrev = zPrev - xPrev := rfl

/-- Simp unfolding of `stepDiff`. -/
@[simp, grind =]
theorem stepDiff_apply (zPrev xPrev : EuclideanSpace ℝ (Fin n)) :
    stepDiff zPrev xPrev = zPrev - xPrev := rfl

/-- Operator evaluation difference vector `gCurr - gPrev` between consecutive iterates. -/
def gradDiff (gCurr gPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := gCurr - gPrev

/-- Definitional unfolding of `gradDiff`. -/
theorem gradDiff_def (gCurr gPrev : EuclideanSpace ℝ (Fin n)) :
    gradDiff gCurr gPrev = gCurr - gPrev := rfl

/-- Simp unfolding of `gradDiff`. -/
@[simp, grind =]
theorem gradDiff_apply (gCurr gPrev : EuclideanSpace ℝ (Fin n)) :
    gradDiff gCurr gPrev = gCurr - gPrev := rfl

/-- Regularized secant difference vector `yPrev + τ • sPrev`. -/
def regGradDiff (τ : ℝ) (yPrev sPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  yPrev + τ • sPrev

/-- Definitional unfolding of `regGradDiff`. -/
theorem regGradDiff_def (τ : ℝ) (yPrev sPrev : EuclideanSpace ℝ (Fin n)) :
    regGradDiff τ yPrev sPrev = yPrev + τ • sPrev := rfl

/-- Simp unfolding of `regGradDiff`. -/
@[simp, grind =]
theorem regGradDiff_apply (τ : ℝ) (yPrev sPrev : EuclideanSpace ℝ (Fin n)) :
    regGradDiff τ yPrev sPrev = yPrev + τ • sPrev := rfl

/-- Triangle-inequality norm upper bound for `regGradDiff`. -/
theorem norm_regGradDiff_le (τ : ℝ) (yPrev sPrev : EuclideanSpace ℝ (Fin n)) :
    ‖regGradDiff τ yPrev sPrev‖ ≤ ‖yPrev‖ + |τ| * ‖sPrev‖ := by
  rw [regGradDiff_apply]
  exact (norm_add_le yPrev (τ • sPrev)).trans (by rw [norm_smul, Real.norm_eq_abs])

/-! ### GMOPCGM Spectral Parameter, Search Direction, and Sufficient Descent -/

/-- Adaptive Barzilai–Borwein spectral parameter for GMOPCGM clamped onto `[αMin, αMax]`. -/
noncomputable def gmopLambda (αMin αMax : ℝ) (sPrev vPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  spectralClamp αMin αMax
    (max (‖sPrev‖ ^ 2 / ⟪sPrev, vPrev⟫_ℝ) (⟪sPrev, vPrev⟫_ℝ / ‖vPrev‖ ^ 2))

/-- Definitional unfolding of `gmopLambda`. -/
theorem gmopLambda_def (αMin αMax : ℝ) (sPrev vPrev : EuclideanSpace ℝ (Fin n)) :
    gmopLambda αMin αMax sPrev vPrev =
      spectralClamp αMin αMax
        (max (‖sPrev‖ ^ 2 / ⟪sPrev, vPrev⟫_ℝ) (⟪sPrev, vPrev⟫_ℝ / ‖vPrev‖ ^ 2)) := rfl

/-- Simp evaluation formula for `gmopLambda`. -/
@[simp, grind =]
theorem gmopLambda_apply (αMin αMax : ℝ) (sPrev vPrev : EuclideanSpace ℝ (Fin n)) :
    gmopLambda αMin αMax sPrev vPrev =
      spectralClamp αMin αMax
        (max (‖sPrev‖ ^ 2 / ⟪sPrev, vPrev⟫_ℝ) (⟪sPrev, vPrev⟫_ℝ / ‖vPrev‖ ^ 2)) := rfl

/-- Lower spectral bound `αMin ≤ gmopLambda αMin αMax sPrev vPrev`. -/
theorem le_gmopLambda (αMin αMax : ℝ) (sPrev vPrev : EuclideanSpace ℝ (Fin n)) :
    αMin ≤ gmopLambda αMin αMax sPrev vPrev := le_spectralClamp αMin αMax _

/-- Upper spectral bound `gmopLambda αMin αMax sPrev vPrev ≤ αMax` whenever `αMin ≤ αMax`. -/
theorem gmopLambda_le {αMin αMax : ℝ} (h : αMin ≤ αMax) (sPrev vPrev : EuclideanSpace ℝ (Fin n)) :
    gmopLambda αMin αMax sPrev vPrev ≤ αMax := spectralClamp_le h _

/-- Membership of `gmopLambda αMin αMax sPrev vPrev` in `Set.Icc αMin αMax` when `αMin ≤ αMax`. -/
theorem gmopLambda_mem_Icc {αMin αMax : ℝ} (h : αMin ≤ αMax)
    (sPrev vPrev : EuclideanSpace ℝ (Fin n)) :
    gmopLambda αMin αMax sPrev vPrev ∈ Icc αMin αMax := spectralClamp_mem_Icc h _

/-- Strict positivity of `gmopLambda αMin αMax sPrev vPrev` whenever `0 < αMin`. -/
theorem gmopLambda_pos {αMin : ℝ} (hpos : 0 < αMin) (αMax : ℝ)
    (sPrev vPrev : EuclideanSpace ℝ (Fin n)) :
    0 < gmopLambda αMin αMax sPrev vPrev := spectralClamp_pos hpos αMax _

/-- Spectrally scaled optimal Perry parameter `lam * (⟪sPrev, vPrev⟫_ℝ / ‖sPrev‖ ^ 2)`. -/
noncomputable def gmopTStar (lam : ℝ) (sPrev vPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * (⟪sPrev, vPrev⟫_ℝ / ‖sPrev‖ ^ 2)

/-- Simp evaluation formula for `gmopTStar`. -/
@[simp, grind =]
theorem gmopTStar_def (lam : ℝ) (sPrev vPrev : EuclideanSpace ℝ (Fin n)) :
    gmopTStar lam sPrev vPrev = lam * (⟪sPrev, vPrev⟫_ℝ / ‖sPrev‖ ^ 2) := rfl

/-- Conjugate gradient scalar `⟪vPrev - gmopTStar lam sPrev vPrev • sPrev, gCurr⟫_ℝ /
⟪pPrev, vPrev⟫_ℝ` for GMOPCGM. -/
noncomputable def gmopTheta (lam : ℝ) (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪vPrev - gmopTStar lam sPrev vPrev • sPrev, gCurr⟫_ℝ / ⟪pPrev, vPrev⟫_ℝ

/-- Simp evaluation formula for `gmopTheta`. -/
@[simp, grind =]
theorem gmopTheta_def (lam : ℝ) (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopTheta lam sPrev vPrev pPrev gCurr =
      ⟪vPrev - gmopTStar lam sPrev vPrev • sPrev, gCurr⟫_ℝ / ⟪pPrev, vPrev⟫_ℝ := rfl

/-- Diagonal scaling coefficient `lam + θ * (⟪gCurr, pPrev⟫_ℝ / ‖gCurr‖ ^ 2)` in GMOPCGM. -/
noncomputable def gmopM (lam θ : ℝ) (pPrev gCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam + θ * (⟪gCurr, pPrev⟫_ℝ / ‖gCurr‖ ^ 2)

/-- Simp evaluation formula for `gmopM`. -/
@[simp, grind =]
theorem gmopM_def (lam θ : ℝ) (pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopM lam θ pPrev gCurr = lam + θ * (⟪gCurr, pPrev⟫_ℝ / ‖gCurr‖ ^ 2) := rfl

/-- Positive-iteration search-direction update `-gmopM lam θ pPrev gCurr • gCurr + θ • pPrev`
for GMOPCGM. -/
noncomputable def gmopStepDir (lam θ : ℝ)
    (pPrev gCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -gmopM lam θ pPrev gCurr • gCurr + θ • pPrev

/-- Definitional unfolding of `gmopStepDir`. -/
theorem gmopStepDir_def (lam θ : ℝ) (pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopStepDir lam θ pPrev gCurr = -gmopM lam θ pPrev gCurr • gCurr + θ • pPrev := rfl

/-- Simp evaluation formula for `gmopStepDir`. -/
@[simp, grind =]
theorem gmopStepDir_apply (lam θ : ℝ) (pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopStepDir lam θ pPrev gCurr =
      -(lam + θ * (⟪gCurr, pPrev⟫_ℝ / ‖gCurr‖ ^ 2)) • gCurr + θ • pPrev := rfl

/-- Search direction of GMOPCGM at iteration `k`, equal to `-gCurr` at `k = 0` and
`gmopStepDir lam (gmopTheta lam sPrev vPrev pPrev gCurr) pPrev gCurr` for `k ≥ 1`. -/
noncomputable def gmopDir (k : ℕ) (lam : ℝ)
    (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  match k with
  | 0 => -gCurr
  | _ + 1 => gmopStepDir lam (gmopTheta lam sPrev vPrev pPrev gCurr) pPrev gCurr

/-- Definitional unfolding of `gmopDir`. -/
theorem gmopDir_def (k : ℕ) (lam : ℝ) (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopDir k lam sPrev vPrev pPrev gCurr =
      match k with
      | 0 => -gCurr
      | _ + 1 => gmopStepDir lam (gmopTheta lam sPrev vPrev pPrev gCurr) pPrev gCurr := rfl

/-- Initial GMOPCGM search direction `gmopDir 0` equals `-gCurr`. -/
@[simp, grind =]
theorem gmopDir_zero (lam : ℝ) (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopDir 0 lam sPrev vPrev pPrev gCurr = -gCurr := rfl

/-- Positive-iteration GMOPCGM search direction `gmopDir (k + 1)`. -/
@[simp, grind =]
theorem gmopDir_succ (k : ℕ) (lam : ℝ) (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopDir (k + 1) lam sPrev vPrev pPrev gCurr =
      gmopStepDir lam (gmopTheta lam sPrev vPrev pPrev gCurr) pPrev gCurr := rfl

private lemma gmopStepDir_smul_left (lam θ r : ℝ) (gCurr : EuclideanSpace ℝ (Fin n)) :
    gmopStepDir lam θ (r • gCurr) gCurr = -lam • gCurr := by
  by_cases hg : gCurr = 0
  · subst hg; simp
  · have hnorm : ‖gCurr‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    rw [gmopStepDir_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ r hnorm, smul_smul, ← add_smul]
    congr 1; ring

/-- **Exact inner-product cancellation for GMOPCGM**: `⟪gCurr, gmopStepDir lam θ pPrev gCurr⟫_ℝ =
-lam * ‖gCurr‖ ^ 2` for every `lam θ : ℝ` and `pPrev gCurr`, independent of `θ` and `gmopTStar`. -/
theorem inner_gmopStepDir (lam θ : ℝ) (pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopStepDir lam θ pPrev gCurr⟫_ℝ = -lam * ‖gCurr‖ ^ 2 := by
  by_cases hg : gCurr = 0
  · subst hg; simp
  · have hnorm : ‖gCurr‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
    rw [gmopStepDir_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    calc -(lam + θ * (⟪gCurr, pPrev⟫_ℝ / ‖gCurr‖ ^ 2)) * ‖gCurr‖ ^ 2 + θ * ⟪gCurr, pPrev⟫_ℝ
        = -lam * ‖gCurr‖ ^ 2 - θ * (⟪gCurr, pPrev⟫_ℝ / ‖gCurr‖ ^ 2 * ‖gCurr‖ ^ 2) +
            θ * ⟪gCurr, pPrev⟫_ℝ := by ring
      _ = -lam * ‖gCurr‖ ^ 2 - θ * ⟪gCurr, pPrev⟫_ℝ + θ * ⟪gCurr, pPrev⟫_ℝ := by
          rw [div_mul_cancel₀ _ hnorm]
      _ = -lam * ‖gCurr‖ ^ 2 := by ring

/-- Exact inner product `⟪gCurr, gmopDir (k + 1) lam sPrev vPrev pPrev gCurr⟫_ℝ =
-lam * ‖gCurr‖ ^ 2` for every positive iteration `k + 1`. -/
theorem inner_gmopDir_succ (k : ℕ) (lam : ℝ)
    (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopDir (k + 1) lam sPrev vPrev pPrev gCurr⟫_ℝ = -lam * ‖gCurr‖ ^ 2 :=
  inner_gmopStepDir lam _ pPrev gCurr

/-- Exact inner product `⟪gCurr, gmopDir 0 lam sPrev vPrev pPrev gCurr⟫_ℝ = -‖gCurr‖ ^ 2` at the
initial iteration `k = 0`. -/
theorem inner_gmopDir_zero (lam : ℝ) (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopDir 0 lam sPrev vPrev pPrev gCurr⟫_ℝ = -‖gCurr‖ ^ 2 := by
  rw [gmopDir_zero, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Sufficient descent of `gmopDir (k + 1)` for any spectral parameter `lam ≥ αMin`. -/
theorem descent_gmopDir_succ_of_le (k : ℕ) {αMin lam : ℝ} (hlam : αMin ≤ lam)
    (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopDir (k + 1) lam sPrev vPrev pPrev gCurr⟫_ℝ ≤ -αMin * ‖gCurr‖ ^ 2 := by
  rw [inner_gmopDir_succ]; nlinarith [sq_nonneg ‖gCurr‖]

/-- **GMOPCGM sufficient descent for `k ≥ 1`**: for every `αMin αMax : ℝ` and all vectors
`sPrev vPrev pPrev gCurr`, `gmopDir (k + 1)` with `gmopLambda` satisfies sufficient descent with
constant `αMin`. -/
theorem descent_gmopDir_succ (k : ℕ) (αMin αMax : ℝ)
    (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopDir (k + 1) (gmopLambda αMin αMax sPrev vPrev) sPrev vPrev pPrev gCurr⟫_ℝ ≤
      -αMin * ‖gCurr‖ ^ 2 :=
  descent_gmopDir_succ_of_le k (le_gmopLambda αMin αMax sPrev vPrev) sPrev vPrev pPrev gCurr

/-- All-iteration GMOPCGM sufficient descent with constant `αMin` whenever `αMin ≤ 1` and
`αMin ≤ lam`. -/
theorem descent_gmopDir_of_le (k : ℕ) {αMin lam : ℝ} (hα1 : αMin ≤ 1) (hlam : αMin ≤ lam)
    (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopDir k lam sPrev vPrev pPrev gCurr⟫_ℝ ≤ -αMin * ‖gCurr‖ ^ 2 := by
  cases k with
  | zero => rw [inner_gmopDir_zero]; nlinarith [sq_nonneg ‖gCurr‖]
  | succ k => exact descent_gmopDir_succ_of_le k hlam sPrev vPrev pPrev gCurr

/-- **All-iteration GMOPCGM sufficient descent under `αMin ≤ 1`**. -/
theorem descent_gmopDir (k : ℕ) {αMin : ℝ} (hα1 : αMin ≤ 1) (αMax : ℝ)
    (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopDir k (gmopLambda αMin αMax sPrev vPrev) sPrev vPrev pPrev gCurr⟫_ℝ ≤
      -αMin * ‖gCurr‖ ^ 2 :=
  descent_gmopDir_of_le k hα1 (le_gmopLambda αMin αMax sPrev vPrev) sPrev vPrev pPrev gCurr

/-- **Unconditional all-iteration GMOPCGM sufficient descent** with constant `min 1 αMin`. -/
theorem descent_gmopDir_min (k : ℕ) (αMin αMax : ℝ)
    (sPrev vPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gmopDir k (gmopLambda αMin αMax sPrev vPrev) sPrev vPrev pPrev gCurr⟫_ℝ ≤
      -min 1 αMin * ‖gCurr‖ ^ 2 :=
  descent_gmopDir_of_le k (min_le_left 1 αMin)
    ((min_le_right 1 αMin).trans (le_gmopLambda αMin αMax sPrev vPrev)) sPrev vPrev pPrev gCurr

/-- Concrete counterexample at `k = 0` on `EuclideanSpace ℝ (Fin 1)` with monotone `1`-Lipschitz
operator `G = id`, admissible spectral bounds `0 < 2 ≤ 2`, and `x₀ ≠ 0`, showing that
`⟪G x₀, gmopDir 0 ...⟫_ℝ ≤ -αMin * ‖G x₀‖ ^ 2` fails at `k = 0` when `αMin = 2 > 1`. -/
theorem not_descent_gmopDir_zero_counterexample :
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsMonotoneOperator G ∧ LipschitzWith 1 G ∧
      (0 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 ∧ G x₀ ≠ 0 ∧
      ¬ (⟪G x₀, gmopDir 0 (gmopLambda (n := 1) 2 2 0 0) 0 0 0 (G x₀)⟫_ℝ ≤ -2 * ‖G x₀‖ ^ 2) := by
  have hx₀_ne : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0
  refine ⟨fun x y ↦ by rw [id, id, real_inner_self_eq_norm_sq]; positivity,
    LipschitzWith.id, by norm_num, le_rfl, hx₀_ne, ?_⟩
  rw [inner_gmopDir_zero]
  have hx₀_sq : 0 < ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne)
  intro hle
  change -‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤
    -2 * ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 at hle
  linarith

/-! ### Reusable Descent-to-Norm and Strict-Descent Consequences -/

/-- Any vector `p` satisfying `⟪g, p⟫_ℝ ≤ -c * ‖g‖ ^ 2` obeys `c * ‖g‖ ≤ ‖p‖`. -/
theorem mul_norm_le_norm_of_inner_le (c : ℝ)
    {g p : EuclideanSpace ℝ (Fin n)} (hdesc : ⟪g, p⟫_ℝ ≤ -c * ‖g‖ ^ 2) :
    c * ‖g‖ ≤ ‖p‖ := by
  by_cases hg : g = 0
  · subst hg; simp
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hcs : -⟪g, p⟫_ℝ ≤ ‖g‖ * ‖p‖ :=
      (neg_le_abs ⟪g, p⟫_ℝ).trans (abs_real_inner_le_norm g p)
    exact le_of_mul_le_mul_right (by nlinarith : (c * ‖g‖) * ‖g‖ ≤ ‖p‖ * ‖g‖) hpos

/-- Strict negativity `⟪g, p⟫_ℝ < 0` whenever `⟪g, p⟫_ℝ ≤ -c * ‖g‖ ^ 2` with `0 < c` and
`g ≠ 0`. -/
theorem inner_lt_zero_of_descent {c : ℝ} (hc : 0 < c)
    {g p : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) (hdesc : ⟪g, p⟫_ℝ ≤ -c * ‖g‖ ^ 2) :
    ⟪g, p⟫_ℝ < 0 := by
  have hsq : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  nlinarith

/-- Nonvanishing search direction `p ≠ 0` whenever `⟪g, p⟫_ℝ < 0`. -/
theorem ne_zero_right_of_inner_lt_zero {g p : EuclideanSpace ℝ (Fin n)}
    (h : ⟪g, p⟫_ℝ < 0) : p ≠ 0 := by
  rintro rfl; simp at h

/-! ### GCGPM Spectral Parameter, Search Direction, and Sufficient Descent -/

/-- Generalized spectral Dai–Liao parameter `lam * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ)`. -/
noncomputable def gcgpmDaiLiaoT (lam : ℝ) (sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ)

/-- Simp evaluation formula for `gcgpmDaiLiaoT`. -/
@[simp, grind =]
theorem gcgpmDaiLiaoT_def (lam : ℝ) (sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    gcgpmDaiLiaoT lam sPrev yPrev = lam * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) := rfl

/-- Regularization coefficient `1 + max 0 (-⟪gCurr, pPrev⟫_ℝ / ⟪yPrev, pPrev⟫_ℝ)` in GCGPM. -/
noncomputable def gcgpmR (yPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + max 0 (-⟪gCurr, pPrev⟫_ℝ / ⟪yPrev, pPrev⟫_ℝ)

/-- Simp evaluation formula for `gcgpmR`. -/
@[simp, grind =]
theorem gcgpmR_def (yPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmR yPrev pPrev gCurr = 1 + max 0 (-⟪gCurr, pPrev⟫_ℝ / ⟪yPrev, pPrev⟫_ℝ) := rfl

/-- Lower bound `1 ≤ gcgpmR yPrev pPrev gCurr`. -/
theorem one_le_gcgpmR (yPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    1 ≤ gcgpmR yPrev pPrev gCurr := by
  rw [gcgpmR_def]; linarith [le_max_left 0 (-⟪gCurr, pPrev⟫_ℝ / ⟪yPrev, pPrev⟫_ℝ)]

/-- Modified secant vector `yPrev + gcgpmR yPrev pPrev gCurr • pPrev` in GCGPM. -/
noncomputable def gcgpmW (yPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  yPrev + gcgpmR yPrev pPrev gCurr • pPrev

/-- Simp evaluation formula for `gcgpmW`. -/
@[simp, grind =]
theorem gcgpmW_def (yPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmW yPrev pPrev gCurr = yPrev + gcgpmR yPrev pPrev gCurr • pPrev := rfl

/-- Auxiliary three-term scalar `⟪gCurr, pPrev⟫_ℝ / ⟪wPrev, pPrev⟫_ℝ` in GCGPM. -/
noncomputable def gcgpmA (wPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gCurr, pPrev⟫_ℝ / ⟪wPrev, pPrev⟫_ℝ

/-- Simp evaluation formula for `gcgpmA`. -/
@[simp, grind =]
theorem gcgpmA_def (wPrev pPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmA wPrev pPrev gCurr = ⟪gCurr, pPrev⟫_ℝ / ⟪wPrev, pPrev⟫_ℝ := rfl

/-- Adaptive Barzilai–Borwein spectral parameter for GCGPM clamped onto `[αMin, αMax]`. -/
noncomputable def gcgpmLambda (αMin αMax : ℝ) (pPrev wPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  spectralClamp αMin αMax
    (max (‖wPrev‖ ^ 2 / ⟪pPrev, wPrev⟫_ℝ) (⟪pPrev, wPrev⟫_ℝ / ‖pPrev‖ ^ 2))

/-- Definitional unfolding of `gcgpmLambda`. -/
theorem gcgpmLambda_def (αMin αMax : ℝ) (pPrev wPrev : EuclideanSpace ℝ (Fin n)) :
    gcgpmLambda αMin αMax pPrev wPrev =
      spectralClamp αMin αMax
        (max (‖wPrev‖ ^ 2 / ⟪pPrev, wPrev⟫_ℝ) (⟪pPrev, wPrev⟫_ℝ / ‖pPrev‖ ^ 2)) := rfl

/-- Simp evaluation formula for `gcgpmLambda`. -/
@[simp, grind =]
theorem gcgpmLambda_apply (αMin αMax : ℝ) (pPrev wPrev : EuclideanSpace ℝ (Fin n)) :
    gcgpmLambda αMin αMax pPrev wPrev =
      spectralClamp αMin αMax
        (max (‖wPrev‖ ^ 2 / ⟪pPrev, wPrev⟫_ℝ) (⟪pPrev, wPrev⟫_ℝ / ‖pPrev‖ ^ 2)) := rfl

/-- Lower spectral bound `αMin ≤ gcgpmLambda αMin αMax pPrev wPrev`. -/
theorem le_gcgpmLambda (αMin αMax : ℝ) (pPrev wPrev : EuclideanSpace ℝ (Fin n)) :
    αMin ≤ gcgpmLambda αMin αMax pPrev wPrev := le_spectralClamp αMin αMax _

/-- Upper spectral bound `gcgpmLambda αMin αMax pPrev wPrev ≤ αMax` whenever `αMin ≤ αMax`. -/
theorem gcgpmLambda_le {αMin αMax : ℝ} (h : αMin ≤ αMax)
    (pPrev wPrev : EuclideanSpace ℝ (Fin n)) :
    gcgpmLambda αMin αMax pPrev wPrev ≤ αMax := spectralClamp_le h _

/-- Membership of `gcgpmLambda αMin αMax pPrev wPrev` in `Set.Icc αMin αMax` when `αMin ≤ αMax`. -/
theorem gcgpmLambda_mem_Icc {αMin αMax : ℝ} (h : αMin ≤ αMax)
    (pPrev wPrev : EuclideanSpace ℝ (Fin n)) :
    gcgpmLambda αMin αMax pPrev wPrev ∈ Icc αMin αMax := spectralClamp_mem_Icc h _

/-- Strict positivity of `gcgpmLambda αMin αMax pPrev wPrev` whenever `0 < αMin`. -/
theorem gcgpmLambda_pos {αMin : ℝ} (hpos : 0 < αMin) (αMax : ℝ)
    (pPrev wPrev : EuclideanSpace ℝ (Fin n)) :
    0 < gcgpmLambda αMin αMax pPrev wPrev := spectralClamp_pos hpos αMax _

/-- Hager–Zhang-type conjugate gradient parameter for GCGPM. -/
noncomputable def gcgpmTheta (lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gCurr, wPrev⟫_ℝ / ⟪pPrev, wPrev⟫_ℝ -
    lam * (‖wPrev‖ ^ 2 / ⟪pPrev, wPrev⟫_ℝ) * (⟪gCurr, pPrev⟫_ℝ / ⟪pPrev, wPrev⟫_ℝ)

/-- Simp evaluation formula for `gcgpmTheta`. -/
@[simp, grind =]
theorem gcgpmTheta_def (lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmTheta lam pPrev wPrev gCurr =
      ⟪gCurr, wPrev⟫_ℝ / ⟪pPrev, wPrev⟫_ℝ -
        lam * (‖wPrev‖ ^ 2 / ⟪pPrev, wPrev⟫_ℝ) * (⟪gCurr, pPrev⟫_ℝ / ⟪pPrev, wPrev⟫_ℝ) := rfl

/-- Positive-iteration three-term search direction
`-lam • gCurr + gcgpmTheta lam pPrev wPrev gCurr • pPrev + (τ * gcgpmA wPrev pPrev gCurr) • wPrev`
for GCGPM. -/
noncomputable def gcgpmStepDir (τ lam : ℝ)
    (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -lam • gCurr + gcgpmTheta lam pPrev wPrev gCurr • pPrev +
    (τ * gcgpmA wPrev pPrev gCurr) • wPrev

/-- Definitional unfolding of `gcgpmStepDir`. -/
theorem gcgpmStepDir_def (τ lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmStepDir τ lam pPrev wPrev gCurr =
      -lam • gCurr + gcgpmTheta lam pPrev wPrev gCurr • pPrev +
        (τ * gcgpmA wPrev pPrev gCurr) • wPrev := rfl

/-- Simp evaluation formula for `gcgpmStepDir`. -/
@[simp, grind =]
theorem gcgpmStepDir_apply (τ lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmStepDir τ lam pPrev wPrev gCurr =
      -lam • gCurr + gcgpmTheta lam pPrev wPrev gCurr • pPrev +
        (τ * gcgpmA wPrev pPrev gCurr) • wPrev := rfl

/-- Search direction of GCGPM at iteration `k`, equal to `-gCurr` at `k = 0` and
`gcgpmStepDir τ lam pPrev wPrev gCurr` for `k ≥ 1`. -/
noncomputable def gcgpmDir (k : ℕ) (τ lam : ℝ)
    (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  match k with
  | 0 => -gCurr
  | _ + 1 => gcgpmStepDir τ lam pPrev wPrev gCurr

/-- Definitional unfolding of `gcgpmDir`. -/
theorem gcgpmDir_def (k : ℕ) (τ lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmDir k τ lam pPrev wPrev gCurr =
      match k with
      | 0 => -gCurr
      | _ + 1 => gcgpmStepDir τ lam pPrev wPrev gCurr := rfl

/-- Initial GCGPM search direction `gcgpmDir 0` equals `-gCurr`. -/
@[simp, grind =]
theorem gcgpmDir_zero (τ lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmDir 0 τ lam pPrev wPrev gCurr = -gCurr := rfl

/-- Positive-iteration GCGPM search direction `gcgpmDir (k + 1)`. -/
@[simp, grind =]
theorem gcgpmDir_succ (k : ℕ) (τ lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    gcgpmDir (k + 1) τ lam pPrev wPrev gCurr = gcgpmStepDir τ lam pPrev wPrev gCurr := rfl

private lemma gcgpmStepDir_smul (τ lam rp rw : ℝ) (hrp : rp ≠ 0) (hrw : rw ≠ 0)
    {gCurr : EuclideanSpace ℝ (Fin n)} (hg : gCurr ≠ 0) :
    gcgpmStepDir τ lam (rp • gCurr) (rw • gCurr) gCurr = (1 - 2 * lam + τ) • gCurr := by
  have hnorm : ‖gCurr‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hpw : ⟪rp • gCurr, rw • gCurr⟫_ℝ = rp * rw * ‖gCurr‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hgw : ⟪gCurr, rw • gCurr⟫_ℝ = rw * ‖gCurr‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hgp : ⟪gCurr, rp • gCurr⟫_ℝ = rp * ‖gCurr‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnw : ‖rw • gCurr‖ ^ 2 = rw ^ 2 * ‖gCurr‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have htheta : gcgpmTheta lam (rp • gCurr) (rw • gCurr) gCurr = (1 - lam) / rp := by
    rw [gcgpmTheta_def, hpw, hgw, hgp, hnw]; field_simp [hrp, hrw, hnorm]
  have ha : gcgpmA (rw • gCurr) (rp • gCurr) gCurr = 1 / rw := by
    rw [gcgpmA_def, real_inner_comm (rp • gCurr) (rw • gCurr), hpw, hgp]
    field_simp [hrp, hrw, hnorm]
  rw [gcgpmStepDir_apply, htheta, ha, smul_smul, smul_smul, div_mul_cancel₀ (1 - lam) hrp]
  have h2 : τ * (1 / rw) * rw = τ := by field_simp [hrw]
  rw [h2, ← add_smul, ← add_smul]; congr 1; ring

/-- Sufficient descent constant `αMin * (1 - (1 + τ) ^ 2 / (4 * αMin ^ 2))` for GCGPM. -/
noncomputable def gcgpmDescentConst (τ αMin : ℝ) : ℝ :=
  αMin * (1 - (1 + τ) ^ 2 / (4 * αMin ^ 2))

/-- Functional definitional unfolding of `gcgpmDescentConst`. -/
theorem gcgpmDescentConst_def (τ : ℝ) :
    gcgpmDescentConst τ = fun αMin ↦ αMin * (1 - (1 + τ) ^ 2 / (4 * αMin ^ 2)) := rfl

/-- Simp evaluation formula for `gcgpmDescentConst`. -/
@[simp, grind =]
theorem gcgpmDescentConst_apply (τ αMin : ℝ) :
    gcgpmDescentConst τ αMin = αMin * (1 - (1 + τ) ^ 2 / (4 * αMin ^ 2)) := rfl

/-- Difference-form rewrite `gcgpmDescentConst τ αMin = αMin - (1 + τ) ^ 2 / (4 * αMin)` when
`αMin ≠ 0`. -/
theorem gcgpmDescentConst_eq_sub {τ αMin : ℝ} (hα : αMin ≠ 0) :
    gcgpmDescentConst τ αMin = αMin - (1 + τ) ^ 2 / (4 * αMin) := by
  rw [gcgpmDescentConst_apply]; field_simp [hα]

/-- Quotient-form rewrite `gcgpmDescentConst τ αMin = (4 * αMin ^ 2 - (1 + τ) ^ 2) / (4 * αMin)`
when `αMin ≠ 0`. -/
theorem gcgpmDescentConst_eq_div {τ αMin : ℝ} (hα : αMin ≠ 0) :
    gcgpmDescentConst τ αMin = (4 * αMin ^ 2 - (1 + τ) ^ 2) / (4 * αMin) := by
  rw [gcgpmDescentConst_apply]; field_simp [hα]

/-- Strict positivity of `gcgpmDescentConst τ αMin` whenever `0 ≤ τ` and `(1 + τ) / 2 < αMin`. -/
theorem gcgpmDescentConst_pos {τ αMin : ℝ} (hτ : 0 ≤ τ) (hα : (1 + τ) / 2 < αMin) :
    0 < gcgpmDescentConst τ αMin := by
  have hα_pos : 0 < αMin := by linarith
  rw [gcgpmDescentConst_eq_div hα_pos.ne']
  exact div_pos (by nlinarith) (by positivity)

/-- Monotonicity of `αMin ↦ gcgpmDescentConst τ αMin` on `(0, ∞)`. -/
theorem gcgpmDescentConst_mono_right (τ : ℝ) {αMin lam : ℝ} (hα : 0 < αMin) (hle : αMin ≤ lam) :
    gcgpmDescentConst τ αMin ≤ gcgpmDescentConst τ lam := by
  have hlam : 0 < lam := lt_of_lt_of_le hα hle
  rw [gcgpmDescentConst_eq_sub hα.ne', gcgpmDescentConst_eq_sub hlam.ne']
  linarith [div_le_div_of_nonneg_left (sq_nonneg (1 + τ)) (by positivity : 0 < 4 * αMin)
    (by linarith : 4 * αMin ≤ 4 * lam)]

/-- Exact inner-product expansion of `⟪gCurr, gcgpmStepDir τ lam pPrev wPrev gCurr⟫_ℝ`. -/
theorem inner_gcgpmStepDir (τ lam : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gcgpmStepDir τ lam pPrev wPrev gCurr⟫_ℝ =
      -lam * ‖gCurr‖ ^ 2 +
        (1 + τ) * ⟪gCurr, wPrev⟫_ℝ * (⟪gCurr, pPrev⟫_ℝ / ⟪pPrev, wPrev⟫_ℝ) -
        lam * ‖wPrev‖ ^ 2 * (⟪gCurr, pPrev⟫_ℝ / ⟪pPrev, wPrev⟫_ℝ) ^ 2 := by
  rw [gcgpmStepDir_apply, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    gcgpmTheta_def, gcgpmA_def, real_inner_comm wPrev pPrev]; ring

private lemma inner_gcgpmStepDir_le_neg_self {τ lam : ℝ} (hτ : 0 ≤ 1 + τ) (hlam : 0 < lam)
    (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gcgpmStepDir τ lam pPrev wPrev gCurr⟫_ℝ ≤
      -gcgpmDescentConst τ lam * ‖gCurr‖ ^ 2 := by
  set q : ℝ := ⟪gCurr, pPrev⟫_ℝ / ⟪pPrev, wPrev⟫_ℝ
  have hcs : ⟪gCurr, wPrev⟫_ℝ * q ≤ ‖gCurr‖ * (‖wPrev‖ * |q|) := by
    calc ⟪gCurr, wPrev⟫_ℝ * q ≤ |⟪gCurr, wPrev⟫_ℝ * q| := le_abs_self _
      _ = |⟪gCurr, wPrev⟫_ℝ| * |q| := abs_mul _ _
      _ ≤ (‖gCurr‖ * ‖wPrev‖) * |q| :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm gCurr wPrev) (abs_nonneg q)
      _ = ‖gCurr‖ * (‖wPrev‖ * |q|) := mul_assoc _ _ _
  have hcross : (1 + τ) * ⟪gCurr, wPrev⟫_ℝ * q ≤ (1 + τ) * ‖gCurr‖ * (‖wPrev‖ * |q|) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcs hτ
  have hsq_exp : ((1 + τ) * ‖gCurr‖ - 2 * lam * (‖wPrev‖ * |q|)) ^ 2 =
      (1 + τ) ^ 2 * ‖gCurr‖ ^ 2 - 4 * lam * ((1 + τ) * ‖gCurr‖ * (‖wPrev‖ * |q|)) +
        4 * lam ^ 2 * ‖wPrev‖ ^ 2 * q ^ 2 := by
    calc ((1 + τ) * ‖gCurr‖ - 2 * lam * (‖wPrev‖ * |q|)) ^ 2
        = (1 + τ) ^ 2 * ‖gCurr‖ ^ 2 - 4 * lam * ((1 + τ) * ‖gCurr‖ * (‖wPrev‖ * |q|)) +
            4 * lam ^ 2 * ‖wPrev‖ ^ 2 * |q| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have hamgm_div : (1 + τ) * ‖gCurr‖ * (‖wPrev‖ * |q|) - lam * ‖wPrev‖ ^ 2 * q ^ 2 ≤
      (1 + τ) ^ 2 / (4 * lam) * ‖gCurr‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4 * lam)]
    linarith [sq_nonneg ((1 + τ) * ‖gCurr‖ - 2 * lam * (‖wPrev‖ * |q|)), hsq_exp]
  rw [inner_gcgpmStepDir, gcgpmDescentConst_eq_sub hlam.ne']
  change -lam * ‖gCurr‖ ^ 2 + (1 + τ) * ⟪gCurr, wPrev⟫_ℝ * q - lam * ‖wPrev‖ ^ 2 * q ^ 2 ≤
    -(lam - (1 + τ) ^ 2 / (4 * lam)) * ‖gCurr‖ ^ 2
  linarith

/-- **GCGPM step-direction sufficient descent**: for any `0 ≤ τ`, `0 < αMin`, and `αMin ≤ lam`,
`⟪gCurr, gcgpmStepDir τ lam pPrev wPrev gCurr⟫_ℝ ≤ -gcgpmDescentConst τ αMin * ‖gCurr‖ ^ 2`
(holding unconditionally, including when `⟪pPrev, wPrev⟫_ℝ = 0`). -/
theorem inner_gcgpmStepDir_le {τ αMin lam : ℝ} (hτ : 0 ≤ τ) (hα : 0 < αMin)
    (hlam : αMin ≤ lam) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gcgpmStepDir τ lam pPrev wPrev gCurr⟫_ℝ ≤
      -gcgpmDescentConst τ αMin * ‖gCurr‖ ^ 2 := by
  have h1 := inner_gcgpmStepDir_le_neg_self (τ := τ) (by linarith) (lt_of_lt_of_le hα hlam)
    pPrev wPrev gCurr
  have h2 := gcgpmDescentConst_mono_right τ hα hlam
  nlinarith [sq_nonneg ‖gCurr‖]

/-- Sufficient descent of `gcgpmDir (k + 1)` for any `0 ≤ τ`, `(1 + τ) / 2 < αMin`, and
`αMin ≤ lam`. -/
theorem descent_gcgpmDir_succ_of_le (k : ℕ) {τ αMin lam : ℝ} (hτ : 0 ≤ τ)
    (hα : (1 + τ) / 2 < αMin) (hlam : αMin ≤ lam)
    (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gcgpmDir (k + 1) τ lam pPrev wPrev gCurr⟫_ℝ ≤
      -gcgpmDescentConst τ αMin * ‖gCurr‖ ^ 2 :=
  inner_gcgpmStepDir_le hτ (by linarith) hlam pPrev wPrev gCurr

/-- **GCGPM sufficient descent for `k ≥ 1`**: whenever `0 ≤ τ` and `(1 + τ) / 2 < αMin`,
`⟪gCurr, gcgpmDir (k + 1) τ (gcgpmLambda αMin αMax pPrev wPrev) pPrev wPrev gCurr⟫_ℝ ≤
-gcgpmDescentConst τ αMin * ‖gCurr‖ ^ 2`. -/
theorem descent_gcgpmDir_succ (k : ℕ) {τ αMin : ℝ} (hτ : 0 ≤ τ)
    (hα : (1 + τ) / 2 < αMin) (αMax : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gcgpmDir (k + 1) τ (gcgpmLambda αMin αMax pPrev wPrev) pPrev wPrev gCurr⟫_ℝ ≤
      -gcgpmDescentConst τ αMin * ‖gCurr‖ ^ 2 :=
  descent_gcgpmDir_succ_of_le k hτ hα (le_gcgpmLambda αMin αMax pPrev wPrev) pPrev wPrev gCurr

/-- **All-iteration GCGPM sufficient descent under `gcgpmDescentConst τ αMin ≤ 1`**. -/
theorem descent_gcgpmDir (k : ℕ) {τ αMin : ℝ} (hτ : 0 ≤ τ)
    (hα : (1 + τ) / 2 < αMin) (hc1 : gcgpmDescentConst τ αMin ≤ 1) (αMax : ℝ)
    (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gcgpmDir k τ (gcgpmLambda αMin αMax pPrev wPrev) pPrev wPrev gCurr⟫_ℝ ≤
      -gcgpmDescentConst τ αMin * ‖gCurr‖ ^ 2 := by
  cases k with
  | zero =>
    rw [gcgpmDir_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖gCurr‖]
  | succ k => exact descent_gcgpmDir_succ k hτ hα αMax pPrev wPrev gCurr

/-- **Unconditional all-iteration GCGPM sufficient descent** with positive constant
`min 1 (gcgpmDescentConst τ αMin)`. -/
theorem descent_gcgpmDir_min (k : ℕ) {τ αMin : ℝ} (hτ : 0 ≤ τ)
    (hα : (1 + τ) / 2 < αMin) (αMax : ℝ) (pPrev wPrev gCurr : EuclideanSpace ℝ (Fin n)) :
    ⟪gCurr, gcgpmDir k τ (gcgpmLambda αMin αMax pPrev wPrev) pPrev wPrev gCurr⟫_ℝ ≤
      -min 1 (gcgpmDescentConst τ αMin) * ‖gCurr‖ ^ 2 := by
  cases k with
  | zero =>
    rw [gcgpmDir_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    have hm : min 1 (gcgpmDescentConst τ αMin) ≤ 1 := min_le_left _ _
    nlinarith [sq_nonneg ‖gCurr‖]
  | succ k =>
    have hstep := descent_gcgpmDir_succ k hτ hα αMax pPrev wPrev gCurr
    have hm : min 1 (gcgpmDescentConst τ αMin) ≤ gcgpmDescentConst τ αMin := min_le_right _ _
    nlinarith [sq_nonneg ‖gCurr‖]

/-- Verification that the benchmark parameters `τ = 1 / 1000` and `αMin = 55 / 100` satisfy
`0 < gcgpmDescentConst τ αMin ≤ 1`. -/
theorem gcgpmDescentConst_table1_bounds :
    0 < gcgpmDescentConst (1 / 1000) (55 / 100) ∧
      gcgpmDescentConst (1 / 1000) (55 / 100) ≤ 1 := by
  rw [gcgpmDescentConst_apply]; norm_num

/-- Concrete counterexample at `k = 0` on `EuclideanSpace ℝ (Fin 1)` with `G = id`, `τ = 0`,
`αMin = αMax = 2` (satisfying `0 ≤ τ ≤ 1`, `(1 + τ) / 2 < αMin`, and `αMin ≤ αMax`), and `x₀ ≠ 0`,
where `gcgpmDescentConst 0 2 = 15 / 8 > 1` so the unclamped bound fails at `k = 0`. -/
theorem not_descent_gcgpmDir_zero_counterexample :
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsMonotoneOperator G ∧ LipschitzWith 1 G ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (1 + (0 : ℝ)) / 2 < 2 ∧ (2 : ℝ) ≤ 2 ∧ G x₀ ≠ 0 ∧
      ¬ (⟪G x₀, gcgpmDir 0 0 (gcgpmLambda (n := 1) 2 2 0 0) 0 0 (G x₀)⟫_ℝ ≤
          -gcgpmDescentConst 0 2 * ‖G x₀‖ ^ 2) := by
  have hx₀_ne : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0
  refine ⟨fun x y ↦ by rw [id, id, real_inner_self_eq_norm_sq]; positivity,
    LipschitzWith.id, le_rfl, by norm_num, by norm_num, le_rfl, hx₀_ne, ?_⟩
  have hc : gcgpmDescentConst 0 2 = 15 / 8 := by rw [gcgpmDescentConst_apply]; norm_num
  rw [gcgpmDir_zero, inner_neg_right, real_inner_self_eq_norm_sq, hc]
  intro hle
  have hx₀_sq : 0 < ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hx₀_ne)
  change -‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤
    -(15 / 8 : ℝ) * ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 at hle
  linarith

/-! ### Backtracking Line Search and Solodov–Svaiter Hyperplane Separation -/

/-- Derivative-free clamped backtracking line-search acceptance predicate
`⟪G (x + α • p), p⟫_ℝ ≤ -ζ * α * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G (x + α • p)‖`. -/
def SatisfiesLineSearch (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ζ ζ₁ ζ₂ : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  ⟪G (x + α • p), p⟫_ℝ ≤ -ζ * α * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G (x + α • p)‖

/-- Definitional unfolding of `SatisfiesLineSearch`. -/
theorem satisfiesLineSearch_def (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ζ ζ₁ ζ₂ : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α =
      (⟪G (x + α • p), p⟫_ℝ ≤ -ζ * α * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G (x + α • p)‖) := rfl

/-- Equivalence unfolding of `SatisfiesLineSearch`. -/
@[simp, grind =]
theorem satisfiesLineSearch_iff {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ζ ζ₁ ζ₂ : ℝ} {x p : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α ↔
      ⟪G (x + α • p), p⟫_ℝ ≤ -ζ * α * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G (x + α • p)‖ := Iff.rfl

/-- Negated line-search characterization: when `0 ≤ ζ`, `0 ≤ α`, and `ζ₁ ≤ ζ₂`, failure of
`SatisfiesLineSearch` yields `-⟪G (x + α • p), p⟫_ℝ < ζ * α * ‖p‖ ^ 2 * ζ₂`. -/
theorem neg_inner_lt_of_not_satisfiesLineSearch
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ζ ζ₁ ζ₂ : ℝ} {x p : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hζ : 0 ≤ ζ) (hα : 0 ≤ α) (hζ₁₂ : ζ₁ ≤ ζ₂)
    (hnot : ¬ SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α) :
    -⟪G (x + α • p), p⟫_ℝ < ζ * α * ‖p‖ ^ 2 * ζ₂ := by
  rw [satisfiesLineSearch_iff, not_le] at hnot
  have hmul : ζ * α * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G (x + α • p)‖ ≤ ζ * α * ‖p‖ ^ 2 * ζ₂ :=
    mul_le_mul_of_nonneg_left (spectralClamp_le hζ₁₂ _) (by positivity)
  linarith

/-- **Termination of backtracking line search**: if `G` is continuous at `x`, `0 ≤ ρ < 1`, and
`p` is a strict descent direction (`⟪G x, p⟫_ℝ < 0`), then there exists `i : ℕ` such that
`SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ i * β)` holds. -/
theorem exists_backtracking_step {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x p : EuclideanSpace ℝ (Fin n)} (hcont : ContinuousAt G x)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (β ζ ζ₁ ζ₂ : ℝ) (hdec : ⟪G x, p⟫_ℝ < 0) :
    ∃ i : ℕ, SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ i * β) := by
  have hα : Tendsto (fun i : ℕ ↦ ρ ^ i * β) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).mul_const β
  have hx : Tendsto (fun i : ℕ ↦ x + (ρ ^ i * β) • p) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hα.smul_const p)
  have hG : Tendsto (fun i : ℕ ↦ G (x + (ρ ^ i * β) • p)) atTop (𝓝 (G x)) :=
    hcont.tendsto.comp hx
  have hlhs : Tendsto (fun i : ℕ ↦ ⟪G (x + (ρ ^ i * β) • p), p⟫_ℝ) atTop (𝓝 ⟪G x, p⟫_ℝ) :=
    hG.inner tendsto_const_nhds
  have hclamp : Tendsto (fun i : ℕ ↦ spectralClamp ζ₁ ζ₂ ‖G (x + (ρ ^ i * β) • p)‖) atTop
      (𝓝 (spectralClamp ζ₁ ζ₂ ‖G x‖)) :=
    ((continuous_spectralClamp ζ₁ ζ₂).tendsto _).comp hG.norm
  have hpref : Tendsto (fun i : ℕ ↦ -ζ * (ρ ^ i * β) * ‖p‖ ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := -ζ)).mul hα).mul_const (‖p‖ ^ 2)
  have hrhs : Tendsto
      (fun i : ℕ ↦ -ζ * (ρ ^ i * β) * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G (x + (ρ ^ i * β) • p)‖)
      atTop (𝓝 0) := by simpa only [zero_mul] using hpref.mul hclamp
  have hdiff : Tendsto (fun i : ℕ ↦ ⟪G (x + (ρ ^ i * β) • p), p⟫_ℝ -
      (-ζ * (ρ ^ i * β) * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G (x + (ρ ^ i * β) • p)‖))
      atTop (𝓝 ⟪G x, p⟫_ℝ) := by simpa only [sub_zero] using hlhs.sub hrhs
  obtain ⟨i, hi⟩ := ((tendsto_order.mp hdiff).2 0 hdec).exists
  exact ⟨i, satisfiesLineSearch_iff.mpr (by linarith)⟩

/-- Maximal geometric backtracking step size `ρ ^ i * β` (for the least `i : ℕ` satisfying
`SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ i * β)`, or `0` if none exists). -/
noncomputable def armijoStep (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β ζ ζ₁ ζ₂ : ℝ) (x p : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if h : ∃ i : ℕ, SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ i * β) then
    ρ ^ Nat.find h * β
  else 0

private lemma armijoStep_eq_of_exists {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ : ℝ} {x p : EuclideanSpace ℝ (Fin n)}
    (hex : ∃ i : ℕ, SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ i * β)) :
    armijoStep G ρ β ζ ζ₁ ζ₂ x p = by classical exact ρ ^ Nat.find hex * β := by
  classical
  unfold armijoStep
  rw [dite_eq_left hex]

/-- If `i = 0` already satisfies `SatisfiesLineSearch G ζ ζ₁ ζ₂ x p β`, then
`armijoStep G ρ β ζ ζ₁ ζ₂ x p = β`. -/
theorem armijoStep_eq_init_of_satisfies {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ : ℝ} {x p : EuclideanSpace ℝ (Fin n)}
    (h0 : SatisfiesLineSearch G ζ ζ₁ ζ₂ x p β) :
    armijoStep G ρ β ζ ζ₁ ζ₂ x p = β := by
  classical
  have hex : ∃ i : ℕ, SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ i * β) := ⟨0, by simpa using h0⟩
  have hfind : Nat.find hex = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' hex (by simpa using h0))
  rw [armijoStep_eq_of_exists hex, hfind, pow_zero, one_mul]

/-- Minimal-index evaluation formula for `armijoStep`. -/
theorem armijoStep_eq_pow_mul {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ β ζ ζ₁ ζ₂ : ℝ} {x p : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hk : SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ k * β))
    (hmin : ∀ j < k, ¬ SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ j * β)) :
    armijoStep G ρ β ζ ζ₁ ζ₂ x p = ρ ^ k * β := by
  classical
  have hex : ∃ i : ℕ, SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ i * β) := ⟨k, hk⟩
  rw [armijoStep_eq_of_exists hex, le_antisymm (Nat.find_min' hex hk)
    (not_lt.mp fun hlt ↦ hmin _ hlt (Nat.find_spec hex))]

/-- Upper bound `armijoStep G ρ β ζ ζ₁ ζ₂ x p ≤ β` whenever `0 ≤ ρ ≤ 1` and `0 ≤ β`. -/
theorem armijoStep_le_init (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ β : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hβ : 0 ≤ β)
    (ζ ζ₁ ζ₂ : ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    armijoStep G ρ β ζ ζ₁ ζ₂ x p ≤ β := by
  classical
  unfold armijoStep
  split_ifs with hex
  · exact mul_le_of_le_one_left hβ (pow_le_one₀ hρ₀ hρ₁)
  · exact hβ

/-- **Positivity of `armijoStep`** for continuous `G` under strict descent `⟪G x, p⟫_ℝ < 0`. -/
theorem armijoStep_pos {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x p : EuclideanSpace ℝ (Fin n)} (hcont : ContinuousAt G x)
    {ρ β : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβ : 0 < β) (ζ ζ₁ ζ₂ : ℝ)
    (hdec : ⟪G x, p⟫_ℝ < 0) :
    0 < armijoStep G ρ β ζ ζ₁ ζ₂ x p := by
  classical
  have hex := exists_backtracking_step hcont hρ₀.le hρ₁ β ζ ζ₁ ζ₂ hdec
  rw [armijoStep_eq_of_exists hex]
  exact mul_pos (pow_pos hρ₀ _) hβ

/-- **Line-search acceptance of `armijoStep`** for continuous `G` under strict descent
`⟪G x, p⟫_ℝ < 0`. -/
theorem satisfiesLineSearch_armijoStep {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x p : EuclideanSpace ℝ (Fin n)} (hcont : ContinuousAt G x)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (β ζ ζ₁ ζ₂ : ℝ) (hdec : ⟪G x, p⟫_ℝ < 0) :
    SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (armijoStep G ρ β ζ ζ₁ ζ₂ x p) := by
  classical
  have hex := exists_backtracking_step hcont hρ₀ hρ₁ β ζ ζ₁ ζ₂ hdec
  rw [armijoStep_eq_of_exists hex]
  exact Nat.find_spec hex

/-- **Maximality of `armijoStep`**: if `G` is continuous at `x`, `0 < ρ < 1`, `⟪G x, p⟫_ℝ < 0`,
and `armijoStep G ρ β ζ ζ₁ ζ₂ x p < β`, then `armijoStep G ρ β ζ ζ₁ ζ₂ x p / ρ` violates
`SatisfiesLineSearch`. -/
theorem not_satisfiesLineSearch_div_rho {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x p : EuclideanSpace ℝ (Fin n)} (hcont : ContinuousAt G x)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {β ζ ζ₁ ζ₂ : ℝ} (hdec : ⟪G x, p⟫_ℝ < 0)
    (hlt : armijoStep G ρ β ζ ζ₁ ζ₂ x p < β) :
    ¬ SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (armijoStep G ρ β ζ ζ₁ ζ₂ x p / ρ) := by
  classical
  have hex := exists_backtracking_step hcont hρ₀.le hρ₁ β ζ ζ₁ ζ₂ hdec
  rw [armijoStep_eq_of_exists hex] at hlt ⊢
  set k := Nat.find hex
  have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, pow_zero, one_mul] at hlt; exact lt_irrefl β hlt
  have hmin : ¬ SatisfiesLineSearch G ζ ζ₁ ζ₂ x p (ρ ^ (k - 1) * β) :=
    Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one)
  have hdiv : ρ ^ k * β / ρ = ρ ^ (k - 1) * β := by
    calc ρ ^ k * β / ρ = ρ ^ (k - 1 + 1) * β / ρ := by
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
      _ = ρ ^ (k - 1) * β * ρ / ρ := by rw [pow_succ, mul_right_comm (ρ ^ (k - 1)) ρ β]
      _ = ρ ^ (k - 1) * β := mul_div_cancel_right₀ _ hρ₀.ne'
  rwa [hdiv]

/-- Solodov–Svaiter hyperplane projection step scalar `⟪gz, x - z⟫_ℝ / ‖gz‖ ^ 2`. -/
noncomputable def solodovMu (gz x z : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪gz, x - z⟫_ℝ / ‖gz‖ ^ 2

/-- Definitional unfolding of `solodovMu`. -/
theorem solodovMu_def (gz x z : EuclideanSpace ℝ (Fin n)) :
    solodovMu gz x z = ⟪gz, x - z⟫_ℝ / ‖gz‖ ^ 2 := rfl

/-- Simp evaluation formula for `solodovMu`. -/
@[simp, grind =]
theorem solodovMu_apply (gz x z : EuclideanSpace ℝ (Fin n)) :
    solodovMu gz x z = ⟪gz, x - z⟫_ℝ / ‖gz‖ ^ 2 := rfl

/-- Agreement of `solodovMu` with `MonotoneEquation.sepHalfspaceCoeff`. -/
theorem solodovMu_eq_sepHalfspaceCoeff (gz x z : EuclideanSpace ℝ (Fin n)) :
    solodovMu gz x z = MonotoneEquation.sepHalfspaceCoeff z gz x := by
  rw [solodovMu_apply, MonotoneEquation.sepHalfspaceCoeff_apply, real_inner_comm]

/-- Unprojected Solodov–Svaiter hyperplane step `x - (γ * solodovMu gz x z) • gz`. -/
noncomputable def solodovPoint (γ : ℝ) (gz x z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - (γ * solodovMu gz x z) • gz

/-- Definitional unfolding of `solodovPoint`. -/
theorem solodovPoint_def (γ : ℝ) (gz x z : EuclideanSpace ℝ (Fin n)) :
    solodovPoint γ gz x z = x - (γ * solodovMu gz x z) • gz := rfl

/-- Simp evaluation formula for `solodovPoint`. -/
@[simp, grind =]
theorem solodovPoint_apply (γ : ℝ) (gz x z : EuclideanSpace ℝ (Fin n)) :
    solodovPoint γ gz x z = x - (γ * (⟪gz, x - z⟫_ℝ / ‖gz‖ ^ 2)) • gz := rfl

/-- **Nonvanishing residual at accepted trial points**: if `SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α`
holds with `0 < α`, `0 < ζ`, `0 < ζ₁`, and `p ≠ 0`, then `G (x + α • p) ≠ 0`. -/
theorem ne_zero_of_satisfiesLineSearch {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ζ ζ₁ ζ₂ : ℝ} {x p : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hls : SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α)
    (hα : 0 < α) (hζ : 0 < ζ) (hζ₁ : 0 < ζ₁) (hp : p ≠ 0) :
    G (x + α • p) ≠ 0 := by
  intro hz
  rw [satisfiesLineSearch_iff, hz, inner_zero_left] at hls
  have hp_sq : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
  have hclamp : 0 < spectralClamp ζ₁ ζ₂ ‖(0 : EuclideanSpace ℝ (Fin n))‖ :=
    spectralClamp_pos hζ₁ ζ₂ _
  have hprod : 0 < ζ * α * ‖p‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖(0 : EuclideanSpace ℝ (Fin n))‖ := by
    positivity
  linarith

/-- **Exact clamped hyperplane-separation inequality**: if `SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α`
holds with `0 ≤ α` and `z = x + α • p`, then
`ζ * ‖x - z‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G z‖ ≤ ⟪G z, x - z⟫_ℝ`. -/
theorem mul_spectralClamp_le_inner_sub_of_satisfiesLineSearch
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ζ ζ₁ ζ₂ : ℝ} {x p z : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hls : SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α) (hα : 0 ≤ α) (hz : z = x + α • p) :
    ζ * ‖x - z‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G z‖ ≤ ⟪G z, x - z⟫_ℝ := by
  subst hz
  have hsub : x - (x + α • p) = -(α • p) := by abel
  have hnorm : ‖x - (x + α • p)‖ ^ 2 = α ^ 2 * ‖p‖ ^ 2 := by
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : ⟪G (x + α • p), x - (x + α • p)⟫_ℝ = -α * ⟪G (x + α • p), p⟫_ℝ := by
    rw [hsub, inner_neg_right, real_inner_smul_right]; ring
  rw [satisfiesLineSearch_iff] at hls
  rw [hnorm, hinner]
  nlinarith

/-- **Uniform positive-floor hyperplane-separation inequality**: if
`SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α` holds with `0 ≤ α`, `0 ≤ ζ`, and `z = x + α • p`, then
`ζ * ζ₁ * ‖x - z‖ ^ 2 ≤ ⟪G z, x - z⟫_ℝ`. -/
theorem mul_zeta_one_le_inner_sub_of_satisfiesLineSearch
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ζ ζ₁ ζ₂ : ℝ} {x p z : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hls : SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α) (hα : 0 ≤ α) (hζ : 0 ≤ ζ)
    (hz : z = x + α • p) :
    ζ * ζ₁ * ‖x - z‖ ^ 2 ≤ ⟪G z, x - z⟫_ℝ := by
  have h1 := mul_spectralClamp_le_inner_sub_of_satisfiesLineSearch hls hα hz
  have hmul : ζ * ‖x - z‖ ^ 2 * ζ₁ ≤ ζ * ‖x - z‖ ^ 2 * spectralClamp ζ₁ ζ₂ ‖G z‖ :=
    mul_le_mul_of_nonneg_left (le_spectralClamp ζ₁ ζ₂ ‖G z‖) (by positivity)
  linarith

/-- Strict positivity of `⟪G z, x - z⟫_ℝ` and `solodovMu (G z) x z` at any nontrivial accepted
trial point `z = x + α • p`. -/
theorem solodovMu_pos_of_satisfiesLineSearch
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ζ ζ₁ ζ₂ : ℝ} {x p z : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hls : SatisfiesLineSearch G ζ ζ₁ ζ₂ x p α) (hα : 0 < α) (hζ : 0 < ζ)
    (hζ₁ : 0 < ζ₁) (hp : p ≠ 0) (hz : z = x + α • p) :
    0 < ⟪G z, x - z⟫_ℝ ∧ 0 < solodovMu (G z) x z := by
  have hgz : G z ≠ 0 := hz ▸ ne_zero_of_satisfiesLineSearch hls hα hζ hζ₁ hp
  have hxz : x - z ≠ 0 := by
    rw [hz]
    have hsub : x - (x + α • p) = -(α • p) := by abel
    rw [hsub, neg_ne_zero, smul_ne_zero_iff]; exact ⟨hα.ne', hp⟩
  have hsep := mul_zeta_one_le_inner_sub_of_satisfiesLineSearch hls hα.le hζ.le hz
  have hxz_sq : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxz)
  have hpos : 0 < ⟪G z, x - z⟫_ℝ := lt_of_lt_of_le (by positivity) hsep
  exact ⟨hpos, div_pos hpos (sq_pos_of_pos (norm_pos_iff.mpr hgz))⟩

/-- **Solodov–Svaiter projected Fejér contraction inequality**: for a monotone operator `G`, any
solution `xStar ∈ Γ` with `G xStar = 0`, relaxation `0 ≤ γ`, and trial point `z` satisfying
`0 ≤ ⟪G z, x - z⟫_ℝ`, projecting `solodovPoint γ (G z) x z` onto `Γ` satisfies
`‖xNext - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - γ * (2 - γ) * (⟪G z, x - z⟫_ℝ ^ 2 / ‖G z‖ ^ 2)`. -/
theorem norm_hilbertProjection_solodovPoint_sub_sq_le
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
    (hconv : Convex ℝ Γ) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hmono : IsMonotoneOperator G) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStarΓ : xStar ∈ Γ) (hxStar0 : G xStar = 0)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {x z : EuclideanSpace ℝ (Fin n)} (hsep : 0 ≤ ⟪G z, x - z⟫_ℝ) :
    ‖GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
        (solodovPoint γ (G z) x z) - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - γ * (2 - γ) * (⟪G z, x - z⟫_ℝ ^ 2 / ‖G z‖ ^ 2) := by
  have hproj_sq :
      ‖GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
          (solodovPoint γ (G z) x z) - xStar‖ ^ 2 ≤
        ‖solodovPoint γ (G z) x z - xStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (MonotoneEquation.norm_hilbertProjection_sub_le hne hclosed.isComplete hconv _ hxStarΓ) 2
  by_cases hgz : G z = 0
  · rw [solodovPoint_def, hgz, smul_zero, sub_zero] at hproj_sq ⊢
    simpa [hgz] using hproj_sq
  · have hnorm_sq : ‖G z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hgz)
    have hmono_z : 0 ≤ ⟪G z, z - xStar⟫_ℝ := by simpa [hxStar0] using hmono z xStar
    have hsplit : x - xStar = (x - z) + (z - xStar) := by abel
    have hinner_ge : ⟪G z, x - z⟫_ℝ ≤ ⟪G z, x - xStar⟫_ℝ := by
      rw [hsplit, inner_add_right]; linarith
    have hμ_nonneg : 0 ≤ solodovMu (G z) x z := div_nonneg hsep (sq_nonneg ‖G z‖)
    have hexpand : ‖solodovPoint γ (G z) x z - xStar‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * (γ * solodovMu (G z) x z) * ⟪G z, x - xStar⟫_ℝ +
          (γ * solodovMu (G z) x z) ^ 2 * ‖G z‖ ^ 2 := by
      have hsub : solodovPoint γ (G z) x z - xStar =
          (x - xStar) - (γ * solodovMu (G z) x z) • G z := by rw [solodovPoint_def]; abel
      rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_comm (x - xStar) (G z)]
      ring
    have hmul_le := mul_le_mul_of_nonneg_left hinner_ge (mul_nonneg hγ₀ hμ_nonneg)
    have halg : -2 * (γ * solodovMu (G z) x z) * ⟪G z, x - z⟫_ℝ +
        (γ * solodovMu (G z) x z) ^ 2 * ‖G z‖ ^ 2 =
          -(γ * (2 - γ) * (⟪G z, x - z⟫_ℝ ^ 2 / ‖G z‖ ^ 2)) := by
      rw [solodovMu_apply]; field_simp [hnorm_sq]; ring
    linarith [hproj_sq, hexpand, hmul_le, halg]

/-! ### Shared Algorithm Trajectory Structure and Concrete GMOPCGM / GCGPM Runs -/

/-- Shared non-terminating trajectory predicate for derivative-free spectral projection algorithms
on a nonempty closed convex constraint set `Γ ⊆ EuclideanSpace ℝ (Fin n)`, accommodating adaptive
relaxation `γSeq k ∈ (0, 2)` and spectral scaling `lamSeq k ∈ [αMin, αMax]`. -/
structure IsAlgProjSequence
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
    (hconv : Convex ℝ Γ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ)
    (x z p : ℕ → EuclideanSpace ℝ (Fin n)) (α γSeq lamSeq : ℕ → ℝ) : Prop where
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  β_pos : 0 < β
  ζ_pos : 0 < ζ
  ζ₁_pos : 0 < ζ₁
  ζ₁_le_ζ₂ : ζ₁ ≤ ζ₂
  αMin_pos : 0 < αMin
  αMin_le_αMax : αMin ≤ αMax
  γ_pos : ∀ k, 0 < γSeq k
  γ_lt_two : ∀ k, γSeq k < 2
  lam_mem : ∀ k, lamSeq k ∈ Icc αMin αMax
  gx_ne_zero : ∀ k, G (x k) ≠ 0
  gz_ne_zero : ∀ k, G (z k) ≠ 0
  α_eq : ∀ k, α k = armijoStep G ρ β ζ ζ₁ ζ₂ (x k) (p k)
  z_eq : ∀ k, z k = x k + α k • p k
  x_succ : ∀ k, x (k + 1) =
    GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
      (solodovPoint (γSeq k) (G (z k)) (x k) (z k))

/-- Every iterate `x (k + 1)` of `IsAlgProjSequence` lies in the constraint set `Γ`. -/
theorem IsAlgProjSequence.x_succ_mem {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty}
    {hclosed : IsClosed Γ} {hconv : Convex ℝ Γ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (k : ℕ) : x (k + 1) ∈ Γ := by
  rw [hrun.x_succ k]; exact GameTheory.hilbertProjection_mem Γ hne hclosed.isComplete hconv _

/-- Step-size properties along an `IsAlgProjSequence` whenever `G` is continuous and each `p k`
is a strict descent direction. -/
theorem IsAlgProjSequence.step_properties {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty}
    {hclosed : IsClosed Γ} {hconv : Convex ℝ Γ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ β ζ ζ₁ ζ₂ αMin αMax : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α γSeq lamSeq : ℕ → ℝ}
    (hrun : IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α γSeq lamSeq)
    (hcont : Continuous G) (hdec : ∀ k, ⟪G (x k), p k⟫_ℝ < 0) (k : ℕ) :
    0 < α k ∧ α k ≤ β ∧ SatisfiesLineSearch G ζ ζ₁ ζ₂ (x k) (p k) (α k) ∧
      (α k < β → ¬ SatisfiesLineSearch G ζ ζ₁ ζ₂ (x k) (p k) (α k / ρ)) := by
  rw [hrun.α_eq k]
  exact ⟨armijoStep_pos hcont.continuousAt hrun.ρ_pos hrun.ρ_lt_one hrun.β_pos ζ ζ₁ ζ₂ (hdec k),
    armijoStep_le_init G hrun.ρ_pos.le hrun.ρ_lt_one.le hrun.β_pos.le ζ ζ₁ ζ₂ (x k) (p k),
    satisfiesLineSearch_armijoStep hcont.continuousAt hrun.ρ_pos.le hrun.ρ_lt_one β ζ ζ₁ ζ₂
      (hdec k),
    not_satisfiesLineSearch_div_rho hcont.continuousAt hrun.ρ_pos hrun.ρ_lt_one (hdec k)⟩

/-- Non-terminating infinite-run trajectory predicate for `GMOPCGM`. -/
structure IsGMOPCGMRun (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hclosed : IsClosed Γ) (hconv : Convex ℝ Γ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ)
    (x z p : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) : Prop where
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  β_pos : 0 < β
  ζ_pos : 0 < ζ
  τ_pos : 0 < τ
  αMin_pos : 0 < αMin
  αMin_le_αMax : αMin ≤ αMax
  ζ₁_pos : 0 < ζ₁
  ζ₁_le_ζ₂ : ζ₁ ≤ ζ₂
  γ_pos : 0 < γ
  γ_lt_two : γ < 2
  gx_ne_zero : ∀ k, G (x k) ≠ 0
  gz_ne_zero : ∀ k, G (z k) ≠ 0
  p_zero : p 0 = -G (x 0)
  p_succ : ∀ k,
    let s := stepDiff (z k) (x k)
    let v := regGradDiff τ (gradDiff (G (x (k + 1))) (G (x k))) s
    p (k + 1) = gmopDir (k + 1) (gmopLambda αMin αMax s v) s v (p k) (G (x (k + 1)))
  α_eq : ∀ k, α k = armijoStep G ρ β ζ ζ₁ ζ₂ (x k) (p k)
  z_eq : ∀ k, z k = x k + α k • p k
  x_succ : ∀ k, x (k + 1) =
    GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
      (solodovPoint γ (G (z k)) (x k) (z k))

/-- Every `IsGMOPCGMRun` canonically induces an `IsAlgProjSequence`. -/
theorem IsGMOPCGMRun.toIsAlgProjSequence {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty}
    {hclosed : IsClosed Γ} {hconv : Convex ℝ Γ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) :
    IsAlgProjSequence Γ hne hclosed hconv G ρ β ζ ζ₁ ζ₂ αMin αMax x z p α (fun _ ↦ γ)
      (fun k ↦ match k with
        | 0 => αMin
        | k + 1 => gmopLambda αMin αMax (stepDiff (z k) (x k))
            (regGradDiff τ (gradDiff (G (x (k + 1))) (G (x k))) (stepDiff (z k) (x k)))) :=
  { ρ_pos := hrun.ρ_pos, ρ_lt_one := hrun.ρ_lt_one, β_pos := hrun.β_pos, ζ_pos := hrun.ζ_pos,
    ζ₁_pos := hrun.ζ₁_pos, ζ₁_le_ζ₂ := hrun.ζ₁_le_ζ₂, αMin_pos := hrun.αMin_pos,
    αMin_le_αMax := hrun.αMin_le_αMax, γ_pos := fun _ ↦ hrun.γ_pos,
    γ_lt_two := fun _ ↦ hrun.γ_lt_two,
    lam_mem := fun k ↦ by
      cases k with
      | zero => exact ⟨le_rfl, hrun.αMin_le_αMax⟩
      | succ k => exact gmopLambda_mem_Icc hrun.αMin_le_αMax _ _,
    gx_ne_zero := hrun.gx_ne_zero, gz_ne_zero := hrun.gz_ne_zero,
    α_eq := hrun.α_eq, z_eq := hrun.z_eq, x_succ := hrun.x_succ }

/-- Strict descent `⟪G (x k), p k⟫_ℝ < 0` at every iteration of an `IsGMOPCGMRun`. -/
theorem IsGMOPCGMRun.inner_lt_zero {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty}
    {hclosed : IsClosed Γ} {hconv : Convex ℝ Γ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) (k : ℕ) :
    ⟪G (x k), p k⟫_ℝ < 0 := by
  cases k with
  | zero =>
    rw [hrun.p_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hrun.gx_ne_zero 0)))
  | succ k =>
    rw [hrun.p_succ k]
    exact inner_lt_zero_of_descent hrun.αMin_pos (hrun.gx_ne_zero (k + 1))
      (descent_gmopDir_succ k αMin αMax _ _ _ _)

/-- Non-terminating infinite-run trajectory predicate for `GCGPM`. -/
structure IsGCGPMRun (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty)
    (hclosed : IsClosed Γ) (hconv : Convex ℝ Γ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ)
    (x z p : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) : Prop where
  ρ_pos : 0 < ρ
  ρ_lt_one : ρ < 1
  η_pos : 0 < η
  ζ_pos : 0 < ζ
  τ_nonneg : 0 ≤ τ
  αMin_pos : 0 < αMin
  αMin_le_αMax : αMin ≤ αMax
  ζ₁_pos : 0 < ζ₁
  ζ₁_le_ζ₂ : ζ₁ ≤ ζ₂
  γ_pos : 0 < γ
  γ_lt_two : γ < 2
  gx_ne_zero : ∀ k, G (x k) ≠ 0
  gz_ne_zero : ∀ k, G (z k) ≠ 0
  p_zero : p 0 = -G (x 0)
  p_succ : ∀ k,
    let w := gcgpmW (gradDiff (G (x (k + 1))) (G (x k))) (p k) (G (x (k + 1)))
    p (k + 1) = gcgpmDir (k + 1) τ (gcgpmLambda αMin αMax (p k) w) (p k) w (G (x (k + 1)))
  α_eq : ∀ k, α k = armijoStep G ρ η ζ ζ₁ ζ₂ (x k) (p k)
  z_eq : ∀ k, z k = x k + α k • p k
  x_succ : ∀ k, x (k + 1) =
    GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
      (solodovPoint γ (G (z k)) (x k) (z k))

/-- Every `IsGCGPMRun` canonically induces an `IsAlgProjSequence`. -/
theorem IsGCGPMRun.toIsAlgProjSequence {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty}
    {hclosed : IsClosed Γ} {hconv : Convex ℝ Γ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α) :
    IsAlgProjSequence Γ hne hclosed hconv G ρ η ζ ζ₁ ζ₂ αMin αMax x z p α (fun _ ↦ γ)
      (fun k ↦ match k with
        | 0 => αMin
        | k + 1 => gcgpmLambda αMin αMax (p k)
            (gcgpmW (gradDiff (G (x (k + 1))) (G (x k))) (p k) (G (x (k + 1))))) :=
  { ρ_pos := hrun.ρ_pos, ρ_lt_one := hrun.ρ_lt_one, β_pos := hrun.η_pos, ζ_pos := hrun.ζ_pos,
    ζ₁_pos := hrun.ζ₁_pos, ζ₁_le_ζ₂ := hrun.ζ₁_le_ζ₂, αMin_pos := hrun.αMin_pos,
    αMin_le_αMax := hrun.αMin_le_αMax, γ_pos := fun _ ↦ hrun.γ_pos,
    γ_lt_two := fun _ ↦ hrun.γ_lt_two,
    lam_mem := fun k ↦ by
      cases k with
      | zero => exact ⟨le_rfl, hrun.αMin_le_αMax⟩
      | succ k => exact gcgpmLambda_mem_Icc hrun.αMin_le_αMax _ _,
    gx_ne_zero := hrun.gx_ne_zero, gz_ne_zero := hrun.gz_ne_zero,
    α_eq := hrun.α_eq, z_eq := hrun.z_eq, x_succ := hrun.x_succ }

/-- Strict descent `⟪G (x k), p k⟫_ℝ < 0` at every iteration of an `IsGCGPMRun` whenever
`(1 + τ) / 2 < αMin`. -/
theorem IsGCGPMRun.inner_lt_zero {Γ : Set (EuclideanSpace ℝ (Fin n))} {hne : Γ.Nonempty}
    {hclosed : IsClosed Γ} {hconv : Convex ℝ Γ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hα : (1 + τ) / 2 < αMin) (k : ℕ) :
    ⟪G (x k), p k⟫_ℝ < 0 := by
  cases k with
  | zero =>
    rw [hrun.p_zero, inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hrun.gx_ne_zero 0)))
  | succ k =>
    rw [hrun.p_succ k]
    exact inner_lt_zero_of_descent (gcgpmDescentConst_pos hrun.τ_nonneg hα)
      (hrun.gx_ne_zero (k + 1)) (descent_gcgpmDir_succ k hrun.τ_nonneg hα αMax _ _ _)

/-- Concrete recursive state generator `(x_k, p_k)` for `GMOPCGM` starting from `x₀`. -/
noncomputable def gmopcgmState
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
    (hconv : Convex ℝ Γ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, -G x₀)
  | k + 1 =>
    let xp := gmopcgmState Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x₀ k
    let zk := xp.1 + armijoStep G ρ β ζ ζ₁ ζ₂ xp.1 xp.2 • xp.2
    let xNext := GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
      (solodovPoint γ (G zk) xp.1 zk)
    let sk := stepDiff zk xp.1
    let vk := regGradDiff τ (gradDiff (G xNext) (G xp.1)) sk
    (xNext, gmopDir (k + 1) (gmopLambda αMin αMax sk vk) sk vk xp.2 (G xNext))

/-- Whenever `G` is continuous and the generated GMOPCGM iterates satisfy `∀ k, G (x_k) ≠ 0`,
`gmopcgmState` produces a valid `IsGMOPCGMRun`. -/
theorem isGMOPCGMRun_gmopcgmState
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
    (hconv : Convex ℝ Γ) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcont : Continuous G) {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hβ : 0 < β) (hζ : 0 < ζ) (hτ : 0 < τ)
    (hαMin : 0 < αMin) (hαMax : αMin ≤ αMax) (hζ₁ : 0 < ζ₁) (hζ₂ : ζ₁ ≤ ζ₂)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (x₀ : EuclideanSpace ℝ (Fin n))
    (hne_zero : ∀ k,
      G (gmopcgmState Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x₀ k).1 ≠ 0) :
    let st := gmopcgmState Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x₀
    IsGMOPCGMRun Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ (fun k ↦ (st k).1)
      (fun k ↦ (st k).1 + armijoStep G ρ β ζ ζ₁ ζ₂ (st k).1 (st k).2 • (st k).2)
      (fun k ↦ (st k).2) (fun k ↦ armijoStep G ρ β ζ ζ₁ ζ₂ (st k).1 (st k).2) := by
  dsimp only
  set st := gmopcgmState Γ hne hclosed hconv G ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x₀
  have hdec : ∀ k, ⟪G (st k).1, (st k).2⟫_ℝ < 0 := fun k ↦ by
    cases k with
    | zero =>
      change ⟪G x₀, -G x₀⟫_ℝ < 0; rw [inner_neg_right, real_inner_self_eq_norm_sq]
      exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hne_zero 0)))
    | succ k =>
      exact inner_lt_zero_of_descent hαMin (hne_zero (k + 1))
        (descent_gmopDir_succ k αMin αMax _ _ _ _)
  exact
    { ρ_pos := hρ₀, ρ_lt_one := hρ₁, β_pos := hβ, ζ_pos := hζ, τ_pos := hτ,
      αMin_pos := hαMin, αMin_le_αMax := hαMax, ζ₁_pos := hζ₁, ζ₁_le_ζ₂ := hζ₂,
      γ_pos := hγ₀, γ_lt_two := hγ₂, gx_ne_zero := hne_zero,
      gz_ne_zero := fun k ↦ ne_zero_of_satisfiesLineSearch
        (satisfiesLineSearch_armijoStep hcont.continuousAt hρ₀.le hρ₁ β ζ ζ₁ ζ₂ (hdec k))
        (armijoStep_pos hcont.continuousAt hρ₀ hρ₁ hβ ζ ζ₁ ζ₂ (hdec k)) hζ hζ₁
        (ne_zero_right_of_inner_lt_zero (hdec k)),
      p_zero := rfl, p_succ := fun _ ↦ rfl, α_eq := fun _ ↦ rfl,
      z_eq := fun _ ↦ rfl, x_succ := fun _ ↦ rfl }

/-- Concrete recursive state generator `(x_k, p_k)` for `GCGPM` starting from `x₀`. -/
noncomputable def gcgpmState
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
    (hconv : Convex ℝ Γ) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, -G x₀)
  | k + 1 =>
    let xp := gcgpmState Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x₀ k
    let zk := xp.1 + armijoStep G ρ η ζ ζ₁ ζ₂ xp.1 xp.2 • xp.2
    let xNext := GameTheory.hilbertProjection Γ hne hclosed.isComplete hconv
      (solodovPoint γ (G zk) xp.1 zk)
    let wk := gcgpmW (gradDiff (G xNext) (G xp.1)) xp.2 (G xNext)
    (xNext, gcgpmDir (k + 1) τ (gcgpmLambda αMin αMax xp.2 wk) xp.2 wk (G xNext))

/-- Whenever `G` is continuous, `(1 + τ) / 2 < αMin`, and the generated GCGPM iterates satisfy
`∀ k, G (x_k) ≠ 0`, `gcgpmState` produces a valid `IsGCGPMRun`. -/
theorem isGCGPMRun_gcgpmState
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
    (hconv : Convex ℝ Γ) {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcont : Continuous G) {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hη : 0 < η) (hζ : 0 < ζ) (hτ : 0 ≤ τ)
    (hα : (1 + τ) / 2 < αMin) (hαMax : αMin ≤ αMax) (hζ₁ : 0 < ζ₁) (hζ₂ : ζ₁ ≤ ζ₂)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (x₀ : EuclideanSpace ℝ (Fin n))
    (hne_zero : ∀ k,
      G (gcgpmState Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x₀ k).1 ≠ 0) :
    let st := gcgpmState Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x₀
    IsGCGPMRun Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ (fun k ↦ (st k).1)
      (fun k ↦ (st k).1 + armijoStep G ρ η ζ ζ₁ ζ₂ (st k).1 (st k).2 • (st k).2)
      (fun k ↦ (st k).2) (fun k ↦ armijoStep G ρ η ζ ζ₁ ζ₂ (st k).1 (st k).2) := by
  dsimp only
  set st := gcgpmState Γ hne hclosed hconv G ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x₀
  have hdec : ∀ k, ⟪G (st k).1, (st k).2⟫_ℝ < 0 := fun k ↦ by
    cases k with
    | zero =>
      change ⟪G x₀, -G x₀⟫_ℝ < 0; rw [inner_neg_right, real_inner_self_eq_norm_sq]
      exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hne_zero 0)))
    | succ k =>
      exact inner_lt_zero_of_descent (gcgpmDescentConst_pos hτ hα) (hne_zero (k + 1))
        (descent_gcgpmDir_succ k hτ hα αMax _ _ _)
  exact
    { ρ_pos := hρ₀, ρ_lt_one := hρ₁, η_pos := hη, ζ_pos := hζ, τ_nonneg := hτ,
      αMin_pos := by linarith, αMin_le_αMax := hαMax, ζ₁_pos := hζ₁, ζ₁_le_ζ₂ := hζ₂,
      γ_pos := hγ₀, γ_lt_two := hγ₂, gx_ne_zero := hne_zero,
      gz_ne_zero := fun k ↦ ne_zero_of_satisfiesLineSearch
        (satisfiesLineSearch_armijoStep hcont.continuousAt hρ₀.le hρ₁ η ζ ζ₁ ζ₂ (hdec k))
        (armijoStep_pos hcont.continuousAt hρ₀ hρ₁ hη ζ ζ₁ ζ₂ (hdec k)) hζ hζ₁
        (ne_zero_right_of_inner_lt_zero (hdec k)),
      p_zero := rfl, p_succ := fun _ ↦ rfl, α_eq := fun _ ↦ rfl,
      z_eq := fun _ ↦ rfl, x_succ := fun _ ↦ rfl }

/-! ### Non-Degenerate Two-Dimensional Constrained Witnesses -/

private noncomputable def witnessX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]

private lemma witnessX0_ne_zero : witnessX0 ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp [witnessX0] at h0

private noncomputable abbrev witnessHalfspace : Set (EuclideanSpace ℝ (Fin 2)) :=
  MonotoneEquation.sepHalfspace 0 (-witnessX0)

private lemma witnessHalfspace_ne_univ : witnessHalfspace ≠ Set.univ := fun huniv ↦ by
  have hmem : -witnessX0 ∈ witnessHalfspace := by rw [huniv]; exact Set.mem_univ _
  exact MonotoneEquation.notMem_sepHalfspace_of_inner_pos (z := 0) (v := -witnessX0)
    (x := -witnessX0) (by
      rw [sub_zero, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (neg_ne_zero.mpr witnessX0_ne_zero))) hmem

private lemma armijo_solodov_collinear_step {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hdc : d ≤ c) :
    let αk := armijoStep id (1 / 2) (1 / 2) (1 / 4) 1 1 (c • witnessX0) (-(d • witnessX0))
    let zk := c • witnessX0 + αk • (-(d • witnessX0))
    αk = 1 / 2 ∧
      GameTheory.hilbertProjection witnessHalfspace
        (MonotoneEquation.sepHalfspace_nonempty 0 (-witnessX0))
        (MonotoneEquation.isClosed_sepHalfspace 0 (-witnessX0)).isComplete
        (MonotoneEquation.convex_sepHalfspace 0 (-witnessX0))
        (solodovPoint (1 / 2) zk (c • witnessX0) zk) = (c - d / 4) • witnessX0 := by
  have hnorm_ne : ‖witnessX0‖ ≠ 0 := norm_ne_zero_iff.mpr witnessX0_ne_zero
  have hls0 : SatisfiesLineSearch id (1 / 4) 1 1 (c • witnessX0) (-(d • witnessX0)) (1 / 2) := by
    rw [satisfiesLineSearch_iff, id, spectralClamp_same]
    have hcomb : c • witnessX0 + (1 / 2 : ℝ) • -(d • witnessX0) = (c - d / 2) • witnessX0 := by
      rw [smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]; ring_nf
    rw [hcomb, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcoef : (1 / 4 : ℝ) * (1 / 2) * d ^ 2 ≤ (c - d / 2) * d := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖witnessX0‖)]
  have hα := armijoStep_eq_init_of_satisfies (ρ := 1 / 2) hls0
  dsimp only; refine ⟨hα, ?_⟩; rw [hα]
  set zk : EuclideanSpace ℝ (Fin 2) := c • witnessX0 + (1 / 2 : ℝ) • -(d • witnessX0)
  have hzk : zk = (c - d / 2) • witnessX0 := by
    dsimp only [zk]; rw [smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]; ring_nf
  have hcd2 : 0 < c - d / 2 := by linarith
  have hdiff : c • witnessX0 - zk = (d / 2) • witnessX0 := by rw [hzk, ← sub_smul]; ring_nf
  have hmu : solodovMu zk (c • witnessX0) zk = (d / 2) / (c - d / 2) := by
    rw [solodovMu_apply, hdiff, hzk, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hcd2.ne', hnorm_ne]
  have hpt : solodovPoint (1 / 2) zk (c • witnessX0) zk = (c - d / 4) • witnessX0 := by
    rw [solodovPoint_def, hmu, hzk, smul_smul]
    have hmul : (1 / 2 : ℝ) * (d / 2 / (c - d / 2)) * (c - d / 2) = d / 4 := by
      rw [mul_assoc, div_mul_cancel₀ _ hcd2.ne']; ring
    rw [hmul, ← sub_smul]
  have hmem : (c - d / 4) • witnessX0 ∈ witnessHalfspace := by
    rw [MonotoneEquation.mem_sepHalfspace_iff, sub_zero, inner_neg_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hc4 : 0 ≤ c - d / 4 := by linarith
    nlinarith [sq_nonneg ‖witnessX0‖]
  rw [hpt, GameTheory.hilbertProjection_eq_self
    (MonotoneEquation.sepHalfspace_nonempty 0 (-witnessX0))
    (MonotoneEquation.isClosed_sepHalfspace 0 (-witnessX0)).isComplete
    (MonotoneEquation.convex_sepHalfspace 0 (-witnessX0)) hmem]

/-- Non-degenerate constrained witness on `EuclideanSpace ℝ (Fin 2)` over a proper closed half-space
inhabiting `IsGMOPCGMRun` (and hence `IsAlgProjSequence`). -/
theorem exists_nondegenerate_isGMOPCGMRun :
    ∃ (Γ : Set (EuclideanSpace ℝ (Fin 2))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
      (hconv : Convex ℝ Γ) (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x z p : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ),
      Γ ≠ Set.univ ∧ IsMonotoneOperator G ∧ LipschitzWith 1 G ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Γ ∧ G 0 = 0 ∧
      IsGMOPCGMRun Γ hne hclosed hconv G (1 / 2) (1 / 2) (1 / 4) 1 1 1 1 1 (1 / 2) x z p α := by
  let st := gmopcgmState witnessHalfspace (MonotoneEquation.sepHalfspace_nonempty 0 (-witnessX0))
    (MonotoneEquation.isClosed_sepHalfspace 0 (-witnessX0))
    (MonotoneEquation.convex_sepHalfspace 0 (-witnessX0))
    id (1 / 2) (1 / 2) (1 / 4) 1 1 1 1 1 (1 / 2) witnessX0
  have hinv : ∀ k, ∃ c : ℝ, 0 < c ∧ st k = (c • witnessX0, -(c • witnessX0)) := fun k ↦ by
    induction k with
    | zero => exact ⟨1, zero_lt_one, by simp [st, gmopcgmState]⟩
    | succ k ih =>
      obtain ⟨c, hc, hst⟩ := ih
      refine ⟨c - c / 4, by linarith, ?_⟩
      change (let xp := st k
        let zk := xp.1 + armijoStep id (1 / 2) (1 / 2) (1 / 4) 1 1 xp.1 xp.2 • xp.2
        let xNext := GameTheory.hilbertProjection witnessHalfspace _ _ _
          (solodovPoint (1 / 2) (id zk) xp.1 zk)
        let sk := stepDiff zk xp.1
        let vk := regGradDiff 1 (gradDiff (id xNext) (id xp.1)) sk
        (xNext, gmopDir (k + 1) (gmopLambda 1 1 sk vk) sk vk xp.2 (id xNext))) = _
      rw [hst]; dsimp only [id]; rw [(armijo_solodov_collinear_step hc hc le_rfl).2]
      refine Prod.ext rfl ?_
      have hcol : -(c • witnessX0) = (-c / (c - c / 4)) • ((c - c / 4) • witnessX0) := by
        rw [smul_smul, div_mul_cancel₀ (-c) (by linarith), neg_smul]
      rw [gmopDir_succ, gmopLambda_apply, spectralClamp_same, hcol, gmopStepDir_smul_left,
        neg_one_smul]
  have hne_zero : ∀ k, id (st k).1 ≠ 0 := fun k ↦ by
    obtain ⟨c, hc, hst⟩ := hinv k; rw [hst]; exact smul_ne_zero hc.ne' witnessX0_ne_zero
  exact ⟨witnessHalfspace, _, _, _, id, fun k ↦ (st k).1,
    fun k ↦ (st k).1 + armijoStep id (1 / 2) (1 / 2) (1 / 4) 1 1 (st k).1 (st k).2 • (st k).2,
    fun k ↦ (st k).2, fun k ↦ armijoStep id (1 / 2) (1 / 2) (1 / 4) 1 1 (st k).1 (st k).2,
    witnessHalfspace_ne_univ, fun x y ↦ by rw [id, id, real_inner_self_eq_norm_sq]; positivity,
    LipschitzWith.id, MonotoneEquation.self_mem_sepHalfspace 0 (-witnessX0), rfl,
    isGMOPCGMRun_gmopcgmState witnessHalfspace _ _ _ continuous_id (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one le_rfl zero_lt_one le_rfl (by norm_num)
      (by norm_num) witnessX0 hne_zero⟩

/-- Non-degenerate constrained witness on `EuclideanSpace ℝ (Fin 2)` over a proper closed half-space
with `τ = 1 / 2 > 0` and `(1 + τ) / 2 < 1 = αMin` inhabiting `IsGCGPMRun` (and hence
`IsAlgProjSequence`). -/
theorem exists_nondegenerate_isGCGPMRun :
    ∃ (Γ : Set (EuclideanSpace ℝ (Fin 2))) (hne : Γ.Nonempty) (hclosed : IsClosed Γ)
      (hconv : Convex ℝ Γ) (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x z p : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ),
      Γ ≠ Set.univ ∧ IsMonotoneOperator G ∧ LipschitzWith 1 G ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Γ ∧ G 0 = 0 ∧
      IsGCGPMRun Γ hne hclosed hconv G (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 1 1 (1 / 2) x z p α := by
  let st := gcgpmState witnessHalfspace (MonotoneEquation.sepHalfspace_nonempty 0 (-witnessX0))
    (MonotoneEquation.isClosed_sepHalfspace 0 (-witnessX0))
    (MonotoneEquation.convex_sepHalfspace 0 (-witnessX0))
    id (1 / 2) (1 / 2) (1 / 4) (1 / 2) 1 1 1 1 (1 / 2) witnessX0
  have hinv : ∀ k, ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ d ≤ c ∧ st k = (c • witnessX0, -(d • witnessX0)) :=
    fun k ↦ by
      induction k with
      | zero => exact ⟨1, 1, zero_lt_one, zero_lt_one, le_rfl, by simp [st, gcgpmState]⟩
      | succ k ih =>
        obtain ⟨c, d, hc, hd, hdc, hst⟩ := ih
        let c' : ℝ := c - d / 4
        have hc' : 0 < c' := by dsimp [c']; linarith
        refine ⟨c', c' / 2, hc', by linarith, by linarith, ?_⟩
        change (let xp := st k
          let zk := xp.1 + armijoStep id (1 / 2) (1 / 2) (1 / 4) 1 1 xp.1 xp.2 • xp.2
          let xNext := GameTheory.hilbertProjection witnessHalfspace _ _ _
            (solodovPoint (1 / 2) (id zk) xp.1 zk)
          let wk := gcgpmW (gradDiff (id xNext) (id xp.1)) xp.2 (id xNext)
          (xNext, gcgpmDir (k + 1) (1 / 2) (gcgpmLambda 1 1 xp.2 wk) xp.2 wk (id xNext))) = _
        rw [hst]; dsimp only [id]; rw [(armijo_solodov_collinear_step hc hd hdc).2]
        refine Prod.ext rfl ?_
        set gNext : EuclideanSpace ℝ (Fin 2) := c' • witnessX0
        have hgNext : gNext ≠ 0 := smul_ne_zero hc'.ne' witnessX0_ne_zero
        set rVal := gcgpmR (gradDiff gNext (c • witnessX0)) (-(d • witnessX0)) gNext
        have hrVal : 1 ≤ rVal := one_le_gcgpmR _ _ _
        set rw : ℝ := (-(d / 4) - rVal * d) / c'
        have hrw : rw ≠ 0 := div_ne_zero (by nlinarith) hc'.ne'
        have hwk : gcgpmW (gradDiff gNext (c • witnessX0)) (-(d • witnessX0)) gNext =
            rw • gNext := by
          change (c' • witnessX0 - c • witnessX0) + rVal • -(d • witnessX0) = rw • (c' • witnessX0)
          rw [← sub_smul, smul_neg, smul_smul, ← neg_smul, ← add_smul, smul_smul,
            div_mul_cancel₀ _ hc'.ne']
          congr 1; dsimp only [c']; ring
        set rp : ℝ := -d / c'
        have hrp : rp ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd.ne') hc'.ne'
        have hpk : -(d • witnessX0) = rp • gNext := by
          dsimp only [rp, gNext]; rw [smul_smul, div_mul_cancel₀ (-d) hc'.ne', neg_smul]
        rw [gcgpmDir_succ, gcgpmLambda_apply, spectralClamp_same, hwk, hpk,
          gcgpmStepDir_smul (1 / 2) 1 rp rw hrp hrw hgNext]
        dsimp only [gNext]; rw [smul_smul, ← neg_smul]; congr 1; ring
  have hne_zero : ∀ k, id (st k).1 ≠ 0 := fun k ↦ by
    obtain ⟨c, _, hc, _, _, hst⟩ := hinv k; rw [hst]; exact smul_ne_zero hc.ne' witnessX0_ne_zero
  exact ⟨witnessHalfspace, _, _, _, id, fun k ↦ (st k).1,
    fun k ↦ (st k).1 + armijoStep id (1 / 2) (1 / 2) (1 / 4) 1 1 (st k).1 (st k).2 • (st k).2,
    fun k ↦ (st k).2, fun k ↦ armijoStep id (1 / 2) (1 / 2) (1 / 4) 1 1 (st k).1 (st k).2,
    witnessHalfspace_ne_univ, fun x y ↦ by rw [id, id, real_inner_self_eq_norm_sq]; positivity,
    LipschitzWith.id, MonotoneEquation.self_mem_sepHalfspace 0 (-witnessX0), rfl,
    isGCGPMRun_gcgpmState witnessHalfspace _ _ _ continuous_id (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_lt_one le_rfl
      (by norm_num) (by norm_num) witnessX0 hne_zero⟩

end Papers.arxiv_2605_15570
