module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00125.KKTConditions

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Nonsmooth Fuzzy KKT Examples (`arXiv:2603.00125v1`, Section 6)

Complete formalizations of the three nonsmooth, nonconvex fuzzy optimization examples in Section 6
of `arXiv:2603.00125v1`:
1. Antczak's logarithmic-cusp trapezoidal/triangular Hukuhara FOP under Clarke invexity at `u = 0`;
2. Two-constraint nonsmooth FOP under `V`-pseudoinvexity and `V`-quasiinvexity at `u = 0`;
3. Piecewise-linear nonconvex FOP under `V`-invexity and quasiinvexity at `u = 0`.

## Main declarations

- **Shared trapezoidal/logarithmic objective**: `trapTwoAL`, `trapTwoAR`, `trapTwoFuzz`,
  `fopLogBase`, `clarkeGradSubdiff_fopLogBase_zero`, `fopCommonObj`, `fopCommonObj_fuzzyLeft`,
  `fopCommonObj_fuzzyRight`, `fopScalarCoeff`, `two_le_fopScalarCoeff`.
- **First worked FOP (invexity)**: `fop1Constraint`, `fop1Constraint_def`, `fop1`,
  `fop1_feasibleSet_eq`, `fop1Eta`, `fop1Eta_def`, `fop1_satisfiesKKTAt_zero`,
  `fop1_isFNondominated_zero`.
- **Second worked FOP (`V`-pseudoinvexity / `V`-quasiinvexity)**: `fop2Con1`, `fop2Con2`, `fop2`,
  `fop2_feasibleSet_eq`, `fop2Eta`, `fop2Eta_def`, `clarkeGradSubdiff_fop2Con2_zero`,
  `fop2_satisfiesKKTAt_zero`, `fop2_isFNondominated_zero`,
  `fop2_isGeoffrionProperlyEfficient_zero`.
- **Third worked FOP (`V`-invexity / quasiinvexity)**: `fop3Constraint`, `fop3Constraint_def`,
  `fop3`, `fop3_feasibleSet_eq`, `clarkeGradSubdiff_fop3Constraint_zero`,
  `fop3_satisfiesKKTAt_zero`, `fop3_isEfficient_and_isWeaklyEfficient_zero`,
  `fop3_isFNondominated_zero`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- `\label{ex:FOP1}` (L1086–1166): `trapTwoAL`, `trapTwoAR`, `trapTwoFuzz`, `fopLogBase`,
  `clarkeGradSubdiff_fopLogBase_zero`, `fopCommonObj`, `fopCommonObj_fuzzyLeft`,
  `fopCommonObj_fuzzyRight`, `fopScalarCoeff`, `two_le_fopScalarCoeff`, `fop1Constraint`, `fop1`,
  `fop1_feasibleSet_eq`, `fop1Eta`, `fop1_satisfiesKKTAt_zero`, `fop1_isFNondominated_zero`.
- `\label{5.2.6}` (L1222–1233): `fop2Con1`, `fop2Con2`, `fop2`, `fop2_feasibleSet_eq`, `fop2Eta`,
  `clarkeGradSubdiff_fop2Con2_zero`, `fop2_satisfiesKKTAt_zero`, `fop2_isFNondominated_zero`,
  `fop2_isGeoffrionProperlyEfficient_zero`.
- Worked `V`-invex / quasiinvex FOP (L1293–1306): `fop3Constraint`, `fop3`, `fop3_feasibleSet_eq`,
  `clarkeGradSubdiff_fop3Constraint_zero`, `fop3_satisfiesKKTAt_zero`,
  `fop3_isEfficient_and_isWeaklyEfficient_zero`, `fop3_isFNondominated_zero`.

## Formalization Notes

- `\label{ex:FOP1}` (L1160): Applying `\label{thm:Ant38}` at `u = 0` uses invexity of `f^L(·, α)`,
  `f^R(·, α)`, and `g(x) = x² - 5x` at `u = 0` on `X = [0, 5]` (whereas at `u = 5`, `g` is not invex
  with respect to `η(x; u) = ln(x² + |x| + 1) - ln(u² + |u| + 1)`).
- Worked example at L1299–1305: The piecewise display for `g(x)` writes overlapping `x ≤ -1`
  (`x - 1`) and `-1 ≤ x ≤ 0` (`0`) at `x = -1` (resolved with `< -1`, which leaves `X = (-∞, 2]`
  and the germ of `g` near `0` unchanged), and L1305 cites `\ref{5.2.6}` where the logarithmic
  kernel `η(x; u) = ln(x² + |x| + 1) - ln(u² + |u| + 1)` from `\label{ex:FOP1}` is intended so that
  `ξᵀ η(x; 0) ≤ 0` holds for `ξ ∈ ∂_C g(0) = [-1, 0]` and `f̃` is invex at `u = 0`
  (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

/-! ### 1. One-Dimensional Clarke Calculus Helpers -/

local notation "E1" => EuclideanSpace ℝ (Fin 1)

private noncomputable abbrev e1 (t : ℝ) : E1 := EuclideanSpace.single 0 t

private lemma e1_apply_zero (t : ℝ) : (e1 t) 0 = t := by
  simp [e1]

private lemma eq_smul_e1_one (x : E1) : x = (x 0) • e1 1 := by
  ext i; fin_cases i; simp [e1]

private lemma e1_ext {x y : E1} (h : x 0 = y 0) : x = y := by
  rw [eq_smul_e1_one x, eq_smul_e1_one y, h]

private lemma inner_e1_one : ⟪e1 1, e1 1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow]

private lemma inner_fin_one (x y : E1) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  conv_lhs => rw [eq_smul_e1_one x, eq_smul_e1_one y]
  rw [real_inner_smul_left, real_inner_smul_right, inner_e1_one, mul_one]

private lemma norm_fin_one (x : E1) : ‖x‖ = |x 0| := by
  conv_lhs => rw [eq_smul_e1_one x]
  rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]

private noncomputable def coord0CLM : E1 →L[ℝ] ℝ := innerSL ℝ (e1 1)

private lemma coord0CLM_apply (x : E1) : coord0CLM x = x 0 := by
  change ⟪e1 1, x⟫_ℝ = x 0
  rw [inner_fin_one, e1_apply_zero, one_mul]

private lemma hasStrictFDerivAt_comp_coord0 {φ : ℝ → ℝ} {d : ℝ} {x : E1}
    (hφ : HasStrictDerivAt φ d (x 0)) :
    HasStrictFDerivAt (fun y : E1 ↦ φ (y 0)) (innerSL ℝ (e1 d)) x := by
  have hφ' : HasStrictDerivAt φ d (coord0CLM x) := by rwa [coord0CLM_apply]
  have hcomp : HasStrictFDerivAt (fun y : E1 ↦ φ (coord0CLM y)) (d • coord0CLM) x :=
    hφ'.comp_hasStrictFDerivAt x coord0CLM.hasStrictFDerivAt
  have hlin : d • coord0CLM = innerSL ℝ (e1 d) := by
    ext y
    change d * coord0CLM y = ⟪e1 d, y⟫_ℝ
    rw [coord0CLM_apply, inner_fin_one, e1_apply_zero]
  have hfun : (fun y : E1 ↦ φ (coord0CLM y)) = fun y : E1 ↦ φ (y 0) :=
    funext fun y ↦ by rw [coord0CLM_apply]
  rwa [hfun, hlin] at hcomp

private lemma isLocallyLipschitzAt_of_hasStrictFDerivAt_e1 {f : E1 → ℝ} {g x : E1}
    (hf : HasStrictFDerivAt f (innerSL ℝ g) x) : IsLocallyLipschitzAt f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖innerSL ℝ g‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr,
    fun y hy z hz ↦ ?_⟩
  have hmem : (y, z) ∈ Metric.ball (x, x) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)
  have hbd : |f y - f z - (innerSL ℝ g) (y - z)| ≤ ‖y - z‖ := by
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |f y - f z| ≤ |f y - f z - (innerSL ℝ g) (y - z)| + |(innerSL ℝ g) (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - (innerSL ℝ g) (y - z))
      ((innerSL ℝ g) (y - z))
  have h2 : |(innerSL ℝ g) (y - z)| ≤ ‖innerSL ℝ g‖ * ‖y - z‖ := by
    simpa [Real.norm_eq_abs] using (innerSL ℝ g).le_opNorm (y - z)
  linarith

private lemma clarkeGradSubdiff_abs_coord0_zero :
    clarkeGradSubdiff (fun x : E1 ↦ |x 0|) 0 = {ξ : E1 | ξ 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have heq : (fun x : E1 ↦ |x 0|) = fun x : E1 ↦ ‖x‖ := funext fun x ↦ (norm_fin_one x).symm
  rw [heq]
  ext ξ
  rw [mem_clarkeGradSubdiff_iff, clarkeSubdiff_norm_zero, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    innerSL_apply_norm, norm_fin_one, Set.mem_Icc, abs_le]

private lemma isLocallyLipschitzAt_congr_nhds {f₁ f₂ : E1 → ℝ} {x : E1}
    (h : f₁ =ᶠ[𝓝 x] f₂) (hf₁ : IsLocallyLipschitzAt f₁ x) : IsLocallyLipschitzAt f₂ x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hf₁
  exact ⟨K, hK, U ∩ {y | f₁ y = f₂ y}, Filter.inter_mem hU h, fun y hy z hz ↦ by
    rw [← hy.2, ← hz.2]; exact hlip y hy.1 z hz.1⟩

private lemma clarkeGradSubdiff_congr_nhds {f₁ f₂ : E1 → ℝ} {x : E1} (h : f₁ =ᶠ[𝓝 x] f₂) :
    clarkeGradSubdiff f₁ x = clarkeGradSubdiff f₂ x := by
  have hdir : ∀ v : E1, clarkeDirDeriv f₁ x v = clarkeDirDeriv f₂ x v := fun v ↦ by
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
    refine Filter.limsup_congr ?_
    have hcont : Continuous (fun p : E1 × ℝ ↦ p.1 + p.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have hlim0 : Tendsto (fun p : E1 × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    have hlim : Tendsto (fun p : E1 × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) :=
      hlim0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    filter_upwards [prod_mem_prod h univ_mem, hlim.eventually h] with p hp₁ hp₂
    change (((f₁ (p.1 + p.2 • v) - f₁ p.1) / p.2 : ℝ) : EReal) =
      (((f₂ (p.1 + p.2 • v) - f₂ p.1) / p.2 : ℝ) : EReal)
    rw [hp₁.1, hp₂]
  ext ξ
  simp only [mem_clarkeGradSubdiff_iff_forall_inner_le, hdir]

/-! ### 2. Shared Trapezoidal/Logarithmic Fuzzy Objective (`fopCommonObj`) -/

/-- Left `α`-cut endpoint curve of the trapezoidal fuzzy number `2̃ = (0, 1, 2, 3, 4)` with
`2̃(1) = 2̃(3) = 3 / 4` and `2̃(2) = 1`. -/
noncomputable def trapTwoAL (α : ℝ) : ℝ :=
  if α ≤ 3 / 4 then α / (3 / 4) else (α - 1 / 2) / (1 / 4)

/-- Right `α`-cut endpoint curve of the trapezoidal fuzzy number `2̃ = (0, 1, 2, 3, 4)`. -/
noncomputable def trapTwoAR (α : ℝ) : ℝ :=
  if α ≤ 3 / 4 then (3 - α) / (3 / 4) else (3 / 2 - α) / (1 / 4)

private lemma trapTwoAL_eq_max (α : ℝ) :
    trapTwoAL α = max (α / (3 / 4)) ((α - 1 / 2) / (1 / 4)) := by
  rw [trapTwoAL]
  split_ifs with h
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

private lemma trapTwoAR_eq_min (α : ℝ) :
    trapTwoAR α = min ((3 - α) / (3 / 4)) ((3 / 2 - α) / (1 / 4)) := by
  rw [trapTwoAR]
  split_ifs with h
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

private lemma trapTwoAL_continuous : Continuous trapTwoAL := by
  rw [show trapTwoAL = fun α ↦ max (α / (3 / 4)) ((α - 1 / 2) / (1 / 4)) from
    funext trapTwoAL_eq_max]
  fun_prop

private lemma trapTwoAR_continuous : Continuous trapTwoAR := by
  rw [show trapTwoAR = fun α ↦ min ((3 - α) / (3 / 4)) ((3 / 2 - α) / (1 / 4)) from
    funext trapTwoAR_eq_min]
  fun_prop

private lemma trapTwoAL_monotone : Monotone trapTwoAL := fun a b hab ↦ by
  rw [trapTwoAL_eq_max, trapTwoAL_eq_max]
  exact max_le_max (by linarith) (by linarith)

private lemma trapTwoAR_antitone : Antitone trapTwoAR := fun a b hab ↦ by
  rw [trapTwoAR_eq_min, trapTwoAR_eq_min]
  exact min_le_min (by linarith) (by linarith)

private lemma trapTwoAL_nonneg {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ trapTwoAL α := by
  have h0 : trapTwoAL 0 = 0 := by norm_num [trapTwoAL]
  exact h0 ▸ trapTwoAL_monotone hα.1

private lemma trapTwoAR_nonneg {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ trapTwoAR α := by
  have h1 : trapTwoAR 1 = 2 := by norm_num [trapTwoAR]
  linarith [trapTwoAR_antitone hα.2]

/-- Trapezoidal fuzzy number `2̃ = (0, 1, 2, 3, 4)` with `2̃(1) = 2̃(3) = 3 / 4` and `2̃(2) = 1`. -/
noncomputable def trapTwoFuzz : FuzzyInterval :=
  FuzzyInterval.ofEndpoints trapTwoAL trapTwoAR
    (trapTwoAL_monotone.monotoneOn _) (trapTwoAR_antitone.antitoneOn _)
    trapTwoAL_continuous.continuousOn trapTwoAR_continuous.continuousOn
    (by norm_num [trapTwoAL, trapTwoAR])

/-- Nonsmooth logarithmic base function `s(x) = ln((x₁² + |x₁| + 1) e)` on `ℝ¹`. -/
noncomputable def fopLogBase (x : E1) : ℝ :=
  Real.log (((x 0) ^ 2 + |x 0| + 1) * Real.exp 1)

private lemma fopLogBase_eq_log_add_one (x : E1) :
    fopLogBase x = Real.log ((x 0) ^ 2 + |x 0| + 1) + 1 := by
  have hpos : 0 < (x 0) ^ 2 + |x 0| + 1 := by positivity
  rw [fopLogBase, Real.log_mul hpos.ne' (Real.exp_pos 1).ne', Real.log_exp]

private lemma one_le_fopLogBase (x : E1) : 1 ≤ fopLogBase x := by
  rw [fopLogBase_eq_log_add_one]
  have h1 : (1 : ℝ) ≤ (x 0) ^ 2 + |x 0| + 1 := by linarith [sq_nonneg (x 0), abs_nonneg (x 0)]
  linarith [Real.log_nonneg h1]

private lemma abs_log_quad_sub_abs_le_sq (t : ℝ) :
    abs (Real.log (t ^ 2 + |t| + 1) - |t|) ≤ t ^ 2 := by
  set r := |t|
  have hr : 0 ≤ r := abs_nonneg t
  have hr2 : r ^ 2 = t ^ 2 := sq_abs t
  have hpos : 0 < t ^ 2 + r + 1 := by positivity
  rw [abs_le]
  constructor
  · have hq_pos : 0 < 1 + r ^ 2 - r := by nlinarith
    have hprod : 1 ≤ (t ^ 2 + r + 1) * (1 + r ^ 2 - r) := by nlinarith [sq_nonneg (r ^ 2)]
    have hexp1 : 1 + r ^ 2 - r ≤ Real.exp (r ^ 2 - r) := by
      linarith [Real.add_one_le_exp (r ^ 2 - r)]
    have h1 : 1 ≤ (t ^ 2 + r + 1) * Real.exp (r ^ 2 - r) :=
      hprod.trans (mul_le_mul_of_nonneg_left hexp1 hpos.le)
    have hexp_le : Real.exp (r - r ^ 2) ≤ t ^ 2 + r + 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (r - r ^ 2)).le
      rw [one_mul, mul_assoc, ← Real.exp_add, show r ^ 2 - r + (r - r ^ 2) = 0 by ring,
        Real.exp_zero, mul_one] at hm
      exact hm
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    linarith
  · have hexp_ge : t ^ 2 + r + 1 ≤ Real.exp (r + r ^ 2) := by
      have h := Real.add_one_le_exp (r + r ^ 2)
      linarith
    have hlog := Real.log_le_log hpos hexp_ge
    rw [Real.log_exp] at hlog
    linarith

private noncomputable def fopLogRem (t : ℝ) : ℝ :=
  Real.log (t ^ 2 + |t| + 1) - |t| + 1

private noncomputable def fopLogRemDeriv (t : ℝ) : ℝ :=
  (t - t * |t|) / (t ^ 2 + |t| + 1)

private lemma hasDerivAt_fopLogRem (t : ℝ) : HasDerivAt fopLogRem (fopLogRemDeriv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : fopLogRem =ᶠ[𝓝 t] fun s ↦ Real.log (s ^ 2 - s + 1) + s + 1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [mem_Iio] at hs
      simp [fopLogRem, abs_of_neg hs, sub_eq_add_neg]
    have hpos : t ^ 2 - t + 1 ≠ 0 := by nlinarith
    have hd_poly : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s + 1) (2 * t - 1) t := by
      convert ((hasDerivAt_pow 2 t).sub (hasDerivAt_id t)).add_const (1 : ℝ) using 1
      · ext s; simp
      · norm_num
    have hd : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2 - s + 1) + s + 1)
        ((2 * t - 1) / (t ^ 2 - t + 1) + 1) t :=
      ((hd_poly.log hpos).add (hasDerivAt_id t)).add_const 1
    have hval : (2 * t - 1) / (t ^ 2 - t + 1) + 1 = fopLogRemDeriv t := by
      rw [fopLogRemDeriv, abs_of_neg ht, ← sub_eq_add_neg, div_add_one hpos]
      congr 1; ring
    exact (hval ▸ hd).congr_of_eventuallyEq hev
  · rw [show fopLogRemDeriv 0 = 0 by simp [fopLogRemDeriv],
      hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have hh' : |h| < c := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have hdiff : fopLogRem (0 + h) - fopLogRem 0 - h • (0 : ℝ) =
        Real.log (h ^ 2 + |h| + 1) - |h| := by
      simp [fopLogRem]
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_log_quad_sub_abs_le_sq h).trans (by rw [← sq_abs]; nlinarith [abs_nonneg h])
  · have hev : fopLogRem =ᶠ[𝓝 t] fun s ↦ Real.log (s ^ 2 + s + 1) - s + 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [mem_Ioi] at hs
      simp [fopLogRem, abs_of_pos hs]
    have hpos : t ^ 2 + t + 1 ≠ 0 := by positivity
    have hd_poly : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s + 1) (2 * t + 1) t := by
      convert ((hasDerivAt_pow 2 t).add (hasDerivAt_id t)).add_const (1 : ℝ) using 1
      · ext s; simp
      · norm_num
    have hd : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2 + s + 1) - s + 1)
        ((2 * t + 1) / (t ^ 2 + t + 1) - 1) t :=
      ((hd_poly.log hpos).sub (hasDerivAt_id t)).add_const 1
    have hval : (2 * t + 1) / (t ^ 2 + t + 1) - 1 = fopLogRemDeriv t := by
      rw [fopLogRemDeriv, abs_of_pos ht, div_sub_one hpos]
      congr 1; ring
    exact (hval ▸ hd).congr_of_eventuallyEq hev

private lemma hasStrictDerivAt_fopLogRem (t : ℝ) :
    HasStrictDerivAt fopLogRem (fopLogRemDeriv t) t := by
  have hcont : Continuous fopLogRemDeriv :=
    (continuous_id.sub (continuous_id.mul continuous_abs)).div
      (((continuous_pow 2).add continuous_abs).add continuous_const)
      fun s ↦ by positivity
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Filter.Eventually.of_forall hasDerivAt_fopLogRem) hcont.continuousAt

private lemma fopLogBase_isLocallyLipschitzAt (x : E1) : IsLocallyLipschitzAt fopLogBase x := by
  have heq : fopLogBase = (fun y : E1 ↦ ‖y‖) + fun y : E1 ↦ fopLogRem (y 0) := by
    ext y; simp [fopLogBase_eq_log_add_one, fopLogRem, norm_fin_one]; ring
  rw [heq]
  exact (isLocallyLipschitzWithAt_norm x).isLocallyLipschitzAt.add
    (isLocallyLipschitzAt_of_hasStrictFDerivAt_e1
      (hasStrictFDerivAt_comp_coord0 (hasStrictDerivAt_fopLogRem (x 0))))

/-- At `0`, the Clarke generalized gradient of `fopLogBase` is `{ξ | ξ 0 ∈ [-1, 1]}`. -/
theorem clarkeGradSubdiff_fopLogBase_zero :
    clarkeGradSubdiff fopLogBase 0 = {ξ : E1 | ξ 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have heq : fopLogBase = (fun y : E1 ↦ |y 0|) + fun y : E1 ↦ fopLogRem (y 0) := by
    ext y; simp [fopLogBase_eq_log_add_one, fopLogRem]; ring
  have hrem : HasStrictFDerivAt (fun y : E1 ↦ fopLogRem (y 0)) (innerSL ℝ (0 : E1)) 0 := by
    have hd0 : HasStrictDerivAt fopLogRem 0 ((0 : E1) 0) := by
      have h := hasStrictDerivAt_fopLogRem 0
      rw [show fopLogRemDeriv 0 = 0 by simp [fopLogRemDeriv]] at h
      rwa [show ((0 : E1) 0) = 0 by simp]
    have he0 : e1 (0 : ℝ) = 0 := by simp [e1]
    rw [← he0]
    exact hasStrictFDerivAt_comp_coord0 hd0
  rw [heq, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hrem, Set.singleton_zero, add_zero,
    clarkeGradSubdiff_abs_coord0_zero]

/-- Shared fuzzy objective `f̃(x) = 2̃ ln((x₁² + |x₁| + 1) e) ⊖_H 1̃` on `ℝ¹`, with `α`-cut
`[a_L(α) s(x) - (2 - α), a_R(α) s(x) - α]`. -/
noncomputable def fopCommonObj (x : E1) : FuzzyInterval :=
  FuzzyInterval.ofEndpoints
    (fun α ↦ trapTwoAL α * fopLogBase x - (2 - α))
    (fun α ↦ trapTwoAR α * fopLogBase x - α)
    (fun a _ b _ hab ↦ by
      have hs : 0 ≤ fopLogBase x := by linarith [one_le_fopLogBase x]
      nlinarith [trapTwoAL_monotone hab])
    (fun a _ b _ hab ↦ by
      have hs : 0 ≤ fopLogBase x := by linarith [one_le_fopLogBase x]
      nlinarith [trapTwoAR_antitone hab])
    ((trapTwoAL_continuous.mul continuous_const).sub
      (continuous_const.sub continuous_id)).continuousOn
    ((trapTwoAR_continuous.mul continuous_const).sub continuous_id).continuousOn
    (by norm_num [trapTwoAL, trapTwoAR])

/-- Left endpoint formula `f^L(x, α) = a_L(α) s(x) - (2 - α)` for `α ∈ [0, 1]`. -/
theorem fopCommonObj_fuzzyLeft (x : E1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyLeft fopCommonObj x α = trapTwoAL α * fopLogBase x - (2 - α) := by
  rw [fuzzyLeft_apply]
  exact FuzzyInterval.left_ofEndpoints _ _ _ _ _ _ _ hα

/-- Right endpoint formula `f^R(x, α) = a_R(α) s(x) - α` for `α ∈ [0, 1]`. -/
theorem fopCommonObj_fuzzyRight (x : E1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fuzzyRight fopCommonObj x α = trapTwoAR α * fopLogBase x - α := by
  rw [fuzzyRight_apply]
  exact FuzzyInterval.right_ofEndpoints _ _ _ _ _ _ _ hα

private lemma fopCommonObj_endpoints_isLLC {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : E1) :
    IsLocallyLipschitzAt (fun y ↦ fuzzyLeft fopCommonObj y α) x ∧
      IsLocallyLipschitzAt (fun y ↦ fuzzyRight fopCommonObj y α) x := by
  have hL_eq : (fun y ↦ fuzzyLeft fopCommonObj y α) =
      (fun y ↦ trapTwoAL α * fopLogBase y) + fun _ ↦ -(2 - α) := by
    ext y; rw [Pi.add_apply, fopCommonObj_fuzzyLeft y hα]; ring
  have hR_eq : (fun y ↦ fuzzyRight fopCommonObj y α) =
      (fun y ↦ trapTwoAR α * fopLogBase y) + fun _ ↦ -α := by
    ext y; rw [Pi.add_apply, fopCommonObj_fuzzyRight y hα]; ring
  have hc (c : ℝ) : IsLocallyLipschitzAt (fun _ : E1 ↦ c) x :=
    ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
  have hmul (a : ℝ) : IsLocallyLipschitzAt (fun y : E1 ↦ a * fopLogBase y) x := by
    obtain ⟨K, hK, U, hU, hlip⟩ := fopLogBase_isLocallyLipschitzAt x
    exact ⟨|a| * K, mul_nonneg (abs_nonneg a) hK, U, hU, fun y hy z hz ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg a)⟩
  exact ⟨hL_eq ▸ (hmul _).add (hc _), hR_eq ▸ (hmul _).add (hc _)⟩

private lemma clarkeGradSubdiff_fopCommonObj_left_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    clarkeGradSubdiff (fun y ↦ fuzzyLeft fopCommonObj y α) 0 =
      trapTwoAL α • {ξ : E1 | ξ 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have hL_eq : (fun y ↦ fuzzyLeft fopCommonObj y α) =
      trapTwoAL α • fopLogBase + fun _ ↦ -(2 - α) := by
    ext y; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fopCommonObj_fuzzyLeft y hα]; ring
  have hc : HasStrictFDerivAt (fun _ : E1 ↦ -(2 - α)) (innerSL ℝ (0 : E1)) 0 := by
    rw [map_zero]; exact hasStrictFDerivAt_const _ 0
  rw [hL_eq, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hc, Set.singleton_zero, add_zero,
    clarkeGradSubdiff_smul (fopLogBase_isLocallyLipschitzAt 0), clarkeGradSubdiff_fopLogBase_zero]

private lemma clarkeGradSubdiff_fopCommonObj_right_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    clarkeGradSubdiff (fun y ↦ fuzzyRight fopCommonObj y α) 0 =
      trapTwoAR α • {ξ : E1 | ξ 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have hR_eq : (fun y ↦ fuzzyRight fopCommonObj y α) =
      trapTwoAR α • fopLogBase + fun _ ↦ -α := by
    ext y; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fopCommonObj_fuzzyRight y hα]; ring
  have hc : HasStrictFDerivAt (fun _ : E1 ↦ -α) (innerSL ℝ (0 : E1)) 0 := by
    rw [map_zero]; exact hasStrictFDerivAt_const _ 0
  rw [hR_eq, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hc, Set.singleton_zero, add_zero,
    clarkeGradSubdiff_smul (fopLogBase_isLocallyLipschitzAt 0), clarkeGradSubdiff_fopLogBase_zero]

/-- Combined subgradient half-width `c(α) = (1 / 4) a_L(α) + (3 / 4) a_R(α)` for weights
`(λ₁, λ₂) = (1 / 4, 3 / 4)`. -/
noncomputable def fopScalarCoeff (α : ℝ) : ℝ :=
  (1 / 4) * trapTwoAL α + (3 / 4) * trapTwoAR α

/-- For every `α ∈ [0, 1]`, `fopScalarCoeff α ≥ 2`. -/
theorem two_le_fopScalarCoeff {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    2 ≤ fopScalarCoeff α := by
  rw [fopScalarCoeff, trapTwoAL, trapTwoAR]
  split_ifs with h <;> linarith [hα.1, hα.2]

private lemma exists_obj_subgradients_at_zero {α v : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hv : |v| ≤ 2) :
    ∃ ξL ∈ clarkeGradSubdiff (fun y ↦ fuzzyLeft fopCommonObj y α) 0,
      ∃ ξR ∈ clarkeGradSubdiff (fun y ↦ fuzzyRight fopCommonObj y α) 0,
        (1 / 4 : ℝ) • ξL + (3 / 4 : ℝ) • ξR = e1 v := by
  have hc2 : 2 ≤ fopScalarCoeff α := two_le_fopScalarCoeff hα
  have hc_pos : 0 < fopScalarCoeff α := by linarith
  set θ := v / fopScalarCoeff α
  have hθ : θ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
    exact hv.trans hc2
  have hmem0 : e1 θ ∈ {ξ : E1 | ξ 0 ∈ Set.Icc (-1 : ℝ) 1} := by simpa [e1] using hθ
  refine ⟨trapTwoAL α • e1 θ, ?_, trapTwoAR α • e1 θ, ?_, ?_⟩
  · rw [clarkeGradSubdiff_fopCommonObj_left_zero hα]
    exact Set.smul_mem_smul_set hmem0
  · rw [clarkeGradSubdiff_fopCommonObj_right_zero hα]
    exact Set.smul_mem_smul_set hmem0
  · apply e1_ext
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply_zero]
    calc (1 / 4) * (trapTwoAL α * θ) + (3 / 4) * (trapTwoAR α * θ)
        = fopScalarCoeff α * θ := by rw [fopScalarCoeff]; ring
      _ = v := mul_div_cancel₀ v hc_pos.ne'

/-! ### 3. First Worked FOP: Clarke KKT under Invexity (`fop1`) -/

/-- Quadratic inequality constraint `g(x) = x₁² - 5 x₁` of the first worked FOP. -/
def fop1Constraint (x : E1) : ℝ := (x 0) ^ 2 - 5 * x 0

/-- Definitional evaluation of `fop1Constraint`. -/
theorem fop1Constraint_def (x : E1) : fop1Constraint x = (x 0) ^ 2 - 5 * x 0 := by rfl

/-- First worked FOP: minimize `fopCommonObj` subject to `x₁² - 5 x₁ ≤ 0` on `ℝ¹`. -/
noncomputable def fop1 : FuzzyOptProblem 1 1 0 where
  obj := fopCommonObj
  ineqCon := ![fop1Constraint]
  eqCon := Fin.elim0

/-- The feasible set of `fop1` is `{x | x 0 ∈ [0, 5]}`. -/
theorem fop1_feasibleSet_eq : fop1.feasibleSet = {x : E1 | x 0 ∈ Set.Icc (0 : ℝ) 5} := by
  ext x
  simp only [FuzzyOptProblem.mem_feasibleSet_iff, FuzzyOptProblem.isFeasible_iff, fop1,
    Fin.forall_fin_one, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
    fop1Constraint, Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h0, h5⟩ ↦ by nlinarith⟩

/-- Logarithmic invexity kernel `η(x; u) = (ln(x₁² + |x₁| + 1) - ln(u₁² + |u₁| + 1)) e₁`. -/
noncomputable def fop1Eta (x u : E1) : E1 :=
  e1 (Real.log ((x 0) ^ 2 + |x 0| + 1) - Real.log ((u 0) ^ 2 + |u 0| + 1))

/-- Definitional evaluation of `fop1Eta`. -/
theorem fop1Eta_def (x u : E1) :
    fop1Eta x u =
      EuclideanSpace.single 0
        (Real.log ((x 0) ^ 2 + |x 0| + 1) - Real.log ((u 0) ^ 2 + |u 0| + 1)) := by rfl

private lemma fopCommonObj_invex_at_zero (S : Set E1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsInvexAtWRT S (fun x ↦ fuzzyLeft fopCommonObj x α) 0 fop1Eta ∧
      IsInvexAtWRT S (fun x ↦ fuzzyRight fopCommonObj x α) 0 fop1Eta := by
  have hlip := fopCommonObj_endpoints_isLLC hα 0
  have hη0 : ∀ x : E1, (fop1Eta x 0) 0 = fopLogBase x - 1 := fun x ↦ by
    simp [fop1Eta, fopLogBase_eq_log_add_one]
  rw [isInvexAtWRT_iff, isInvexAtWRT_iff]
  refine ⟨⟨hlip.1, fun x _ ξL hξL ↦ ?_⟩, ⟨hlip.2, fun x _ ξR hξR ↦ ?_⟩⟩
  · rw [clarkeGradSubdiff_fopCommonObj_left_zero hα] at hξL
    obtain ⟨ζ, hζ, rfl⟩ := Set.mem_smul_set.mp hξL
    have hζ1 : ζ 0 ≤ 1 := hζ.2
    have hd : 0 ≤ fopLogBase x - 1 := by linarith [one_le_fopLogBase x]
    have hprod : 0 ≤ trapTwoAL α * (1 - ζ 0) :=
      mul_nonneg (trapTwoAL_nonneg hα) (by linarith)
    rw [inner_fin_one, hη0 x, fopCommonObj_fuzzyLeft x hα, fopCommonObj_fuzzyLeft 0 hα]
    have hb0 : fopLogBase 0 = 1 := by simp [fopLogBase_eq_log_add_one]
    rw [hb0]
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · rw [clarkeGradSubdiff_fopCommonObj_right_zero hα] at hξR
    obtain ⟨ζ, hζ, rfl⟩ := Set.mem_smul_set.mp hξR
    have hζ1 : ζ 0 ≤ 1 := hζ.2
    have hd : 0 ≤ fopLogBase x - 1 := by linarith [one_le_fopLogBase x]
    have hprod : 0 ≤ trapTwoAR α * (1 - ζ 0) :=
      mul_nonneg (trapTwoAR_nonneg hα) (by linarith)
    rw [inner_fin_one, hη0 x, fopCommonObj_fuzzyRight x hα, fopCommonObj_fuzzyRight 0 hα]
    have hb0 : fopLogBase 0 = 1 := by simp [fopLogBase_eq_log_add_one]
    rw [hb0]
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith

private lemma hasStrictFDerivAt_fop1Constraint (x : E1) :
    HasStrictFDerivAt fop1Constraint (innerSL ℝ (e1 (2 * x 0 - 5))) x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 - 5 * s) (2 * t - 5) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 5) using 1
    · ext s; simp
    · norm_num
  have hstrict : HasStrictDerivAt (fun s : ℝ ↦ s ^ 2 - 5 * s) (2 * x 0 - 5) (x 0) :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Filter.Eventually.of_forall hd)
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * t - 5).continuousAt
  exact hasStrictFDerivAt_comp_coord0 hstrict

private lemma neg_five_log_le_quad_on_Icc {t : ℝ} (ht0 : 0 ≤ t) :
    -5 * Real.log (t ^ 2 + t + 1) ≤ t ^ 2 - 5 * t := by
  set w := (t - t ^ 2 / 5) / 2
  have h1mw_pos : 0 < 1 - w := by
    have hsq : 1 - w = ((t - 5 / 2) ^ 2 + 15 / 4) / 10 := by dsimp [w]; ring
    rw [hsq]; positivity
  have hexp_neg : 1 - w ≤ Real.exp (-w) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-w)
  have hsq_le : (1 - w) ^ 2 ≤ Real.exp (-2 * w) := by
    calc (1 - w) ^ 2 ≤ (Real.exp (-w)) ^ 2 :=
          pow_le_pow_left₀ h1mw_pos.le hexp_neg 2
      _ = Real.exp (-2 * w) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
  have hpoly : 1 ≤ (t ^ 2 + t + 1) * (1 - w) ^ 2 := by
    have hid : (t ^ 2 + t + 1) * (1 - w) ^ 2 - 1 =
        t ^ 2 * ((t ^ 2 - 9 / 2 * t + 6) ^ 2 + 15 / 4 * (t - 22 / 15) ^ 2 + 14 / 15) / 100 := by
      dsimp [w]; ring
    have hnn : 0 ≤ (t ^ 2 + t + 1) * (1 - w) ^ 2 - 1 := by rw [hid]; positivity
    linarith
  have hpos : 0 < t ^ 2 + t + 1 := by positivity
  have h1 : 1 ≤ (t ^ 2 + t + 1) * Real.exp (-2 * w) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hsq_le hpos.le)
  have hexp_le : Real.exp (2 * w) ≤ t ^ 2 + t + 1 := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * w)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, show -2 * w + 2 * w = 0 by ring,
      Real.exp_zero, mul_one] at hm
    exact hm
  have hlog := Real.log_le_log (Real.exp_pos (2 * w)) hexp_le
  rw [Real.log_exp] at hlog
  have h2w : 2 * w = t - t ^ 2 / 5 := by dsimp [w]; ring
  linarith

/-- At `u = 0`, `fop1` satisfies the Clarke KKT conditions with `λ₁ = 1 / 4`, `λ₂ = 3 / 4`, and
`μ = 2 / 5` for every `α ∈ [0, 1]`. -/
theorem fop1_satisfiesKKTAt_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fop1.SatisfiesKKTAt 0 α (1 / 4) (3 / 4) ![2 / 5] Fin.elim0 := by
  rw [FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients]
  refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr (by norm_num),
    Fin.forall_fin_one.mpr (by simp [fop1, fop1Constraint]), ?_⟩
  obtain ⟨ξL, hξL, ξR, hξR, hcomb⟩ := exists_obj_subgradients_at_zero hα (v := 2) (by norm_num)
  have hsub_g : clarkeGradSubdiff fop1Constraint 0 = {e1 (-5)} := by
    simpa using (hasStrictFDerivAt_fop1Constraint 0).clarkeGradSubdiff_eq_singleton
  refine ⟨ξL, hξL, ξR, hξR, fun _ ↦ e1 (-5), fun j _ ↦ ?_, Fin.elim0, fun k ↦ Fin.elim0 k, ?_⟩
  · fin_cases j
    change e1 (-5) ∈ clarkeGradSubdiff fop1Constraint 0
    rw [hsub_g]; rfl
  · have hact : fop1.activeFinset 0 = {0} := by
      ext j; fin_cases j; simp [fop1, fop1Constraint]
    rw [hact, Finset.sum_singleton, Fintype.sum_empty, add_zero, hcomb]
    apply e1_ext
    simp [e1]

/-- `0` is an `f̃`-nondominated solution of `fop1`. -/
theorem fop1_isFNondominated_zero : fop1.IsFNondominated 0 := by
  have hu : (0 : E1) ∈ fop1.feasibleSet := by rw [fop1_feasibleSet_eq]; simp
  refine antczak_fNondominated_noEq hu (fun _ hα ↦ fopCommonObj_invex_at_zero _ hα)
    (Fin.forall_fin_one.mpr fun _ ↦ ?_)
    (fun α hα ↦ ⟨1 / 4, 3 / 4, ![2 / 5], fop1_satisfiesKKTAt_zero hα⟩)
  rw [isInvexAtWRT_iff]
  have hstrict := hasStrictFDerivAt_fop1Constraint 0
  refine ⟨isLocallyLipschitzAt_of_hasStrictFDerivAt_e1 hstrict, fun x hx ξ hξ ↦ ?_⟩
  have hsub : clarkeGradSubdiff (fop1.ineqCon 0) 0 = {e1 (-5)} := by
    simpa [fop1] using hstrict.clarkeGradSubdiff_eq_singleton
  rw [hsub, Set.mem_singleton_iff] at hξ
  subst hξ
  have hx0 : 0 ≤ x 0 := (by rwa [fop1_feasibleSet_eq] at hx : x 0 ∈ Set.Icc (0 : ℝ) 5).1
  rw [inner_fin_one, e1_apply_zero]
  simp only [fop1, Matrix.cons_val_zero, fop1Constraint, fop1Eta, e1_apply_zero,
    PiLp.zero_apply, zero_pow two_ne_zero, abs_zero, zero_add, Real.log_one, mul_zero,
    sub_zero, abs_of_nonneg hx0]
  exact neg_five_log_le_quad_on_Icc hx0

/-! ### 4. Second Worked FOP: `V`-Pseudoinvexity and `V`-Quasiinvexity (`fop2`) -/

/-- First inequality constraint `g₁(x) = x₁² + x₁` of `fop2`. -/
def fop2Con1 (x : E1) : ℝ := (x 0) ^ 2 + x 0

/-- Second piecewise nonsmooth constraint `g₂(x) = -3 x₁²` (`x₁ < 0`), `x₁` (`x₁ ≥ 0`) of `fop2`. -/
noncomputable def fop2Con2 (x : E1) : ℝ :=
  if x 0 < 0 then -3 * (x 0) ^ 2 else x 0

/-- Second worked FOP: minimize `fopCommonObj` subject to `g₁(x) ≤ 0` and `g₂(x) ≤ 0` on `ℝ¹`. -/
noncomputable def fop2 : FuzzyOptProblem 1 2 0 where
  obj := fopCommonObj
  ineqCon := ![fop2Con1, fop2Con2]
  eqCon := Fin.elim0

/-- The feasible set of `fop2` is `{x | x 0 ∈ [-1, 0]}`. -/
theorem fop2_feasibleSet_eq : fop2.feasibleSet = {x : E1 | x 0 ∈ Set.Icc (-1 : ℝ) 0} := by
  ext x
  simp only [FuzzyOptProblem.mem_feasibleSet_iff, FuzzyOptProblem.isFeasible_iff, fop2,
    Fin.forall_fin_two, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, fop2Con1, fop2Con2, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨by nlinarith, ?_⟩
    split_ifs with hlt
    · nlinarith [sq_nonneg (x 0)]
    · exact hhi

/-- Generalized invexity kernel `η(x; u) = (-x₁² - 1 + u₁) e₁` of `fop2`. -/
noncomputable def fop2Eta (x u : E1) : E1 :=
  e1 (-(x 0) ^ 2 - 1 + u 0)

/-- Definitional evaluation of `fop2Eta`. -/
theorem fop2Eta_def (x u : E1) :
    fop2Eta x u = EuclideanSpace.single 0 (-(x 0) ^ 2 - 1 + u 0) := by rfl

private lemma hasStrictFDerivAt_fop2Con1 (x : E1) :
    HasStrictFDerivAt fop2Con1 (innerSL ℝ (e1 (2 * x 0 + 1))) x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * t + 1) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).add (hasDerivAt_id t) using 1
    · ext s; simp
    · norm_num
  exact hasStrictFDerivAt_comp_coord0 (hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Filter.Eventually.of_forall hd) (by fun_prop : Continuous fun t : ℝ ↦ 2 * t + 1).continuousAt)

private noncomputable def fop2QuadNeg (t : ℝ) : ℝ :=
  if t < 0 then -3 * t ^ 2 else 0

private lemma hasStrictDerivAt_fop2QuadNeg_zero : HasStrictDerivAt fop2QuadNeg 0 0 := by
  have hd : ∀ t : ℝ, HasDerivAt fop2QuadNeg (-6 * min t 0) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : fop2QuadNeg =ᶠ[𝓝 t] fun s ↦ -3 * s ^ 2 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        rw [mem_Iio] at hs
        simp [fop2QuadNeg, hs]
      have hd0 : HasDerivAt (fun s : ℝ ↦ -3 * s ^ 2) (-6 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (-3 : ℝ) using 1; ring
      rw [min_eq_left ht.le]
      exact hd0.congr_of_eventuallyEq hev
    · rw [min_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc (by norm_num : (0 : ℝ) < 3))]
        with h hh
      have hh' : |h| < c / 3 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
      have hle : |fop2QuadNeg h| ≤ 3 * |h| * |h| := by
        rw [fop2QuadNeg]
        split_ifs
        · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]; ring_nf; rfl
        · rw [abs_zero]; positivity
      have h0 : fop2QuadNeg (0 + h) - fop2QuadNeg 0 - h • (0 : ℝ) = fop2QuadNeg h := by
        simp [fop2QuadNeg]
      rw [h0, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg h]
    · have hev : fop2QuadNeg =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [mem_Ioi] at hs
        simp [fop2QuadNeg, not_lt.mpr hs.le]
      rw [min_eq_right ht.le, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hstrict : HasStrictDerivAt fop2QuadNeg (-6 * min (0 : ℝ) 0) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Filter.Eventually.of_forall hd)
      (by fun_prop : Continuous fun t : ℝ ↦ -6 * min t 0).continuousAt
  rwa [min_self, mul_zero] at hstrict

private lemma fop2Con2_decomp :
    fop2Con2 = (1 / 2 : ℝ) • (fun y : E1 ↦ |y 0|) +
      fun y : E1 ↦ (1 / 2) * y 0 + fop2QuadNeg (y 0) := by
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fop2Con2, fop2QuadNeg]
  split_ifs with hy
  · rw [abs_of_neg hy]; ring
  · rw [abs_of_nonneg (not_lt.mp hy)]; ring

private lemma fop2Con2_isLocallyLipschitzAt_zero : IsLocallyLipschitzAt fop2Con2 0 := by
  rw [fop2Con2_decomp]
  have h1 : IsLocallyLipschitzAt ((1 / 2 : ℝ) • fun y : E1 ↦ |y 0|) 0 := by
    have heq : (fun y : E1 ↦ |y 0|) = fun y : E1 ↦ ‖y‖ := funext fun y ↦ (norm_fin_one y).symm
    rw [heq]
    obtain ⟨K, hK, U, hU, hlip⟩ := (isLocallyLipschitzWithAt_norm (0 : E1)).isLocallyLipschitzAt
    exact ⟨(1 / 2) * K, by positivity, U, hU, fun y hy z hz ↦ by
      change |(1 / 2) * ‖y‖ - (1 / 2) * ‖z‖| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (by norm_num)⟩
  have h2_strict : HasStrictDerivAt (fun t : ℝ ↦ (1 / 2) * t + fop2QuadNeg t) (1 / 2) 0 := by
    have h := ((hasStrictDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).add
      hasStrictDerivAt_fop2QuadNeg_zero
    rwa [mul_one, add_zero] at h
  exact h1.add (isLocallyLipschitzAt_of_hasStrictFDerivAt_e1
    (hasStrictFDerivAt_comp_coord0 (φ := fun t ↦ (1 / 2) * t + fop2QuadNeg t) h2_strict))

/-- At `0`, the Clarke generalized gradient of `fop2Con2` is `{ξ | ξ 0 ∈ [0, 1]}`. -/
theorem clarkeGradSubdiff_fop2Con2_zero :
    clarkeGradSubdiff fop2Con2 0 = {ξ : E1 | ξ 0 ∈ Set.Icc (0 : ℝ) 1} := by
  have h2_strict : HasStrictDerivAt (fun t : ℝ ↦ (1 / 2) * t + fop2QuadNeg t) (1 / 2) 0 := by
    have h := ((hasStrictDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).add
      hasStrictDerivAt_fop2QuadNeg_zero
    rwa [mul_one, add_zero] at h
  have hnorm_lip : IsLocallyLipschitzAt (fun y : E1 ↦ |y 0|) 0 := by
    have heq : (fun y : E1 ↦ |y 0|) = fun y : E1 ↦ ‖y‖ := funext fun y ↦ (norm_fin_one y).symm
    rw [heq]; exact (isLocallyLipschitzWithAt_norm 0).isLocallyLipschitzAt
  have h2_fderiv :=
    hasStrictFDerivAt_comp_coord0 (φ := fun t ↦ (1 / 2) * t + fop2QuadNeg t) (x := 0) h2_strict
  rw [fop2Con2_decomp, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt h2_fderiv,
    clarkeGradSubdiff_smul hnorm_lip, clarkeGradSubdiff_abs_coord0_zero]
  ext ξ
  simp only [Set.mem_add, Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨ζ, ⟨hlo, hhi⟩, rfl⟩, _, rfl, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply_zero]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨(1 / 2 : ℝ) • e1 (2 * ξ 0 - 1), ⟨e1 (2 * ξ 0 - 1), ?_, rfl⟩, e1 (1 / 2), rfl, ?_⟩
    · simp only [e1_apply_zero]; exact ⟨by linarith, by linarith⟩
    · apply e1_ext; simp [e1]; ring

/-- At `u = 0`, `fop2` satisfies the Clarke KKT conditions with `λ₁ = 1 / 4`, `λ₂ = 3 / 4`, and
`μ = (1, 1)` for every `α ∈ [0, 1]`. -/
theorem fop2_satisfiesKKTAt_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fop2.SatisfiesKKTAt 0 α (1 / 4) (3 / 4) ![1, 1] Fin.elim0 := by
  rw [FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients]
  refine ⟨by norm_num, by norm_num, Fin.forall_fin_two.mpr ⟨zero_le_one, zero_le_one⟩,
    Fin.forall_fin_two.mpr ⟨by simp [fop2, fop2Con1], by simp [fop2, fop2Con2]⟩, ?_⟩
  obtain ⟨ξL, hξL, ξR, hξR, hcomb⟩ := exists_obj_subgradients_at_zero hα (v := -2) (by norm_num)
  refine ⟨ξL, hξL, ξR, hξR, fun _ ↦ e1 1, fun j _ ↦ ?_, Fin.elim0, fun k ↦ Fin.elim0 k, ?_⟩
  · fin_cases j
    · change e1 1 ∈ clarkeGradSubdiff fop2Con1 0
      have hsub : clarkeGradSubdiff fop2Con1 0 = {e1 1} := by
        simpa using (hasStrictFDerivAt_fop2Con1 0).clarkeGradSubdiff_eq_singleton
      rw [hsub]; rfl
    · change e1 1 ∈ clarkeGradSubdiff fop2Con2 0
      rw [clarkeGradSubdiff_fop2Con2_zero]; simp [e1]
  · have hact : fop2.activeFinset 0 = Finset.univ := by
      ext j; fin_cases j <;> simp [fop2, fop2Con1, fop2Con2]
    rw [hact, Fin.sum_univ_two, Fintype.sum_empty, add_zero, hcomb]
    apply e1_ext
    simp [e1]; norm_num

private lemma fop2_active_vquasiinvex_zero :
    IsVQuasiinvexAtWRT fop2.feasibleSet
      (fun x (j : ↥(fop2.activeFinset 0)) ↦ (![1, 1] : Fin 2 → ℝ) j.1 * fop2.ineqCon j.1 x)
      0 fop2Eta := by
  rw [isVQuasiinvexAtWRT_iff]
  refine ⟨fun j ↦ ?_, fun _ _ _ ↦ 1, fun _ _ _ ↦ zero_lt_one, fun x _ ξ hξ _ ↦ ?_⟩
  · rcases j with ⟨j, _⟩
    fin_cases j
    · simpa [fop2] using isLocallyLipschitzAt_of_hasStrictFDerivAt_e1 (hasStrictFDerivAt_fop2Con1 0)
    · simpa [fop2] using fop2Con2_isLocallyLipschitzAt_zero
  · have hact : fop2.activeFinset 0 = Finset.univ := by
      ext j; fin_cases j <;> simp [fop2, fop2Con1, fop2Con2]
    have h0_mem : (0 : Fin 2) ∈ fop2.activeFinset 0 := by simp [hact]
    have h1_mem : (1 : Fin 2) ∈ fop2.activeFinset 0 := by simp [hact]
    have hξ0 : ξ ⟨0, h0_mem⟩ = e1 1 := by
      have h := hξ ⟨0, h0_mem⟩
      have hsub : clarkeGradSubdiff (fun y ↦ (![1, 1] : Fin 2 → ℝ) 0 * fop2.ineqCon 0 y) 0 =
          {e1 1} := by
        simpa [fop2] using (hasStrictFDerivAt_fop2Con1 0).clarkeGradSubdiff_eq_singleton
      rwa [hsub, Set.mem_singleton_iff] at h
    have hξ1 : (ξ ⟨1, h1_mem⟩) 0 ∈ Set.Icc (0 : ℝ) 1 := by
      have h := hξ ⟨1, h1_mem⟩
      have hsub : clarkeGradSubdiff (fun y ↦ (![1, 1] : Fin 2 → ℝ) 1 * fop2.ineqCon 1 y) 0 =
          {ζ : E1 | ζ 0 ∈ Set.Icc (0 : ℝ) 1} := by
        simpa [fop2] using clarkeGradSubdiff_fop2Con2_zero
      rwa [hsub, Set.mem_ofPred_eq] at h
    have hsum_eq : (∑ j : ↥(fop2.activeFinset 0), ⟪ξ j, fop2Eta x 0⟫_ℝ) =
        ⟪ξ ⟨0, h0_mem⟩, fop2Eta x 0⟫_ℝ + ⟪ξ ⟨1, h1_mem⟩, fop2Eta x 0⟫_ℝ := by
      rw [Finset.univ_eq_attach]
      have hbij : ∑ j ∈ (fop2.activeFinset 0).attach, ⟪ξ j, fop2Eta x 0⟫_ℝ =
          ∑ j : Fin 2, ⟪ξ ⟨j, by simp [hact]⟩, fop2Eta x 0⟫_ℝ := by
        refine Finset.sum_bij (fun j _ ↦ j.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun b _ ↦ ⟨⟨b, by simp [hact]⟩, Finset.mem_attach _ _,
            rfl⟩) (fun _ _ ↦ rfl)
      rw [hbij, Fin.sum_univ_two]
    rw [hsum_eq, hξ0, inner_fin_one, inner_fin_one, e1_apply_zero]
    simp only [fop2Eta, PiLp.zero_apply, add_zero, e1_apply_zero]
    nlinarith [sq_nonneg (x 0), hξ1.1]

/-- `0` is Geoffrion properly efficient for `VMP_α` of `fop2` at every `α ∈ [0, 1]`. -/
theorem fop2_isGeoffrionProperlyEfficient_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsGeoffrionProperlyEfficient fop2.feasibleSet (vmpAlphaObj fop2.obj α) 0 := by
  have hu : (0 : E1) ∈ fop2.feasibleSet := by rw [fop2_feasibleSet_eq]; simp
  have hlip := fopCommonObj_endpoints_isLLC hα 0
  have hmul_lip (c : ℝ) {g : E1 → ℝ} (hg : IsLocallyLipschitzAt g 0) :
      IsLocallyLipschitzAt (fun y ↦ c * g y) 0 := by
    obtain ⟨K, hK, U, hU, hl⟩ := hg
    exact ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, U, hU, fun y hy z hz ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl y hy z hz) (abs_nonneg c)⟩
  refine kkt_vpseudoinvex_const_weights_isGeoffrionProperlyEfficient (b := ![1, 1]) (η := fop2Eta)
    hu (fop2_satisfiesKKTAt_zero hα)
    (Fin.forall_fin_two.mpr ⟨hmul_lip _ hlip.1, hmul_lip _ hlip.2⟩)
    (Fin.forall_fin_two.mpr ⟨zero_lt_one, zero_lt_one⟩)
    (fun x _ _ _ _ ↦ ?_) fop2_active_vquasiinvex_zero
    (isVQuasiinvexAtWRT_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun _ _ ↦ Fin.elim0,
      fun _ _ i ↦ Fin.elim0 i, fun _ _ _ _ _ ↦ by simp⟩)
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, fop2,
    fopCommonObj_fuzzyLeft _ hα, fopCommonObj_fuzzyRight _ hα]
  have hb0 : fopLogBase 0 = 1 := by simp [fopLogBase_eq_log_add_one]
  rw [hb0]
  nlinarith [one_le_fopLogBase x, trapTwoAL_nonneg hα, trapTwoAR_nonneg hα]

/-- `0` is an `f̃`-nondominated solution of `fop2`. -/
theorem fop2_isFNondominated_zero : fop2.IsFNondominated 0 :=
  isFNondominated_of_forall_isEfficient_vmpAlpha fun _ hα ↦
    (fop2_isGeoffrionProperlyEfficient_zero hα).isEfficient

/-! ### 5. Third Worked FOP: `V`-Invexity and Quasiinvexity (`fop3`) -/

/-- Piecewise-linear nonconvex constraint function `g` of `fop3`. -/
noncomputable def fop3Constraint (x : E1) : ℝ :=
  if x 0 < -1 then x 0 - 1
  else if x 0 ≤ 0 then 0
  else if x 0 ≤ 1 then -x 0
  else x 0 - 2

/-- Definitional evaluation of `fop3Constraint`. -/
theorem fop3Constraint_def (x : E1) :
    fop3Constraint x =
      if x 0 < -1 then x 0 - 1
      else if x 0 ≤ 0 then 0
      else if x 0 ≤ 1 then -x 0
      else x 0 - 2 := by rfl

/-- Third worked FOP: minimize `fopCommonObj` subject to `fop3Constraint x ≤ 0` on `ℝ¹`. -/
noncomputable def fop3 : FuzzyOptProblem 1 1 0 where
  obj := fopCommonObj
  ineqCon := ![fop3Constraint]
  eqCon := Fin.elim0

/-- The feasible set of `fop3` is `{x | x 0 ≤ 2}`. -/
theorem fop3_feasibleSet_eq : fop3.feasibleSet = {x : E1 | x 0 ≤ 2} := by
  ext x
  simp only [FuzzyOptProblem.mem_feasibleSet_iff, FuzzyOptProblem.isFeasible_iff, fop3,
    Fin.forall_fin_one, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
    fop3Constraint, Set.mem_ofPred_eq]
  split_ifs <;> constructor <;> intro h <;> linarith

private lemma fop3Constraint_eventuallyEq_zero :
    fop3Constraint =ᶠ[𝓝 (0 : E1)]
      ((-1 / 2 : ℝ) • (fun y : E1 ↦ |y 0|) + fun y : E1 ↦ (-1 / 2) * y 0) := by
  filter_upwards [Metric.ball_mem_nhds (0 : E1) one_pos] with y hy
  have hy1 : |y 0| < 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_fin_one] using hy
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hy1
  simp only [fop3Constraint, not_lt.mpr hlo.le, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  split_ifs with hy0
  · rw [abs_of_nonpos hy0]; ring
  · rw [abs_of_pos (not_le.mp hy0)]; ring
  · linarith

private lemma fop3Constraint_isLocallyLipschitzAt_zero : IsLocallyLipschitzAt fop3Constraint 0 := by
  refine isLocallyLipschitzAt_congr_nhds fop3Constraint_eventuallyEq_zero.symm ?_
  have h1 : IsLocallyLipschitzAt ((-1 / 2 : ℝ) • fun y : E1 ↦ |y 0|) 0 := by
    have heq : (fun y : E1 ↦ |y 0|) = fun y : E1 ↦ ‖y‖ := funext fun y ↦ (norm_fin_one y).symm
    rw [heq]
    obtain ⟨K, hK, U, hU, hlip⟩ := (isLocallyLipschitzWithAt_norm (0 : E1)).isLocallyLipschitzAt
    exact ⟨(1 / 2) * K, by positivity, U, hU, fun y hy z hz ↦ by
      change |(-1 / 2) * ‖y‖ - (-1 / 2) * ‖z‖| ≤ _
      rw [← mul_sub, abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (by norm_num)⟩
  have h2_strict : HasStrictDerivAt (fun t : ℝ ↦ (-1 / 2) * t) (-1 / 2) 0 := by
    have h := (hasStrictDerivAt_id (0 : ℝ)).const_mul (-1 / 2 : ℝ)
    rwa [mul_one] at h
  exact h1.add (isLocallyLipschitzAt_of_hasStrictFDerivAt_e1
    (hasStrictFDerivAt_comp_coord0 (φ := fun t ↦ (-1 / 2) * t) h2_strict))

/-- At `0`, the Clarke generalized gradient of `fop3Constraint` is `{ξ | ξ 0 ∈ [-1, 0]}`. -/
theorem clarkeGradSubdiff_fop3Constraint_zero :
    clarkeGradSubdiff fop3Constraint 0 = {ξ : E1 | ξ 0 ∈ Set.Icc (-1 : ℝ) 0} := by
  have h2_strict : HasStrictDerivAt (fun t : ℝ ↦ (-1 / 2) * t) (-1 / 2) 0 := by
    have h := (hasStrictDerivAt_id (0 : ℝ)).const_mul (-1 / 2 : ℝ)
    rwa [mul_one] at h
  have hnorm_lip : IsLocallyLipschitzAt (fun y : E1 ↦ |y 0|) 0 := by
    have heq : (fun y : E1 ↦ |y 0|) = fun y : E1 ↦ ‖y‖ := funext fun y ↦ (norm_fin_one y).symm
    rw [heq]; exact (isLocallyLipschitzWithAt_norm 0).isLocallyLipschitzAt
  have h2_fderiv :=
    hasStrictFDerivAt_comp_coord0 (φ := fun t ↦ (-1 / 2) * t) (x := 0) h2_strict
  rw [clarkeGradSubdiff_congr_nhds fop3Constraint_eventuallyEq_zero,
    clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt h2_fderiv,
    clarkeGradSubdiff_smul hnorm_lip, clarkeGradSubdiff_abs_coord0_zero]
  ext ξ
  simp only [Set.mem_add, Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨ζ, ⟨hlo, hhi⟩, rfl⟩, _, rfl, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply_zero]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨(-1 / 2 : ℝ) • e1 (-2 * ξ 0 - 1), ⟨e1 (-2 * ξ 0 - 1), ?_, rfl⟩, e1 (-1 / 2), rfl, ?_⟩
    · simp only [e1_apply_zero]; exact ⟨by linarith, by linarith⟩
    · apply e1_ext; simp [e1]; ring

/-- At `u = 0`, `fop3` satisfies the Clarke KKT conditions with `λ₁ = 1 / 4`, `λ₂ = 3 / 4`, and
`μ = 1` for every `α ∈ [0, 1]`. -/
theorem fop3_satisfiesKKTAt_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    fop3.SatisfiesKKTAt 0 α (1 / 4) (3 / 4) ![1] Fin.elim0 := by
  rw [FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients]
  refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr zero_le_one,
    Fin.forall_fin_one.mpr (by simp [fop3, fop3Constraint]), ?_⟩
  obtain ⟨ξL, hξL, ξR, hξR, hcomb⟩ := exists_obj_subgradients_at_zero hα (v := 1) (by norm_num)
  refine ⟨ξL, hξL, ξR, hξR, fun _ ↦ e1 (-1), fun j _ ↦ ?_, Fin.elim0, fun k ↦ Fin.elim0 k, ?_⟩
  · fin_cases j
    change e1 (-1) ∈ clarkeGradSubdiff fop3Constraint 0
    rw [clarkeGradSubdiff_fop3Constraint_zero]; simp [e1]
  · have hact : fop3.activeFinset 0 = {0} := by
      ext j; fin_cases j; simp [fop3, fop3Constraint]
    rw [hact, Finset.sum_singleton, Fintype.sum_empty, add_zero, hcomb]
    apply e1_ext; simp [e1]

private lemma fop3_vinvex_at_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsVInvexAtWRT fop3.feasibleSet (vmpAlphaObj fop3.obj α) 0 fop1Eta := by
  obtain ⟨hL, hR⟩ := fopCommonObj_invex_at_zero fop3.feasibleSet hα
  rw [isInvexAtWRT_iff] at hL hR
  rw [isVInvexAtWRT_iff]
  refine ⟨Fin.forall_fin_two.mpr
    ⟨by simpa only [fop3, vmpAlphaObj_zero] using hL.1,
      by simpa only [fop3, vmpAlphaObj_one] using hR.1⟩,
    fun _ _ _ ↦ 1, fun _ _ _ ↦ zero_lt_one, fun x hx ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro ξ hξ
    rw [one_mul]
    simpa only [fop3, vmpAlphaObj_zero] using
      hL.2 x hx ξ (by simpa only [fop3, vmpAlphaObj_zero] using hξ)
  · intro ξ hξ
    rw [one_mul]
    simpa only [fop3, vmpAlphaObj_one] using
      hR.2 x hx ξ (by simpa only [fop3, vmpAlphaObj_one] using hξ)

private lemma fop3_quasiinvex_at_zero :
    ∀ j ∈ fop3.activeSet 0, IsQuasiinvexAtWRT fop3.feasibleSet (fop3.ineqCon j) 0 fop1Eta := by
  intro j _
  fin_cases j
  dsimp only
  rw [isQuasiinvexAtWRT_iff]
  refine ⟨fop3Constraint_isLocallyLipschitzAt_zero, fun x _ ξ hξ _ ↦ ?_⟩
  change ξ ∈ clarkeGradSubdiff fop3Constraint 0 at hξ
  rw [clarkeGradSubdiff_fop3Constraint_zero, Set.mem_ofPred_eq] at hξ
  rw [inner_fin_one]
  have hlog : 0 ≤ (fop1Eta x 0) 0 := by
    have h0_eq : ((0 : E1) 0) ^ 2 + |(0 : E1) 0| + 1 = 1 := by simp
    simp only [fop1Eta, e1_apply_zero, h0_eq, Real.log_one, sub_zero]
    exact Real.log_nonneg (by linarith [sq_nonneg (x 0), abs_nonneg (x 0)])
  exact mul_nonpos_of_nonpos_of_nonneg hξ.2 hlog

/-- At every level `α ∈ [0, 1]`, `0` is both Pareto efficient and weakly Pareto efficient for
`VMP_α` of `fop3`. -/
theorem fop3_isEfficient_and_isWeaklyEfficient_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsEfficient fop3.feasibleSet (vmpAlphaObj fop3.obj α) 0 ∧
      IsWeaklyEfficient fop3.feasibleSet (vmpAlphaObj fop3.obj α) 0 := by
  have hu : (0 : E1) ∈ fop3.feasibleSet := by rw [fop3_feasibleSet_eq]; norm_num
  have heff := kkt_vinvex_quasiinvex_isEfficient hu (fop3_satisfiesKKTAt_zero hα)
    (fop3_vinvex_at_zero hα) fop3_quasiinvex_at_zero (fun k ↦ Fin.elim0 k)
  exact ⟨heff, heff.isWeaklyEfficient⟩

/-- `0` is an `f̃`-nondominated solution of `fop3`. -/
theorem fop3_isFNondominated_zero : fop3.IsFNondominated 0 := by
  have hu : (0 : E1) ∈ fop3.feasibleSet := by rw [fop3_feasibleSet_eq]; norm_num
  exact kkt_vinvex_quasiinvex_fNondominated hu (fun _ hα ↦ fop3_vinvex_at_zero hα)
    fop3_quasiinvex_at_zero fun α hα ↦
      ⟨1 / 4, 3 / 4, ![1], Fin.elim0, fop3_satisfiesKKTAt_zero hα, fun k ↦ Fin.elim0 k⟩

end Papers.arxiv_2603_00125
