module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2602_24225.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Asymptotic ORA Optimization, Smoothness, and Unimodal Branch Inverses

First-order asymptotic Orthogonal Resource Allocation (ORA) optimization, global $C^2(\mathbb{R})$
smoothness of $t(v)$, structural optimality properties of optimal splits, and unimodal branch
inverses $V_{R,\theta}^\pm$ of $\mathscr{U}(v)$ from Sections IV and VII of Adeel Mahmood,
*"Weighted Unequal Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.IsFirstOrderOptORASplit`, `exists_isFirstOrderOptORASplit`
* `Papers.arxiv_2602_24225.oraCriticalTheta`, `oraAuxU`, `oraDerivSign`, `oraLayerGainDeriv`,
  `oraLayerGainSecondDeriv`, `contDiff_oraLayerGain`
* `Papers.arxiv_2602_24225.oraActiveCutoff`, `HasORAOptStructure`,
  `IsFirstOrderOptORASplit.hasORAOptStructure`
* `Papers.arxiv_2602_24225.oraPeakV`, `oraMaxU`, `oraUpperBranch`, `oraLowerBranch`

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`): Definition 3
  (`\label{firstorderORAsol}`, lines 1318--1324), Theorem 10
  (`\label{opt_mu_properties_theorem}`, lines 1342--1351), `\label{particularthmORA}`
  (line 1376), $\mathscr{U}(v)$ and $V_{R,\theta}^\pm$ (`\label{ORAequation}`,
  lines 1372--1399), and Section VII (`main.tex:2130--2260`, specifically `2138--2147` and
  `2174--2260`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2602_24225

open Filter Real Set
open scoped BigOperators Topology ContDiff

/-! ### 1. First-order asymptotically optimal ORA resource splits -/

section FirstOrderOpt

/-- First-order asymptotically optimal ORA split maximizing $T(\vec{v})$ on $\Delta^{K-1}$. -/
def IsFirstOrderOptORASplit {K : ℕ} (R θ : ℝ) (d v : Fin K → ℝ) : Prop :=
  v ∈ probSimplex K ∧ IsMaxOn (oraAsympObj R θ d) (probSimplex K) v
theorem isFirstOrderOptORASplit_def {K : ℕ} (R θ : ℝ) (d v : Fin K → ℝ) :
    IsFirstOrderOptORASplit R θ d v =
      (v ∈ probSimplex K ∧ IsMaxOn (oraAsympObj R θ d) (probSimplex K) v) := rfl
@[simp, grind =] theorem isFirstOrderOptORASplit_iff {K : ℕ} (R θ : ℝ) (d v : Fin K → ℝ) :
    IsFirstOrderOptORASplit R θ d v ↔
      v ∈ probSimplex K ∧ IsMaxOn (oraAsympObj R θ d) (probSimplex K) v := Iff.rfl
theorem IsFirstOrderOptORASplit.mem_probSimplex {K : ℕ} {R θ : ℝ} {d v : Fin K → ℝ}
    (hv : IsFirstOrderOptORASplit R θ d v) : v ∈ probSimplex K := hv.1
theorem IsFirstOrderOptORASplit.isMaxOn {K : ℕ} {R θ : ℝ} {d v : Fin K → ℝ}
    (hv : IsFirstOrderOptORASplit R θ d v) : IsMaxOn (oraAsympObj R θ d) (probSimplex K) v := hv.2
/-- Existence of a first-order asymptotically optimal ORA split on $\Delta^{K-1}$ ($K \ge 1$). -/
theorem exists_isFirstOrderOptORASplit {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (d : Fin K → ℝ) : ∃ v : Fin K → ℝ, IsFirstOrderOptORASplit R θ d v :=
  (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK)
    (continuous_oraAsympObj hR hθ d).continuousOn
end FirstOrderOpt

/-! ### 2. Auxiliary functions and $C^2$ calculus of `oraLayerGain` -/
section LayerGainCalculus
/-- Critical SNR-threshold $\theta_c = \frac{2^R - 1}{2^R}\left(\frac{2}{R \ln 2} + 1\right)$. -/
def oraCriticalTheta (R : ℝ) : ℝ :=
  (((2 : ℝ) ^ R - 1) / (2 : ℝ) ^ R) * (2 / (R * Real.log 2) + 1)
theorem oraCriticalTheta_def (R : ℝ) :
    oraCriticalTheta R = (((2 : ℝ) ^ R - 1) / (2 : ℝ) ^ R) * (2 / (R * Real.log 2) + 1) := rfl
theorem oraCriticalTheta_pos {R : ℝ} (hR : 0 < R) : 0 < oraCriticalTheta R := by
  rw [oraCriticalTheta_def]
  have hpow1 : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  have hlog : 0 < R * Real.log 2 := mul_pos hR (Real.log_pos (by norm_num))
  exact mul_pos (div_pos (sub_pos.mpr hpow1) (by linarith)) (by positivity)
/-- Auxiliary function $\mathscr{U}(v) = (2^{R/v} / v^2) t(v)$ on $(0, \infty)$ ($0$ else). -/
def oraAuxU (R θ v : ℝ) : ℝ :=
  if 0 < v then ((2 : ℝ) ^ (R / v) / v ^ 2) *
    Real.exp (-(((2 : ℝ) ^ (R / v) - 1) / ((2 : ℝ) ^ R - 1)) * θ) else 0
theorem oraAuxU_def (R θ v : ℝ) :
    oraAuxU R θ v = if 0 < v then ((2 : ℝ) ^ (R / v) / v ^ 2) *
      Real.exp (-(((2 : ℝ) ^ (R / v) - 1) / ((2 : ℝ) ^ R - 1)) * θ) else 0 := rfl
@[simp, grind =] theorem oraAuxU_of_nonpos {R θ v : ℝ} (hv : v ≤ 0) : oraAuxU R θ v = 0 := by
  rw [oraAuxU_def]; split_ifs <;> [linarith; rfl]
theorem oraAuxU_of_pos {R θ v : ℝ} (hv : 0 < v) :
    oraAuxU R θ v = ((2 : ℝ) ^ (R / v) / v ^ 2) *
      Real.exp (-(((2 : ℝ) ^ (R / v) - 1) / ((2 : ℝ) ^ R - 1)) * θ) := by
  rw [oraAuxU_def]; split_ifs; rfl
theorem oraAuxU_eq_mul_oraLayerGain {R θ v : ℝ} (hv : 0 < v) :
    oraAuxU R θ v = ((2 : ℝ) ^ (R / v) / v ^ 2) * oraLayerGain R θ v := by
  rw [oraAuxU_of_pos hv, oraLayerGain_of_pos hv]
theorem oraAuxU_nonneg (R θ v : ℝ) : 0 ≤ oraAuxU R θ v := by
  rw [oraAuxU_def]; split_ifs with hv
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) (sq_nonneg v)) (Real.exp_pos _).le
  · exact le_rfl
theorem oraAuxU_pos {R θ v : ℝ} (hv : 0 < v) : 0 < oraAuxU R θ v := by
  rw [oraAuxU_of_pos hv]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos two_pos _) (sq_pos_of_pos hv)) (Real.exp_pos _)
theorem oraAuxU_one {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    oraAuxU R θ 1 = (2 : ℝ) ^ R * Real.exp (-θ) := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  rw [oraAuxU_of_pos zero_lt_one]; simp [div_one, div_self hden]
/-- Derivative sign function $N(v) = R \ln 2 (\theta 2^{R/v} / (2^R - 1) - 1) - 2v$. -/
def oraDerivSign (R θ v : ℝ) : ℝ :=
  R * Real.log 2 * (θ * (2 : ℝ) ^ (R / v) / ((2 : ℝ) ^ R - 1) - 1) - 2 * v
theorem oraDerivSign_def (R θ v : ℝ) :
    oraDerivSign R θ v =
      R * Real.log 2 * (θ * (2 : ℝ) ^ (R / v) / ((2 : ℝ) ^ R - 1) - 1) - 2 * v := rfl
/-- First derivative $t'(v)$ of `oraLayerGain` on $\mathbb{R}$ ($0$ for $v \le 0$). -/
def oraLayerGainDeriv (R θ v : ℝ) : ℝ :=
  if 0 < v then (θ * R * Real.log 2 * (2 : ℝ) ^ (R / v) * oraLayerGain R θ v) /
    (((2 : ℝ) ^ R - 1) * v ^ 2) else 0
theorem oraLayerGainDeriv_def (R θ v : ℝ) :
    oraLayerGainDeriv R θ v = if 0 < v then
      (θ * R * Real.log 2 * (2 : ℝ) ^ (R / v) * oraLayerGain R θ v) /
        (((2 : ℝ) ^ R - 1) * v ^ 2) else 0 := rfl
@[simp, grind =] theorem oraLayerGainDeriv_of_nonpos {R θ v : ℝ} (hv : v ≤ 0) :
    oraLayerGainDeriv R θ v = 0 := by rw [oraLayerGainDeriv_def]; split_ifs <;> [linarith; rfl]
theorem oraLayerGainDeriv_of_pos {R θ v : ℝ} (hv : 0 < v) :
    oraLayerGainDeriv R θ v = (θ * R * Real.log 2 * (2 : ℝ) ^ (R / v) * oraLayerGain R θ v) /
      (((2 : ℝ) ^ R - 1) * v ^ 2) := by rw [oraLayerGainDeriv_def]; split_ifs; rfl
theorem oraLayerGainDeriv_eq_mul_oraAuxU (R θ v : ℝ) :
    oraLayerGainDeriv R θ v = (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)) * oraAuxU R θ v := by
  rcases le_or_gt v 0 with hv | hv
  · simp [oraLayerGainDeriv_of_nonpos hv, oraAuxU_of_nonpos hv]
  · rw [oraLayerGainDeriv_of_pos hv, oraAuxU_eq_mul_oraLayerGain hv]
    simp only [div_eq_mul_inv, mul_inv]; ring
theorem oraLayerGainDeriv_pos {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hv : 0 < v) :
    0 < oraLayerGainDeriv R θ v := by
  rw [oraLayerGainDeriv_eq_mul_oraAuxU]
  exact mul_pos (div_pos (mul_pos (mul_pos hθ hR) (Real.log_pos (by norm_num)))
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR))) (oraAuxU_pos hv)
/-- Second derivative $t''(v)$ of `oraLayerGain` on $\mathbb{R}$ ($0$ for $v \le 0$). -/
def oraLayerGainSecondDeriv (R θ v : ℝ) : ℝ :=
  if 0 < v then (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)) *
    ((2 : ℝ) ^ (R / v) * oraLayerGain R θ v / v ^ 4) * oraDerivSign R θ v else 0
theorem oraLayerGainSecondDeriv_def (R θ v : ℝ) :
    oraLayerGainSecondDeriv R θ v = if 0 < v then
      (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)) *
        ((2 : ℝ) ^ (R / v) * oraLayerGain R θ v / v ^ 4) * oraDerivSign R θ v else 0 := rfl
@[simp, grind =] theorem oraLayerGainSecondDeriv_of_nonpos {R θ v : ℝ} (hv : v ≤ 0) :
    oraLayerGainSecondDeriv R θ v = 0 := by
  rw [oraLayerGainSecondDeriv_def]; split_ifs <;> [linarith; rfl]
theorem oraLayerGainSecondDeriv_of_pos {R θ v : ℝ} (hv : 0 < v) :
    oraLayerGainSecondDeriv R θ v = (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)) *
      ((2 : ℝ) ^ (R / v) * oraLayerGain R θ v / v ^ 4) * oraDerivSign R θ v := by
  rw [oraLayerGainSecondDeriv_def]; split_ifs; rfl

private lemma hasDerivAt_rpow_two_div {R v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ (R / y))
      (-(R * Real.log 2 / v ^ 2) * (2 : ℝ) ^ (R / v)) v := by
  rw [show (fun y : ℝ ↦ (2 : ℝ) ^ (R / y)) = fun y : ℝ ↦ Real.exp (Real.log 2 * (R * y⁻¹)) by
    ext y; rw [Real.rpow_def_of_pos two_pos, div_eq_mul_inv]]
  refine ((((hasDerivAt_inv hv.ne').const_mul R).const_mul (Real.log 2)).exp).congr_deriv ?_
  rw [Real.rpow_def_of_pos two_pos, div_eq_mul_inv, div_eq_mul_inv]; ring
private lemma hasDerivAt_oraLayerGain_of_pos {R θ v : ℝ} (hv : 0 < v) :
    HasDerivAt (oraLayerGain R θ) (oraLayerGainDeriv R θ v) v := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(((2 : ℝ) ^ (R / y) - 1) / ((2 : ℝ) ^ R - 1)) * θ)
  have hg : HasDerivAt g (oraLayerGainDeriv R θ v) v := by
    have h1 := ((hasDerivAt_rpow_two_div (R := R) hv).sub_const 1).div_const ((2 : ℝ) ^ R - 1)
    refine ((h1.fun_neg.mul_const θ).exp).congr_deriv ?_
    rw [oraLayerGainDeriv_of_pos hv, oraLayerGain_of_pos hv]; simp only [div_eq_mul_inv, mul_inv]
    ring
  exact hg.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hv) fun y hy ↦ by simp [g, oraLayerGain_of_pos hy])
private lemma hasDerivAt_oraAuxU_of_pos {R θ v : ℝ} (hR : 0 < R) (hv : 0 < v) :
    HasDerivAt (oraAuxU R θ) ((oraAuxU R θ v / v ^ 2) * oraDerivSign R θ v) v := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  have hp := ((hasDerivAt_rpow_two_div (R := R) hv).fun_mul
    ((hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv.ne'))).fun_mul
    (hasDerivAt_oraLayerGain_of_pos (R := R) (θ := θ) hv)
  have heq : (fun y : ℝ ↦ ((2 : ℝ) ^ (R / y) * (y ^ 2)⁻¹) * oraLayerGain R θ y) =ᶠ[𝓝 v]
      oraAuxU R θ := Filter.eventually_of_mem (Ioi_mem_nhds hv) fun y hy ↦ by
    rw [oraAuxU_eq_mul_oraLayerGain hy, div_eq_mul_inv]
  refine (hp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [oraLayerGainDeriv_of_pos hv, oraAuxU_eq_mul_oraLayerGain hv, oraDerivSign_def]
  push_cast; field_simp [hden, hv.ne']; ring
private lemma hasDerivAt_oraLayerGainDeriv_of_pos {R θ v : ℝ} (hR : 0 < R) (hv : 0 < v) :
    HasDerivAt (oraLayerGainDeriv R θ) (oraLayerGainSecondDeriv R θ v) v := by
  rw [funext (oraLayerGainDeriv_eq_mul_oraAuxU R θ)]
  refine ((hasDerivAt_oraAuxU_of_pos (θ := θ) hR hv).const_mul
    (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1))).congr_deriv ?_
  rw [oraLayerGainSecondDeriv_of_pos hv, oraAuxU_eq_mul_oraLayerGain hv]
  simp only [div_eq_mul_inv]; ring
private lemma tendsto_scaled_rpow_atTop {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    Tendsto (fun v : ℝ ↦ (θ / ((2 : ℝ) ^ R - 1)) * (2 : ℝ) ^ (R / v)) (𝓝[>] 0) atTop := by
  have hrpow : Tendsto (fun v : ℝ ↦ (2 : ℝ) ^ (R / v)) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
      ((tendsto_const_mul_atTop_iff_pos tendsto_inv_nhdsGT_zero).mpr hR)).congr fun v ↦ by
        dsimp; rw [div_eq_mul_inv]
  exact (tendsto_const_mul_atTop_iff_pos hrpow).mpr
    (div_pos hθ (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)))
private lemma tendsto_rpow_div_pow_oraLayerGain_nhdsGT_zero {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (m n : ℕ) :
    Tendsto (fun v : ℝ ↦ ((2 : ℝ) ^ (R / v)) ^ m / v ^ n * oraLayerGain R θ v) (𝓝[>] 0) (𝓝 0) := by
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  set c : ℝ := θ / ((2 : ℝ) ^ R - 1); have hc : 0 < c := div_pos hθ hden
  set a : ℝ := R * Real.log 2; have ha : 0 < a := mul_pos hR (Real.log_pos (by norm_num))
  let y : ℝ → ℝ := fun v ↦ c * (2 : ℝ) ^ (R / v)
  let K : ℝ := Real.exp c / (a ^ n * c ^ (m + n))
  have hlim : Tendsto (fun v : ℝ ↦ K * (y v ^ (m + n) * Real.exp (-y v))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + n)).comp
        (tendsto_scaled_rpow_atTop hR hθ)).const_mul K
  refine squeeze_zero'
    (eventually_of_mem self_mem_nhdsWithin fun v hv ↦ mul_nonneg
      (div_nonneg (pow_nonneg (Real.rpow_nonneg zero_le_two _) m)
        (pow_nonneg (le_of_lt hv) n)) (oraLayerGain_nonneg R θ v))
    (eventually_of_mem self_mem_nhdsWithin fun v hv ↦ ?_) hlim
  have hv0 : 0 < v := hv
  have hinv : v⁻¹ ≤ (a * c)⁻¹ * y v := calc
    v⁻¹ = a⁻¹ * (a / v) := by field_simp [ha.ne']
    _ ≤ a⁻¹ * (2 : ℝ) ^ (R / v) := mul_le_mul_of_nonneg_left (by
        rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * (R / v) = a / v by simp [a]; ring]
        linarith [Real.add_one_le_exp (a / v)]) (inv_nonneg.mpr ha.le)
    _ = (a * c)⁻¹ * y v := by simp only [y]; field_simp [ha.ne', hc.ne']
  have hinv_n : (v ^ n)⁻¹ ≤ (a * c)⁻¹ ^ n * y v ^ n := by
    simpa [inv_pow, mul_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hv0.le) hinv n
  have hexp_eq : oraLayerGain R θ v = Real.exp c * Real.exp (-y v) := by
    rw [oraLayerGain_of_pos hv0, ← Real.exp_add]; congr 1; simp only [c, y]
    field_simp [hden.ne']; ring
  rw [hexp_eq, show (2 : ℝ) ^ (R / v) = c⁻¹ * y v by simp only [y]; field_simp [hc.ne'],
    div_eq_mul_inv]
  calc (c⁻¹ * y v) ^ m * (v ^ n)⁻¹ * (Real.exp c * Real.exp (-y v))
      ≤ (c⁻¹ * y v) ^ m * ((a * c)⁻¹ ^ n * y v ^ n) * (Real.exp c * Real.exp (-y v)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_n (by positivity))
          (by positivity)
    _ = K * (y v ^ (m + n) * Real.exp (-y v)) := by
        simp only [K, mul_pow, pow_add, inv_pow]; field_simp [ha.ne', hc.ne']
private lemma tendsto_oraLayerGainSecondDeriv_nhdsGT_zero {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    Tendsto (oraLayerGainSecondDeriv R θ) (𝓝[>] 0) (𝓝 0) := by
  have hden : (2 : ℝ) ^ R - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) hR).ne'
  set α := θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)
  have ht := (((tendsto_rpow_div_pow_oraLayerGain_nhdsGT_zero hR hθ 2 4).const_mul (α ^ 2)).sub
    ((tendsto_rpow_div_pow_oraLayerGain_nhdsGT_zero hR hθ 1 4).const_mul
      (α * (R * Real.log 2)))).sub
    ((tendsto_rpow_div_pow_oraLayerGain_nhdsGT_zero hR hθ 1 3).const_mul (2 * α))
  simp only [mul_zero, sub_zero] at ht
  refine ht.congr' (eventually_of_mem self_mem_nhdsWithin fun v hv ↦ ?_)
  have hv0 : 0 < v := hv
  rw [oraLayerGainSecondDeriv_of_pos hv0, oraDerivSign_def]
  simp only [α]; field_simp [hden, hv0.ne']
private lemma hasDerivAt_zero_and_continuous_of_tendsto_nhdsGT {f f' : ℝ → ℝ}
    (hnonpos : ∀ x ≤ 0, f x = 0) (hf'_nonpos : ∀ x ≤ 0, f' x = 0)
    (hcont0 : ContinuousAt f 0) (hderiv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' (𝓝[>] 0) (𝓝 0)) (hf'_cont_pos : ∀ x > 0, ContinuousAt f' x) :
    HasDerivAt f (f' 0) 0 ∧ Continuous f' := by
  have hf'0 : f' 0 = 0 := hf'_nonpos 0 le_rfl
  have hf'_cont0 : ContinuousAt f' 0 := Metric.continuousAt_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases le_or_gt y 0 with hy0 | hy0 <;>
      [simpa [hf'_nonpos y hy0, hf'0] using hε; simpa [hf'0] using hball hy0 hy]
  refine ⟨?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  · rw [hf'0, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf'_cont0 ε hε
    refine ⟨δ, hδ, fun t ht_ne ht_dist ↦ ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [hnonpos t ht.le, hnonpos 0 le_rfl, hε]
    · exact absurd rfl ht_ne
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht (fun z hz ↦ by
        rcases eq_or_lt_of_le hz.1 with rfl | hz0 <;>
          [exact hcont0.continuousWithinAt; exact (hderiv z hz0).continuousAt.continuousWithinAt])
        fun z hz ↦ hderiv z hz.1
      have hc_dist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        rw [Real.dist_eq, sub_zero, abs_of_pos ht] at ht_dist; exact hc.2.trans ht_dist
      rw [show t⁻¹ • (f (0 + t) - f 0) = f' c by
        rw [zero_add, smul_eq_mul, inv_mul_eq_div]; simpa [sub_zero] using hslope.symm]
      simpa [hf'0] using hball hc_dist
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (hf'_nonpos y hy.le).symm)
    · exact hf'_cont0
    · exact hf'_cont_pos x hx
private lemma hasDerivAt_zero_and_continuous_oraLayerGainDeriv {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    HasDerivAt (oraLayerGain R θ) (oraLayerGainDeriv R θ 0) 0 ∧
      Continuous (oraLayerGainDeriv R θ) := by
  have haux : Tendsto (oraAuxU R θ) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_div_pow_oraLayerGain_nhdsGT_zero hR hθ 1 2).congr' <|
      eventually_of_mem self_mem_nhdsWithin fun _ hv ↦ by
        rw [oraAuxU_eq_mul_oraLayerGain hv, pow_one]
  exact hasDerivAt_zero_and_continuous_of_tendsto_nhdsGT
    (fun _ hx ↦ oraLayerGain_of_nonpos hx) (fun _ hx ↦ oraLayerGainDeriv_of_nonpos hx)
    (continuous_oraLayerGain hR hθ).continuousAt (fun _ hx ↦ hasDerivAt_oraLayerGain_of_pos hx)
    (by rw [funext (oraLayerGainDeriv_eq_mul_oraAuxU R θ)]
        simpa only [mul_zero] using haux.const_mul _)
    (fun _ hx ↦ (hasDerivAt_oraLayerGainDeriv_of_pos hR hx).continuousAt)

theorem continuous_oraLayerGainDeriv {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    Continuous (oraLayerGainDeriv R θ) := (hasDerivAt_zero_and_continuous_oraLayerGainDeriv hR hθ).2
theorem continuous_oraAuxU {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) : Continuous (oraAuxU R θ) := by
  have hc : θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1) ≠ 0 :=
    (div_pos (mul_pos (mul_pos hθ hR) (Real.log_pos (by norm_num)))
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR))).ne'
  rw [show oraAuxU R θ = fun v ↦
    (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1))⁻¹ * oraLayerGainDeriv R θ v by
      ext v; rw [oraLayerGainDeriv_eq_mul_oraAuxU, inv_mul_cancel_left₀ hc]]
  exact continuous_const.mul (continuous_oraLayerGainDeriv hR hθ)

/-- Pointwise first derivative of $t(v)$ across $\mathbb{R}$ (including $v = 0$). -/
theorem hasDerivAt_oraLayerGain {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (v : ℝ) :
    HasDerivAt (oraLayerGain R θ) (oraLayerGainDeriv R θ v) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [oraLayerGainDeriv_of_nonpos hv.le]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hv) fun y hy ↦ by simp [oraLayerGain_of_nonpos hy.le])
  · exact (hasDerivAt_zero_and_continuous_oraLayerGainDeriv hR hθ).1
  · exact hasDerivAt_oraLayerGain_of_pos hv

private lemma hasDerivAt_zero_and_continuous_oraLayerGainSecondDeriv {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) :
    HasDerivAt (oraLayerGainDeriv R θ) (oraLayerGainSecondDeriv R θ 0) 0 ∧
      Continuous (oraLayerGainSecondDeriv R θ) :=
  hasDerivAt_zero_and_continuous_of_tendsto_nhdsGT
    (fun _ hx ↦ oraLayerGainDeriv_of_nonpos hx) (fun _ hx ↦ oraLayerGainSecondDeriv_of_nonpos hx)
    (continuous_oraLayerGainDeriv hR hθ).continuousAt
    (fun _ hx ↦ hasDerivAt_oraLayerGainDeriv_of_pos hR hx)
    (tendsto_oraLayerGainSecondDeriv_nhdsGT_zero hR hθ) fun x hx ↦ by
      let f : ℝ → ℝ := fun y ↦ (θ * R * Real.log 2 / ((2 : ℝ) ^ R - 1)) *
        ((2 : ℝ) ^ (R / y) * oraLayerGain R θ y / y ^ 4) * oraDerivSign R θ y
      have h1 := (hasDerivAt_rpow_two_div (R := R) hx).continuousAt
      have h3 : ContinuousAt (fun y : ℝ ↦ oraDerivSign R θ y) x :=
        (continuousAt_const.mul (((continuousAt_const.mul h1).div_const _).sub
          continuousAt_const)).sub (continuousAt_const.mul continuousAt_id)
      have hf : ContinuousAt f x :=
        (continuousAt_const.mul ((h1.mul (continuous_oraLayerGain hR hθ).continuousAt).div
          (continuousAt_id.pow 4) (pow_ne_zero 4 hx.ne'))).mul h3
      exact hf.congr (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
        simp [f, oraLayerGainSecondDeriv_of_pos hy])

/-- Pointwise second derivative of $t(v)$ across $\mathbb{R}$ (including $v = 0$). -/
theorem hasDerivAt_oraLayerGainDeriv {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (v : ℝ) :
    HasDerivAt (oraLayerGainDeriv R θ) (oraLayerGainSecondDeriv R θ v) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · rw [oraLayerGainSecondDeriv_of_nonpos hv.le]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hv) fun y hy ↦ by
        simp [oraLayerGainDeriv_of_nonpos hy.le])
  · exact (hasDerivAt_zero_and_continuous_oraLayerGainSecondDeriv hR hθ).1
  · exact hasDerivAt_oraLayerGainDeriv_of_pos hR hv
theorem continuous_oraLayerGainSecondDeriv {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    Continuous (oraLayerGainSecondDeriv R θ) :=
  (hasDerivAt_zero_and_continuous_oraLayerGainSecondDeriv hR hθ).2

/-- Global $C^2(\mathbb{R})$ smoothness of the single-layer ORA gain $t(v)$. -/
theorem contDiff_oraLayerGain {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    ContDiff ℝ 2 (oraLayerGain R θ) := by
  have hd1 : deriv (oraLayerGain R θ) = oraLayerGainDeriv R θ :=
    funext fun v ↦ (hasDerivAt_oraLayerGain hR hθ v).deriv
  have hd2 : deriv (oraLayerGainDeriv R θ) = oraLayerGainSecondDeriv R θ :=
    funext fun v ↦ (hasDerivAt_oraLayerGainDeriv hR hθ v).deriv
  have hc1 : ContDiff ℝ 1 (oraLayerGainDeriv R θ) :=
    contDiff_one_iff_deriv.mpr ⟨fun v ↦ (hasDerivAt_oraLayerGainDeriv hR hθ v).differentiableAt,
      hd2 ▸ continuous_oraLayerGainSecondDeriv hR hθ⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun v ↦ (hasDerivAt_oraLayerGain hR hθ v).differentiableAt, by simp, hd1 ▸ hc1⟩

/-- Strict monotonicity of $t(v)$ on $[0, \infty)$. -/
theorem strictMonoOn_oraLayerGain {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    StrictMonoOn (oraLayerGain R θ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_oraLayerGain hR hθ).continuousOn
    fun v hv ↦ ?_
  rw [interior_Ici] at hv; rw [(hasDerivAt_oraLayerGain hR hθ v).deriv]
  exact oraLayerGainDeriv_pos hR hθ hv

end LayerGainCalculus

/-! ### 3. Structural properties of optimal ORA resource splits -/

section OptimalSplitStructure

/-- Largest active layer index $\ell \in \mathrm{Fin}\, K$ with $v_\ell > 0$ (or $0$). -/
def oraActiveCutoff {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) : Fin K :=
  if h : (Finset.univ.filter fun i : Fin K ↦ 0 < v i).Nonempty then
    (Finset.univ.filter fun i : Fin K ↦ 0 < v i).max' h
  else ⟨0, hK⟩
theorem oraActiveCutoff_def {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    oraActiveCutoff hK v = if h : (Finset.univ.filter fun i : Fin K ↦ 0 < v i).Nonempty then
      (Finset.univ.filter fun i : Fin K ↦ 0 < v i).max' h else ⟨0, hK⟩ := rfl
theorem pos_oraActiveCutoff_of_first_pos {K : ℕ} {hK : 0 < K} {v : Fin K → ℝ}
    (hv0 : 0 < v ⟨0, hK⟩) : 0 < v (oraActiveCutoff hK v) := by
  have hne : (Finset.univ.filter fun i : Fin K ↦ 0 < v i).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
  rw [oraActiveCutoff_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
theorem pos_iff_le_oraActiveCutoff {K : ℕ} {hK : 0 < K} {v : Fin K → ℝ}
    (hant : Antitone v) (hv0 : 0 < v ⟨0, hK⟩) (i : Fin K) :
    0 < v i ↔ i ≤ oraActiveCutoff hK v := by
  have hne : (Finset.univ.filter fun j : Fin K ↦ 0 < v j).Nonempty :=
    ⟨⟨0, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
  refine ⟨fun hi ↦ ?_, fun hle ↦ lt_of_lt_of_le (pos_oraActiveCutoff_of_first_pos hv0) (hant hle)⟩
  rw [oraActiveCutoff_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- Bundled structural optimality properties: non-increasing coordinates, $v_1 > 0$, zero-suffix
persistence, and strict decrease across the active prefix $\{0, \dots, \ell\}$. -/
def HasORAOptStructure {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) : Prop :=
  Antitone v ∧ 0 < v ⟨0, hK⟩ ∧ (∀ i : Fin K, 0 < i.1 → (v i = 0 ↔ ∀ j ≥ i, v j = 0)) ∧
    StrictAntiOn v {i : Fin K | i ≤ oraActiveCutoff hK v}
theorem hasORAOptStructure_def {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    HasORAOptStructure hK v =
      (Antitone v ∧ 0 < v ⟨0, hK⟩ ∧ (∀ i : Fin K, 0 < i.1 → (v i = 0 ↔ ∀ j ≥ i, v j = 0)) ∧
        StrictAntiOn v {i : Fin K | i ≤ oraActiveCutoff hK v}) := rfl
@[simp, grind =] theorem hasORAOptStructure_iff {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    HasORAOptStructure hK v ↔
      Antitone v ∧ 0 < v ⟨0, hK⟩ ∧ (∀ i : Fin K, 0 < i.1 → (v i = 0 ↔ ∀ j ≥ i, v j = 0)) ∧
        StrictAntiOn v {i : Fin K | i ≤ oraActiveCutoff hK v} := Iff.rfl

private lemma sum_sub_eq_pair {K : ℕ} {i j : Fin K} (hij : i ≠ j) (f g : Fin K → ℝ)
    (heq : ∀ k : Fin K, k ≠ i → k ≠ j → f k = g k) :
    (∑ k : Fin K, f k) - (∑ k : Fin K, g k) = (f i - g i) + (f j - g j) := by
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin K))) fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [heq k hk.1 hk.2, sub_self], Finset.sum_pair hij]

/-- Non-increasing coordinates $v_1^\star \ge \dots \ge v_K^\star$ at any optimal ORA split. -/
theorem IsFirstOrderOptORASplit.antitone {K : ℕ} {R θ : ℝ} {d v : Fin K → ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d) (hv : IsFirstOrderOptORASplit R θ d v) :
    Antitone v := by
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  intro i j hij; rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
  by_contra hgt; push Not at hgt
  let σ : Fin K ≃ Fin K := Equiv.swap i j; let v' : Fin K → ℝ := fun k ↦ v (σ k)
  have hle : oraAsympObj R θ d v' ≤ oraAsympObj R θ d v := hv.isMaxOn (mem_probSimplex_iff.mpr
    ⟨fun k ↦ hnn (σ k), by simpa [v'] using (Equiv.sum_comp σ v).trans hsum⟩)
  have hdiff : oraAsympObj R θ d v' - oraAsympObj R θ d v =
      (oraLayerGain R θ (v j) - oraLayerGain R θ (v i)) * (d i - d j) := by
    rw [oraAsympObj_def, oraAsympObj_def, sum_sub_eq_pair hlt.ne _ _
      (fun k hki hkj ↦ by simp [v', σ, Equiv.swap_apply_of_ne_of_ne hki hkj])]
    simp only [v', σ, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  linarith [mul_pos (sub_pos.mpr (strictMonoOn_oraLayerGain hR hθ (hnn i) (hnn j) hgt))
    (sub_pos.mpr (hd.strictAnti hlt))]

/-- Strict positivity $v_1^\star > 0$ of the first layer at any optimal ORA split ($K \ge 1$). -/
theorem IsFirstOrderOptORASplit.first_pos {K : ℕ} (hK : 0 < K) {R θ : ℝ} {d v : Fin K → ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d) (hv : IsFirstOrderOptORASplit R θ d v) :
    0 < v ⟨0, hK⟩ := by
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  have hant := hv.antitone hR hθ hd
  by_contra hle; push Not at hle
  have hall : ∀ i : Fin K, v i = 0 := fun i ↦
    le_antisymm ((hant (Fin.le_def.mpr (Nat.zero_le i.1))).trans hle) (hnn i)
  linarith [show ∑ i : Fin K, v i = 0 from Finset.sum_eq_zero fun i _ ↦ hall i]

/-- Zero-suffix persistence $v_i^\star = 0 \iff \forall j \ge i,\, v_j^\star = 0$. -/
theorem IsFirstOrderOptORASplit.eq_zero_iff_forall_ge {K : ℕ} {R θ : ℝ} {d v : Fin K → ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d) (hv : IsFirstOrderOptORASplit R θ d v)
    (i : Fin K) : v i = 0 ↔ ∀ j ≥ i, v j = 0 := by
  obtain ⟨hnn, _⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  have hant := hv.antitone hR hθ hd
  exact ⟨fun hi j hij ↦ le_antisymm ((hant hij).trans_eq hi) (hnn j), fun h ↦ h i le_rfl⟩

/-- Strict decrease across active layers ($i < j$ and $v_j^\star > 0 \implies v_j^\star <
v_i^\star$). -/
theorem IsFirstOrderOptORASplit.strictAntiOn_pos {K : ℕ} {R θ : ℝ} {d v : Fin K → ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d) (hv : IsFirstOrderOptORASplit R θ d v) :
    StrictAntiOn v {i : Fin K | 0 < v i} := by
  obtain ⟨hnn, hsum⟩ := mem_probSimplex_iff.mp hv.mem_probSimplex
  have hant := hv.antitone hR hθ hd
  intro i _ j hj hlt
  refine lt_of_le_of_ne (hant hlt.le) fun heq ↦ ?_
  set w : ℝ := v i; have hw : 0 < w := heq ▸ hj
  let vPert : ℝ → Fin K → ℝ := fun δ k ↦ if k = i then w + δ else if k = j then w - δ else v k
  have hvPert_mem : ∀ δ ∈ Ioc 0 w, vPert δ ∈ probSimplex K := fun δ hδ ↦ by
    refine mem_probSimplex_iff.mpr ⟨fun k ↦ ?_, ?_⟩
    · dsimp only [vPert]; split_ifs <;> [linarith [hδ.1]; linarith [hδ.2]; exact hnn k]
    · have hs := sum_sub_eq_pair hlt.ne (vPert δ) v fun k hki hkj ↦ by simp [vPert, hki, hkj]
      simp only [vPert, ↓reduceIte, hlt.ne.symm, w] at hs; linarith [heq]
  let φ : ℝ → ℝ := fun δ ↦ oraAsympObj R θ d (vPert δ)
  have hφ0 : φ 0 = oraAsympObj R θ d v := congr_arg (oraAsympObj R θ d) <| funext fun k ↦ by
    dsimp only [vPert]; split_ifs with hki hkj <;> [subst hki; subst hkj; rfl] <;> simp [w, heq]
  have hφ_eq : φ =ᶠ[𝓝 0] fun δ ↦
      (φ 0 + (oraLayerGain R θ (w + δ) * d i + oraLayerGain R θ (w - δ) * d j)) -
        (oraLayerGain R θ w * d i + oraLayerGain R θ w * d j) :=
    Eventually.of_forall fun δ ↦ by
      have hs : φ δ - φ 0 =
          (oraLayerGain R θ (vPert δ i) * d i - oraLayerGain R θ (vPert 0 i) * d i) +
            (oraLayerGain R θ (vPert δ j) * d j - oraLayerGain R θ (vPert 0 j) * d j) :=
        sum_sub_eq_pair hlt.ne _ _ fun k hki hkj ↦ by simp [vPert, hki, hkj]
      rw [show vPert δ i = w + δ by simp [vPert], show vPert 0 i = w by simp [vPert],
        show vPert δ j = w - δ by simp [vPert, hlt.ne.symm],
        show vPert 0 j = w by simp [vPert, hlt.ne.symm]] at hs; linarith
  have h1 : HasDerivAt (fun δ : ℝ ↦ oraLayerGain R θ (w + δ)) (oraLayerGainDeriv R θ w) 0 := by
    have hc := (hasDerivAt_oraLayerGain hR hθ (w + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add w)
    rw [add_zero, mul_one] at hc; exact hc
  have h2 : HasDerivAt (fun δ : ℝ ↦ oraLayerGain R θ (w - δ)) (-oraLayerGainDeriv R θ w) 0 := by
    have hc := (hasDerivAt_oraLayerGain hR hθ (w - 0)).comp (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) w).fun_sub (hasDerivAt_id (0 : ℝ)))
    rw [sub_zero, zero_sub, mul_neg_one] at hc; exact hc
  have hderiv : HasDerivAt φ ((d i - d j) * oraLayerGainDeriv R θ w) 0 :=
    (((((h1.mul_const (d i)).fun_add (h2.mul_const (d j))).const_add (φ 0)).sub_const
      _).congr_of_eventuallyEq hφ_eq).congr_deriv (by ring)
  have hpos_deriv : 0 < (d i - d j) * oraLayerGainDeriv R θ w :=
    mul_pos (sub_pos.mpr (hd.strictAnti hlt)) (oraLayerGainDeriv_pos hR hθ hw)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ h ↦ ne_of_gt h : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
  obtain ⟨δ, ⟨hδ_slope, hδ_lt⟩, hδ_pos⟩ :=
    ((hslope.eventually (Ioi_mem_nhds hpos_deriv)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hw))).and self_mem_nhdsWithin |>.exists
  have hδ_pos' : 0 < δ := hδ_pos
  rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hδ_pos'] at hδ_slope
  linarith [show φ δ ≤ oraAsympObj R θ d v from hv.isMaxOn (hvPert_mem δ ⟨hδ_pos', hδ_lt.le⟩), hφ0]
theorem IsFirstOrderOptORASplit.strictAntiOn_oraActiveCutoff {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    {d v : Fin K → ℝ} (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d)
    (hv : IsFirstOrderOptORASplit R θ d v) :
    StrictAntiOn v {i : Fin K | i ≤ oraActiveCutoff hK v} :=
  (hv.strictAntiOn_pos hR hθ hd).mono fun i hi ↦
    (pos_iff_le_oraActiveCutoff (hv.antitone hR hθ hd) (hv.first_pos hK hR hθ hd) i).mpr hi
/-- Complete structural optimality theorem for first-order optimal ORA splits. -/
theorem IsFirstOrderOptORASplit.hasORAOptStructure {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    {d v : Fin K → ℝ} (hR : 0 < R) (hθ : 0 < θ) (hd : IsImportanceVec d)
    (hv : IsFirstOrderOptORASplit R θ d v) : HasORAOptStructure hK v :=
  ⟨hv.antitone hR hθ hd, hv.first_pos hK hR hθ hd,
    fun i _ ↦ hv.eq_zero_iff_forall_ge hR hθ hd i,
    hv.strictAntiOn_oraActiveCutoff hK hR hθ hd⟩
end OptimalSplitStructure

/-! ### 4. Unimodality of $\mathscr{U}(v)$, peak $v_{\mathrm{int}}^*$, and branch inverses -/
section UnimodalAndBranches
theorem strictAntiOn_oraDerivSign {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    StrictAntiOn (oraDerivSign R θ) (Ioi 0) := by
  intro a ha b _ hab
  have hrpow : (2 : ℝ) ^ (R / b) < (2 : ℝ) ^ (R / a) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_left hR ha hab)
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hlog : 0 < R * Real.log 2 := mul_pos hR (Real.log_pos (by norm_num))
  have h1 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hrpow hθ) hden
  rw [oraDerivSign_def, oraDerivSign_def]
  nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right h1 1) hlog]
theorem continuousOn_oraDerivSign (R θ : ℝ) : ContinuousOn (oraDerivSign R θ) (Ioi 0) :=
  fun _ hv ↦ ((continuousAt_const.mul
    (((continuousAt_const.mul (hasDerivAt_rpow_two_div hv).continuousAt).div_const _).sub
      continuousAt_const)).sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
theorem tendsto_oraDerivSign_nhdsGT_zero {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    Tendsto (oraDerivSign R θ) (𝓝[>] 0) atTop := by
  have ha : 0 < R * Real.log 2 := mul_pos hR (Real.log_pos (by norm_num))
  have hy : Tendsto (fun v : ℝ ↦ θ * (2 : ℝ) ^ (R / v) / ((2 : ℝ) ^ R - 1) - 1) (𝓝[>] 0) atTop :=
    ((tendsto_scaled_rpow_atTop hR hθ).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun v ↦ by ring
  have h2 : Tendsto (fun v : ℝ ↦ -(2 * v)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ ↦ -(2 * v)) := (continuous_const.mul continuous_id).neg
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (((tendsto_const_mul_atTop_iff_pos hy).mpr ha).atTop_add h2).congr
    fun v ↦ by dsimp [oraDerivSign_def]; ring
theorem oraDerivSign_one_nonneg_iff {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    0 ≤ oraDerivSign R θ 1 ↔ oraCriticalTheta R ≤ θ := by
  have hpow1 : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow (by norm_num) hR
  have hpow0 : 0 < (2 : ℝ) ^ R := by linarith
  have hden : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr hpow1
  have ha : 0 < R * Real.log 2 := mul_pos hR (Real.log_pos (by norm_num))
  rw [oraDerivSign_def, oraCriticalTheta_def, div_one,
    show R * Real.log 2 * (θ * (2 : ℝ) ^ R / ((2 : ℝ) ^ R - 1) - 1) - 2 * 1 =
      (R * Real.log 2 * θ * (2 : ℝ) ^ R - (2 + R * Real.log 2) * ((2 : ℝ) ^ R - 1)) /
        ((2 : ℝ) ^ R - 1) by field_simp [hden.ne']; ring,
    show (((2 : ℝ) ^ R - 1) / (2 : ℝ) ^ R) * (2 / (R * Real.log 2) + 1) =
      (2 + R * Real.log 2) * ((2 : ℝ) ^ R - 1) / (R * Real.log 2 * (2 : ℝ) ^ R) by
        field_simp [hpow0.ne', ha.ne'],
    div_nonneg_iff, div_le_iff₀ (mul_pos ha hpow0)]
  exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
    fun h ↦ Or.inl ⟨by linarith, hden.le⟩⟩
theorem exists_oraDerivSign_eq_zero {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) : ∃ v ∈ Ioo 0 1, oraDerivSign R θ v = 0 := by
  have h1_neg : oraDerivSign R θ 1 < 0 := by
    rwa [← not_le, oraDerivSign_one_nonneg_iff hR, not_le]
  obtain ⟨v₀, ⟨hv₀_gt, hv₀_lt1⟩, hv₀_pos⟩ :=
    (((tendsto_oraDerivSign_nhdsGT_zero hR hθ).eventually (eventually_gt_atTop 0)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))).and self_mem_nhdsWithin |>.exists
  have hv₀_pos' : 0 < v₀ := hv₀_pos; have hv₀_lt1' : v₀ < 1 := hv₀_lt1
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' hv₀_lt1'.le
    ((continuousOn_oraDerivSign R θ).mono fun _ hx ↦ lt_of_lt_of_le hv₀_pos' hx.1)
    ⟨h1_neg.le, hv₀_gt.le⟩
  exact ⟨v, ⟨lt_of_lt_of_le hv₀_pos' hv_mem.1, lt_of_le_of_ne hv_mem.2 fun h ↦ by
    subst h; linarith⟩, hv_eq⟩

/-- Peak location $v_{\mathrm{int}}^* \in (0, 1]$ of $\mathscr{U}(v)$ on $[0, 1]$. -/
def oraPeakV (R θ : ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < θ ∧ θ < oraCriticalTheta R then
    (exists_oraDerivSign_eq_zero h.1 h.2.1 h.2.2).choose
  else 1
theorem oraPeakV_of_ge_oraCriticalTheta {R θ : ℝ} (hθc : oraCriticalTheta R ≤ θ) :
    oraPeakV R θ = 1 := by rw [oraPeakV]; split_ifs with h <;> [linarith [h.2.2]; rfl]
theorem oraPeakV_mem_Ioo {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθc : θ < oraCriticalTheta R) :
    oraPeakV R θ ∈ Ioo 0 1 := by
  rw [oraPeakV, dite_eq_left_of_eq_true (eq_true ⟨hR, hθ, hθc⟩)]
  exact (exists_oraDerivSign_eq_zero hR hθ hθc).choose_spec.1
theorem oraDerivSign_oraPeakV {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) : oraDerivSign R θ (oraPeakV R θ) = 0 := by
  rw [oraPeakV, dite_eq_left_of_eq_true (eq_true ⟨hR, hθ, hθc⟩)]
  exact (exists_oraDerivSign_eq_zero hR hθ hθc).choose_spec.2
theorem oraPeakV_pos (R θ : ℝ) : 0 < oraPeakV R θ := by
  rw [oraPeakV]; split_ifs with h
  · exact (exists_oraDerivSign_eq_zero h.1 h.2.1 h.2.2).choose_spec.1.1
  · exact zero_lt_one
theorem oraPeakV_le_one (R θ : ℝ) : oraPeakV R θ ≤ 1 := by
  rw [oraPeakV]; split_ifs with h
  · exact (exists_oraDerivSign_eq_zero h.1 h.2.1 h.2.2).choose_spec.1.2.le
  · exact le_rfl
theorem oraDerivSign_eq_zero_iff {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) (hv : 0 < v) :
    oraDerivSign R θ v = 0 ↔ v = oraPeakV R θ :=
  ⟨fun h0 ↦ (strictAntiOn_oraDerivSign hR hθ).injOn hv (oraPeakV_pos R θ)
    (h0.trans (oraDerivSign_oraPeakV hR hθ hθc).symm),
    fun h ↦ h ▸ oraDerivSign_oraPeakV hR hθ hθc⟩
theorem oraDerivSign_pos_of_lt_oraPeakV {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hv : 0 < v) (hlt : v < oraPeakV R θ) : 0 < oraDerivSign R θ v := by
  rcases lt_or_ge θ (oraCriticalTheta R) with hθc | hθc
  · exact oraDerivSign_oraPeakV hR hθ hθc ▸
      strictAntiOn_oraDerivSign hR hθ hv (oraPeakV_pos R θ) hlt
  · rw [oraPeakV_of_ge_oraCriticalTheta hθc] at hlt
    exact lt_of_le_of_lt ((oraDerivSign_one_nonneg_iff hR θ).mpr hθc)
      (strictAntiOn_oraDerivSign hR hθ hv zero_lt_one hlt)
theorem oraDerivSign_neg_of_oraPeakV_lt {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) (hlt : oraPeakV R θ < v) : oraDerivSign R θ v < 0 :=
  oraDerivSign_oraPeakV hR hθ hθc ▸
    strictAntiOn_oraDerivSign hR hθ (oraPeakV_pos R θ) (lt_trans (oraPeakV_pos R θ) hlt) hlt

/-- Strict negativity $t''(v) < 0$ for all $v > v_{\mathrm{int}}^*$ when $0 < \theta < \theta_c$. -/
theorem oraLayerGainSecondDeriv_neg_of_oraPeakV_lt {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) (hlt : oraPeakV R θ < v) :
    oraLayerGainSecondDeriv R θ v < 0 := by
  have hv : 0 < v := lt_trans (oraPeakV_pos R θ) hlt
  have hgain : 0 < oraLayerGain R θ v := by rw [oraLayerGain_of_pos hv]; positivity
  rw [oraLayerGainSecondDeriv_of_pos hv]
  exact mul_neg_of_pos_of_neg
    (mul_pos (div_pos (mul_pos (mul_pos hθ hR) (Real.log_pos (by norm_num)))
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)))
      (div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hgain) (pow_pos hv 4)))
    (oraDerivSign_neg_of_oraPeakV_lt hR hθ hθc hlt)
theorem oraLayerGainSecondDeriv_nonpos_of_oraPeakV_le {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) (hle : oraPeakV R θ ≤ v) :
    oraLayerGainSecondDeriv R θ v ≤ 0 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [oraLayerGainSecondDeriv_of_pos (oraPeakV_pos R θ), oraDerivSign_oraPeakV hR hθ hθc,
      mul_zero]
  · exact (oraLayerGainSecondDeriv_neg_of_oraPeakV_lt hR hθ hθc hlt).le
theorem strictMonoOn_oraAuxU_Icc_oraPeakV {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    StrictMonoOn (oraAuxU R θ) (Icc 0 (oraPeakV R θ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (oraPeakV R θ))
    (continuous_oraAuxU hR hθ).continuousOn fun v hv ↦ ?_
  rw [interior_Icc] at hv; rw [(hasDerivAt_oraAuxU_of_pos (θ := θ) hR hv.1).deriv]
  exact mul_pos (div_pos (oraAuxU_pos hv.1) (sq_pos_of_pos hv.1))
    (oraDerivSign_pos_of_lt_oraPeakV hR hθ hv.1 hv.2)
theorem strictMonoOn_oraAuxU_Icc_of_ge_oraCriticalTheta {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : oraCriticalTheta R ≤ θ) : StrictMonoOn (oraAuxU R θ) (Icc 0 1) := by
  simpa [oraPeakV_of_ge_oraCriticalTheta hθc] using strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ
theorem strictAntiOn_oraAuxU_oraPeakV_Icc {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    StrictAntiOn (oraAuxU R θ) (Icc (oraPeakV R θ) 1) := by
  rcases lt_or_ge θ (oraCriticalTheta R) with hθc | hθc
  · refine strictAntiOn_of_deriv_neg (convex_Icc (oraPeakV R θ) 1)
      (continuous_oraAuxU hR hθ).continuousOn fun v hv ↦ ?_
    rw [interior_Icc] at hv; have hv_pos : 0 < v := lt_trans (oraPeakV_pos R θ) hv.1
    rw [(hasDerivAt_oraAuxU_of_pos (θ := θ) hR hv_pos).deriv]
    exact mul_neg_of_pos_of_neg (div_pos (oraAuxU_pos hv_pos) (sq_pos_of_pos hv_pos))
      (oraDerivSign_neg_of_oraPeakV_lt hR hθ hθc hv.1)
  · rw [oraPeakV_of_ge_oraCriticalTheta hθc, Icc_self]; intro x hx y hy hxy
    rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy] at hxy; exact absurd hxy (lt_irrefl _)

/-- Maximum value $M_{\mathrm{int}}^* = \sup_{v \in [0, 1]} \mathscr{U}(v)$. -/
def oraMaxU (R θ : ℝ) : ℝ := sSup (oraAuxU R θ '' Icc 0 1)
theorem oraMaxU_def (R θ : ℝ) : oraMaxU R θ = sSup (oraAuxU R θ '' Icc 0 1) := rfl
private lemma oraAuxU_le_oraAuxU_oraPeakV {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hv : v ∈ Icc 0 1) : oraAuxU R θ v ≤ oraAuxU R θ (oraPeakV R θ) := by
  rcases le_or_gt v (oraPeakV R θ) with hle | hgt
  · exact (strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ).monotoneOn
      ⟨hv.1, hle⟩ ⟨(oraPeakV_pos R θ).le, le_rfl⟩ hle
  · exact (strictAntiOn_oraAuxU_oraPeakV_Icc hR hθ).antitoneOn
      ⟨le_rfl, oraPeakV_le_one R θ⟩ ⟨hgt.le, hv.2⟩ hgt.le
theorem oraMaxU_eq_oraAuxU_oraPeakV {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    oraMaxU R θ = oraAuxU R θ (oraPeakV R θ) :=
  IsGreatest.csSup_eq ⟨⟨oraPeakV R θ, ⟨(oraPeakV_pos R θ).le, oraPeakV_le_one R θ⟩, rfl⟩,
    by rintro _ ⟨v, hv, rfl⟩; exact oraAuxU_le_oraAuxU_oraPeakV hR hθ hv⟩
theorem oraAuxU_le_oraMaxU {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hv : v ∈ Icc 0 1) :
    oraAuxU R θ v ≤ oraMaxU R θ :=
  oraMaxU_eq_oraAuxU_oraPeakV hR hθ ▸ oraAuxU_le_oraAuxU_oraPeakV hR hθ hv
theorem oraMaxU_pos {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) : 0 < oraMaxU R θ :=
  oraMaxU_eq_oraAuxU_oraPeakV hR hθ ▸ oraAuxU_pos (oraPeakV_pos R θ)
theorem two_rpow_mul_exp_neg_le_oraMaxU {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    (2 : ℝ) ^ R * Real.exp (-θ) ≤ oraMaxU R θ :=
  oraAuxU_one hR θ ▸ oraAuxU_le_oraMaxU hR hθ ⟨zero_le_one, le_rfl⟩
theorem oraMaxU_eq_of_ge_oraCriticalTheta {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : oraCriticalTheta R ≤ θ) : oraMaxU R θ = (2 : ℝ) ^ R * Real.exp (-θ) := by
  rw [oraMaxU_eq_oraAuxU_oraPeakV hR hθ, oraPeakV_of_ge_oraCriticalTheta hθc, oraAuxU_one hR θ]
theorem two_rpow_mul_exp_neg_lt_oraMaxU {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθc : θ < oraCriticalTheta R) : (2 : ℝ) ^ R * Real.exp (-θ) < oraMaxU R θ := by
  rw [oraMaxU_eq_oraAuxU_oraPeakV hR hθ, ← oraAuxU_one hR θ]
  have hp := oraPeakV_mem_Ioo hR hθ hθc
  exact strictAntiOn_oraAuxU_oraPeakV_Icc hR hθ ⟨le_rfl, hp.2.le⟩ ⟨hp.2.le, le_rfl⟩ hp.2
theorem exists_oraUpperBranch {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :
    ∃ v ∈ Icc (oraPeakV R θ) 1, oraAuxU R θ v = C :=
  intermediate_value_Icc' (oraPeakV_le_one R θ) (continuous_oraAuxU hR hθ).continuousOn
    ⟨by rw [oraAuxU_one hR θ]; exact hC.1, by rw [← oraMaxU_eq_oraAuxU_oraPeakV hR hθ]; exact hC.2⟩
theorem exists_oraLowerBranch {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc 0 (oraMaxU R θ)) :
    ∃ v ∈ Icc 0 (oraPeakV R θ), oraAuxU R θ v = C :=
  intermediate_value_Icc (oraPeakV_pos R θ).le (continuous_oraAuxU hR hθ).continuousOn
    ⟨by rw [oraAuxU_of_nonpos le_rfl]; exact hC.1,
      by rw [← oraMaxU_eq_oraAuxU_oraPeakV hR hθ]; exact hC.2⟩

/-- Upper branch inverse $V_{R,\theta}^+(C)$ on $[v_{\mathrm{int}}^*, 1]$ solving
$\mathscr{U}(v) = C$. -/
def oraUpperBranch (R θ C : ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < θ ∧ C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ) then
    (exists_oraUpperBranch h.1 h.2.1 h.2.2).choose
  else 1

/-- Lower branch inverse $V_{R,\theta}^-(C)$ on $[0, v_{\mathrm{int}}^*]$ solving
$\mathscr{U}(v) = C$. -/
def oraLowerBranch (R θ C : ℝ) : ℝ :=
  if h : 0 < R ∧ 0 < θ ∧ C ∈ Icc 0 (oraMaxU R θ) then
    (exists_oraLowerBranch h.1 h.2.1 h.2.2).choose
  else 0
theorem oraUpperBranch_mem_Icc {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :
    oraUpperBranch R θ C ∈ Icc (oraPeakV R θ) 1 := by
  rw [oraUpperBranch, dite_eq_left_of_eq_true (eq_true ⟨hR, hθ, hC⟩)]
  exact (exists_oraUpperBranch hR hθ hC).choose_spec.1
theorem oraAuxU_oraUpperBranch {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :
    oraAuxU R θ (oraUpperBranch R θ C) = C := by
  rw [oraUpperBranch, dite_eq_left_of_eq_true (eq_true ⟨hR, hθ, hC⟩)]
  exact (exists_oraUpperBranch hR hθ hC).choose_spec.2
theorem oraLowerBranch_mem_Icc_of_nonneg {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc 0 (oraMaxU R θ)) : oraLowerBranch R θ C ∈ Icc 0 (oraPeakV R θ) := by
  rw [oraLowerBranch, dite_eq_left_of_eq_true (eq_true ⟨hR, hθ, hC⟩)]
  exact (exists_oraLowerBranch hR hθ hC).choose_spec.1
theorem oraAuxU_oraLowerBranch_of_nonneg {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc 0 (oraMaxU R θ)) : oraAuxU R θ (oraLowerBranch R θ C) = C := by
  rw [oraLowerBranch, dite_eq_left_of_eq_true (eq_true ⟨hR, hθ, hC⟩)]
  exact (exists_oraLowerBranch hR hθ hC).choose_spec.2
theorem oraLowerBranch_mem_Icc {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :
    oraLowerBranch R θ C ∈ Icc 0 (oraPeakV R θ) :=
  oraLowerBranch_mem_Icc_of_nonneg hR hθ ⟨le_trans (by positivity) hC.1, hC.2⟩
theorem oraAuxU_oraLowerBranch {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :
    oraAuxU R θ (oraLowerBranch R θ C) = C :=
  oraAuxU_oraLowerBranch_of_nonneg hR hθ ⟨le_trans (by positivity) hC.1, hC.2⟩
theorem oraLowerBranch_pos_of_pos {R θ C : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC0 : 0 < C) (hC : C ≤ oraMaxU R θ) : 0 < oraLowerBranch R θ C := by
  refine lt_of_le_of_ne (oraLowerBranch_mem_Icc_of_nonneg hR hθ ⟨hC0.le, hC⟩).1 fun h0 ↦ ?_
  have := oraAuxU_oraLowerBranch_of_nonneg hR hθ ⟨hC0.le, hC⟩
  rw [← h0, oraAuxU_of_nonpos le_rfl] at this; linarith
theorem oraUpperBranch_oraAuxU {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hv : v ∈ Icc (oraPeakV R θ) 1) : oraUpperBranch R θ (oraAuxU R θ v) = v := by
  have hC : oraAuxU R θ v ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ) :=
    ⟨oraAuxU_one hR θ ▸ (strictAntiOn_oraAuxU_oraPeakV_Icc hR hθ).antitoneOn hv
      ⟨oraPeakV_le_one R θ, le_rfl⟩ hv.2,
      oraAuxU_le_oraMaxU hR hθ ⟨le_trans (oraPeakV_pos R θ).le hv.1, hv.2⟩⟩
  exact (strictAntiOn_oraAuxU_oraPeakV_Icc hR hθ).injOn
    (oraUpperBranch_mem_Icc hR hθ hC) hv (oraAuxU_oraUpperBranch hR hθ hC)
theorem oraLowerBranch_oraAuxU {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hv : v ∈ Icc 0 (oraPeakV R θ)) : oraLowerBranch R θ (oraAuxU R θ v) = v := by
  have hC : oraAuxU R θ v ∈ Icc 0 (oraMaxU R θ) :=
    ⟨oraAuxU_nonneg R θ v, oraAuxU_le_oraMaxU hR hθ ⟨hv.1, le_trans hv.2 (oraPeakV_le_one R θ)⟩⟩
  exact (strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ).injOn
    (oraLowerBranch_mem_Icc_of_nonneg hR hθ hC) hv (oraAuxU_oraLowerBranch_of_nonneg hR hθ hC)
@[simp] theorem oraUpperBranch_two_rpow_mul_exp_neg {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    oraUpperBranch R θ ((2 : ℝ) ^ R * Real.exp (-θ)) = 1 := by
  simpa [oraAuxU_one hR θ] using oraUpperBranch_oraAuxU hR hθ ⟨oraPeakV_le_one R θ, le_rfl⟩
@[simp] theorem oraUpperBranch_oraMaxU {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    oraUpperBranch R θ (oraMaxU R θ) = oraPeakV R θ := by
  simpa [oraMaxU_eq_oraAuxU_oraPeakV hR hθ] using
    oraUpperBranch_oraAuxU hR hθ ⟨le_rfl, oraPeakV_le_one R θ⟩
@[simp] theorem oraLowerBranch_oraMaxU {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    oraLowerBranch R θ (oraMaxU R θ) = oraPeakV R θ := by
  simpa [oraMaxU_eq_oraAuxU_oraPeakV hR hθ] using
    oraLowerBranch_oraAuxU hR hθ ⟨(oraPeakV_pos R θ).le, le_rfl⟩

/-- Exact two-branch characterization of $v \in (0, 1]$ solving $\mathscr{U}(v) = C$. -/
theorem oraAuxU_eq_iff_eq_oraUpperBranch_or_oraLowerBranch {R θ C v : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hC : C ∈ Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) (hv : v ∈ Ioc 0 1) :
    oraAuxU R θ v = C ↔ v = oraUpperBranch R θ C ∨ v = oraLowerBranch R θ C := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases le_or_gt (oraPeakV R θ) v with hge | hlt
    · exact Or.inl (heq ▸ (oraUpperBranch_oraAuxU hR hθ ⟨hge, hv.2⟩).symm)
    · exact Or.inr (heq ▸ (oraLowerBranch_oraAuxU hR hθ ⟨hv.1.le, hlt.le⟩).symm)
  · rintro (rfl | rfl) <;> [exact oraAuxU_oraUpperBranch hR hθ hC;
      exact oraAuxU_oraLowerBranch hR hθ hC]
theorem strictAntiOn_oraUpperBranch {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    StrictAntiOn (oraUpperBranch R θ) (Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) := by
  intro C₁ hC₁ C₂ hC₂ hlt; by_contra hle; push Not at hle
  have h := (strictAntiOn_oraAuxU_oraPeakV_Icc hR hθ).antitoneOn
    (oraUpperBranch_mem_Icc hR hθ hC₁) (oraUpperBranch_mem_Icc hR hθ hC₂) hle
  rw [oraAuxU_oraUpperBranch hR hθ hC₁, oraAuxU_oraUpperBranch hR hθ hC₂] at h; linarith
theorem strictMonoOn_oraLowerBranch {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    StrictMonoOn (oraLowerBranch R θ) (Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) := by
  intro C₁ hC₁ C₂ hC₂ hlt; by_contra hle; push Not at hle
  have h := (strictMonoOn_oraAuxU_Icc_oraPeakV hR hθ).monotoneOn
    (oraLowerBranch_mem_Icc hR hθ hC₂) (oraLowerBranch_mem_Icc hR hθ hC₁) hle
  rw [oraAuxU_oraLowerBranch hR hθ hC₁, oraAuxU_oraLowerBranch hR hθ hC₂] at h; linarith
private lemma continuousOn_of_compact_inv {K L : Set ℝ} {f g : ℝ → ℝ}
    (hK : IsCompact K) (hf_cont : ContinuousOn f K) (hg_maps : MapsTo g L K)
    (hfg : ∀ y ∈ L, f (g y) = y) (hgf : ∀ x ∈ K, g (f x) = x) :
    ContinuousOn g L := by
  rw [continuousOn_iff_isClosed]; intro t ht
  refine ⟨f '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn
    (hf_cont.mono inter_subset_left)).isClosed, Set.ext fun y ↦ ?_⟩
  exact ⟨fun ⟨hyg, hyL⟩ ↦ ⟨⟨g y, ⟨hg_maps hyL, hyg⟩, hfg y hyL⟩, hyL⟩,
    fun ⟨⟨x, ⟨hxK, hxt⟩, hfx⟩, hyL⟩ ↦ ⟨by simpa [← hfx, hgf x hxK] using hxt, hyL⟩⟩
theorem continuousOn_oraUpperBranch {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    ContinuousOn (oraUpperBranch R θ) (Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :=
  continuousOn_of_compact_inv isCompact_Icc (continuous_oraAuxU hR hθ).continuousOn
    (fun _ hC ↦ oraUpperBranch_mem_Icc hR hθ hC)
    (fun _ hC ↦ oraAuxU_oraUpperBranch hR hθ hC) (fun _ hv ↦ oraUpperBranch_oraAuxU hR hθ hv)
theorem continuousOn_oraLowerBranch {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    ContinuousOn (oraLowerBranch R θ) (Icc ((2 : ℝ) ^ R * Real.exp (-θ)) (oraMaxU R θ)) :=
  (continuousOn_of_compact_inv isCompact_Icc (continuous_oraAuxU hR hθ).continuousOn
    (fun _ hC ↦ oraLowerBranch_mem_Icc_of_nonneg hR hθ hC)
    (fun _ hC ↦ oraAuxU_oraLowerBranch_of_nonneg hR hθ hC)
    (fun _ hv ↦ oraLowerBranch_oraAuxU hR hθ hv)).mono
      fun _ hC ↦ ⟨le_trans (by positivity) hC.1, hC.2⟩

end UnimodalAndBranches

end Papers.arxiv_2602_24225
