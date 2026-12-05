module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentin V. Andreev, Miron B. Bekker, Joseph A. Cima, "Remark Concerning Cesàro Operator on the
Hardy Space H^p(ℂ_+) in the Upper Half-Plane", arXiv:2601.01201 (v1),
https://arxiv.org/abs/2601.01201. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_01201/README.md. -/

public import Papers.arxiv_2601_01201.CesaroOperator
public import Papers.arxiv_2601_01201.PhiAnalysis

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Main Theorem: Strict Lower Bound `‖V‖_p > 1` on `H^p(ℂ_+)` for `1 < p < ∞`, `p ≠ 2`

This module formalizes the main theorem of Andreev, Bekker, and Cima (`arXiv:2601.01201`): for
`1 < p < ∞` with `p ≠ 2`, the shifted Cesàro operator `V = (2(p - 1)/p) C - I` on the upper
half-plane Hardy space `H^p(ℂ_+)` satisfies `‖V‖_p > 1`.

## Main declarations

* `cesaroTestFunRaw`, `cesaroTestFunRaw_def`, `cesaroTestFunRaw_apply`,
  `inUpperHalfPlaneHardy_cesaroTestFunRaw`:
  the rational test family `f_t(z) = -i t / (-i t - z)^2` (`t > 0`) in `H^p(ℂ_+)`.
* `cesaroTestVec`, `cesaroTestVec_apply`:
  the test vector `f_t` inside `Complex.UpperHalfPlaneHardySpace p`.
* `upperHalfPlaneHardyNormPow_cesaroTestFunRaw`, `norm_cesaroTestVec_rpow`,
  `norm_cesaroTestVec_pos`:
  exact `H^p(ℂ_+)` norm identity `‖f_t‖_p^p = t^(1 - p) * √π * Γ(p - 1/2) / Γ(p)` and positivity.
* `cesaroRaw_cesaroTestFunRaw`, `cesaroOp_cesaroTestVec_apply`,
  `shiftedCesaroOp_cesaroTestVec_apply`:
  explicit formulas `(C f_t)(z) = (-i t - z)⁻¹` and
  `(V f_t)(z) = (2(p - 1)/p) (i γ(p) t - z) / (-i t - z)^2` on `ℂ_+`.
* `norm_shiftedCesaroOp_cesaroTestVec_rpow_ge`,
  `norm_testVec_lt_norm_shiftedCesaroOp`:
  lower bound `‖V f_t‖_p^p ≥ Φ(p) ‖f_t‖_p^p`, strict inequality `‖V f_t‖_p > ‖f_t‖_p` for `p ≠ 2`.
* `norm_shiftedCesaroOp_gt_one`:
  main theorem `1 < ‖shiftedCesaroOp hp‖` for `1 < p < ∞` and `p ≠ 2`.

## Source correspondence

`arXiv:2601.01201v1` (`Remark.tex`, lines 139–202):

* Theorem 1 (lines 139–141): `norm_shiftedCesaroOp_gt_one`.
* Line 146: `cesaroTestFunRaw`, `cesaroTestVec`.
* `\label{ft p-norm}` (line 150): `upperHalfPlaneHardyNormPow_cesaroTestFunRaw`,
  `norm_cesaroTestVec_rpow`.
* Line 156: `cesaroRaw_cesaroTestFunRaw`, `cesaroOp_cesaroTestVec_apply`.
* Line 160: `shiftedCesaroOp_cesaroTestVec_apply`.
* `\label{Vft pnorm}` and lines 164–174: `norm_shiftedCesaroOp_cesaroTestVec_rpow_ge`,
  `norm_testVec_lt_norm_shiftedCesaroOp`.

## Formalization notes

* `Remark.tex` line 160 writes `-i γ t - z` in the numerator of `(V f_t)(z)` instead of
  `+i γ t - z` (`shiftedCesaroOp_cesaroTestVec_apply`; see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2601_01201

/-! ### Test Family `f_t(z) = -i t / (-i t - z)^2` and Its `H^p(ℂ_+)` Norm -/

/-- The rational test function `f_t(z) = -i t / (-i t - z)^2` (`t > 0`) on `ℂ`. -/
def cesaroTestFunRaw (t : ℝ) (z : ℂ) : ℂ :=
  (-I * (t : ℂ)) / (-I * (t : ℂ) - z) ^ 2

/-- Definitional formula for `cesaroTestFunRaw`. -/
theorem cesaroTestFunRaw_def (t : ℝ) :
    cesaroTestFunRaw t = fun z : ℂ ↦ (-I * (t : ℂ)) / (-I * (t : ℂ) - z) ^ 2 := by
  ext z
  rw [cesaroTestFunRaw]

/-- Pointwise evaluation of `cesaroTestFunRaw`. -/
@[simp]
theorem cesaroTestFunRaw_apply (t : ℝ) (z : ℂ) :
    cesaroTestFunRaw t z = (-I * (t : ℂ)) / (-I * (t : ℂ) - z) ^ 2 := by
  rw [cesaroTestFunRaw]

/-- For `1 < p` and `t > 0`, the test function `cesaroTestFunRaw t` belongs to `H^p(ℂ_+)`. -/
theorem inUpperHalfPlaneHardy_cesaroTestFunRaw {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    Complex.InUpperHalfPlaneHardy p (cesaroTestFunRaw t) := by
  have hw : (-I * (t : ℂ)).im < 0 := by simp [ht]
  refine ((Complex.inUpperHalfPlaneHardy_inv_sub_sq hp.le hw).smul (-I * (t : ℂ))).congr
    fun z _ ↦ ?_
  dsimp only
  rw [cesaroTestFunRaw_apply, div_eq_mul_inv]
  congr 2
  ring

/-- The test vector `f_t` as an element of `Complex.UpperHalfPlaneHardySpace p`. -/
def cesaroTestVec {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 < t) :
    Complex.UpperHalfPlaneHardySpace p :=
  Complex.UpperHalfPlaneHardySpace.ofInHardy (inUpperHalfPlaneHardy_cesaroTestFunRaw hp ht)

/-- Pointwise evaluation of `cesaroTestVec` on `UpperHalfPlane.upperHalfPlaneSet`. -/
@[simp]
theorem cesaroTestVec_apply {p : ℝ} (hp : 1 < p) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cesaroTestVec hp ht z = cesaroTestFunRaw t z := by
  simp [cesaroTestVec, hz]

private lemma norm_cesaroTestFunRaw_slice {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖cesaroTestFunRaw t ((x : ℂ) + (y : ℂ) * I)‖ = t / (x ^ 2 + (y + t) ^ 2) := by
  rw [cesaroTestFunRaw_apply, norm_div, norm_pow, norm_mul, _root_.norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hsq : ‖-I * (t : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = x ^ 2 + (y + t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hsq]

private lemma integral_scaling_mul_left {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ x : ℝ, g x) = t * ∫ u : ℝ, g (t * u) := by
  have hmap : Measure.map (fun u : ℝ ↦ t * u) volume = ENNReal.ofReal t⁻¹ • volume := by
    simpa [abs_of_pos ht] using Real.map_volume_mul_left ht.ne'
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ t * u) :=
    (Homeomorph.mulLeft₀ t ht.ne').measurableEmbedding
  have hcomp := hemb.integral_map (μ := volume) g
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le), smul_eq_mul]
    at hcomp
  rw [← hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- **Exact `H^p(ℂ_+)` norm identity for the test family**:
`‖f_t‖_p^p = t ^ (1 - p) * √π * Γ(p - 1/2) / Γ(p)` for `1 < p` and `t > 0`. -/
theorem upperHalfPlaneHardyNormPow_cesaroTestFunRaw {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    Complex.upperHalfPlaneHardyNormPow p (cesaroTestFunRaw t) =
      t ^ (1 - p) * (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p) := by
  have hp0 : 0 < p := by linarith
  have hcont : ContinuousOn (cesaroTestFunRaw t) {z : ℂ | 0 ≤ z.im} := by
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun z hz ↦ ?_
    intro h0
    have him := congrArg Complex.im (mul_self_eq_zero.mp (by simpa [sq] using h0))
    simp only [sub_im, neg_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re,
      zero_add, zero_im] at him
    have hzim : 0 ≤ z.im := hz
    linarith
  have hbd_eq : ∀ x : ℝ, ‖cesaroTestFunRaw t (x : ℂ)‖ ^ p = t ^ p / (x ^ 2 + t ^ 2) ^ p := by
    intro x
    have h0 := norm_cesaroTestFunRaw_slice ht x 0
    simp only [ofReal_zero, zero_mul, add_zero, zero_add] at h0
    rw [h0, Real.div_rpow (by positivity) (by positivity)]
  have hanti : ∀ y : ℝ, 0 < y → ∀ x : ℝ,
      ‖cesaroTestFunRaw t ((x : ℂ) + (y : ℂ) * I)‖ ^ p ≤ ‖cesaroTestFunRaw t (x : ℂ)‖ ^ p := by
    intro y hy x
    rw [norm_cesaroTestFunRaw_slice ht x y, hbd_eq x,
      Real.div_rpow (by positivity) (by positivity)]
    have hden_le : x ^ 2 + t ^ 2 ≤ x ^ 2 + (y + t) ^ 2 := by nlinarith
    have hpos_lhs : 0 < (x ^ 2 + t ^ 2) ^ p := by positivity
    have hrpow_le : (x ^ 2 + t ^ 2) ^ p ≤ (x ^ 2 + (y + t) ^ 2) ^ p :=
      Real.rpow_le_rpow (by positivity) hden_le hp0.le
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos_lhs hrpow_le) (by positivity)
  have hg_int : Integrable (fun x : ℝ ↦ t ^ p / (x ^ 2 + t ^ 2) ^ p) volume := by
    have h1 := (integrable_one_div_sq_add_one_rpow (by linarith : 1 / 2 < p)).comp_div ht.ne'
    have h2 := h1.const_mul (t ^ (-p))
    refine h2.congr (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_def]
    have hden : (x / t) ^ 2 + 1 = (x ^ 2 + t ^ 2) / t ^ 2 := by
      field_simp [ht.ne']
    rw [hden, Real.div_rpow (by positivity) (sq_nonneg t), ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le, Real.rpow_neg ht.le]
    field_simp [(Real.rpow_pos_of_pos ht _).ne']
    rw [sq, ← Real.rpow_add ht]
    congr 1
    norm_num
    ring
  have hnorm_bd := Complex.upperHalfPlaneHardyNormPow_eq_integral_boundary
    (inUpperHalfPlaneHardy_cesaroTestFunRaw hp ht) hcont hg_int hanti
    fun x ↦ (hbd_eq x).le
  rw [hnorm_bd, integral_scaling_mul_left ht]
  have hrew : (fun u : ℝ ↦ t * ‖cesaroTestFunRaw t ((t * u : ℝ) : ℂ)‖ ^ p) =
      fun u : ℝ ↦ t ^ (1 - p) * (1 / (u ^ 2 + 1) ^ p) := by
    ext u
    rw [hbd_eq (t * u)]
    have hden : (t * u) ^ 2 + t ^ 2 = t ^ 2 * (u ^ 2 + 1) := by ring
    rw [hden, Real.mul_rpow (sq_nonneg t) (by positivity), ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le]
    have hcoeff : t * (t ^ p / (t ^ ((2 : ℕ) * p))) = t ^ (1 - p) := by
      rw [Nat.cast_ofNat]
      calc
        t * (t ^ p / t ^ (2 * p))
          = (t ^ (1 : ℝ) * t ^ p) * (t ^ (2 * p))⁻¹ := by
              rw [Real.rpow_one, div_eq_mul_inv]
              ring
        _ = t ^ (1 + p) * t ^ (-(2 * p)) := by
              rw [← Real.rpow_add ht, ← Real.rpow_neg ht.le]
        _ = t ^ (1 + p + -(2 * p)) := by
              rw [← Real.rpow_add ht]
        _ = t ^ (1 - p) := by congr 1; ring
    calc
      t * (t ^ p / (t ^ ((2 : ℕ) * p) * (u ^ 2 + 1) ^ p))
        = (t * (t ^ p / t ^ ((2 : ℕ) * p))) * (1 / (u ^ 2 + 1) ^ p) := by ring
      _ = t ^ (1 - p) * (1 / (u ^ 2 + 1) ^ p) := by rw [hcoeff]
  have hpull : (t * ∫ u : ℝ, ‖cesaroTestFunRaw t ((t * u : ℝ) : ℂ)‖ ^ p) =
      ∫ u : ℝ, t * ‖cesaroTestFunRaw t ((t * u : ℝ) : ℂ)‖ ^ p :=
    (integral_const_mul t _).symm
  have hsub : (-1 / 2 + p : ℝ) = p - 1 / 2 := by ring
  rw [hpull, hrew, integral_const_mul, integral_one_div_sq_add_one_rpow (by linarith : 1 / 2 < p),
    hsub]

/-- Exact `p`-th power of the `H^p(ℂ_+)` norm of `cesaroTestVec hp ht`. -/
theorem norm_cesaroTestVec_rpow {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    ‖cesaroTestVec hp ht‖ ^ p =
      t ^ (1 - p) * (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p) := by
  have hp0 : 0 < p := by linarith
  have hnorm : ‖cesaroTestVec hp ht‖ =
      (Complex.upperHalfPlaneHardyNormPow p (cesaroTestFunRaw t)) ^ (1 / p) := by
    dsimp only [cesaroTestVec]
    rw [Complex.UpperHalfPlaneHardySpace.norm_ofInHardy_eq,
      Complex.upperHalfPlaneHardyNorm_def]
  rw [hnorm, ← Real.rpow_mul (inUpperHalfPlaneHardy_cesaroTestFunRaw hp ht).normPow_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one,
    upperHalfPlaneHardyNormPow_cesaroTestFunRaw hp ht]

/-- The test vector `cesaroTestVec hp ht` has strictly positive norm. -/
theorem norm_cesaroTestVec_pos {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    0 < ‖cesaroTestVec hp ht‖ := by
  have hp0 : 0 < p := by linarith
  have hpow_pos : 0 < ‖cesaroTestVec hp ht‖ ^ p := by
    rw [norm_cesaroTestVec_rpow hp ht]
    have hg1 : 0 < Real.Gamma (p - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
    positivity [Real.sqrt_pos.mpr Real.pi_pos, Real.rpow_pos_of_pos ht (1 - p)]
  by_contra hle
  push Not at hle
  have hnonneg : 0 ≤ ‖cesaroTestVec hp ht‖ := by
    dsimp only [cesaroTestVec]
    rw [Complex.UpperHalfPlaneHardySpace.norm_ofInHardy_eq]
    exact (inUpperHalfPlaneHardy_cesaroTestFunRaw hp ht).norm_nonneg
  have h0 : ‖cesaroTestVec hp ht‖ = 0 := le_antisymm hle hnonneg
  rw [h0, Real.zero_rpow hp0.ne'] at hpow_pos
  exact lt_irrefl 0 hpow_pos

/-! ### Action of `C` and `V` on `f_t` -/

/-- Exact evaluation `(C f_t)(z) = (-i t - z)⁻¹` for `z ∈ ℂ_+` and `t > 0`. -/
theorem cesaroRaw_cesaroTestFunRaw {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cesaroRaw (cesaroTestFunRaw t) z = 1 / (-I * (t : ℂ) - z) := by
  change 0 < z.im at hz
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, zero_im] at hz
    exact lt_irrefl 0 hz
  let F : ℝ → ℂ := fun s ↦ (-I * (t : ℂ)) / (z * (-I * (t : ℂ) - (s : ℂ) * z))
  have hdenom_ne : ∀ s ∈ Set.uIcc (0 : ℝ) 1, -I * (t : ℂ) - (s : ℂ) * z ≠ 0 := by
    intro s hs h0
    rw [Set.uIcc_of_le zero_le_one] at hs
    have him := congrArg Complex.im h0
    simp only [sub_im, neg_im, mul_im, ofReal_im, mul_zero, I_im, ofReal_re,
      zero_add, zero_im] at him
    have hprod : 0 ≤ s * z.im := mul_nonneg hs.1 hz.le
    linarith
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (cesaroTestFunRaw t ((s : ℂ) * z)) s := by
    intro s hs
    have hd_s : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hd_lin : HasDerivAt (fun u : ℝ ↦ -I * (t : ℂ) - (u : ℂ) * z) (-z) s := by
      have hm : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) ((1 : ℂ) * z) s := hd_s.mul_const z
      exact ((hasDerivAt_const s (-I * (t : ℂ))).sub hm).congr_deriv (by simp)
    have hd_prod : HasDerivAt (fun u : ℝ ↦ z * (-I * (t : ℂ) - (u : ℂ) * z)) (z * (-z)) s :=
      hd_lin.const_mul z
    have hprod_ne : z * (-I * (t : ℂ) - (s : ℂ) * z) ≠ 0 :=
      mul_ne_zero hz_ne (hdenom_ne s hs)
    have hd_div := (hasDerivAt_const s (-I * (t : ℂ))).div hd_prod hprod_ne
    refine hd_div.congr_deriv ?_
    simp only [zero_mul, zero_sub]
    rw [cesaroTestFunRaw_apply]
    have hden_sq : (z * (-I * (t : ℂ) - (s : ℂ) * z)) ^ 2 =
        z ^ 2 * (-I * (t : ℂ) - (s : ℂ) * z) ^ 2 := by ring
    rw [hden_sq]
    field_simp [hz_ne, hdenom_ne s hs]
  have hint : IntervalIntegrable (fun s : ℝ ↦ cesaroTestFunRaw t ((s : ℂ) * z)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_const.div
      ((continuousOn_const.sub
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn)).pow 2)
      fun s hs ↦ ?_
    have hne := hdenom_ne s (by rwa [Set.uIcc_of_le zero_le_one])
    exact pow_ne_zero 2 hne
  rw [cesaroRaw_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, sub_zero]
  have h1_ne : -I * (t : ℂ) - z ≠ 0 := by
    simpa using hdenom_ne 1 (by simp)
  have h0_ne : -I * (t : ℂ) ≠ 0 := by
    simpa using hdenom_ne 0 (by simp)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp [hz_ne, h1_ne, h0_ne, ht_ne]
  have h1_ne' : -(I * (t : ℂ)) - z ≠ 0 := by simpa using h1_ne
  field_simp [h1_ne']
  ring

/-- Pointwise evaluation `(C f_t)(z) = (-i t - z)⁻¹` for `cesaroOp hp (cesaroTestVec hp ht)`. -/
theorem cesaroOp_cesaroTestVec_apply {p t : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (ht : 0 < t)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    cesaroOp hp (cesaroTestVec hp ht) z = 1 / (-I * (t : ℂ) - z) := by
  rw [cesaroOp_apply hp _ hz, cesaroRaw_congr (fun _ hw ↦ cesaroTestVec_apply hp ht hw) hz,
    cesaroRaw_cesaroTestFunRaw ht hz]

/-- Exact evaluation `(V f_t)(z) = (2(p - 1)/p) (i γ(p) t - z) / (-i t - z)^2` on `ℂ_+`
(correcting the sign before `i γ(p) t` in `Remark.tex` line 160; see
`README.md#formalization-notes`). -/
theorem shiftedCesaroOp_cesaroTestVec_apply {p t : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (ht : 0 < t)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    shiftedCesaroOp hp (cesaroTestVec hp ht) z =
      ((2 * (p - 1) / p : ℝ) : ℂ) *
        ((I * (cesaroGammaParam p : ℂ) * (t : ℂ) - z) / (-I * (t : ℂ) - z) ^ 2) := by
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have h2p1 : (2 : ℂ) * ((p : ℂ) - 1) ≠ 0 := mul_ne_zero two_ne_zero hp1
  have hden : -I * (t : ℂ) - z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [sub_im, neg_im, mul_im, ofReal_im, mul_zero, I_im, ofReal_re,
      zero_add, zero_im] at him
    change 0 < z.im at hz
    linarith
  rw [shiftedCesaroOp_apply hp _ hz,
    cesaroRaw_congr (fun _ hw ↦ cesaroTestVec_apply hp ht hw) hz,
    cesaroRaw_cesaroTestFunRaw ht hz, cesaroTestVec_apply hp ht hz, cesaroTestFunRaw_apply,
    cesaroGammaParam_apply]
  push_cast
  field_simp [hp0, hp1, h2p1, hden]
  ring

/-! ### Lower Bound `‖V f_t‖_p^p ≥ Φ(p) ‖f_t‖_p^p` and Main Theorem `‖V‖_p > 1` -/

/-- **Lower bound on `‖V f_t‖_p^p` in terms of `Φ(p)`**: for `1 < p < ∞` and `t > 0`,
`Φ(p) * ‖f_t‖_p^p ≤ ‖V f_t‖_p^p`. -/
theorem norm_shiftedCesaroOp_cesaroTestVec_rpow_ge {p t : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (ht : 0 < t) :
    cesaroPhi p * ‖cesaroTestVec hp ht‖ ^ p ≤ ‖shiftedCesaroOp hp (cesaroTestVec hp ht)‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let γ : ℝ := cesaroGammaParam p
  let α : ℝ := 2 * (p - 1) / p
  have hα : 0 < α := by dsimp [α]; positivity
  let g : ℂ → ℂ := fun z ↦
    (α : ℂ) * ((I * (γ : ℂ) * (t : ℂ) - z) / (-I * (t : ℂ) - z) ^ 2)
  have hg_hardy : Complex.InUpperHalfPlaneHardy p g := by
    have hw : (-I * (t : ℂ)).im < 0 := by simp [ht]
    have hrat := Complex.inUpperHalfPlaneHardy_linear_div_sub_sq hp (-1)
      (I * (γ : ℂ) * (t : ℂ)) hw
    refine (hrat.smul (α : ℂ)).congr fun z _ ↦ ?_
    dsimp only [g]
    congr 1
    have hnum : (-1 : ℂ) * z + I * (γ : ℂ) * (t : ℂ) = I * (γ : ℂ) * (t : ℂ) - z := by ring
    have hden : (z - -I * (t : ℂ)) ^ 2 = (-I * (t : ℂ) - z) ^ 2 := by ring
    rw [hnum, hden]
  have heq_uhp : Set.EqOn (shiftedCesaroOp hp (cesaroTestVec hp ht)) g
      UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    exact shiftedCesaroOp_cesaroTestVec_apply hp ht hz
  have hnorm_eq : ‖shiftedCesaroOp hp (cesaroTestVec hp ht)‖ ^ p =
      Complex.upperHalfPlaneHardyNormPow p g := by
    have h1 : ‖shiftedCesaroOp hp (cesaroTestVec hp ht)‖ = Complex.upperHalfPlaneHardyNorm p g := by
      rw [Complex.UpperHalfPlaneHardySpace.norm_def]
      exact Complex.InUpperHalfPlaneHardy.norm_congr heq_uhp
    rw [h1, Complex.upperHalfPlaneHardyNorm_def,
      ← Real.rpow_mul hg_hardy.normPow_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im} := by
    refine continuousOn_const.mul
      (((continuousOn_const.sub continuousOn_id).div
        ((continuousOn_const.sub continuousOn_id).pow 2) fun z hz h0 ↦ ?_))
    have him := congrArg Complex.im (mul_self_eq_zero.mp (by simpa [sq] using h0))
    simp only [sub_im, neg_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re,
      zero_add, zero_im] at him
    have hzim : 0 ≤ z.im := hz
    linarith
  let c₀ : ℝ := min 1 (t ^ 2)
  have hc₀ : 0 < c₀ := lt_min zero_lt_one (sq_pos_of_pos ht)
  let C₀ : ℝ := α ^ p * (2 * (1 + |γ| * t) ^ 2) ^ (p / 2) * c₀ ^ (-p)
  have hdom_int : Integrable (fun x : ℝ ↦ C₀ * (1 / (x ^ 2 + 1) ^ (p / 2))) volume :=
    (integrable_one_div_sq_add_one_rpow (by linarith : 1 / 2 < p / 2)).const_mul C₀
  have hdom_strip : ∀ y : ℝ, 0 < y → y < 1 → ∀ x : ℝ,
      ‖g ((x : ℂ) + (y : ℂ) * I)‖ ^ p ≤ C₀ * (1 / (x ^ 2 + 1) ^ (p / 2)) := by
    intro y hy0 hy1 x
    have hnum_sq : ‖I * (γ : ℂ) * (t : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
        x ^ 2 + (y - γ * t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hden_sq : ‖-I * (t : ℂ) - ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = x ^ 2 + (y + t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hnum_ub : x ^ 2 + (y - γ * t) ^ 2 ≤ 2 * (1 + |γ| * t) ^ 2 * (x ^ 2 + 1) := by
      have habs : |y - γ * t| ≤ 1 + |γ| * t := by
        calc
          |y - γ * t| ≤ |y| + |γ * t| := abs_sub _ _
          _ = y + |γ| * t := by
              rw [abs_of_pos hy0, abs_mul, abs_of_pos ht]
          _ ≤ 1 + |γ| * t := by linarith
      have hnonneg_rhs : 0 ≤ 1 + |γ| * t := by linarith [mul_nonneg (abs_nonneg γ) ht.le]
      have hyt_sq : (y - γ * t) ^ 2 ≤ (1 + |γ| * t) ^ 2 := by
        rw [← sq_abs (y - γ * t)]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hnonneg_rhs]; exact habs)
      have hcoeff_ge : 1 ≤ 2 * (1 + |γ| * t) ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg γ) ht.le]
      nlinarith [sq_nonneg x]
    have hden_lb : c₀ * (x ^ 2 + 1) ≤ x ^ 2 + (y + t) ^ 2 := by
      have h1 : c₀ * x ^ 2 ≤ 1 * x ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg x)
      have h2 : c₀ * 1 ≤ t ^ 2 := by rw [mul_one]; exact min_le_right _ _
      have ht2 : t ^ 2 ≤ (y + t) ^ 2 := by nlinarith
      linarith
    have hnorm_g : ‖g ((x : ℂ) + (y : ℂ) * I)‖ =
        α * ((x ^ 2 + (y - γ * t) ^ 2) ^ (1 / 2 : ℝ) / (x ^ 2 + (y + t) ^ 2)) := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, norm_div, norm_pow, hden_sq]
      congr 2
      rw [← Real.sqrt_sq (_root_.norm_nonneg _), hnum_sq, Real.sqrt_eq_rpow]
    rw [hnorm_g, Real.mul_rpow hα.le (by positivity),
      Real.div_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
      ← Real.rpow_mul (by positivity)]
    have hhalf_p : (1 / 2 : ℝ) * p = p / 2 := by ring
    rw [hhalf_p]
    have hrpow_num : (x ^ 2 + (y - γ * t) ^ 2) ^ (p / 2) ≤
        (2 * (1 + |γ| * t) ^ 2) ^ (p / 2) * (x ^ 2 + 1) ^ (p / 2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hnum_ub (by positivity)
    have hrpow_den : ((x ^ 2 + (y + t) ^ 2) ^ p)⁻¹ ≤
        c₀ ^ (-p) * ((x ^ 2 + 1) ^ p)⁻¹ := by
      have h1 : (c₀ * (x ^ 2 + 1)) ^ p ≤ (x ^ 2 + (y + t) ^ 2) ^ p :=
        Real.rpow_le_rpow (by positivity) hden_lb hp0.le
      have h2 : ((x ^ 2 + (y + t) ^ 2) ^ p)⁻¹ ≤ ((c₀ * (x ^ 2 + 1)) ^ p)⁻¹ :=
        inv_anti₀ (by positivity) h1
      refine h2.trans_eq ?_
      rw [Real.mul_rpow hc₀.le (by positivity), mul_inv, ← Real.rpow_neg hc₀.le]
    have hsplit : (x ^ 2 + 1) ^ (p / 2) * ((x ^ 2 + 1) ^ p)⁻¹ = 1 / (x ^ 2 + 1) ^ (p / 2) := by
      have hx1_pos : 0 < x ^ 2 + 1 := by positivity
      calc
        (x ^ 2 + 1) ^ (p / 2) * ((x ^ 2 + 1) ^ p)⁻¹
          = (x ^ 2 + 1) ^ (p / 2) * (x ^ 2 + 1) ^ (-p) := by rw [← Real.rpow_neg hx1_pos.le]
        _ = (x ^ 2 + 1) ^ (p / 2 + -p) := by rw [← Real.rpow_add hx1_pos]
        _ = (x ^ 2 + 1) ^ (-(p / 2)) := by congr 1; ring
        _ = 1 / (x ^ 2 + 1) ^ (p / 2) := by rw [Real.rpow_neg hx1_pos.le, one_div]
    calc
      α ^ p * ((x ^ 2 + (y - γ * t) ^ 2) ^ (p / 2) / (x ^ 2 + (y + t) ^ 2) ^ p)
        = α ^ p * ((x ^ 2 + (y - γ * t) ^ 2) ^ (p / 2) * ((x ^ 2 + (y + t) ^ 2) ^ p)⁻¹) := by
            rw [div_eq_mul_inv]
      _ ≤ α ^ p * (((2 * (1 + |γ| * t) ^ 2) ^ (p / 2) * (x ^ 2 + 1) ^ (p / 2)) *
            (c₀ ^ (-p) * ((x ^ 2 + 1) ^ p)⁻¹)) := by
            gcongr
      _ = C₀ * ((x ^ 2 + 1) ^ (p / 2) * ((x ^ 2 + 1) ^ p)⁻¹) := by
            dsimp only [C₀]; ring
      _ = C₀ * (1 / (x ^ 2 + 1) ^ (p / 2)) := by rw [hsplit]
  have hbd_le := Complex.integral_boundary_le_upperHalfPlaneHardyNormPow hg_hardy hg_cont
    hdom_int zero_lt_one hdom_strip
  rw [← hnorm_eq] at hbd_le
  have hbd_eval : ∀ x : ℝ, ‖g (x : ℂ)‖ ^ p =
      α ^ p * ((x ^ 2 + (γ * t) ^ 2) ^ (p / 2) / (x ^ 2 + t ^ 2) ^ p) := by
    intro x
    dsimp only [g]
    have hnum_sq : ‖I * (γ : ℂ) * (t : ℂ) - (x : ℂ)‖ ^ 2 = x ^ 2 + (γ * t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    have hden_sq : ‖-I * (t : ℂ) - (x : ℂ)‖ ^ 2 = x ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, norm_div, norm_pow, hden_sq,
      ← Real.sqrt_sq (_root_.norm_nonneg _), hnum_sq, Real.sqrt_eq_rpow,
      Real.mul_rpow hα.le (by positivity),
      Real.div_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
      ← Real.rpow_mul (by positivity)]
    congr 3
    ring
  have hscale_int : (∫ x : ℝ, ‖g (x : ℂ)‖ ^ p) =
      t ^ (1 - p) * α ^ p * ∫ u : ℝ, (u ^ 2 + γ ^ 2) ^ (p / 2) / (u ^ 2 + 1) ^ p := by
    rw [integral_scaling_mul_left ht]
    have hrew : (fun u : ℝ ↦ t * ‖g ((t * u : ℝ) : ℂ)‖ ^ p) =
        fun u : ℝ ↦ (t ^ (1 - p) * α ^ p) * ((u ^ 2 + γ ^ 2) ^ (p / 2) / (u ^ 2 + 1) ^ p) := by
      ext u
      rw [hbd_eval (t * u)]
      have hnum : (t * u) ^ 2 + (γ * t) ^ 2 = t ^ 2 * (u ^ 2 + γ ^ 2) := by ring
      have hden : (t * u) ^ 2 + t ^ 2 = t ^ 2 * (u ^ 2 + 1) := by ring
      rw [hnum, hden, Real.mul_rpow (sq_nonneg t) (by positivity),
        Real.mul_rpow (sq_nonneg t) (by positivity), ← Real.rpow_natCast t 2,
        ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
      have hp2 : (2 : ℕ) * (p / 2) = p := by norm_num; ring
      have hp2' : (2 : ℕ) * p = 2 * p := by norm_num
      rw [hp2, hp2']
      have hcoeff : t * (α ^ p * (t ^ p / t ^ (2 * p))) = t ^ (1 - p) * α ^ p := by
        calc
          t * (α ^ p * (t ^ p / t ^ (2 * p)))
            = ((t ^ (1 : ℝ) * t ^ p) * (t ^ (2 * p))⁻¹) * α ^ p := by
                rw [Real.rpow_one, div_eq_mul_inv]; ring
          _ = (t ^ (1 + p) * t ^ (-(2 * p))) * α ^ p := by
                rw [← Real.rpow_add ht, ← Real.rpow_neg ht.le]
          _ = t ^ (1 + p + -(2 * p)) * α ^ p := by rw [← Real.rpow_add ht]
          _ = t ^ (1 - p) * α ^ p := by
                congr 2
                ring
      calc
        t * (α ^ p * (t ^ p * (u ^ 2 + γ ^ 2) ^ (p / 2) / (t ^ (2 * p) * (u ^ 2 + 1) ^ p)))
          = (t * (α ^ p * (t ^ p / t ^ (2 * p)))) *
              ((u ^ 2 + γ ^ 2) ^ (p / 2) / (u ^ 2 + 1) ^ p) := by ring
        _ = (t ^ (1 - p) * α ^ p) * ((u ^ 2 + γ ^ 2) ^ (p / 2) / (u ^ 2 + 1) ^ p) := by
            rw [hcoeff]
    have hpull : (t * ∫ u : ℝ, ‖g ((t * u : ℝ) : ℂ)‖ ^ p) =
        ∫ u : ℝ, t * ‖g ((t * u : ℝ) : ℂ)‖ ^ p := (integral_const_mul t _).symm
    rw [hpull, hrew, integral_const_mul]
  have hphi_id : α ^ p * (2 * ∫ u in Set.Ioi (0 : ℝ), u ^ p / (u ^ 2 + 1) ^ p) =
      cesaroPhi p * (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p) := by
    have hsub : (-1 / 2 + p : ℝ) = p - 1 / 2 := by ring
    rw [mul_integral_rpow_div_sq_add_one_rpow_Ioi_eq_cesaroPhi_mul hp,
      integral_one_div_sq_add_one_rpow (by linarith : 1 / 2 < p), hsub]
  rw [hscale_int] at hbd_le
  have hge := integral_sq_add_gamma_rpow_ge hp
  have hstep : cesaroPhi p * ‖cesaroTestVec hp ht‖ ^ p ≤
      t ^ (1 - p) * α ^ p * ∫ u : ℝ, (u ^ 2 + γ ^ 2) ^ (p / 2) / (u ^ 2 + 1) ^ p := by
    rw [norm_cesaroTestVec_rpow hp ht]
    calc
      cesaroPhi p * (t ^ (1 - p) * (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p))
        = t ^ (1 - p) *
            (cesaroPhi p * (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p)) := by ring
      _ = t ^ (1 - p) * (α ^ p * (2 * ∫ u in Set.Ioi (0 : ℝ), u ^ p / (u ^ 2 + 1) ^ p)) := by
            rw [hphi_id]
      _ ≤ t ^ (1 - p) * (α ^ p * ∫ u : ℝ, (u ^ 2 + γ ^ 2) ^ (p / 2) / (u ^ 2 + 1) ^ p) := by
            gcongr
      _ = t ^ (1 - p) * α ^ p * ∫ u : ℝ, (u ^ 2 + γ ^ 2) ^ (p / 2) / (u ^ 2 + 1) ^ p := by ring
  exact hstep.trans hbd_le

/-- For `1 < p < ∞` with `p ≠ 2`, `‖f_t‖_p < ‖V f_t‖_p`. -/
theorem norm_testVec_lt_norm_shiftedCesaroOp {p t : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp2 : p ≠ 2) (ht : 0 < t) :
    ‖cesaroTestVec hp ht‖ < ‖shiftedCesaroOp hp (cesaroTestVec hp ht)‖ := by
  have hp0 : 0 < p := by linarith
  have hphi : 1 < cesaroPhi p := one_lt_cesaroPhi_of_ne_two hp hp2
  have hft_pos : 0 < ‖cesaroTestVec hp ht‖ ^ p := by
    rw [norm_cesaroTestVec_rpow hp ht]
    have hg1 : 0 < Real.Gamma (p - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
    positivity [Real.sqrt_pos.mpr Real.pi_pos, Real.rpow_pos_of_pos ht (1 - p)]
  have hpow_lt : ‖cesaroTestVec hp ht‖ ^ p < ‖shiftedCesaroOp hp (cesaroTestVec hp ht)‖ ^ p := by
    calc
      ‖cesaroTestVec hp ht‖ ^ p = 1 * ‖cesaroTestVec hp ht‖ ^ p := (one_mul _).symm
      _ < cesaroPhi p * ‖cesaroTestVec hp ht‖ ^ p :=
          mul_lt_mul_of_pos_right hphi hft_pos
      _ ≤ ‖shiftedCesaroOp hp (cesaroTestVec hp ht)‖ ^ p :=
          norm_shiftedCesaroOp_cesaroTestVec_rpow_ge hp ht
  by_contra hle
  push Not at hle
  have hpow_le : ‖shiftedCesaroOp hp (cesaroTestVec hp ht)‖ ^ p ≤ ‖cesaroTestVec hp ht‖ ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
  linarith

/-- **Main Theorem (Andreev–Bekker–Cima, `arXiv:2601.01201`, Theorem 1)**:
For `1 < p < ∞` with `p ≠ 2`, the shifted Cesàro operator `V = (2(p - 1)/p) C - I` on the upper
half-plane Hardy space `H^p(ℂ_+)` satisfies `‖V‖_p > 1`. -/
theorem norm_shiftedCesaroOp_gt_one {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (hp2 : p ≠ 2) :
    1 < ‖shiftedCesaroOp hp‖ := by
  have hpos : 0 < ‖cesaroTestVec hp zero_lt_one‖ := norm_cesaroTestVec_pos hp zero_lt_one
  have hlt : ‖cesaroTestVec hp zero_lt_one‖ < ‖shiftedCesaroOp hp (cesaroTestVec hp zero_lt_one)‖ :=
    norm_testVec_lt_norm_shiftedCesaroOp hp hp2 zero_lt_one
  have hop : ‖shiftedCesaroOp hp (cesaroTestVec hp zero_lt_one)‖ ≤
      ‖shiftedCesaroOp hp‖ * ‖cesaroTestVec hp zero_lt_one‖ :=
    ContinuousLinearMap.le_opNorm (shiftedCesaroOp hp) (cesaroTestVec hp zero_lt_one)
  have hmul : 1 * ‖cesaroTestVec hp zero_lt_one‖ <
      ‖shiftedCesaroOp hp‖ * ‖cesaroTestVec hp zero_lt_one‖ := by
    linarith
  exact lt_of_mul_lt_mul_right hmul (norm_nonneg _)

end Papers.arxiv_2601_01201
