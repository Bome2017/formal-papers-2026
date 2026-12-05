module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Martin Köhler, Xiaobo Liu,
   Eda Oktay, "Reduced and Mixed-Precision Block Householder QR Factorization",
   arXiv:2610.38537, https://arxiv.org/abs/2610.38537. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2610_38537.Defs

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.UnitaryProductPerturbation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Precision Householder Reflector Construction and Application Error

This module formalizes the single-reflector forward and backward rounding error analysis of
mixed-precision Householder QR (`mpWYQR`) in Lean with standard axioms, covering mixed-precision
norm evaluation, computed Householder vector and scaling factor perturbation bounds, reflector
application backward error, first-order asymptotic expansions, and a concrete IEEE-754 fp32/fp16
benchmark instantiation:

1. **Mixed-precision norm and diagonal entry bounds**: two-sided enclosure for
   `flNormHighToLow` and all-orders `mpHouseholderAlpha` perturbation bounds valid for all vectors
   `x : Fin m → ℝ`, including `x = 0`.
2. **Computed Householder vector and scaling factor bounds**: componentwise and Euclidean-norm
   forward error bounds for `mpHouseholderVec`, scaling factor error bounds for
   `mpHouseholderBeta`, explicit quadratic-remainder estimates, and raywise `O(t ^ 2)` asymptotics.
3. **Reflector application backward error**: Frobenius-norm perturbation of the stored reflector
   matrix, low-precision application rounding error, combined forward error bounded by `epsilonMp`,
   explicit rank-at-most-one backward perturbation matrix `mpApplyDeltaP` bounded in both Frobenius
   and spectral (`L2Operator`) norms, and first-order expansion of `epsilonMp`.
4. **Concrete IEEE-754 fp32/fp16 benchmark check**: non-vacuity verification on a nontrivial
   vector in `Fin 3 → ℝ`.

## Main declarations

In `namespace Papers.arxiv_2610_38537`:
- Norm and diagonal entry bounds: `flNormHighToLow_sandwich`, `abs_mpHouseholderAlpha_sub_le`,
  `etaMixed_alpha_le_epsilonMp`, `abs_mpHouseholderAlpha_sub_le_epsilonMp`.
- Reflector construction error: `mpHouseholderUnnormVec_ne_zero`, `mpHouseholderVec_ne_zero`,
  `abs_mpHouseholderVec_sub_le`, `abs_mpHouseholderBeta_sub_le`, `abs_mpHouseholderBeta_sub_two_le`,
  `norm_mpHouseholderVec_sub_le`, `norm_mpHouseholderVec_sub_le_etaMixed`,
  `norm_mpHouseholderVec_sub_first_order`, `abs_mpHouseholderBeta_sub_first_order`,
  `isBigO_etaMixed_vec_sub_muMixed`, `isBigO_etaMixed_beta_sub_muMixed`,
  `isBigO_mpHouseholderVec_first_order`, `isBigO_mpHouseholderBeta_first_order`.
- Reflector application error: `mpApplyReflector_zero_right`,
  `frobenius_norm_mpHouseholderReflector_sub_le`, `norm_mpApplyReflector_sub_stored_mulVec_le`,
  `norm_mpApplyReflector_sub_mulVec_le`, `mpApplyDeltaP`, `mpApplyDeltaP_def`,
  `mpApplyDeltaP_zero_right`, `mpApplyReflector_eq_add_mpApplyDeltaP_mulVec`,
  `frobenius_norm_mpApplyDeltaP_le`, `exists_mpApplyReflector_backward_error`,
  `l2_opNorm_mpApplyDeltaP_le`, `exists_mpApplyReflector_backward_error_l2Op`.
- First-order expansion of `epsilonMp` and benchmark: `muMixed_le_epsilonMp`,
  `epsilonMp_sub_muMixed_le`, `epsilonMp_first_order_le`, `isBigO_epsilonMp_sub_muMixed`,
  `isBigO_mpApplyReflector_first_order`, `fp32_fp16_muMixed_benchmark_lt_one`,
  `benchmark_fin_three_reflector_and_apply_error`.

## Source correspondence

- `error.tex`:
  - `\label{eq:householder-norm-bound}`: `flNormHighToLow_sandwich`.
  - Active diagonal entry bound (line 332): `abs_mpHouseholderAlpha_sub_le`,
    `etaMixed_alpha_le_epsilonMp`, `abs_mpHouseholderAlpha_sub_le_epsilonMp`.
  - `\label{lem:householder-scaler-vec}`, `\label{eq:householder-scaler-vec}`:
    `abs_mpHouseholderVec_sub_le`, `abs_mpHouseholderBeta_sub_le`,
    `abs_mpHouseholderBeta_sub_two_le`, `norm_mpHouseholderVec_sub_le`,
    `norm_mpHouseholderVec_sub_first_order`, `abs_mpHouseholderBeta_sub_first_order`,
    `isBigO_mpHouseholderVec_first_order`, `isBigO_mpHouseholderBeta_first_order`.
  - `\label{thm:householder-application-mp}`, `\label{eq:epsilon-m-first-order}`:
    `frobenius_norm_mpHouseholderReflector_sub_le`, `norm_mpApplyReflector_sub_stored_mulVec_le`,
    `norm_mpApplyReflector_sub_mulVec_le`, `mpApplyDeltaP`,
    `mpApplyReflector_eq_add_mpApplyDeltaP_mulVec`, `frobenius_norm_mpApplyDeltaP_le`,
    `l2_opNorm_mpApplyDeltaP_le`, `exists_mpApplyReflector_backward_error`,
    `muMixed_le_epsilonMp`, `epsilonMp_sub_muMixed_le`, `isBigO_epsilonMp_sub_muMixed`,
    `isBigO_mpApplyReflector_first_order`.

## Formalization Notes

None.
-/

public section

open Filter Topology Matrix

namespace Papers.arxiv_2610_38537

/-! ### 1. Sandwich helpers, mixed-precision norm enclosure, and diagonal entry bounds -/

section NormAndAlpha

private lemma mul_le_one_aux {x y : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y ≤ 1 :=
  (mul_le_mul hx1 hy1 hy0 zero_le_one).trans_eq (one_mul 1)

private lemma one_add_le_inv_sub_aux {u : ℝ} (hu1 : u < 1) : 1 + u ≤ (1 - u)⁻¹ := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  have hmul : (1 + u) * (1 - u) ≤ (1 - u)⁻¹ * (1 - u) := by
    rw [inv_mul_cancel₀ hpos.ne']; nlinarith [sq_nonneg u]
  exact le_of_mul_le_mul_right hmul hpos

private lemma sandwich_of_abs_le {δ u : ℝ} (hu1 : u < 1) (hδ : |δ| ≤ u) :
    1 - u ≤ 1 + δ ∧ 1 + δ ≤ (1 - u)⁻¹ := by
  have hbd := abs_le.mp hδ
  exact ⟨by linarith, (by linarith : 1 + δ ≤ 1 + u).trans (one_add_le_inv_sub_aux hu1)⟩

private lemma sandwich_inv {L q : ℝ} (hL0 : 0 < L) (hlow : L ≤ q) (hhigh : q ≤ L⁻¹) :
    L ≤ q⁻¹ ∧ q⁻¹ ≤ L⁻¹ := by
  have hq0 : 0 < q := lt_of_lt_of_le hL0 hlow
  exact ⟨(le_inv_comm₀ hL0 hq0).mpr hhigh, (inv_le_inv₀ hq0 hL0).mpr hlow⟩

private lemma sandwich_mul {L₁ L₂ q₁ q₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h1l : L₁ ≤ q₁) (h1h : q₁ ≤ L₁⁻¹) (h2l : L₂ ≤ q₂) (h2h : q₂ ≤ L₂⁻¹) :
    L₁ * L₂ ≤ q₁ * q₂ ∧ q₁ * q₂ ≤ (L₁ * L₂)⁻¹ := by
  have hq₁ : 0 ≤ q₁ := le_trans hL₁.le h1l
  have hq₂ : 0 ≤ q₂ := le_trans hL₂.le h2l
  refine ⟨mul_le_mul h1l h2l hL₂.le hq₁, ?_⟩
  rw [mul_inv]; exact mul_le_mul h1h h2h hq₂ (inv_nonneg.mpr hL₁.le)

private lemma abs_sub_one_le_etaMixed_of_sandwich {u_h u_l q : ℝ} (p q_cnt : ℕ)
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hlo : (1 - u_h) ^ p * (1 - u_l) ^ q_cnt ≤ q)
    (hhi : q ≤ ((1 - u_h) ^ p * (1 - u_l) ^ q_cnt)⁻¹) :
    |q - 1| ≤ FloatingPoint.etaMixed u_h u_l p q_cnt := by
  set L : ℝ := (1 - u_h) ^ p * (1 - u_l) ^ q_cnt
  have hL0 : 0 < L := mul_pos (pow_pos (sub_pos.mpr huh1) p) (pow_pos (sub_pos.mpr hul1) q_cnt)
  have hL1 : L ≤ 1 := mul_le_one_aux (pow_nonneg (sub_pos.mpr huh1).le _)
    (pow_le_one₀ (sub_pos.mpr huh1).le (by linarith))
    (pow_nonneg (sub_pos.mpr hul1).le _) (pow_le_one₀ (sub_pos.mpr hul1).le (by linarith))
  have hprod : L * L⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
  have h1mL : 1 - L ≤ L⁻¹ - 1 := by nlinarith
  rw [FloatingPoint.etaMixed_def, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma norm_toLp_le_of_abs_le {m : ℕ} {u w : Fin m → ℝ}
    (h : ∀ i, |u i| ≤ w i) : ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (h i) 2

private lemma norm_toLp_abs_eq {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ |v i|)‖ = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

private lemma norm_sub_le_of_abs_sub_le {m : ℕ} {w v : Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |w i - v i| ≤ C * |v i|) :
    ‖WithLp.toLp 2 (w - v)‖ ≤ C * ‖WithLp.toLp 2 v‖ := by
  have hle := norm_toLp_le_of_abs_le h
  have hsmul : WithLp.toLp 2 (fun i ↦ C * |v i|) = C • WithLp.toLp 2 (fun i ↦ |v i|) := rfl
  rwa [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, norm_toLp_abs_eq] at hle

private lemma sum_abs_mul_le_norm_toLp {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i : Fin m, |x i| * |y i| ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  let xabs : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ |x i|)
  let yabs : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ |y i|)
  have hinner : @inner ℝ _ _ xabs yabs = ∑ i : Fin m, |x i| * |y i| := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [xabs, yabs, mul_comm]
  calc ∑ i : Fin m, |x i| * |y i|
      = @inner ℝ _ _ xabs yabs := hinner.symm
    _ ≤ |@inner ℝ _ _ xabs yabs| := le_abs_self _
    _ ≤ ‖xabs‖ * ‖yabs‖ := abs_real_inner_le_norm xabs yabs
    _ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
        rw [norm_toLp_abs_eq x, norm_toLp_abs_eq y]

/-- Two-sided enclosure for mixed-precision Euclidean norm evaluation `flNormHighToLow`:
for `0 ≤ u_h < 1`, `u_l < 1`, and perturbation bounds `u_h` on `(δMul, δAdd, δSqrt)` and `u_l` on
`δConv`, `a * ‖WithLp.toLp 2 x‖ ≤ flNormHighToLow x δMul δAdd δSqrt δConv ≤ a⁻¹ * ‖WithLp.toLp 2 x‖`
with `a = (1 - u_h) ^ (m + 1) * (1 - u_l)`. -/
theorem flNormHighToLow_sandwich {m : ℕ} (x δMul δAdd : Fin m → ℝ) (δSqrt δConv : ℝ)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul1 : u_l < 1)
    (hδMul : ∀ i, |δMul i| ≤ u_h) (hδAdd : ∀ i, |δAdd i| ≤ u_h)
    (hδSqrt : |δSqrt| ≤ u_h) (hδConv : |δConv| ≤ u_l) :
    (1 - u_h) ^ (m + 1) * (1 - u_l) * ‖WithLp.toLp 2 x‖ ≤
        flNormHighToLow x δMul δAdd δSqrt δConv ∧
      flNormHighToLow x δMul δAdd δSqrt δConv ≤
        ((1 - u_h) ^ (m + 1) * (1 - u_l))⁻¹ * ‖WithLp.toLp 2 x‖ := by
  have hh_pos : 0 < 1 - u_h := sub_pos.mpr huh1
  have hl_pos : 0 < 1 - u_l := sub_pos.mpr hul1
  have hsum_eq : ∑ i : Fin m, x i ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  obtain ⟨hdot_low, _, hdot_high⟩ :=
    FloatingPoint.flDot_self_bounds x δMul δAdd huh0 huh1 hδMul hδAdd
  rw [hsum_eq] at hdot_low hdot_high
  have hpow_pos : 0 < (1 - u_h) ^ m := pow_pos hh_pos m
  have hpow_le : (1 - u_h) ^ m ≤ 1 := pow_le_one₀ hh_pos.le (by linarith)
  have hinv_ge : 1 ≤ ((1 - u_h) ^ m)⁻¹ := (one_le_inv₀ hpow_pos).mpr hpow_le
  have hsqrt_low : (1 - u_h) ^ m * ‖WithLp.toLp 2 x‖ ≤
      Real.sqrt (FloatingPoint.flDot x x δMul δAdd) := by
    have hpow_sq : ((1 - u_h) ^ m) ^ 2 ≤ (1 - u_h) ^ m := by nlinarith
    have hsq_le : ((1 - u_h) ^ m * ‖WithLp.toLp 2 x‖) ^ 2 ≤ FloatingPoint.flDot x x δMul δAdd :=
      le_trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hpow_sq (sq_nonneg _)) hdot_low
    simpa only [Real.sqrt_sq (mul_nonneg hpow_pos.le (norm_nonneg _))] using
      Real.sqrt_le_sqrt hsq_le
  have hsqrt_high : Real.sqrt (FloatingPoint.flDot x x δMul δAdd) ≤
      ((1 - u_h) ^ m)⁻¹ * ‖WithLp.toLp 2 x‖ := by
    have hinv_sq : ((1 - u_h) ^ m)⁻¹ ≤ (((1 - u_h) ^ m)⁻¹) ^ 2 := by nlinarith
    have hsq_le : FloatingPoint.flDot x x δMul δAdd ≤
        (((1 - u_h) ^ m)⁻¹ * ‖WithLp.toLp 2 x‖) ^ 2 :=
      hdot_high.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _))
    simpa only [Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hpow_pos.le) (norm_nonneg _))] using
      Real.sqrt_le_sqrt hsq_le
  obtain ⟨hsf_l, hsf_h⟩ := sandwich_of_abs_le huh1 hδSqrt
  obtain ⟨hcv_l, hcv_h⟩ := sandwich_of_abs_le hul1 hδConv
  have hsqrt_nn : 0 ≤ Real.sqrt (FloatingPoint.flDot x x δMul δAdd) := Real.sqrt_nonneg _
  have hsf_nn : 0 ≤ 1 + δSqrt := le_trans hh_pos.le hsf_l
  have hcv_nn : 0 ≤ 1 + δConv := le_trans hl_pos.le hcv_l
  rw [flNormHighToLow_def, FloatingPoint.flSqrt_def]
  constructor
  · have h1 := mul_le_mul hsqrt_low hsf_l hh_pos.le hsqrt_nn
    have h2 := mul_le_mul_of_nonneg_left hcv_l (mul_nonneg hsqrt_nn hsf_nn)
    calc (1 - u_h) ^ (m + 1) * (1 - u_l) * ‖WithLp.toLp 2 x‖
        = (1 - u_h) ^ m * ‖WithLp.toLp 2 x‖ * (1 - u_h) * (1 - u_l) := by rw [pow_succ]; ring
      _ ≤ Real.sqrt (FloatingPoint.flDot x x δMul δAdd) * (1 + δSqrt) * (1 - u_l) :=
          mul_le_mul_of_nonneg_right h1 hl_pos.le
      _ ≤ Real.sqrt (FloatingPoint.flDot x x δMul δAdd) * (1 + δSqrt) * (1 + δConv) := h2
  · have h1 := mul_le_mul hsqrt_high hsf_h hsf_nn
      (mul_nonneg (inv_nonneg.mpr hpow_pos.le) (norm_nonneg _))
    calc Real.sqrt (FloatingPoint.flDot x x δMul δAdd) * (1 + δSqrt) * (1 + δConv)
        ≤ ((1 - u_h) ^ m)⁻¹ * ‖WithLp.toLp 2 x‖ * (1 - u_h)⁻¹ * (1 - u_l)⁻¹ :=
          mul_le_mul h1 hcv_h hcv_nn (by positivity)
      _ = ((1 - u_h) ^ (m + 1) * (1 - u_l))⁻¹ * ‖WithLp.toLp 2 x‖ := by
          rw [pow_succ, mul_inv, mul_inv]; ring

/-- All-orders forward error bound for the computed Householder target scalar `mpHouseholderAlpha`,
valid for every vector `x : Fin m → ℝ` (including `x = 0`). -/
theorem abs_mpHouseholderAlpha_sub_le {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    |mpHouseholderAlpha x ρ - householderAlpha x| ≤
      FloatingPoint.etaMixed u_h u_l (m + 1) 1 * ‖WithLp.toLp 2 x‖ := by
  by_cases hx : x = 0
  · subst hx
    have h0 : ‖WithLp.toLp 2 (0 : Fin m → ℝ)‖ = 0 := by simp
    have hr := flNormHighToLow_sandwich (0 : Fin m → ℝ) ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX
      huh0 huh1 hul1 hρ.dotXMul_le hρ.dotXAdd_le hρ.sqrtX_le hρ.convX_le
    rw [h0, mul_zero, mul_zero] at hr
    have hr0 : flNormHighToLow (0 : Fin m → ℝ) ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX = 0 :=
      le_antisymm hr.2 hr.1
    rw [mpHouseholderAlpha_def, householderAlpha_def, hr0, h0]
    simp
  · have hx_pos : 0 < ‖WithLp.toLp 2 x‖ :=
      norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h)
    have hr := flNormHighToLow_sandwich x ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX huh0 huh1 hul1
      hρ.dotXMul_le hρ.dotXAdd_le hρ.sqrtX_le hρ.convX_le
    set r_x := flNormHighToLow x ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX
    have hq : |r_x / ‖WithLp.toLp 2 x‖ - 1| ≤ FloatingPoint.etaMixed u_h u_l (m + 1) 1 :=
      abs_sub_one_le_etaMixed_of_sandwich (m + 1) 1 huh0 huh1 hul0 hul1
        (by simpa only [pow_one] using (le_div_iff₀ hx_pos).mpr hr.1)
        (by simpa only [pow_one] using (div_le_iff₀ hx_pos).mpr hr.2)
    have hdiff : mpHouseholderAlpha x ρ - householderAlpha x =
        -signNonzero (x 0) * ((r_x / ‖WithLp.toLp 2 x‖ - 1) * ‖WithLp.toLp 2 x‖) := by
      rw [mpHouseholderAlpha_def, householderAlpha_def]; field_simp [hx_pos.ne']; ring
    rw [hdiff, abs_mul, abs_neg, abs_signNonzero, one_mul, abs_mul,
      abs_of_pos hx_pos]
    exact mul_le_mul_of_nonneg_right hq hx_pos.le

/-- Comparison between the diagonal-entry error constant `etaMixed u_h u_l (m + 1) 1` and the
all-orders application constant `epsilonMp u_h u_l m`. -/
theorem etaMixed_alpha_le_epsilonMp {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) (m : ℕ) :
    FloatingPoint.etaMixed u_h u_l (m + 1) 1 ≤ epsilonMp u_h u_l m := by
  have hmono := FloatingPoint.etaMixed_mono huh0 le_rfl huh1 hul0 le_rfl hul1
    (le_refl (m + 1)) (by omega : 1 ≤ 4)
  have h1 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 1)
  have h2 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 (m + 1) 4
  have h3 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 1
  have h4 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 3)
  rw [epsilonMp_def]
  nlinarith

/-- Forward error bound for `mpHouseholderAlpha x ρ` in terms of `epsilonMp u_h u_l m`, valid
for all `x : Fin m → ℝ` including `x = 0`. -/
theorem abs_mpHouseholderAlpha_sub_le_epsilonMp {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    |mpHouseholderAlpha x ρ - householderAlpha x| ≤ epsilonMp u_h u_l m * ‖WithLp.toLp 2 x‖ :=
  (abs_mpHouseholderAlpha_sub_le x huh0 huh1 hul0 hul1 hρ).trans
    (mul_le_mul_of_nonneg_right (etaMixed_alpha_le_epsilonMp huh0 huh1 hul0 hul1 m)
      (norm_nonneg _))

end NormAndAlpha

/-! ### 2. Unified mixed-precision reflector decomposition and forward error bounds -/

section ReflectorConstruction

private lemma mpHouseholder_z_step {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    let b_fac := (1 - u_h) ^ (m + 1) * (1 - u_l) ^ 2
    ∃ g : ℝ,
      b_fac ≤ g ∧ g ≤ b_fac⁻¹ ∧
      mpHouseholderUnnormVec x ρ 0 = g * householderUnnormVec x 0 ∧
      (∀ i : Fin m, i ≠ 0 → mpHouseholderUnnormVec x ρ i = householderUnnormVec x i) ∧
      mpHouseholderUnnormVec x ρ ≠ 0 := by
  dsimp only
  have hh_pos : 0 < 1 - u_h := sub_pos.mpr huh1
  have hl_pos : 0 < 1 - u_l := sub_pos.mpr hul1
  set a : ℝ := (1 - u_h) ^ (m + 1) * (1 - u_l)
  have ha_pos : 0 < a := mul_pos (pow_pos hh_pos (m + 1)) hl_pos
  have ha_le : a ≤ 1 := mul_le_one_aux (pow_nonneg hh_pos.le _)
    (pow_le_one₀ hh_pos.le (by linarith)) hl_pos.le (by linarith)
  have h1_le_ainv : 1 ≤ a⁻¹ := (one_le_inv₀ ha_pos).mpr ha_le
  have hx_norm_pos : 0 < ‖WithLp.toLp 2 x‖ :=
    norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h)
  have hz0_ne : householderUnnormVec x 0 ≠ 0 :=
    abs_pos.mp (pos_abs_householderUnnormVec_zero hx)
  obtain ⟨hrx_low, hrx_high⟩ := flNormHighToLow_sandwich x ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX
    huh0 huh1 hul1 hρ.dotXMul_le hρ.dotXAdd_le hρ.sqrtX_le hρ.convX_le
  set r_x := flNormHighToLow x ρ.dotXMul ρ.dotXAdd ρ.sqrtX ρ.convX
  have hratio_sw : a ≤ (x 0 - mpHouseholderAlpha x ρ) / householderUnnormVec x 0 ∧
      (x 0 - mpHouseholderAlpha x ρ) / householderUnnormVec x 0 ≤ a⁻¹ := by
    have hz0_eq : householderUnnormVec x 0 =
        signNonzero (x 0) * (|x 0| + ‖WithLp.toLp 2 x‖) := by
      calc householderUnnormVec x 0
          = x 0 - -signNonzero (x 0) * ‖WithLp.toLp 2 x‖ := by
            rw [householderUnnormVec_apply_zero, householderAlpha_def]
        _ = signNonzero (x 0) * |x 0| + signNonzero (x 0) * ‖WithLp.toLp 2 x‖ := by
            rw [signNonzero_mul_abs]; ring
        _ = signNonzero (x 0) * (|x 0| + ‖WithLp.toLp 2 x‖) := by ring
    have hnum_eq : x 0 - mpHouseholderAlpha x ρ = signNonzero (x 0) * (|x 0| + r_x) := by
      calc x 0 - mpHouseholderAlpha x ρ
          = x 0 - -signNonzero (x 0) * r_x := by rw [mpHouseholderAlpha_def]
        _ = signNonzero (x 0) * |x 0| + signNonzero (x 0) * r_x := by
            rw [signNonzero_mul_abs]; ring
        _ = signNonzero (x 0) * (|x 0| + r_x) := by ring
    rw [hnum_eq, hz0_eq, mul_div_mul_left _ _ (signNonzero_ne_zero (x 0))]
    have hden_pos : 0 < |x 0| + ‖WithLp.toLp 2 x‖ :=
      add_pos_of_nonneg_of_pos (abs_nonneg _) hx_norm_pos
    have hax0 : a * |x 0| ≤ |x 0| := mul_le_of_le_one_left (abs_nonneg _) ha_le
    have hx0a : |x 0| ≤ a⁻¹ * |x 0| := le_mul_of_one_le_left (abs_nonneg _) h1_le_ainv
    rw [le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hsub_low, hsub_high⟩ := sandwich_of_abs_le hul1 hρ.subZ0_le
  set g : ℝ := (1 + ρ.subZ0) * ((x 0 - mpHouseholderAlpha x ρ) / householderUnnormVec x 0)
  obtain ⟨hg_low, hg_high⟩ := sandwich_mul hl_pos ha_pos hsub_low hsub_high hratio_sw.1 hratio_sw.2
  have hb_eq : (1 - u_h) ^ (m + 1) * (1 - u_l) ^ 2 = (1 - u_l) * a := by simp only [a]; ring
  have hg_pos : 0 < g := lt_of_lt_of_le (mul_pos hl_pos ha_pos) hg_low
  have hzhat0_eq : mpHouseholderUnnormVec x ρ 0 = g * householderUnnormVec x 0 := by
    rw [mpHouseholderUnnormVec_apply_zero, FloatingPoint.flSub_def]
    simp only [g]; field_simp [hz0_ne]
  have hzhat_ne : mpHouseholderUnnormVec x ρ ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; rw [hzhat0_eq] at h; exact (mul_ne_zero hg_pos.ne' hz0_ne) h
  refine ⟨g, hb_eq ▸ hg_low, hb_eq ▸ hg_high, hzhat0_eq, fun i hi ↦ ?_, hzhat_ne⟩
  rw [mpHouseholderUnnormVec_apply_ne x ρ hi, householderUnnormVec_apply_ne x hi]

private lemma mpHouseholder_q_ratios {b_fac g t : ℝ} (hb_pos : 0 < b_fac) (hb_le : b_fac ≤ 1)
    (ht_pos : 0 < t) (hg_l : b_fac ≤ g) (hg_h : g ≤ b_fac⁻¹)
    (ht_sq_eq : ∃ v0sq : ℝ, 0 ≤ v0sq ∧ v0sq ≤ 1 ∧ t ^ 2 = 1 + (g ^ 2 - 1) * v0sq) :
    (b_fac ≤ g / t ∧ g / t ≤ b_fac⁻¹) ∧ (b_fac ≤ 1 / t ∧ 1 / t ≤ b_fac⁻¹) := by
  obtain ⟨v0sq, hv0, hv1, htsq⟩ := ht_sq_eq
  have hg_pos : 0 < g := lt_of_lt_of_le hb_pos hg_l
  have hb_inv_ge : 1 ≤ b_fac⁻¹ := (one_le_inv₀ hb_pos).mpr hb_le
  have hb_le_ginv : b_fac ≤ g⁻¹ := (sandwich_inv hb_pos hg_l hg_h).1
  have hginv_le_binv : g⁻¹ ≤ b_fac⁻¹ := inv_anti₀ hb_pos hg_l
  rcases le_or_gt g 1 with hg1 | hg1
  · have hgm1 : g ^ 2 - 1 ≤ 0 := by nlinarith
    have h1 : (g ^ 2 - 1) * 1 ≤ (g ^ 2 - 1) * v0sq := mul_le_mul_of_nonpos_left hv1 hgm1
    have h2 : (g ^ 2 - 1) * v0sq ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hgm1 hv0
    have hg_le_t : g ≤ t := (sq_le_sq₀ hg_pos.le ht_pos.le).mp (by linarith)
    have ht_le_1 : t ≤ 1 := (sq_le_sq₀ ht_pos.le zero_le_one).mp (by linarith)
    refine ⟨⟨le_trans hg_l ((le_div_iff₀ ht_pos).mpr (mul_le_of_le_one_right hg_pos.le ht_le_1)),
        le_trans ((div_le_one ht_pos).mpr hg_le_t) hb_inv_ge⟩,
      ⟨le_trans hb_le (one_le_one_div ht_pos ht_le_1),
        by simpa only [one_div] using le_trans (inv_anti₀ hg_pos hg_le_t) hginv_le_binv⟩⟩
  · have hgm1 : 0 ≤ g ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hg1.le)
    have h1 : 0 ≤ (g ^ 2 - 1) * v0sq := mul_nonneg hgm1 hv0
    have h2 : (g ^ 2 - 1) * v0sq ≤ (g ^ 2 - 1) * 1 := mul_le_mul_of_nonneg_left hv1 hgm1
    have h1_le_t : 1 ≤ t := (sq_le_sq₀ zero_le_one ht_pos.le).mp (by linarith)
    have ht_le_g : t ≤ g := (sq_le_sq₀ ht_pos.le hg_pos.le).mp (by linarith)
    refine ⟨⟨le_trans hb_le ((one_le_div ht_pos).mpr ht_le_g),
        le_trans (div_le_self hg_pos.le h1_le_t) hg_h⟩,
      ⟨by simpa only [one_div] using le_trans hb_le_ginv (inv_anti₀ ht_pos ht_le_g),
        le_trans ((div_le_one ht_pos).mpr h1_le_t) hb_inv_ge⟩⟩

private lemma mpHouseholder_q_step {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    let q : Fin m → ℝ := (‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖)⁻¹ •
      mpHouseholderUnnormVec x ρ
    let b_fac : ℝ := (1 - u_h) ^ (m + 1) * (1 - u_l) ^ 2
    mpHouseholderUnnormVec x ρ ≠ 0 ∧ ‖WithLp.toLp 2 q‖ = 1 ∧
      ∃ ratio : Fin m → ℝ,
        (∀ i, b_fac ≤ ratio i ∧ ratio i ≤ b_fac⁻¹) ∧
        (∀ i, q i = ratio i * householderUnitVec x i) := by
  dsimp only
  have hh_pos : 0 < 1 - u_h := sub_pos.mpr huh1
  have hl_pos : 0 < 1 - u_l := sub_pos.mpr hul1
  set b_fac : ℝ := (1 - u_h) ^ (m + 1) * (1 - u_l) ^ 2
  have hb_pos : 0 < b_fac := mul_pos (pow_pos hh_pos (m + 1)) (pow_pos hl_pos 2)
  have hb_le : b_fac ≤ 1 := mul_le_one_aux (pow_nonneg hh_pos.le _)
    (pow_le_one₀ hh_pos.le (by linarith)) (pow_nonneg hl_pos.le _)
    (pow_le_one₀ hl_pos.le (by linarith))
  obtain ⟨g, hg_l, hg_h, hzhat0, hzhat_tail, hzhat_ne⟩ :=
    mpHouseholder_z_step hx huh0 huh1 hul0 hul1 hρ
  have hz_norm_pos : 0 < ‖WithLp.toLp 2 (householderUnnormVec x)‖ :=
    norm_pos_iff.mpr fun h ↦ householderUnnormVec_ne_zero hx (congrArg WithLp.ofLp h)
  have hzhat_norm_pos : 0 < ‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖ :=
    norm_pos_iff.mpr fun h ↦ hzhat_ne (congrArg WithLp.ofLp h)
  set t : ℝ := ‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖ /
    ‖WithLp.toLp 2 (householderUnnormVec x)‖
  have ht_pos : 0 < t := div_pos hzhat_norm_pos hz_norm_pos
  have hv_norm : ‖WithLp.toLp 2 (householderUnitVec x)‖ = 1 := norm_householderUnitVec hx
  have hv0_sq : 0 ≤ householderUnitVec x 0 ^ 2 ∧ householderUnitVec x 0 ^ 2 ≤ 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    have hsum : ∑ i : Fin m, householderUnitVec x i ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (householderUnitVec x))
      rw [hv_norm, one_pow] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
    rw [← hsum]; exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ 0)
  have ht_sq_eq : t ^ 2 = 1 + (g ^ 2 - 1) * householderUnitVec x 0 ^ 2 := by
    have hnorm_zhat_sq : ‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖ ^ 2 =
        (g ^ 2 - 1) * householderUnnormVec x 0 ^ 2 +
          ‖WithLp.toLp 2 (householderUnnormVec x)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m)),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ householderUnnormVec x i ^ 2)
          (Finset.mem_univ (0 : Fin m))]
      have htail_sq : ∑ i ∈ Finset.univ.erase 0, mpHouseholderUnnormVec x ρ i ^ 2 =
          ∑ i ∈ Finset.univ.erase 0, householderUnnormVec x i ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hzhat_tail i (Finset.ne_of_mem_erase hi)]
      rw [htail_sq, hzhat0]; ring
    have hz0_eq_v : householderUnnormVec x 0 =
        ‖WithLp.toLp 2 (householderUnnormVec x)‖ * householderUnitVec x 0 := by
      have hv0 : householderUnitVec x 0 =
          (‖WithLp.toLp 2 (householderUnnormVec x)‖)⁻¹ * householderUnnormVec x 0 := by
        rw [householderUnitVec_def]; simp
      rw [hv0]; field_simp [hz_norm_pos.ne']
    rw [show t = ‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖ /
        ‖WithLp.toLp 2 (householderUnnormVec x)‖ from rfl, div_pow, hnorm_zhat_sq, hz0_eq_v]
    field_simp [hz_norm_pos.ne']; ring
  obtain ⟨hgt_sw, h1t_sw⟩ := mpHouseholder_q_ratios hb_pos hb_le ht_pos hg_l hg_h
    ⟨householderUnitVec x 0 ^ 2, hv0_sq.1, hv0_sq.2, ht_sq_eq⟩
  have hq_norm : ‖WithLp.toLp 2 ((‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖)⁻¹ •
      mpHouseholderUnnormVec x ρ)‖ = 1 := by
    change ‖(‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖)⁻¹ •
      WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzhat_norm_pos),
      inv_mul_cancel₀ hzhat_norm_pos.ne']
  refine ⟨hzhat_ne, hq_norm, fun i ↦ if i = 0 then g / t else 1 / t, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact hgt_sw
    · simp only [hi, ↓reduceIte]; simpa only [one_div] using h1t_sw
  · by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, hzhat0, t]
      rw [householderUnitVec_def, Pi.smul_apply, smul_eq_mul]
      field_simp [hzhat_norm_pos.ne', hz_norm_pos.ne']
    · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hzhat_tail i hi, t]
      rw [householderUnitVec_def, Pi.smul_apply, smul_eq_mul]
      field_simp [hzhat_norm_pos.ne', hz_norm_pos.ne']

private lemma reflector_intermediate_decomp {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    ∃ (p : Fin m → ℝ) (c s lam : ℝ),
      0 < c ∧ 0 < s ∧ 0 < lam ∧ (1 - u_l) ^ (m + 1) ≤ lam ∧ lam ≤ ((1 - u_l) ^ (m + 1))⁻¹ ∧
      ‖WithLp.toLp 2 p‖ = 1 ∧
      mpHouseholderUnnormVec x ρ ≠ 0 ∧
      mpHouseholderVec x ρ = (s / c) • p ∧
      mpHouseholderBeta x ρ = 2 * lam * c ^ 2 / s ^ 2 ∧
      (∀ i, |mpHouseholderVec x ρ i - householderUnitVec x i| ≤
        FloatingPoint.etaMixed u_h u_l (2 * m + 2) 4 * |householderUnitVec x i|) ∧
      |mpHouseholderBeta x ρ - householderBeta (householderUnitVec x)| ≤
        FloatingPoint.etaMixed u_h u_l (2 * m + 2) (m + 5) *
          |householderBeta (householderUnitVec x)| ∧
      ‖WithLp.toLp 2 (p - householderUnitVec x)‖ ≤
        FloatingPoint.etaMixed u_h u_l (m + 1) 4 := by
  have hh_pos : 0 < 1 - u_h := sub_pos.mpr huh1
  have hl_pos : 0 < 1 - u_l := sub_pos.mpr hul1
  set a : ℝ := (1 - u_h) ^ (m + 1) * (1 - u_l)
  set b_fac : ℝ := (1 - u_h) ^ (m + 1) * (1 - u_l) ^ 2
  have ha_pos : 0 < a := mul_pos (pow_pos hh_pos (m + 1)) hl_pos
  have hb_pos : 0 < b_fac := mul_pos (pow_pos hh_pos (m + 1)) (pow_pos hl_pos 2)
  have hb_eq_a : b_fac = a * (1 - u_l) := by simp only [b_fac, a]; ring
  set q : Fin m → ℝ := (‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖)⁻¹ •
    mpHouseholderUnnormVec x ρ
  obtain ⟨hzhat_ne, hq_norm, ratio, hratio_sw, hq_eq⟩ :=
    mpHouseholder_q_step hx huh0 huh1 hul0 hul1 hρ
  have hzhat_norm_pos : 0 < ‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖ :=
    norm_pos_iff.mpr fun h ↦ hzhat_ne (congrArg WithLp.ofLp h)
  set r_z := flNormHighToLow (mpHouseholderUnnormVec x ρ) ρ.dotZMul ρ.dotZAdd ρ.sqrtZ ρ.convZ
  set c : ℝ := r_z / ‖WithLp.toLp 2 (mpHouseholderUnnormVec x ρ)‖
  obtain ⟨hrz_low, hrz_high⟩ := flNormHighToLow_sandwich (mpHouseholderUnnormVec x ρ)
    ρ.dotZMul ρ.dotZAdd ρ.sqrtZ ρ.convZ huh0 huh1 hul1
    hρ.dotZMul_le hρ.dotZAdd_le hρ.sqrtZ_le hρ.convZ_le
  have hc_low : a ≤ c := (le_div_iff₀ hzhat_norm_pos).mpr hrz_low
  have hc_high : c ≤ a⁻¹ := (div_le_iff₀ hzhat_norm_pos).mpr hrz_high
  have hc_pos : 0 < c := lt_of_lt_of_le ha_pos hc_low
  obtain ⟨hc_inv_low, hc_inv_high⟩ := sandwich_inv ha_pos hc_low hc_high
  set d : Fin m → ℝ := fun i ↦ 1 + ρ.divV i
  have hd_sw : ∀ i, 1 - u_l ≤ d i ∧ d i ≤ (1 - u_l)⁻¹ :=
    fun i ↦ sandwich_of_abs_le hul1 (hρ.divV_le i)
  have hvhat_eq : ∀ i, mpHouseholderVec x ρ i = c⁻¹ * (d i * q i) := fun i ↦ by
    rw [mpHouseholderVec_apply]
    simp only [c, d, q, r_z, Pi.smul_apply, smul_eq_mul]
    field_simp [hc_pos.ne', hzhat_norm_pos.ne']
  set s_sq : ℝ := ∑ i : Fin m, (d i * q i) ^ 2
  have hq_sum_sq : ∑ i : Fin m, q i ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 q)
    rw [hq_norm, one_pow] at hsq; simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hs_sq_sw : (1 - u_l) ^ 2 ≤ s_sq ∧ s_sq ≤ ((1 - u_l) ^ 2)⁻¹ := by
    have hpt : ∀ i, (1 - u_l) ^ 2 * q i ^ 2 ≤ (d i * q i) ^ 2 ∧
        (d i * q i) ^ 2 ≤ ((1 - u_l) ^ 2)⁻¹ * q i ^ 2 := fun i ↦ by
      obtain ⟨hdl, hdh⟩ := hd_sw i
      rw [mul_pow]
      exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl_pos.le hdl 2) (sq_nonneg _),
        mul_le_mul_of_nonneg_right
          (by rw [← inv_pow]; exact pow_le_pow_left₀ (le_trans hl_pos.le hdl) hdh 2) (sq_nonneg _)⟩
    have hlo : (1 - u_l) ^ 2 * (∑ i : Fin m, q i ^ 2) ≤ s_sq := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hpt i).1
    have hhi : s_sq ≤ ((1 - u_l) ^ 2)⁻¹ * (∑ i : Fin m, q i ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hpt i).2
    rw [hq_sum_sq, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩
  set s : ℝ := Real.sqrt s_sq
  have hs_sq_eq : s ^ 2 = s_sq := Real.sq_sqrt (le_trans (sq_nonneg _) hs_sq_sw.1)
  have hs_low : 1 - u_l ≤ s := by
    have h := Real.sqrt_le_sqrt hs_sq_sw.1; rwa [Real.sqrt_sq hl_pos.le] at h
  have hs_high : s ≤ (1 - u_l)⁻¹ := by
    have h := Real.sqrt_le_sqrt hs_sq_sw.2
    rw [← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hl_pos.le)] at h; exact h
  have hs_pos : 0 < s := lt_of_lt_of_le hl_pos hs_low
  obtain ⟨hs_inv_low, hs_inv_high⟩ := sandwich_inv hl_pos hs_low hs_high
  set p : Fin m → ℝ := fun i ↦ (d i * q i) / s
  have hp_norm : ‖WithLp.toLp 2 p‖ = 1 := by
    have hsq1 : ‖WithLp.toLp 2 p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, p, div_pow, ← Finset.sum_div]
      change s_sq / s ^ 2 = 1; rw [← hs_sq_eq, div_self (pow_ne_zero 2 hs_pos.ne')]
    nlinarith [norm_nonneg (WithLp.toLp 2 p)]
  have hvhat_smul : mpHouseholderVec x ρ = (s / c) • p := by
    ext i; rw [hvhat_eq i, Pi.smul_apply, smul_eq_mul]; simp only [p]
    field_simp [hs_pos.ne', hc_pos.ne']
  have hvhat_norm_sq : ‖WithLp.toLp 2 (mpHouseholderVec x ρ)‖ ^ 2 = s ^ 2 / c ^ 2 := by
    have hvec_smul : WithLp.toLp 2 (mpHouseholderVec x ρ) = (s / c) • WithLp.toLp 2 p := by
      rw [hvhat_smul]; rfl
    rw [hvec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs_pos hc_pos), hp_norm,
      mul_one, div_pow]
  set F : ℝ :=
    FloatingPoint.flDot (mpHouseholderVec x ρ) (mpHouseholderVec x ρ) ρ.dotVMul ρ.dotVAdd
  have hF_sw : (1 - u_l) ^ m * (s ^ 2 / c ^ 2) ≤ F ∧
      F ≤ ((1 - u_l) ^ m)⁻¹ * (s ^ 2 / c ^ 2) := by
    have hsum_vhat : ∑ i : Fin m, mpHouseholderVec x ρ i ^ 2 = s ^ 2 / c ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (mpHouseholderVec x ρ))
      rw [hvhat_norm_sq] at hsq; simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
    obtain ⟨hFl, _, hFh⟩ := FloatingPoint.flDot_self_bounds (mpHouseholderVec x ρ)
      ρ.dotVMul ρ.dotVAdd hul0 hul1 hρ.dotVMul_le hρ.dotVAdd_le
    rw [hsum_vhat] at hFl hFh; exact ⟨hFl, hFh⟩
  have hsc_pos : 0 < s ^ 2 / c ^ 2 := div_pos (sq_pos_of_pos hs_pos) (sq_pos_of_pos hc_pos)
  set xi : ℝ := F / (s ^ 2 / c ^ 2)
  obtain ⟨hxi_inv_low, hxi_inv_high⟩ := sandwich_inv (pow_pos hl_pos m)
    ((le_div_iff₀ hsc_pos).mpr hF_sw.1) ((div_le_iff₀ hsc_pos).mpr hF_sw.2)
  obtain ⟨hbeta_d_low, hbeta_d_high⟩ := sandwich_of_abs_le hul1 hρ.divBeta_le
  set lam : ℝ := (1 + ρ.divBeta) / xi
  obtain ⟨hlam_low, hlam_high⟩ :=
    sandwich_mul hl_pos (pow_pos hl_pos m) hbeta_d_low hbeta_d_high hxi_inv_low hxi_inv_high
  have hlam_low' : (1 - u_l) ^ (m + 1) ≤ lam := by
    rw [pow_succ']; dsimp only [lam]; rw [div_eq_mul_inv]; exact hlam_low
  have hlam_high' : lam ≤ ((1 - u_l) ^ (m + 1))⁻¹ := by
    rw [pow_succ']; dsimp only [lam]; rw [div_eq_mul_inv]; exact hlam_high
  have hlam_pos : 0 < lam := lt_of_lt_of_le (pow_pos hl_pos (m + 1)) hlam_low'
  have hbeta_eq : mpHouseholderBeta x ρ = 2 * lam * c ^ 2 / s ^ 2 := by
    rw [mpHouseholderBeta_def]
    change (2 / F) * (1 + ρ.divBeta) = 2 * ((1 + ρ.divBeta) / (F / (s ^ 2 / c ^ 2))) * c ^ 2 / s ^ 2
    have hF_pos : 0 < F := lt_of_lt_of_le (mul_pos (pow_pos hl_pos m) hsc_pos) hF_sw.1
    field_simp [hF_pos.ne', hs_pos.ne', hc_pos.ne']
  have hv_comp : ∀ i, |mpHouseholderVec x ρ i - householderUnitVec x i| ≤
      FloatingPoint.etaMixed u_h u_l (2 * m + 2) 4 * |householderUnitVec x i| := by
    intro i
    obtain ⟨hdl, hdh⟩ := hd_sw i
    obtain ⟨hdq_l, hdq_h⟩ :=
      sandwich_mul hl_pos hb_pos hdl hdh (hratio_sw i).1 (hratio_sw i).2
    obtain ⟨hkap_l, hkap_h⟩ :=
      sandwich_mul ha_pos (mul_pos hl_pos hb_pos) hc_inv_low hc_inv_high hdq_l hdq_h
    have hLv_eq : a * ((1 - u_l) * b_fac) = (1 - u_h) ^ (2 * m + 2) * (1 - u_l) ^ 4 := by
      simp only [hb_eq_a, a]; ring
    have hkap_diff := abs_sub_one_le_etaMixed_of_sandwich (2 * m + 2) 4 huh0 huh1 hul0 hul1
      (hLv_eq ▸ hkap_l) (hLv_eq ▸ hkap_h)
    have hqi : q i = ratio i * householderUnitVec x i := hq_eq i
    have hvhat_factor : mpHouseholderVec x ρ i - householderUnitVec x i =
        (c⁻¹ * (d i * ratio i) - 1) * householderUnitVec x i := by
      rw [hvhat_eq i, hqi]; ring
    rw [hvhat_factor, abs_mul]; exact mul_le_mul_of_nonneg_right hkap_diff (abs_nonneg _)
  have hbeta_bd : |mpHouseholderBeta x ρ - householderBeta (householderUnitVec x)| ≤
      FloatingPoint.etaMixed u_h u_l (2 * m + 2) (m + 5) *
        |householderBeta (householderUnitVec x)| := by
    rw [householderBeta_householderUnitVec hx, hbeta_eq]
    have hc2_sw : a ^ 2 ≤ c ^ 2 ∧ c ^ 2 ≤ (a ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact ⟨pow_le_pow_left₀ ha_pos.le hc_low 2, pow_le_pow_left₀ hc_pos.le hc_high 2⟩
    have hs2_sw : (1 - u_l) ^ 2 ≤ (s ^ 2)⁻¹ ∧ (s ^ 2)⁻¹ ≤ ((1 - u_l) ^ 2)⁻¹ := by
      rw [← inv_pow, ← inv_pow]
      exact ⟨pow_le_pow_left₀ hl_pos.le hs_inv_low 2,
        pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hs_inv_high 2⟩
    obtain ⟨hlc_l, hlc_h⟩ := sandwich_mul (pow_pos hl_pos (m + 1)) (pow_pos ha_pos 2)
      hlam_low' hlam_high' hc2_sw.1 hc2_sw.2
    obtain ⟨hkb_l, hkb_h⟩ := sandwich_mul (mul_pos (pow_pos hl_pos (m + 1)) (pow_pos ha_pos 2))
      (pow_pos hl_pos 2) hlc_l hlc_h hs2_sw.1 hs2_sw.2
    have hLb_eq : (1 - u_l) ^ (m + 1) * a ^ 2 * (1 - u_l) ^ 2 =
        (1 - u_h) ^ (2 * m + 2) * (1 - u_l) ^ (m + 5) := by simp only [a]; ring
    have hkb_diff := abs_sub_one_le_etaMixed_of_sandwich (2 * m + 2) (m + 5) huh0 huh1 hul0 hul1
      (hLb_eq ▸ hkb_l) (hLb_eq ▸ hkb_h)
    have hfac : 2 * lam * c ^ 2 / s ^ 2 - 2 = (lam * c ^ 2 * (s ^ 2)⁻¹ - 1) * 2 := by ring
    rw [hfac, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_right hkb_diff (by norm_num)
  have hp_comp : ∀ i, |p i - householderUnitVec x i| ≤
      FloatingPoint.etaMixed u_h u_l (m + 1) 4 * |householderUnitVec x i| := by
    intro i
    obtain ⟨hdl, hdh⟩ := hd_sw i
    obtain ⟨hds_l, hds_h⟩ := sandwich_mul hl_pos hl_pos hdl hdh hs_inv_low hs_inv_high
    obtain ⟨hkp_l, hkp_h⟩ :=
      sandwich_mul (mul_pos hl_pos hl_pos) hb_pos hds_l hds_h (hratio_sw i).1 (hratio_sw i).2
    have hLp_eq : (1 - u_l) * (1 - u_l) * b_fac = (1 - u_h) ^ (m + 1) * (1 - u_l) ^ 4 := by
      simp only [hb_eq_a, a]; ring
    have hkp_diff := abs_sub_one_le_etaMixed_of_sandwich (m + 1) 4 huh0 huh1 hul0 hul1
      (hLp_eq ▸ hkp_l) (hLp_eq ▸ hkp_h)
    have hqi : q i = ratio i * householderUnitVec x i := hq_eq i
    have hp_factor : p i - householderUnitVec x i =
        (d i * s⁻¹ * ratio i - 1) * householderUnitVec x i := by
      simp only [p]; rw [hqi]; ring
    rw [hp_factor, abs_mul]; exact mul_le_mul_of_nonneg_right hkp_diff (abs_nonneg _)
  have hp_norm_sub : ‖WithLp.toLp 2 (p - householderUnitVec x)‖ ≤
      FloatingPoint.etaMixed u_h u_l (m + 1) 4 := by
    have h := norm_sub_le_of_abs_sub_le
      (FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 (m + 1) 4) hp_comp
    rwa [norm_householderUnitVec hx, mul_one] at h
  exact ⟨p, c, s, lam, hc_pos, hs_pos, hlam_pos, hlam_low', hlam_high', hp_norm, hzhat_ne,
    hvhat_smul, hbeta_eq, hv_comp, hbeta_bd, hp_norm_sub⟩

/-- Whenever `x ≠ 0` and `ρ.BoundedBy u_h u_l` with `0 ≤ u_h < 1` and `0 ≤ u_l < 1`, the computed
unnormalized Householder vector `mpHouseholderUnnormVec x ρ` is nonzero. -/
theorem mpHouseholderUnnormVec_ne_zero {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    mpHouseholderUnnormVec x ρ ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hzhat_ne, _⟩ :=
    reflector_intermediate_decomp hx huh0 huh1 hul0 hul1 hρ
  exact hzhat_ne

/-- Whenever `x ≠ 0` and `ρ.BoundedBy u_h u_l` with `0 ≤ u_h < 1` and `0 ≤ u_l < 1`, the computed
Householder vector `mpHouseholderVec x ρ` is nonzero. -/
theorem mpHouseholderVec_ne_zero {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    mpHouseholderVec x ρ ≠ 0 := by
  obtain ⟨p, c, s, _, hc_pos, hs_pos, _, _, _, hp_norm, _, hvhat_smul, _⟩ :=
    reflector_intermediate_decomp hx huh0 huh1 hul0 hul1 hρ
  intro hv0
  have hnorm : ‖WithLp.toLp 2 (mpHouseholderVec x ρ)‖ = 0 := by rw [hv0]; simp
  have hsmul : WithLp.toLp 2 (mpHouseholderVec x ρ) = (s / c) • WithLp.toLp 2 p := by
    rw [hvhat_smul]; rfl
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs_pos hc_pos), hp_norm,
    mul_one] at hnorm
  exact (div_pos hs_pos hc_pos).ne' hnorm

/-- Componentwise forward error bound for the computed Householder vector `mpHouseholderVec x ρ`
relative to `householderUnitVec x`. -/
theorem abs_mpHouseholderVec_sub_le {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) (i : Fin m) :
    |mpHouseholderVec x ρ i - householderUnitVec x i| ≤
      FloatingPoint.etaMixed u_h u_l (2 * m + 2) 4 * |householderUnitVec x i| := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hv_comp, _⟩ :=
    reflector_intermediate_decomp hx huh0 huh1 hul0 hul1 hρ
  exact hv_comp i

/-- Forward error bound for the computed Householder scaling factor `mpHouseholderBeta x ρ`
relative to `householderBeta (householderUnitVec x)`. -/
theorem abs_mpHouseholderBeta_sub_le {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    |mpHouseholderBeta x ρ - householderBeta (householderUnitVec x)| ≤
      FloatingPoint.etaMixed u_h u_l (2 * m + 2) (m + 5) *
        |householderBeta (householderUnitVec x)| := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hbeta_bd, _⟩ :=
    reflector_intermediate_decomp hx huh0 huh1 hul0 hul1 hρ
  exact hbeta_bd

/-- Exact-value specialization of `abs_mpHouseholderBeta_sub_le` using
`householderBeta (householderUnitVec x) = 2`. -/
theorem abs_mpHouseholderBeta_sub_two_le {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    |mpHouseholderBeta x ρ - 2| ≤ FloatingPoint.etaMixed u_h u_l (2 * m + 2) (m + 5) * 2 := by
  have h := abs_mpHouseholderBeta_sub_le hx huh0 huh1 hul0 hul1 hρ
  rwa [householderBeta_householderUnitVec hx, show |(2 : ℝ)| = 2 by norm_num] at h

/-- Euclidean-norm forward error bound for `mpHouseholderVec x ρ`. -/
theorem norm_mpHouseholderVec_sub_le {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    ‖WithLp.toLp 2 (mpHouseholderVec x ρ - householderUnitVec x)‖ ≤
      FloatingPoint.etaMixed u_h u_l (2 * m + 2) 4 * ‖WithLp.toLp 2 (householderUnitVec x)‖ :=
  norm_sub_le_of_abs_sub_le (FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 (2 * m + 2) 4)
    (abs_mpHouseholderVec_sub_le hx huh0 huh1 hul0 hul1 hρ)

/-- Unit-norm specialization of `norm_mpHouseholderVec_sub_le`:
`‖WithLp.toLp 2 (mpHouseholderVec x ρ - householderUnitVec x)‖ ≤ etaMixed u_h u_l (2 * m + 2) 4`. -/
theorem norm_mpHouseholderVec_sub_le_etaMixed {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    ‖WithLp.toLp 2 (mpHouseholderVec x ρ - householderUnitVec x)‖ ≤
      FloatingPoint.etaMixed u_h u_l (2 * m + 2) 4 := by
  simpa only [norm_householderUnitVec hx, mul_one] using
    norm_mpHouseholderVec_sub_le hx huh0 huh1 hul0 hul1 hρ

/-- Explicit first-order plus quadratic-remainder bound for the Euclidean norm of
`mpHouseholderVec x ρ - householderUnitVec x` when `muMixed u_h u_l (2 * m + 2) 4 < 1`. -/
theorem norm_mpHouseholderVec_sub_first_order {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hmu : FloatingPoint.muMixed u_h u_l (2 * m + 2) 4 < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    ‖WithLp.toLp 2 (mpHouseholderVec x ρ - householderUnitVec x)‖ ≤
      ((2 * (m : ℝ) + 2) * u_h + 4 * u_l +
        FloatingPoint.muMixed u_h u_l (2 * m + 2) 4 ^ 2 /
          (1 - FloatingPoint.muMixed u_h u_l (2 * m + 2) 4)) *
        ‖WithLp.toLp 2 (householderUnitVec x)‖ := by
  have hvec := norm_mpHouseholderVec_sub_le hx huh0 huh1 hul0 hul1 hρ
  have hrem := FloatingPoint.etaMixed_sub_muMixed_le huh0 huh1 hul0 hul1 hmu
  have hmu_eq : FloatingPoint.muMixed u_h u_l (2 * m + 2) 4 =
      (2 * (m : ℝ) + 2) * u_h + 4 * u_l := by rw [FloatingPoint.muMixed_def]; push_cast; ring
  exact hvec.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Explicit first-order plus quadratic-remainder bound for `mpHouseholderBeta x ρ` when
`muMixed u_h u_l (2 * m + 2) (m + 5) < 1`. -/
theorem abs_mpHouseholderBeta_sub_first_order {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hmu : FloatingPoint.muMixed u_h u_l (2 * m + 2) (m + 5) < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    |mpHouseholderBeta x ρ - householderBeta (householderUnitVec x)| ≤
      ((2 * (m : ℝ) + 2) * u_h + ((m : ℝ) + 5) * u_l +
        FloatingPoint.muMixed u_h u_l (2 * m + 2) (m + 5) ^ 2 /
          (1 - FloatingPoint.muMixed u_h u_l (2 * m + 2) (m + 5))) *
        |householderBeta (householderUnitVec x)| := by
  have hbeta := abs_mpHouseholderBeta_sub_le hx huh0 huh1 hul0 hul1 hρ
  have hrem := FloatingPoint.etaMixed_sub_muMixed_le huh0 huh1 hul0 hul1 hmu
  have hmu_eq : FloatingPoint.muMixed u_h u_l (2 * m + 2) (m + 5) =
      (2 * (m : ℝ) + 2) * u_h + ((m : ℝ) + 5) * u_l := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  exact hbeta.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

private lemma eventually_ray_nonneg_lt_one {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l) :
    ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
      0 ≤ c_h * t ∧ c_h * t < 1 ∧ 0 ≤ c_l * t ∧ c_l * t < 1 := by
  let δ : ℝ := 1 / (c_h + c_l + 1)
  have hδ_pos : 0 < δ := by positivity
  have hmem : Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]; exact ⟨Set.Iio δ, isOpen_Iio, hδ_pos, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with t ⟨ht0, htδ⟩
  have hmul : t * (c_h + c_l + 1) < 1 := (lt_div_iff₀ (by positivity)).mp htδ
  exact ⟨mul_nonneg hc_h ht0, by nlinarith, mul_nonneg hc_l ht0, by nlinarith⟩

private lemma isBigO_mul_const_right {f h : ℝ → ℝ} {l : Filter ℝ} (c : ℝ)
    (hf : f =O[l] h) : (fun t ↦ f t * c) =O[l] h := by
  rw [Asymptotics.isBigO_iff] at hf ⊢
  rcases hf with ⟨C, hC⟩
  refine ⟨C * |c|, ?_⟩
  filter_upwards [hC] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  calc |f t| * |c| ≤ (C * ‖h t‖) * |c| :=
        mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using ht) (abs_nonneg c)
    _ = C * |c| * ‖h t‖ := by ring

private lemma isBigO_of_eventually_nonneg_le {f g h : ℝ → ℝ} {l : Filter ℝ}
    (hf : ∀ᶠ t in l, 0 ≤ f t ∧ f t ≤ g t) (hg : g =O[l] h) : f =O[l] h := by
  rw [Asymptotics.isBigO_iff] at hg ⊢
  rcases hg with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hf, hC] with t ⟨hf0, hfg⟩ hgt
  rw [Real.norm_eq_abs, abs_of_nonneg hf0]
  exact hfg.trans ((le_abs_self (g t)).trans (by simpa only [Real.norm_eq_abs] using hgt))

/-- Raywise `O(t ^ 2)` remainder estimate for `etaMixed (c_h * t) (c_l * t) (2 * m + 2) 4` as
`t → 0⁺` (`0 ≤ c_h`, `0 ≤ c_l`). -/
theorem isBigO_etaMixed_vec_sub_muMixed {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    (m : ℕ) :
    (fun t : ℝ ↦
        FloatingPoint.etaMixed (c_h * t) (c_l * t) (2 * m + 2) 4 -
          FloatingPoint.muMixed (c_h * t) (c_l * t) (2 * m + 2) 4) =O[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 :=
  FloatingPoint.isBigO_etaMixed_sub_muMixed hc_h hc_l (2 * m + 2) 4

/-- Raywise `O(t ^ 2)` remainder estimate for `etaMixed (c_h * t) (c_l * t) (2 * m + 2) (m + 5)`
as `t → 0⁺` (`0 ≤ c_h`, `0 ≤ c_l`). -/
theorem isBigO_etaMixed_beta_sub_muMixed {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    (m : ℕ) :
    (fun t : ℝ ↦
        FloatingPoint.etaMixed (c_h * t) (c_l * t) (2 * m + 2) (m + 5) -
          FloatingPoint.muMixed (c_h * t) (c_l * t) (2 * m + 2) (m + 5)) =O[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 :=
  FloatingPoint.isBigO_etaMixed_sub_muMixed hc_h hc_l (2 * m + 2) (m + 5)

/-- Raywise first-order asymptotic bound for `mpHouseholderVec`: along `(u_h, u_l) = (c_h t, c_l t)`
as `t → 0⁺`, the excess above `((2m + 2) u_h + 4 u_l) * ‖v‖₂` is `O(t ^ 2)`. -/
theorem isBigO_mpHouseholderVec_first_order {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l) {ρ : ℝ → ReflectorRound m}
    (hρ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), (ρ t).BoundedBy (c_h * t) (c_l * t)) :
    (fun t : ℝ ↦
        max 0
          (‖WithLp.toLp 2 (mpHouseholderVec x (ρ t) - householderUnitVec x)‖ -
            ((2 * (m : ℝ) + 2) * (c_h * t) + 4 * (c_l * t)) *
              ‖WithLp.toLp 2 (householderUnitVec x)‖)) =O[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  have hbase := isBigO_mul_const_right ‖WithLp.toLp 2 (householderUnitVec x)‖
    (isBigO_etaMixed_vec_sub_muMixed hc_h hc_l m)
  refine isBigO_of_eventually_nonneg_le ?_ hbase
  filter_upwards [eventually_ray_nonneg_lt_one hc_h hc_l, hρ] with t ⟨ht0, ht1, hl0, hl1⟩ hρt
  have hvec := norm_mpHouseholderVec_sub_le hx ht0 ht1 hl0 hl1 hρt
  have hmu_eq : FloatingPoint.muMixed (c_h * t) (c_l * t) (2 * m + 2) 4 =
      (2 * (m : ℝ) + 2) * (c_h * t) + 4 * (c_l * t) := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  have hrem_nn := FloatingPoint.sub_le_etaMixed_sub_muMixed ht0 ht1 hl0 hl1 (2 * m + 2) 4
  refine ⟨le_max_left _ _, max_le (mul_nonneg hrem_nn (norm_nonneg _)) ?_⟩
  rw [hmu_eq]; linarith

/-- Raywise first-order asymptotic bound for `mpHouseholderBeta`: along
`(u_h, u_l) = (c_h t, c_l t)` as `t → 0⁺`, the excess above `((2m + 2) u_h + (m + 5) u_l) * |β|`
is `O(t ^ 2)`. -/
theorem isBigO_mpHouseholderBeta_first_order {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l) {ρ : ℝ → ReflectorRound m}
    (hρ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), (ρ t).BoundedBy (c_h * t) (c_l * t)) :
    (fun t : ℝ ↦
        max 0
          (|mpHouseholderBeta x (ρ t) - householderBeta (householderUnitVec x)| -
            ((2 * (m : ℝ) + 2) * (c_h * t) + ((m : ℝ) + 5) * (c_l * t)) *
              |householderBeta (householderUnitVec x)|)) =O[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  have hbase := isBigO_mul_const_right |householderBeta (householderUnitVec x)|
    (isBigO_etaMixed_beta_sub_muMixed hc_h hc_l m)
  refine isBigO_of_eventually_nonneg_le ?_ hbase
  filter_upwards [eventually_ray_nonneg_lt_one hc_h hc_l, hρ] with t ⟨ht0, ht1, hl0, hl1⟩ hρt
  have hbeta := abs_mpHouseholderBeta_sub_le hx ht0 ht1 hl0 hl1 hρt
  have hmu_eq : FloatingPoint.muMixed (c_h * t) (c_l * t) (2 * m + 2) (m + 5) =
      (2 * (m : ℝ) + 2) * (c_h * t) + ((m : ℝ) + 5) * (c_l * t) := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  have hrem_nn := FloatingPoint.sub_le_etaMixed_sub_muMixed ht0 ht1 hl0 hl1 (2 * m + 2) (m + 5)
  refine ⟨le_max_left _ _, max_le (mul_nonneg hrem_nn (abs_nonneg _)) ?_⟩
  rw [hmu_eq]; linarith

end ReflectorConstruction

/-! ### 3. Mixed-precision reflector application error and backward matrix perturbation -/

section ReflectorApplication

private lemma flSum_zero_fun : ∀ {n : ℕ} (η : Fin n → ℝ), FloatingPoint.flSum (0 : Fin n → ℝ) η = 0
  | 0, _ => by simp
  | 1, _ => by simp
  | n + 2, η => by
    rw [FloatingPoint.flSum_succ_succ]
    have hinit : Fin.init (0 : Fin (n + 2) → ℝ) = 0 := rfl
    rw [hinit, flSum_zero_fun (Fin.init η)]; simp

/-- Applying any computed reflector to the zero vector yields `0` regardless of the rounding
schedule `σ`. -/
@[simp] theorem mpApplyReflector_zero_right {m : ℕ} (β_hat : ℝ) (v_hat : Fin m → ℝ)
    (σ : ApplyRound m) : mpApplyReflector β_hat v_hat 0 σ = 0 := by
  ext i; rw [mpApplyReflector_apply]
  have hdot : FloatingPoint.flDot v_hat 0 σ.dotMul σ.dotAdd = 0 := by
    rw [FloatingPoint.flDot_def]
    have hzero : (fun j : Fin m ↦ v_hat j * (0 : Fin m → ℝ) j * (1 + σ.dotMul j)) = 0 := by
      ext j; simp
    rw [hzero, flSum_zero_fun]
  rw [hdot]; simp [FloatingPoint.flMul_def, FloatingPoint.flSub_def]

section FrobeniusBounds
open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm perturbation bound between the exact reflector associated to `(β_hat, v_hat)`
and the exact reflector associated to `(β, v)`. -/
theorem frobenius_norm_mpHouseholderReflector_sub_le {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    ‖householderReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) -
        householderReflector (householderBeta (householderUnitVec x))
          (householderUnitVec x)‖ ≤
      2 * FloatingPoint.etaMixed u_h u_l 0 (m + 1) +
        4 * FloatingPoint.etaMixed u_h u_l (m + 1) 4 := by
  obtain ⟨p, c, s, lam, hc_pos, hs_pos, _, hlam_low, hlam_high, hp_norm, _, hvhat_smul, hbeta_eq,
      _, _, hp_norm_sub⟩ :=
    reflector_intermediate_decomp hx huh0 huh1 hul0 hul1 hρ
  set v := householderUnitVec x
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := norm_householderUnitVec hx
  have hlam_diff : |lam - 1| ≤ FloatingPoint.etaMixed u_h u_l 0 (m + 1) :=
    abs_sub_one_le_etaMixed_of_sandwich 0 (m + 1) huh0 huh1 hul0 hul1
      (by simpa only [pow_zero, one_mul] using hlam_low)
      (by simpa only [pow_zero, one_mul] using hlam_high)
  have houter_eq : mpHouseholderBeta x ρ •
        Matrix.vecMulVec (mpHouseholderVec x ρ) (mpHouseholderVec x ρ) =
      (2 * lam) • Matrix.vecMulVec p p := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hbeta_eq, hvhat_smul,
      Pi.smul_apply]
    field_simp [hs_pos.ne', hc_pos.ne']
  have hsplit : householderReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) -
      householderReflector (householderBeta v) v =
      -((2 * (lam - 1)) • Matrix.vecMulVec p p + (2 : ℝ) • Matrix.vecMulVec p (p - v) +
        (2 : ℝ) • Matrix.vecMulVec (p - v) v) := by
    rw [householderReflector_def, householderReflector_def, householderBeta_householderUnitVec hx,
      sub_sub_sub_cancel_left, houter_eq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hsplit, norm_neg]
  have hn1 : ‖(2 * (lam - 1)) • Matrix.vecMulVec p p‖ ≤
      2 * FloatingPoint.etaMixed u_h u_l 0 (m + 1) := by
    rw [norm_smul, Matrix.frobenius_norm_vecMulVec, hp_norm, mul_one, mul_one, Real.norm_eq_abs,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hlam_diff (by norm_num)
  have hn2 : ‖(2 : ℝ) • Matrix.vecMulVec p (p - v)‖ ≤
      2 * FloatingPoint.etaMixed u_h u_l (m + 1) 4 := by
    rw [norm_smul, Matrix.frobenius_norm_vecMulVec, hp_norm, one_mul, Real.norm_eq_abs,
      show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hp_norm_sub (by norm_num)
  have hn3 : ‖(2 : ℝ) • Matrix.vecMulVec (p - v) v‖ ≤
      2 * FloatingPoint.etaMixed u_h u_l (m + 1) 4 := by
    rw [norm_smul, Matrix.frobenius_norm_vecMulVec, hv_norm, mul_one, Real.norm_eq_abs,
      show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left hp_norm_sub (by norm_num)
  have htri1 := norm_add_le
    ((2 * (lam - 1)) • Matrix.vecMulVec p p + (2 : ℝ) • Matrix.vecMulVec p (p - v))
    ((2 : ℝ) • Matrix.vecMulVec (p - v) v)
  have htri2 := norm_add_le ((2 * (lam - 1)) • Matrix.vecMulVec p p)
    ((2 : ℝ) • Matrix.vecMulVec p (p - v))
  linarith

private lemma abs_mpHouseholderBeta_mul_norm_sq_le {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l) :
    |mpHouseholderBeta x ρ| * ‖WithLp.toLp 2 (mpHouseholderVec x ρ)‖ ^ 2 ≤
      2 * (1 + FloatingPoint.etaMixed u_h u_l 0 (m + 1)) := by
  obtain ⟨p, c, s, lam, hc_pos, hs_pos, hlam_pos, _, hlam_high, hp_norm, _, hvhat_smul,
      hbeta_eq, _⟩ :=
    reflector_intermediate_decomp hx huh0 huh1 hul0 hul1 hρ
  have hvhat_norm_sq : ‖WithLp.toLp 2 (mpHouseholderVec x ρ)‖ ^ 2 = s ^ 2 / c ^ 2 := by
    have hsmul : WithLp.toLp 2 (mpHouseholderVec x ρ) = (s / c) • WithLp.toLp 2 p := by
      rw [hvhat_smul]; rfl
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs_pos hc_pos), hp_norm,
      mul_one, div_pow]
  have hbeta_pos : 0 < mpHouseholderBeta x ρ := by
    rw [hbeta_eq]; exact div_pos (mul_pos (mul_pos (by norm_num) hlam_pos) (sq_pos_of_pos hc_pos))
      (sq_pos_of_pos hs_pos)
  have hprod : |mpHouseholderBeta x ρ| * ‖WithLp.toLp 2 (mpHouseholderVec x ρ)‖ ^ 2 = 2 * lam := by
    rw [abs_of_pos hbeta_pos, hbeta_eq, hvhat_norm_sq]; field_simp [hs_pos.ne', hc_pos.ne']
  have heta : ((1 - u_l) ^ (m + 1))⁻¹ - 1 = FloatingPoint.etaMixed u_h u_l 0 (m + 1) := by
    simp [FloatingPoint.etaMixed_def]
  rw [hprod, ← heta]; linarith

/-- Low-precision application rounding error relative to the exact action of the stored reflector
`(mpHouseholderBeta x ρ, mpHouseholderVec x ρ)` on `b`. -/
theorem norm_mpApplyReflector_sub_stored_mulVec_le {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) (b : Fin m → ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l)
    {σ : ApplyRound m} (hσ : σ.BoundedBy u_l) :
    ‖WithLp.toLp 2 (mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ -
        householderReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) *ᵥ b)‖ ≤
      (FloatingPoint.etaMixed u_h u_l 0 1 +
        2 * (1 + FloatingPoint.etaMixed u_h u_l 0 (m + 1)) *
          FloatingPoint.etaMixed u_h u_l 0 (m + 3)) * ‖WithLp.toLp 2 b‖ := by
  set v_hat := mpHouseholderVec x ρ
  set β_hat := mpHouseholderBeta x ρ
  set d := ∑ i : Fin m, v_hat i * b i
  set d_hat := FloatingPoint.flDot v_hat b σ.dotMul σ.dotAdd
  set S_abs := ∑ i : Fin m, |v_hat i| * |b i|
  have hS_abs_nn : 0 ≤ S_abs := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpow_le_eta : (1 + u_l) ^ m - 1 ≤ FloatingPoint.etaMixed u_h u_l 0 m := by
    have h2 : (1 + u_l) ^ m ≤ ((1 - u_l) ^ m)⁻¹ := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by linarith) (one_add_le_inv_sub_aux hul1) m
    simpa only [FloatingPoint.etaMixed_def, pow_zero, one_mul] using sub_le_sub_right h2 1
  have hd_diff : |d - d_hat| ≤ FloatingPoint.etaMixed u_h u_l 0 m * S_abs :=
    (FloatingPoint.abs_dot_sub_flDot_le_mul v_hat b σ.dotMul σ.dotAdd hul0 hσ.dotMul_le
      hσ.dotAdd_le).trans (mul_le_mul_of_nonneg_right hpow_le_eta hS_abs_nn)
  have hd_abs : |d| ≤ S_abs :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [S_abs, abs_mul])
  have hdhat_abs : |d_hat| ≤ (1 + FloatingPoint.etaMixed u_h u_l 0 m) * S_abs := by
    have htri : |d_hat| - |d| ≤ |d - d_hat| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  have heta01_nn := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 1
  have heta0mp3_nn := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 3)
  have hul_le_eta01 : u_l ≤ FloatingPoint.etaMixed u_h u_l 0 1 := by
    simpa only [FloatingPoint.muMixed_def, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one,
      one_mul] using FloatingPoint.muMixed_le_etaMixed huh0 huh1 hul0 hul1 0 1
  have heta_comb := FloatingPoint.etaMixed_add_mul u_h u_l 0 m 0 3
  have hcomp : ∀ i : Fin m,
      |mpApplyReflector β_hat v_hat b σ i - (householderReflector β_hat v_hat *ᵥ b) i| ≤
        FloatingPoint.etaMixed u_h u_l 0 1 * |b i| +
          |β_hat| * FloatingPoint.etaMixed u_h u_l 0 (m + 3) * S_abs * |v_hat i| := by
    intro i
    rw [mpApplyReflector_apply, householderReflector_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, FloatingPoint.flSub_def, FloatingPoint.flMul_def, FloatingPoint.flMul_def]
    change |(b i - β_hat * (v_hat i * d_hat * (1 + σ.mulVec i)) * (1 + σ.mulScale i)) *
        (1 + σ.subVec i) - (b i - β_hat * (v_hat ⬝ᵥ b) * v_hat i)| ≤ _
    set θ₃ : ℝ := (1 + σ.mulVec i) * (1 + σ.mulScale i) * (1 + σ.subVec i) - 1
    have hθ₃_mixed : FloatingPoint.IsMixedTheta u_h u_l 0 3 θ₃ := by
      have h123 := FloatingPoint.isMixedTheta_mul
        (FloatingPoint.isMixedTheta_mul
          (FloatingPoint.isMixedTheta_single_low (u_h := u_h) (hσ.mulVec_le i))
          (FloatingPoint.isMixedTheta_single_low (u_h := u_h) (hσ.mulScale_le i)))
        (FloatingPoint.isMixedTheta_single_low (u_h := u_h) (hσ.subVec_le i))
      have hexp : (1 + ((1 + σ.mulVec i) * (1 + σ.mulScale i) - 1)) * (1 + σ.subVec i) - 1 =
          θ₃ := by simp only [θ₃]; ring
      simpa only [Nat.add_zero, hexp] using h123
    have hθ₃_bd : |θ₃| ≤ FloatingPoint.etaMixed u_h u_l 0 3 :=
      hθ₃_mixed.abs_le_etaMixed huh0 huh1 hul0 hul1
    have halg : (b i - β_hat * (v_hat i * d_hat * (1 + σ.mulVec i)) * (1 + σ.mulScale i)) *
          (1 + σ.subVec i) - (b i - β_hat * d * v_hat i) =
        b i * σ.subVec i - β_hat * v_hat i * d_hat * θ₃ + β_hat * v_hat i * (d - d_hat) := by
      simp only [θ₃]; ring
    change |(b i - β_hat * (v_hat i * d_hat * (1 + σ.mulVec i)) * (1 + σ.mulScale i)) *
        (1 + σ.subVec i) - (b i - β_hat * d * v_hat i)| ≤ _
    rw [halg]
    have htri : |b i * σ.subVec i - β_hat * v_hat i * d_hat * θ₃ + β_hat * v_hat i * (d - d_hat)| ≤
        |b i| * |σ.subVec i| + |β_hat| * |v_hat i| * |d_hat| * |θ₃| +
          |β_hat| * |v_hat i| * |d - d_hat| := by
      have h1 := abs_add_le (b i * σ.subVec i - β_hat * v_hat i * d_hat * θ₃)
        (β_hat * v_hat i * (d - d_hat))
      have h2 := abs_sub (b i * σ.subVec i) (β_hat * v_hat i * d_hat * θ₃)
      simp only [abs_mul] at h1 h2; linarith
    have ht1 : |b i| * |σ.subVec i| ≤ FloatingPoint.etaMixed u_h u_l 0 1 * |b i| :=
      (mul_le_mul_of_nonneg_left ((hσ.subVec_le i).trans hul_le_eta01) (abs_nonneg _)).trans_eq
        (mul_comm _ _)
    have ht2 : |β_hat| * |v_hat i| * |d_hat| * |θ₃| ≤
        |β_hat| * |v_hat i| * ((1 + FloatingPoint.etaMixed u_h u_l 0 m) * S_abs) *
          FloatingPoint.etaMixed u_h u_l 0 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdhat_abs (by positivity)) hθ₃_bd (abs_nonneg _)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (by linarith [FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 m])
            hS_abs_nn))
    have ht3 : |β_hat| * |v_hat i| * |d - d_hat| ≤
        |β_hat| * |v_hat i| * (FloatingPoint.etaMixed u_h u_l 0 m * S_abs) :=
      mul_le_mul_of_nonneg_left hd_diff (by positivity)
    calc _ ≤ |b i| * |σ.subVec i| + |β_hat| * |v_hat i| * |d_hat| * |θ₃| +
              |β_hat| * |v_hat i| * |d - d_hat| := htri
      _ ≤ _ := by
          have hlin : FloatingPoint.etaMixed u_h u_l 0 1 * |b i| +
              |β_hat| * |v_hat i| * ((1 + FloatingPoint.etaMixed u_h u_l 0 m) * S_abs) *
                FloatingPoint.etaMixed u_h u_l 0 3 +
              |β_hat| * |v_hat i| * (FloatingPoint.etaMixed u_h u_l 0 m * S_abs) =
              FloatingPoint.etaMixed u_h u_l 0 1 * |b i| +
              |β_hat| * FloatingPoint.etaMixed u_h u_l 0 (m + 3) * S_abs * |v_hat i| := by
            rw [← heta_comb]; ring
          linarith
  set c₁ : ℝ := FloatingPoint.etaMixed u_h u_l 0 1
  set c₂ : ℝ := |β_hat| * FloatingPoint.etaMixed u_h u_l 0 (m + 3) * S_abs
  have htri_norm : ‖WithLp.toLp 2 (mpApplyReflector β_hat v_hat b σ -
      householderReflector β_hat v_hat *ᵥ b)‖ ≤
      c₁ * ‖WithLp.toLp 2 b‖ + c₂ * ‖WithLp.toLp 2 v_hat‖ := by
    have h1 := norm_toLp_le_of_abs_le hcomp
    have h2 : ‖c₁ • WithLp.toLp 2 (fun i ↦ |b i|) + c₂ • WithLp.toLp 2 (fun i ↦ |v_hat i|)‖ ≤
        ‖c₁ • WithLp.toLp 2 (fun i ↦ |b i|)‖ + ‖c₂ • WithLp.toLp 2 (fun i ↦ |v_hat i|)‖ :=
      norm_add_le _ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg heta01_nn,
      abs_of_nonneg (by positivity : 0 ≤ c₂), norm_toLp_abs_eq b, norm_toLp_abs_eq v_hat] at h2
    exact h1.trans h2
  have hcs : S_abs ≤ ‖WithLp.toLp 2 v_hat‖ * ‖WithLp.toLp 2 b‖ := sum_abs_mul_le_norm_toLp v_hat b
  have hbeta_vhat := abs_mpHouseholderBeta_mul_norm_sq_le hx huh0 huh1 hul0 hul1 hρ
  have hc₂_bound : c₂ * ‖WithLp.toLp 2 v_hat‖ ≤
      2 * (1 + FloatingPoint.etaMixed u_h u_l 0 (m + 1)) *
        FloatingPoint.etaMixed u_h u_l 0 (m + 3) * ‖WithLp.toLp 2 b‖ := by
    dsimp only [c₂]
    calc |β_hat| * FloatingPoint.etaMixed u_h u_l 0 (m + 3) * S_abs * ‖WithLp.toLp 2 v_hat‖
        ≤ |β_hat| * FloatingPoint.etaMixed u_h u_l 0 (m + 3) *
            (‖WithLp.toLp 2 v_hat‖ * ‖WithLp.toLp 2 b‖) * ‖WithLp.toLp 2 v_hat‖ := by gcongr
      _ = (|β_hat| * ‖WithLp.toLp 2 v_hat‖ ^ 2) *
            FloatingPoint.etaMixed u_h u_l 0 (m + 3) * ‖WithLp.toLp 2 b‖ := by ring
      _ ≤ (2 * (1 + FloatingPoint.etaMixed u_h u_l 0 (m + 1))) *
            FloatingPoint.etaMixed u_h u_l 0 (m + 3) * ‖WithLp.toLp 2 b‖ := by gcongr
  linarith

/-- Combined forward error bound for mixed-precision reflector application:
`‖y_hat - P *ᵥ b‖₂ ≤ epsilonMp u_h u_l m * ‖b‖₂`. -/
theorem norm_mpApplyReflector_sub_mulVec_le {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) (b : Fin m → ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l)
    {σ : ApplyRound m} (hσ : σ.BoundedBy u_l) :
    ‖WithLp.toLp 2 (mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ -
        householderReflector (householderBeta (householderUnitVec x))
          (householderUnitVec x) *ᵥ b)‖ ≤
      epsilonMp u_h u_l m * ‖WithLp.toLp 2 b‖ := by
  set y_hat := mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ
  set P_tilde := householderReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ)
  set P := householderReflector (householderBeta (householderUnitVec x)) (householderUnitVec x)
  have hsplit : WithLp.toLp 2 (y_hat - P *ᵥ b) =
      WithLp.toLp 2 ((P_tilde - P) *ᵥ b) + WithLp.toLp 2 (y_hat - P_tilde *ᵥ b) := by
    apply WithLp.ofLp_injective 2; ext i; simp [Matrix.sub_mulVec]
  have hmul : ‖WithLp.toLp 2 ((P_tilde - P) *ᵥ b)‖ ≤ ‖P_tilde - P‖ * ‖WithLp.toLp 2 b‖ := by
    simpa using Matrix.frobenius_norm_mulVec_le (P_tilde - P) (WithLp.toLp 2 b)
  have h1 := hmul.trans (mul_le_mul_of_nonneg_right
    (frobenius_norm_mpHouseholderReflector_sub_le hx huh0 huh1 hul0 hul1 hρ) (norm_nonneg _))
  have h2 := norm_mpApplyReflector_sub_stored_mulVec_le hx b huh0 huh1 hul0 hul1 hρ hσ
  calc ‖WithLp.toLp 2 (y_hat - P *ᵥ b)‖
      = ‖WithLp.toLp 2 ((P_tilde - P) *ᵥ b) + WithLp.toLp 2 (y_hat - P_tilde *ᵥ b)‖ := by
        rw [hsplit]
    _ ≤ ‖WithLp.toLp 2 ((P_tilde - P) *ᵥ b)‖ + ‖WithLp.toLp 2 (y_hat - P_tilde *ᵥ b)‖ :=
        norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = epsilonMp u_h u_l m * ‖WithLp.toLp 2 b‖ := by rw [epsilonMp_def]; ring

end FrobeniusBounds

/-- Explicit rank-at-most-one backward perturbation matrix `ΔP` associated with applying the
computed Householder reflector `(mpHouseholderBeta x ρ, mpHouseholderVec x ρ)` to `b` under
application rounding schedule `σ`. -/
noncomputable def mpApplyDeltaP {m : ℕ} [NeZero m] (x b : Fin m → ℝ)
    (ρ : ReflectorRound m) (σ : ApplyRound m) : Matrix (Fin m) (Fin m) ℝ :=
  if b = 0 then 0
  else
    let y_hat := mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ
    let P := householderReflector (householderBeta (householderUnitVec x)) (householderUnitVec x)
    (‖WithLp.toLp 2 b‖ ^ 2)⁻¹ • Matrix.vecMulVec (y_hat - P *ᵥ b) b

/-- Definitional expansion of `mpApplyDeltaP`. -/
theorem mpApplyDeltaP_def {m : ℕ} [NeZero m] (x b : Fin m → ℝ)
    (ρ : ReflectorRound m) (σ : ApplyRound m) :
    mpApplyDeltaP x b ρ σ =
      if b = 0 then 0
      else
        let y_hat := mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ
        let P :=
          householderReflector (householderBeta (householderUnitVec x)) (householderUnitVec x)
        (‖WithLp.toLp 2 b‖ ^ 2)⁻¹ • Matrix.vecMulVec (y_hat - P *ᵥ b) b := by rfl

/-- At `b = 0`, the backward perturbation matrix `mpApplyDeltaP x 0 ρ σ` vanishes. -/
@[simp] theorem mpApplyDeltaP_zero_right {m : ℕ} [NeZero m] (x : Fin m → ℝ)
    (ρ : ReflectorRound m) (σ : ApplyRound m) :
    mpApplyDeltaP x 0 ρ σ = 0 := by simp [mpApplyDeltaP_def]

/-- Exact backward-error factorization `y_hat = (P + mpApplyDeltaP x b ρ σ) *ᵥ b`, holding
for all `x, b : Fin m → ℝ` and schedules `ρ, σ`. -/
theorem mpApplyReflector_eq_add_mpApplyDeltaP_mulVec {m : ℕ} [NeZero m]
    (x b : Fin m → ℝ) (ρ : ReflectorRound m) (σ : ApplyRound m) :
    mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ =
      (householderReflector (householderBeta (householderUnitVec x)) (householderUnitVec x) +
        mpApplyDeltaP x b ρ σ) *ᵥ b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hbnorm_pos : 0 < ‖WithLp.toLp 2 b‖ :=
      norm_pos_iff.mpr fun h ↦ hb (congrArg WithLp.ofLp h)
    have hdot : b ⬝ᵥ b = ‖WithLp.toLp 2 b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]
    simp only [mpApplyDeltaP_def, hb, ↓reduceIte]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Pi.sub_apply]
    have hden : ‖WithLp.toLp 2 b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hbnorm_pos.ne'
    field_simp [hden]; ring

section DeltaPFrobenius
open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm bound on `mpApplyDeltaP x b ρ σ` matching the all-orders constant
`epsilonMp u_h u_l m`. -/
theorem frobenius_norm_mpApplyDeltaP_le {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) (b : Fin m → ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l)
    {σ : ApplyRound m} (hσ : σ.BoundedBy u_l) :
    ‖mpApplyDeltaP x b ρ σ‖ ≤ epsilonMp u_h u_l m := by
  by_cases hb : b = 0
  · subst hb; rw [mpApplyDeltaP_zero_right, norm_zero]
    exact epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  · have hbnorm_pos : 0 < ‖WithLp.toLp 2 b‖ :=
      norm_pos_iff.mpr fun h ↦ hb (congrArg WithLp.ofLp h)
    rw [mpApplyDeltaP_def, ite_eq_right_iff.mpr fun h ↦ absurd h hb]; dsimp only
    rw [norm_smul, Matrix.frobenius_norm_vecMulVec, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hvec := norm_mpApplyReflector_sub_mulVec_le hx b huh0 huh1 hul0 hul1 hρ hσ
    have hsimp : (‖WithLp.toLp 2 b‖ ^ 2)⁻¹ *
        (‖WithLp.toLp 2 (mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ -
          householderReflector (householderBeta (householderUnitVec x))
            (householderUnitVec x) *ᵥ b)‖ * ‖WithLp.toLp 2 b‖) =
        ‖WithLp.toLp 2 (mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ -
          householderReflector (householderBeta (householderUnitVec x))
            (householderUnitVec x) *ᵥ b)‖ / ‖WithLp.toLp 2 b‖ := by
      field_simp [hbnorm_pos.ne']
    rw [hsimp, div_le_iff₀ hbnorm_pos]; exact hvec

/-- Existential backward-error formulation of mixed-precision Householder reflector application
in the Frobenius norm (`Matrix.Norms.Frobenius` scope). -/
theorem exists_mpApplyReflector_backward_error {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) (b : Fin m → ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l)
    {σ : ApplyRound m} (hσ : σ.BoundedBy u_l) :
    ∃ ΔP : Matrix (Fin m) (Fin m) ℝ,
      mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ =
        (householderReflector (householderBeta (householderUnitVec x))
          (householderUnitVec x) + ΔP) *ᵥ b ∧
      ‖ΔP‖ ≤ epsilonMp u_h u_l m :=
  ⟨mpApplyDeltaP x b ρ σ, mpApplyReflector_eq_add_mpApplyDeltaP_mulVec x b ρ σ,
    frobenius_norm_mpApplyDeltaP_le hx b huh0 huh1 hul0 hul1 hρ hσ⟩

end DeltaPFrobenius

section DeltaPL2Op
open scoped Matrix.Norms.L2Operator

/-- Spectral (`L2Operator`) norm bound on `mpApplyDeltaP x b ρ σ`, deduced from the Frobenius-norm
bound via `Matrix.l2_opNorm_le_frobeniusNorm`. -/
theorem l2_opNorm_mpApplyDeltaP_le {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) (b : Fin m → ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l)
    {σ : ApplyRound m} (hσ : σ.BoundedBy u_l) :
    ‖mpApplyDeltaP x b ρ σ‖ ≤ epsilonMp u_h u_l m :=
  (Matrix.l2_opNorm_le_frobeniusNorm (mpApplyDeltaP x b ρ σ)).trans
    (frobenius_norm_mpApplyDeltaP_le hx b huh0 huh1 hul0 hul1 hρ hσ)

/-- Existential backward-error formulation of mixed-precision Householder reflector application
in the spectral operator norm (`Matrix.Norms.L2Operator` scope). -/
theorem exists_mpApplyReflector_backward_error_l2Op {m : ℕ} [NeZero m]
    {x : Fin m → ℝ} (hx : x ≠ 0) (b : Fin m → ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : ReflectorRound m} (hρ : ρ.BoundedBy u_h u_l)
    {σ : ApplyRound m} (hσ : σ.BoundedBy u_l) :
    ∃ ΔP : Matrix (Fin m) (Fin m) ℝ,
      mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ =
        (householderReflector (householderBeta (householderUnitVec x))
          (householderUnitVec x) + ΔP) *ᵥ b ∧
      ‖ΔP‖ ≤ epsilonMp u_h u_l m :=
  ⟨mpApplyDeltaP x b ρ σ, mpApplyReflector_eq_add_mpApplyDeltaP_mulVec x b ρ σ,
    l2_opNorm_mpApplyDeltaP_le hx b huh0 huh1 hul0 hul1 hρ hσ⟩

end DeltaPL2Op

end ReflectorApplication

/-! ### 4. First-order expansion of `epsilonMp` and raywise `O(t ^ 2)` asymptotics -/

section FirstOrderEpsilon

private lemma muMixed_epsilon_decomp (u_h u_l : ℝ) (m : ℕ) :
    FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) =
      2 * FloatingPoint.muMixed u_h u_l 0 (m + 1) +
        4 * FloatingPoint.muMixed u_h u_l (m + 1) 4 +
        FloatingPoint.muMixed u_h u_l 0 1 +
        2 * FloatingPoint.muMixed u_h u_l 0 (m + 3) := by
  simp only [FloatingPoint.muMixed_def]; push_cast; ring

/-- First-order lower bound on `epsilonMp`:
`muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ epsilonMp u_h u_l m` for all `0 ≤ u_h, u_l < 1`. -/
theorem muMixed_le_epsilonMp {u_h u_l : ℝ} (huh0 : 0 ≤ u_h) (huh1 : u_h < 1)
    (hul0 : 0 ≤ u_l) (hul1 : u_l < 1) (m : ℕ) :
    FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ epsilonMp u_h u_l m := by
  have h1 := FloatingPoint.muMixed_le_etaMixed huh0 huh1 hul0 hul1 0 (m + 1)
  have h2 := FloatingPoint.muMixed_le_etaMixed huh0 huh1 hul0 hul1 (m + 1) 4
  have h3 := FloatingPoint.muMixed_le_etaMixed huh0 huh1 hul0 hul1 0 1
  have h4 := FloatingPoint.muMixed_le_etaMixed huh0 huh1 hul0 hul1 0 (m + 3)
  have hn1 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 1)
  have hn4 := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 3)
  have hprod : 0 ≤ 2 * FloatingPoint.etaMixed u_h u_l 0 (m + 1) *
      FloatingPoint.etaMixed u_h u_l 0 (m + 3) := by positivity
  rw [muMixed_epsilon_decomp, epsilonMp_def]; linarith

/-- Explicit quadratic-order remainder upper bound for `epsilonMp u_h u_l m` when
`μ := muMixed u_h u_l (4 * m + 4) (4 * m + 25) < 1`:
`epsilonMp u_h u_l m - ((4 * m + 4) * u_h + (4 * m + 25) * u_l) ≤ (3 / 2) * μ ^ 2 / (1 - μ) ^ 2`. -/
theorem epsilonMp_sub_muMixed_le {u_h u_l : ℝ} {m : ℕ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hmu : FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) < 1) :
    epsilonMp u_h u_l m - ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) ≤
      (3 / 2) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ^ 2 /
        (1 - FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)) ^ 2 := by
  set μ := FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)
  set μ₁ := FloatingPoint.muMixed u_h u_l 0 (m + 1)
  set μ₂ := FloatingPoint.muMixed u_h u_l (m + 1) 4
  set μ₃ := FloatingPoint.muMixed u_h u_l 0 1
  set μ₄ := FloatingPoint.muMixed u_h u_l 0 (m + 3)
  set η₁ := FloatingPoint.etaMixed u_h u_l 0 (m + 1)
  set η₂ := FloatingPoint.etaMixed u_h u_l (m + 1) 4
  set η₃ := FloatingPoint.etaMixed u_h u_l 0 1
  set η₄ := FloatingPoint.etaMixed u_h u_l 0 (m + 3)
  have hμ_nn : 0 ≤ μ := FloatingPoint.muMixed_nonneg huh0 hul0 _ _
  have hμ_sum : μ = 2 * μ₁ + 4 * μ₂ + μ₃ + 2 * μ₄ := muMixed_epsilon_decomp u_h u_l m
  have hμ_lin : μ = (4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l := by
    dsimp only [μ]; rw [FloatingPoint.muMixed_def]; push_cast; ring
  have hden_pos : 0 < 1 - μ := sub_pos.mpr hmu
  have hrem (p q : ℕ) (hle : FloatingPoint.muMixed u_h u_l p q ≤ μ) :
      FloatingPoint.etaMixed u_h u_l p q - FloatingPoint.muMixed u_h u_l p q ≤
        FloatingPoint.muMixed u_h u_l p q ^ 2 / (1 - μ) :=
    (FloatingPoint.etaMixed_sub_muMixed_le huh0 huh1 hul0 hul1 (lt_of_le_of_lt hle hmu)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith))
  have heta_bd (p q : ℕ) (hle : FloatingPoint.muMixed u_h u_l p q ≤ μ) :
      FloatingPoint.etaMixed u_h u_l p q ≤ FloatingPoint.muMixed u_h u_l p q / (1 - μ) :=
    (FloatingPoint.etaMixed_le_div_one_sub_muMixed huh0 huh1 hul0 hul1
      (lt_of_le_of_lt hle hmu)).trans
      (div_le_div_of_nonneg_left (FloatingPoint.muMixed_nonneg huh0 hul0 p q) hden_pos
        (by linarith))
  have hμ₁_nn := FloatingPoint.muMixed_nonneg huh0 hul0 0 (m + 1)
  have hμ₂_nn := FloatingPoint.muMixed_nonneg huh0 hul0 (m + 1) 4
  have hμ₃_nn := FloatingPoint.muMixed_nonneg huh0 hul0 0 1
  have hμ₄_nn := FloatingPoint.muMixed_nonneg huh0 hul0 0 (m + 3)
  have hr1 := hrem 0 (m + 1) (by linarith); have hr2 := hrem (m + 1) 4 (by linarith)
  have hr3 := hrem 0 1 (by linarith); have hr4 := hrem 0 (m + 3) (by linarith)
  have hsum_sq : 2 * μ₁ ^ 2 + 4 * μ₂ ^ 2 + μ₃ ^ 2 + 2 * μ₄ ^ 2 ≤ μ ^ 2 := by
    have h1 : μ₁ ^ 2 ≤ μ₁ * μ := by nlinarith
    have h2 : μ₂ ^ 2 ≤ μ₂ * μ := by nlinarith
    have h3 : μ₃ ^ 2 ≤ μ₃ * μ := by nlinarith
    have h4 : μ₄ ^ 2 ≤ μ₄ * μ := by nlinarith
    have hfact : 2 * (μ₁ * μ) + 4 * (μ₂ * μ) + (μ₃ * μ) + 2 * (μ₄ * μ) =
        (2 * μ₁ + 4 * μ₂ + μ₃ + 2 * μ₄) * μ := by ring
    linarith [show (2 * μ₁ + 4 * μ₂ + μ₃ + 2 * μ₄) * μ = μ ^ 2 by rw [← hμ_sum, sq]]
  have hlin_rem : 2 * (η₁ - μ₁) + 4 * (η₂ - μ₂) + (η₃ - μ₃) + 2 * (η₄ - μ₄) ≤
      μ ^ 2 / (1 - μ) ^ 2 := by
    have h1 : 2 * (η₁ - μ₁) + 4 * (η₂ - μ₂) + (η₃ - μ₃) + 2 * (η₄ - μ₄) ≤
        (2 * μ₁ ^ 2 + 4 * μ₂ ^ 2 + μ₃ ^ 2 + 2 * μ₄ ^ 2) / (1 - μ) := by
      have hdiv : 2 * (μ₁ ^ 2 / (1 - μ)) + 4 * (μ₂ ^ 2 / (1 - μ)) + μ₃ ^ 2 / (1 - μ) +
          2 * (μ₄ ^ 2 / (1 - μ)) = (2 * μ₁ ^ 2 + 4 * μ₂ ^ 2 + μ₃ ^ 2 + 2 * μ₄ ^ 2) / (1 - μ) := by
        ring
      linarith
    have h2 : (2 * μ₁ ^ 2 + 4 * μ₂ ^ 2 + μ₃ ^ 2 + 2 * μ₄ ^ 2) / (1 - μ) ≤ μ ^ 2 / (1 - μ) :=
      div_le_div_of_nonneg_right hsum_sq hden_pos.le
    exact h1.trans (h2.trans (div_le_div_of_nonneg_left (sq_nonneg _)
      (sq_pos_of_pos hden_pos) (by nlinarith)))
  have hη₁_le := heta_bd 0 (m + 1) (by linarith)
  have hη₄_le := heta_bd 0 (m + 3) (by linarith)
  have hη₁_nn := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 1)
  have hη₄_nn := FloatingPoint.etaMixed_nonneg huh0 huh1 hul0 hul1 0 (m + 3)
  have hμ₁_half : μ₁ ≤ μ / 2 := by linarith
  have hμ₄_half : μ₄ ≤ μ / 2 := by linarith
  have hcross : 2 * η₁ * η₄ ≤ (1 / 2) * μ ^ 2 / (1 - μ) ^ 2 := by
    have hdiv1 : 2 * (μ₁ / (1 - μ)) * (μ₄ / (1 - μ)) = 2 * μ₁ * μ₄ / (1 - μ) ^ 2 := by
      field_simp
    calc 2 * η₁ * η₄ ≤ 2 * (μ₁ / (1 - μ)) * (μ₄ / (1 - μ)) := by gcongr
      _ = 2 * μ₁ * μ₄ / (1 - μ) ^ 2 := hdiv1
      _ ≤ 2 * (μ / 2) * (μ / 2) / (1 - μ) ^ 2 := by gcongr
      _ = (1 / 2) * μ ^ 2 / (1 - μ) ^ 2 := by ring
  have hdiff_eq : epsilonMp u_h u_l m - ((4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l) =
      2 * (η₁ - μ₁) + 4 * (η₂ - μ₂) + (η₃ - μ₃) + 2 * (η₄ - μ₄) + 2 * η₁ * η₄ := by
    rw [← hμ_lin, hμ_sum, epsilonMp_def]
    change 2 * η₁ + 4 * η₂ + η₃ + 2 * (1 + η₁) * η₄ - (2 * μ₁ + 4 * μ₂ + μ₃ + 2 * μ₄) = _
    ring
  rw [hdiff_eq]
  calc 2 * (η₁ - μ₁) + 4 * (η₂ - μ₂) + (η₃ - μ₃) + 2 * (η₄ - μ₄) + 2 * η₁ * η₄
      ≤ μ ^ 2 / (1 - μ) ^ 2 + (1 / 2) * μ ^ 2 / (1 - μ) ^ 2 := add_le_add hlin_rem hcross
    _ = (3 / 2) * μ ^ 2 / (1 - μ) ^ 2 := by ring

/-- Explicit upper bound on `epsilonMp u_h u_l m` separating its first-order linear part
`(4m + 4) u_h + (4m + 25) u_l` from the quadratic remainder when
`muMixed u_h u_l (4 * m + 4) (4 * m + 25) < 1`. -/
theorem epsilonMp_first_order_le {u_h u_l : ℝ} {m : ℕ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hmu : FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) < 1) :
    epsilonMp u_h u_l m ≤ (4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l +
      (3 / 2) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ^ 2 /
        (1 - FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)) ^ 2 := by
  linarith [epsilonMp_sub_muMixed_le huh0 huh1 hul0 hul1 hmu]

/-- Raywise `O(t ^ 2)` remainder estimate for `epsilonMp (c_h * t) (c_l * t) m` as `t → 0⁺`
(`0 ≤ c_h`, `0 ≤ c_l`). -/
theorem isBigO_epsilonMp_sub_muMixed {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l) (m : ℕ) :
    (fun t : ℝ ↦
        epsilonMp (c_h * t) (c_l * t) m -
          ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t))) =O[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  set c : ℝ := (4 * (m : ℝ) + 4) * c_h + (4 * (m : ℝ) + 25) * c_l
  have hc_nn : 0 ≤ c := by positivity
  let δ : ℝ := 1 / (2 * (c_h + c_l + c + 1))
  have hδ_pos : 0 < δ := by positivity
  rw [Asymptotics.isBigO_iff]; refine ⟨6 * c ^ 2, ?_⟩
  have hmem : Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]; exact ⟨Set.Iio δ, isOpen_Iio, hδ_pos, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with t ⟨ht0, htδ⟩
  have hmul : t * (2 * (c_h + c_l + c + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp htδ
  have hht : c_h * t < 1 := by nlinarith
  have hlt : c_l * t < 1 := by nlinarith
  have hmu_eq : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) = c * t := by
    rw [FloatingPoint.muMixed_def]; push_cast; simp only [c]; ring
  have hct_half : c * t ≤ 1 / 2 := by nlinarith
  have hmu_lt : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) < 1 := by
    rw [hmu_eq]; linarith
  have hlow := muMixed_le_epsilonMp (mul_nonneg hc_h ht0) hht (mul_nonneg hc_l ht0) hlt m
  have hnonneg : 0 ≤ epsilonMp (c_h * t) (c_l * t) m -
      ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) := by
    have hmu_lin : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) =
        (4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t) := by
      rw [FloatingPoint.muMixed_def]; push_cast; ring
    linarith [hlow]
  have hupper := epsilonMp_sub_muMixed_le (mul_nonneg hc_h ht0) hht (mul_nonneg hc_l ht0) hlt hmu_lt
  rw [hmu_eq] at hupper
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg (sq_nonneg t)]
  have h1m_sq : (1 / 4 : ℝ) ≤ (1 - c * t) ^ 2 := by nlinarith
  have hfrac : (3 / 2) * (c * t) ^ 2 / (1 - c * t) ^ 2 ≤ 6 * c ^ 2 * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (c * t)]
  exact hupper.trans hfrac

section RayApplyFrobenius
open scoped Matrix.Norms.Frobenius

/-- Raywise first-order backward-error bound for mixed-precision reflector application: along
`(u_h, u_l) = (c_h t, c_l t)` as `t → 0⁺`, the excess of `‖mpApplyDeltaP x b (ρ t) (σ t)‖`
above `(4m + 4) u_h + (4m + 25) u_l` is `O(t ^ 2)`. -/
theorem isBigO_mpApplyReflector_first_order {m : ℕ} [NeZero m] {x : Fin m → ℝ} (hx : x ≠ 0)
    (b : Fin m → ℝ) {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    {ρ : ℝ → ReflectorRound m} {σ : ℝ → ApplyRound m}
    (hρ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), (ρ t).BoundedBy (c_h * t) (c_l * t))
    (hσ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), (σ t).BoundedBy (c_l * t)) :
    (fun t : ℝ ↦
        max 0
          (‖mpApplyDeltaP x b (ρ t) (σ t)‖ -
            ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)))) =O[𝓝[≥] (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  refine isBigO_of_eventually_nonneg_le ?_ (isBigO_epsilonMp_sub_muMixed hc_h hc_l m)
  filter_upwards [eventually_ray_nonneg_lt_one hc_h hc_l, hρ, hσ] with
    t ⟨ht0, ht1, hl0, hl1⟩ hρt hσt
  have hΔ := frobenius_norm_mpApplyDeltaP_le hx b ht0 ht1 hl0 hl1 hρt hσt
  have hlow := muMixed_le_epsilonMp ht0 ht1 hl0 hl1 m
  have hmu_eq : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) =
      (4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t) := by
    rw [FloatingPoint.muMixed_def]; push_cast; ring
  refine ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩

end RayApplyFrobenius

end FirstOrderEpsilon

/-! ### 5. Non-vacuity benchmark check in IEEE-754 fp32/fp16 on `Fin 3 → ℝ` -/

section BenchmarkCheck
open scoped Matrix.Norms.Frobenius

/-- In dimension `m = 3` with IEEE-754 fp32/fp16 unit roundoffs, the first-order mixed-precision
threshold `muMixed fp32UnitRoundoff fp16UnitRoundoff (4 * 3 + 4) (4 * 3 + 25) < 1` holds. -/
theorem fp32_fp16_muMixed_benchmark_lt_one :
    FloatingPoint.muMixed fp32UnitRoundoff fp16UnitRoundoff (4 * 3 + 4) (4 * 3 + 25) < 1 := by
  rw [FloatingPoint.muMixed_def, fp32UnitRoundoff_eq, fp16UnitRoundoff_eq]; norm_num

/-- Non-vacuity benchmark instantiation of the reflector construction and application error bounds
on `x = ![3, 4, 0] : Fin 3 → ℝ` and `b = ![1, 2, -1] : Fin 3 → ℝ` with nontrivial IEEE-754
fp32/fp16 rounding schedules. -/
theorem benchmark_fin_three_reflector_and_apply_error :
    let x : Fin 3 → ℝ := ![3, 4, 0]; let b : Fin 3 → ℝ := ![1, 2, -1]
    ∃ (ρ : ReflectorRound 3) (σ : ApplyRound 3),
      ρ ≠ ReflectorRound.zero 3 ∧ σ ≠ ApplyRound.zero 3 ∧
      ‖WithLp.toLp 2 (mpHouseholderVec x ρ - householderUnitVec x)‖ ≤
        FloatingPoint.etaMixed fp32UnitRoundoff fp16UnitRoundoff (2 * 3 + 2) 4 *
          ‖WithLp.toLp 2 (householderUnitVec x)‖ ∧
      |mpHouseholderBeta x ρ - 2| ≤
        FloatingPoint.etaMixed fp32UnitRoundoff fp16UnitRoundoff (2 * 3 + 2) (3 + 5) * 2 ∧
      mpApplyReflector (mpHouseholderBeta x ρ) (mpHouseholderVec x ρ) b σ =
        (householderReflector (householderBeta (householderUnitVec x))
          (householderUnitVec x) + mpApplyDeltaP x b ρ σ) *ᵥ b ∧
      ‖mpApplyDeltaP x b ρ σ‖ ≤ epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3 ∧
      epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3 ≤
        (4 * (3 : ℝ) + 4) * fp32UnitRoundoff + (4 * (3 : ℝ) + 25) * fp16UnitRoundoff +
          (3 / 2) *
            FloatingPoint.muMixed fp32UnitRoundoff fp16UnitRoundoff (4 * 3 + 4) (4 * 3 + 25) ^ 2 /
            (1 - FloatingPoint.muMixed fp32UnitRoundoff fp16UnitRoundoff
              (4 * 3 + 4) (4 * 3 + 25)) ^ 2 := by
  dsimp only; let x : Fin 3 → ℝ := ![3, 4, 0]; let b : Fin 3 → ℝ := ![1, 2, -1]
  have hx : x ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; simp [x] at h00
  obtain ⟨ρ, hρ, hρ_ne⟩ := exists_reflectorRound_boundedBy 3
  obtain ⟨σ, hσ, hσ_ne⟩ := exists_applyRound_boundedBy 3
  have huh0 := fp32UnitRoundoff_nonneg; have huh1 := fp32UnitRoundoff_lt_one
  have hul0 := fp16UnitRoundoff_nonneg; have hul1 := fp16UnitRoundoff_lt_one
  exact ⟨ρ, σ, hρ_ne, hσ_ne, norm_mpHouseholderVec_sub_le hx huh0 huh1 hul0 hul1 hρ,
    abs_mpHouseholderBeta_sub_two_le hx huh0 huh1 hul0 hul1 hρ,
    mpApplyReflector_eq_add_mpApplyDeltaP_mulVec x b ρ σ,
    frobenius_norm_mpApplyDeltaP_le hx b huh0 huh1 hul0 hul1 hρ hσ,
    epsilonMp_first_order_le huh0 huh1 hul0 hul1 fp32_fp16_muMixed_benchmark_lt_one⟩

end BenchmarkCheck

end Papers.arxiv_2610_38537
