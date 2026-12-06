module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugal Zhanlav, Lkhamsuren Altangerel,
   Khuder Otgondorj, "Adaptation and Development of Super Schemes for Unconstrained Optimization
   Problems", arXiv:2604.21526, https://arxiv.org/abs/2604.21526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21526.Schemes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Source Discrepancy Counterexamples for Theorem 1 and Corollary 1

Compiling counterexamples on genuine canonical carriers (`ℝ` and `EuclideanSpace ℝ (Fin 2)`)
demonstrating why the unrestricted statements of Theorem 1 (Section 2) and Corollary 1
(`lines 236–238`) in `arXiv:2604.21526` require additional coercivity, solvability, Jacobian
nondegeneracy, or isotropy hypotheses:

- `arctan_ss1Step_residual_increase`: `Real.arctan` is `C^∞`, strictly monotone on `ℝ`, and
  vanishes at `0`, yet `|Real.arctan 10| < |Real.arctan (ss1Step Real.arctan 10)|`.
- `exp_strictMono_no_zero`: `Real.exp` is `C^∞` and strictly monotone on `ℝ`, yet has no zero.
- `ss2Step_quadPerturb_eq`: `g(x) = x + x^2` satisfies `g''(0) = 2 ≠ 0` yet `SS2` achieves local
  fourth-order convergence in 1D (`22 x^4 + O(x^5)`).
- `ss1Step_cubicDegenerate_eq`: `g(x) = x^3` satisfies all hypotheses of Theorem 1 (`C^∞`,
  strictly monotone, `g(0) = 0`), yet `SS1` converges only linearly with factor `≥ 2 / 3`.
- `norm_ss1Step_anisoLinear` and `norm_ss2Step_anisoLinear`: on the 2D anisotropic SPD linear
  gradient `g(x₁, x₂) = (x₁, 2 x₂)`, both `SS1` and `SS2` exhibit strictly positive linear
  convergence factors along `(t, t)^T` (`t ≠ 0`), refuting superlinear/higher-order convergence
  in dimension `n ≥ 2` without isotropy.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2604_21526

section ErrataCounterexamples

/-! ### Counterexample 1a (`README.md#formalization-notes` #1): `g(x) = arctan x` breaks residual
decrease -/

/-- Counterexample 1a (`README.md#formalization-notes` #1): `Real.arctan` is `C^∞`, strictly
monotone on `ℝ`, and
vanishes at `0`, yet from `x₀ = 10` one `SS1` step strictly increases `|g(x)|`
(`|Real.arctan 10| < |Real.arctan (ss1Step Real.arctan 10)|`), refuting Eq. (20) and
unrestricted global convergence in Theorem 1 (Section 2). -/
theorem arctan_ss1Step_residual_increase :
    ContDiff ℝ ⊤ Real.arctan ∧
      (∀ u v : ℝ, u ≠ v → 0 < ⟪Real.arctan u - Real.arctan v, u - v⟫_ℝ) ∧
      Real.arctan 0 = 0 ∧
      |Real.arctan 10| < |Real.arctan (ss1Step Real.arctan 10)| := by
  refine ⟨Real.contDiff_arctan, ?_, Real.arctan_zero, ?_⟩
  · intro u v huv
    rw [RCLike.inner_apply, conj_trivial]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have ha := Real.arctan_strictMono hlt
      nlinarith
    · have ha := Real.arctan_strictMono hgt
      nlinarith
  · set a : ℝ := Real.arctan 10
    have ha_pos : 0 < a := Real.arctan_pos.mpr (by norm_num)
    have ha_gt : (3 : ℝ) / 4 < a := by
      have h1 : (3 : ℝ) / 4 < Real.arctan 1 := by
        rw [Real.arctan_one]
        linarith [Real.pi_gt_three]
      exact lt_trans h1 (Real.arctan_strictMono (by norm_num))
    have hlt_w : (10 : ℝ) < 10 + a := by linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹) hlt_w
        Real.continuous_arctan.continuousOn
        (fun x _ ↦ Real.hasDerivAt_arctan' x)
    have hξ_gt : (10 : ℝ) < ξ := hξ_mem.1
    have h101 : (101 : ℝ) ≤ 1 + ξ ^ 2 := by nlinarith
    have hpos101 : (0 : ℝ) < 1 + ξ ^ 2 := by linarith
    have hslope_pos : 0 < (1 + ξ ^ 2)⁻¹ := inv_pos.mpr hpos101
    have hslope_le : (1 + ξ ^ 2)⁻¹ ≤ 1 / 101 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h101
    have hsub_eq : (10 + a) - 10 = a := by ring
    rw [hsub_eq, eq_div_iff (ne_of_gt ha_pos)] at hξ_eq
    set d : ℝ := Real.arctan (10 + a) - Real.arctan 10
    have hd_pos : 0 < d := by
      rw [← hξ_eq]
      exact mul_pos hslope_pos ha_pos
    have hd_le : d ≤ a / 101 := by
      calc
        d = (1 + ξ ^ 2)⁻¹ * a := hξ_eq.symm
        _ ≤ (1 / 101) * a := mul_le_mul_of_nonneg_right hslope_le ha_pos.le
        _ = a / 101 := by ring
    have hopt_ge : (101 : ℝ) ≤ optStepBB1 Real.arctan 10 := by
      rw [optStepBB1_def, auxPoint_def, RCLike.inner_apply, conj_trivial,
        Real.norm_eq_abs, sq_abs]
      have hsimpl : (a * d) / d ^ 2 = a / d := by
        field_simp [ne_of_gt hd_pos]
      change 101 ≤ (a * d) / d ^ 2
      rw [hsimpl, le_div_iff₀ hd_pos]
      linarith
    have hstep_lt : ss1Step Real.arctan 10 < -10 := by
      rw [ss1Step_def, Optimization.steepestDescentStep_def, smul_eq_mul]
      change 10 - optStepBB1 Real.arctan 10 * a < -10
      nlinarith
    have hval_lt : Real.arctan (ss1Step Real.arctan 10) < -a := by
      have h1 := Real.arctan_strictMono hstep_lt
      rw [Real.arctan_neg] at h1
      exact h1
    rw [abs_of_pos ha_pos, abs_of_neg (by linarith)]
    linarith

/-! ### Counterexample 1b (`README.md#formalization-notes` #1): `g(x) = exp x` has no zero on `ℝ` -/

/-- Counterexample 1b (`README.md#formalization-notes` #1): `Real.exp` is `C^∞` and strictly
monotone on `ℝ`, yet
`Real.exp x ≠ 0` for all `x : ℝ`, showing that Theorem 1 (Section 2) cannot hold without a
solvability / coercivity hypothesis guaranteeing `∃ x^*, g(x^*) = 0`. -/
theorem exp_strictMono_no_zero :
    ContDiff ℝ ⊤ Real.exp ∧
      (∀ u v : ℝ, u ≠ v → 0 < ⟪Real.exp u - Real.exp v, u - v⟫_ℝ) ∧
      (∀ x : ℝ, Real.exp x ≠ 0) := by
  refine ⟨Real.contDiff_exp, ?_, Real.exp_ne_zero⟩
  intro u v huv
  rw [RCLike.inner_apply, conj_trivial]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have he := Real.exp_strictMono hlt
    nlinarith
  · have he := Real.exp_strictMono hgt
    nlinarith

/-! ### Counterexample 2a (`README.md#formalization-notes` #2): 1D higher-order &
degenerate-Jacobian behavior -/

/-- Smooth 1D quadratic perturbation `g(x) = x + x^2` with `g(0) = 0`, `g'(0) = 1`, `g''(0) = 2`. -/
@[expose] def quadPerturb (x : ℝ) : ℝ := x + x ^ 2

/-- Definitional unfolding of `quadPerturb`. -/
theorem quadPerturb_def (x : ℝ) : quadPerturb x = x + x ^ 2 := rfl

/-- Exact rational expansion of `ss2Step quadPerturb x` for `x > 0`, showing leading term
`22 x^4` (fourth-order convergence in 1D even when `g''(0) = 2 ≠ 0`). -/
theorem ss2Step_quadPerturb_eq {x : ℝ} (hx : 0 < x) :
    ss2Step quadPerturb x =
      (x ^ 4 * (2 + x) *
        (11 + 55 * x + 103 * x ^ 2 + 91 * x ^ 3 + 42 * x ^ 4 + 10 * x ^ 5 + x ^ 6)) /
        (1 + 3 * x + x ^ 2) ^ 5 := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h1x : 1 + x ≠ 0 := by positivity
  have h2x : 2 + x ≠ 0 := by positivity
  have hD : 1 + 3 * x + x ^ 2 ≠ 0 := by positivity
  have hgx : quadPerturb x = x * (1 + x) := by rw [quadPerturb_def]; ring
  have hw : auxPoint quadPerturb x = x * (2 + x) := by
    rw [auxPoint_def, quadPerturb_def]; ring
  have hgw : quadPerturb (auxPoint quadPerturb x) = x * (2 + x) * (1 + x) ^ 2 := by
    rw [hw, quadPerturb_def]; ring
  have hdiff : quadPerturb (auxPoint quadPerturb x) - quadPerturb x =
      x * (1 + x) * (1 + 3 * x + x ^ 2) := by
    rw [hgw, hgx]; ring
  have hopt : optStepBB1 quadPerturb x = 1 / (1 + 3 * x + x ^ 2) := by
    rw [optStepBB1_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, hdiff, hgx]
    field_simp [hx_ne, h1x, hD]
  have hy : ss1Step quadPerturb x = x ^ 2 * (2 + x) / (1 + 3 * x + x ^ 2) := by
    rw [ss1Step_def, Optimization.steepestDescentStep_def, smul_eq_mul, hopt, hgx]
    field_simp [hD]
    ring
  have hgy : quadPerturb (ss1Step quadPerturb x) =
      x ^ 2 * (2 + x) * (1 + x) ^ 3 / (1 + 3 * x + x ^ 2) ^ 2 := by
    rw [hy, quadPerturb_def]
    field_simp [hD]
    ring
  have hT : accelParamT quadPerturb x (ss1Step quadPerturb x) =
      1 + x * (2 + x) * (1 + x) ^ 2 / (1 + 3 * x + x ^ 2) ^ 2 +
        x * (1 + x) / (1 + 3 * x + x ^ 2) ^ 2 := by
    rw [accelParamT_def]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    rw [hgy, hgx, hgw]
    field_simp [hx_ne, h1x, h2x, hD]
  rw [ss2Step_def, Optimization.steepestDescentStep_def, smul_eq_mul, hopt, hT, hgy, hy]
  field_simp [hD]
  ring

/-- Counterexample 2a (`README.md#formalization-notes` #2, degenerate Jacobian):
`cubicDegenerate x = x^3` satisfies all
hypotheses of Theorem 1 (`C^∞`, strictly monotone on `ℝ`, `g(0) = 0`), yet `SS1` reduces `|x|`
only by a linear factor `(2 + 3x^2 + x^4) / (3 + 3x^2 + x^4) ≥ 2 / 3`, refuting Corollary 1's
claim that superlinear / fourth-order convergence follows from Theorem 1 without `g'(x^*)`
nonsingularity. -/
@[expose] def cubicDegenerate (x : ℝ) : ℝ := x ^ 3

/-- Definitional unfolding of `cubicDegenerate`. -/
theorem cubicDegenerate_def (x : ℝ) : cubicDegenerate x = x ^ 3 := rfl

/-- Exact closed form of `ss1Step cubicDegenerate x` for `x ≠ 0`, proving linear convergence
factor `(2 + 3x^2 + x^4) / (3 + 3x^2 + x^4) ≥ 2 / 3`. -/
theorem ss1Step_cubicDegenerate_eq {x : ℝ} (hx : x ≠ 0) :
    ss1Step cubicDegenerate x = x * (2 + 3 * x ^ 2 + x ^ 4) / (3 + 3 * x ^ 2 + x ^ 4) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hD : 3 + 3 * x ^ 2 + x ^ 4 ≠ 0 := by positivity
  have hdiff : cubicDegenerate (auxPoint cubicDegenerate x) - cubicDegenerate x =
      x ^ 5 * (3 + 3 * x ^ 2 + x ^ 4) := by
    rw [auxPoint_def, cubicDegenerate_def, cubicDegenerate_def]
    ring
  have hopt : optStepBB1 cubicDegenerate x = 1 / (x ^ 2 * (3 + 3 * x ^ 2 + x ^ 4)) := by
    rw [optStepBB1_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, hdiff,
      cubicDegenerate_def]
    field_simp [hx, hx2, hD]
  rw [ss1Step_def, Optimization.steepestDescentStep_def, smul_eq_mul, hopt, cubicDegenerate_def]
  field_simp [hx2, hD]
  ring

/-! ### Counterexample 2b (`README.md#formalization-notes` #2): Linear-only rate on 2D anisotropic
SPD map -/

/-- Two-dimensional anisotropic SPD linear gradient `g(x₁, x₂) = (x₁, 2 x₂)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def anisoLinear (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 2 * x 1]

/-- Definitional unfolding of `anisoLinear`. -/
theorem anisoLinear_def (x : EuclideanSpace ℝ (Fin 2)) :
    anisoLinear x = WithLp.toLp 2 ![x 0, 2 * x 1] := rfl

@[simp]
theorem anisoLinear_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : anisoLinear x 0 = x 0 := rfl

@[simp]
theorem anisoLinear_apply_one (x : EuclideanSpace ℝ (Fin 2)) : anisoLinear x 1 = 2 * x 1 := rfl

/-- `anisoLinear` is `1`-strongly monotone on `EuclideanSpace ℝ (Fin 2)` and vanishes at `0`. -/
theorem anisoLinear_stronglyMono (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 ≤ ⟪anisoLinear u - anisoLinear v, u - v⟫_ℝ := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [star_trivial, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
    anisoLinear_apply_zero, anisoLinear_apply_one]
  nlinarith [sq_nonneg (u 1 - v 1)]

/-- Diagonal test vector `(t, t)^T` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def diagVec2 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, t]

@[simp]
theorem diagVec2_apply_zero (t : ℝ) : diagVec2 t 0 = t := rfl

@[simp]
theorem diagVec2_apply_one (t : ℝ) : diagVec2 t 1 = t := rfl

/-- Counterexample 2b (`README.md#formalization-notes` #2, `SS1` on 2D anisotropic SPD linear
gradient): along
`x_t = (t, t)^T` (`t ≠ 0`), `‖ss1Step anisoLinear x_t‖ = Real.sqrt (65 / 578) * ‖x_t‖`
(linear convergence rate `√(65/578) > 0`, refuting superlinear/quadratic convergence in `n ≥ 2`). -/
theorem norm_ss1Step_anisoLinear {t : ℝ} (ht : t ≠ 0) :
    ‖ss1Step anisoLinear (diagVec2 t)‖ = Real.sqrt (65 / 578) * ‖diagVec2 t‖ := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hopt : optStepBB1 anisoLinear (diagVec2 t) = 9 / 17 := by
    rw [optStepBB1_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, auxPoint_def,
      PiLp.add_apply, anisoLinear_apply_zero, anisoLinear_apply_one,
      diagVec2_apply_zero, diagVec2_apply_one]
    field_simp [ht2]
    ring
  have hsq : ‖ss1Step anisoLinear (diagVec2 t)‖ ^ 2 =
      (65 / 578) * ‖diagVec2 t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, ss1Step_def, Optimization.steepestDescentStep_def,
      hopt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, anisoLinear_apply_zero,
      anisoLinear_apply_one, diagVec2_apply_zero, diagVec2_apply_one]
    ring
  have hroot := congr_arg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _)] at hroot
  exact hroot

/-- Counterexample 2b (`README.md#formalization-notes` #2, `SS2` on 2D anisotropic SPD linear
gradient): along
`x_t = (t, t)^T` (`t ≠ 0`), `‖ss2Step anisoLinear x_t‖ = Real.sqrt (13100506 / 603439225) * ‖x_t‖`
(strictly linear convergence rate `> 0`, refuting fourth-order convergence of `SS2` in
Corollary 1). -/
theorem norm_ss2Step_anisoLinear {t : ℝ} (ht : t ≠ 0) :
    ‖ss2Step anisoLinear (diagVec2 t)‖ =
      Real.sqrt (13100506 / 603439225) * ‖diagVec2 t‖ := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hopt : optStepBB1 anisoLinear (diagVec2 t) = 9 / 17 := by
    rw [optStepBB1_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, auxPoint_def,
      PiLp.add_apply, anisoLinear_apply_zero, anisoLinear_apply_one,
      diagVec2_apply_zero, diagVec2_apply_one]
    field_simp [ht2]
    ring
  have hT : accelParamT anisoLinear (diagVec2 t) (ss1Step anisoLinear (diagVec2 t)) =
      179 / 170 := by
    rw [accelParamT_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, Real.norm_eq_abs, sq_abs, ss1Step_def,
      Optimization.steepestDescentStep_def, hopt, auxPoint_def, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, anisoLinear_apply_zero,
      anisoLinear_apply_one, diagVec2_apply_zero, diagVec2_apply_one]
    field_simp [ht2]
    norm_num
  have hsq : ‖ss2Step anisoLinear (diagVec2 t)‖ ^ 2 =
      (13100506 / 603439225) * ‖diagVec2 t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      ss2Step_def, hT]
    simp only [Real.norm_eq_abs, sq_abs, ss1Step_def,
      Optimization.steepestDescentStep_def, hopt, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, anisoLinear_apply_zero, anisoLinear_apply_one,
      diagVec2_apply_zero, diagVec2_apply_one]
    ring
  have hroot := congr_arg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _)] at hroot
  exact hroot

end ErrataCounterexamples

end Papers.arxiv_2604_21526
