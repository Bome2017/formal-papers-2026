module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2610_15670.Asymptotics
public import Papers.arxiv_2610_15670.Competing
public import Papers.arxiv_2610_15670.CompetingExit
public import Papers.arxiv_2610_15670.CompetingODE
public import Papers.arxiv_2610_15670.Defs
public import Papers.arxiv_2610_15670.MainResult

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Worked Examples: Explicit Exit Points and Competing-Mode Switching

Explicit instantiations and analytic/asymptotic verifications for both worked examples of Section 4
of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`, formalized under standard Lean axioms.

## Main declarations

* **Section 4.1**:
  * `ex1N`, `ex1X₀1`, `ex1X₀2`, `ex1System1`, `ex1System2`:
    instantiations of `SingleNilpotentSystem 2` for `\eqref{eq:example_1}` with `λ(y, ε) = y + ε`,
    `g(y, ε) = 1`, `N = [[0, 1], [0, 0]]`, any `y₀ < 0`, and initial vectors `(1, 0)^T` (`d = 0`)
    and `(0, 1)^T` (`d = 1`).
  * `ex1System1_profile_coord0`, `ex1System1_profile_coord1`,
    `ex1System1_trueExitPoint_eq_of_lt`, `ex1System1_trueExitPoint_asymptotic`: exact planar-like
    solution `x_2 ≡ 0`, `x_1(y) = exp(y - y₀ + (y^2 - y₀^2) / (2ε))`, `y_E^ε = -y₀ - 2ε`, and
    `O(ε)` error bound.
  * `ex1System2_norm_sq`, `ex1System2_trueExitPoint_isLittleO`, `ex1System2_not_isBigO_id`:
    exact squared norm formula `exp(2(y - y₀) + (y^2 - y₀^2)/ε) (1 + (y - y₀)^2 / ε^2)`, the
    sharp refined expansion
    `y_E^ε = -y₀ - (ε / y₀) log ε - 2ε + (ε / y₀) log (-2 y₀) + o(ε)`, and breakdown of
    `O(ε)` approximation.
* **Section 4.2**:
  * `ex2Dim`, `ex2N`, `ex2X₀`, `ex2System`, `ex2Default`:
    instantiation of `CompetingNilpotentSystem 2 ex2Dim` for `\eqref{eq:example_2}` with
    `(3, 2)` Jordan blocks, `λ_1(y, ε) = y + ε`, `λ_2(y, ε) = 2y + 1/4 - ε`, `g(y, ε) = 1 + ε`,
    `y₀ = -1`, `x_{1,0} = (0, 0, 1)^T` (`d_1 = 2`), and `x_{2,0} = (0, 1)^T` (`d_2 = 1`).
  * `ex2System_phiMax_lt`, `ex2System_phiMax_ge`, `ex2System_exitPoint`,
    `ex2System_trueExitPoint_asymptotic`, `ex2System_switchingPoint_asymptotic`,
    `ex2System_dominance_reversal_near_half`, `ex2System_dominance_before_half`,
    `ex2System_dominance_after_half`, `ex2System_ratio_at_half`,
    `ex2System_no_switching_on_Ioc_half`:
    exact piecewise maximum `Φ_1` vs. `Φ_2` splitting at `y = 1/2`, `y_E = 3/4`,
    `y_E^ε = 3/4 - (4/7) ε |log ε| + O(ε)`, `y_{sw}^ε = 1/2 + (4/3) ε |log ε| + O(ε)`,
    dominance reversal across `y_{sw}^ε`, exponential dominance of `x_1` on `(-1, 1/2)` and `x_2`
    on `(1/2, ∞)`, `K ε^{-1}` divergence of `‖x_1(1/2)‖ / ‖x_2(1/2)‖` as `ε → 0⁺`, and
    absence of switching points on `(-1, 1/2]` near `y₀ = -1`.

## Source correspondence

Corresponds to Section 4 of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`:
* Section 4.1, `\eqref{eq:example_1}`: `ex1System1`, `ex1System2`, and
  their explicit profile and exit-point theorems.
* Section 4.2 (`\eqref{eq:example_2}`, Figure `fig:numeric`): `ex2System`, `ex2Default`, and their
  piecewise balance, exit, switching, and dominance theorems.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_15670

/-! ## Section 4.1: Comparison with explicit exit points (`\eqref{eq:example_1}`) -/

section Example1

/-- Nilpotent `2 × 2` Jordan block `[[0, 1], [0, 0]]` for Section 4.1. -/
noncomputable def ex1N : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0

/-- Definitional unfolding of `ex1N`. -/
theorem ex1N_def :
    ex1N = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- Coordinate evaluation of `ex1N`. -/
@[simp, grind =]
theorem ex1N_apply (i j : Fin 2) :
    ex1N i j = if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- First initial vector `(1, 0)^T` for Section 4.1. -/
noncomputable def ex1X₀1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0

/-- Coordinate evaluation of `ex1X₀1`. -/
@[simp, grind =]
theorem ex1X₀1_apply (i : Fin 2) : ex1X₀1 i = if i = 0 then (1 : ℝ) else 0 := by rfl

/-- Second initial vector `(0, 1)^T` for Section 4.1. -/
noncomputable def ex1X₀2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 1 then (1 : ℝ) else 0

/-- Coordinate evaluation of `ex1X₀2`. -/
@[simp, grind =]
theorem ex1X₀2_apply (i : Fin 2) : ex1X₀2 i = if i = 1 then (1 : ℝ) else 0 := by rfl

/-- `ex1N` squares to `0`. -/
theorem ex1N_sq : ex1N ^ 2 = 0 := by
  ext i k
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [ex1N_apply]

/-- `ex1N` is nonzero. -/
theorem ex1N_ne_zero : ex1N ≠ 0 := by
  intro h
  have h01 : ex1N 0 1 = 0 := by rw [h]; rfl
  simp at h01

/-- `ex1N` is nilpotent. -/
theorem isNilpotent_ex1N : IsNilpotent ex1N := ⟨2, ex1N_sq⟩

/-- `ex1X₀1` is nonzero and has Euclidean norm `1`. -/
theorem ex1X₀1_ne_zero : ex1X₀1 ≠ 0 := by
  intro h
  have h0 : ex1X₀1 0 = 0 := by rw [h]; rfl
  simp at h0

/-- Euclidean norm of `ex1X₀1`. -/
@[simp, grind =]
theorem norm_ex1X₀1 : ‖ex1X₀1‖ = 1 := by
  have hsq : ‖ex1X₀1‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `ex1X₀2` is nonzero. -/
theorem ex1X₀2_ne_zero : ex1X₀2 ≠ 0 := by
  intro h
  have h1 : ex1X₀2 1 = 0 := by rw [h]; rfl
  simp at h1

/-- Euclidean norm of `ex1X₀2`. -/
@[simp, grind =]
theorem norm_ex1X₀2 : ‖ex1X₀2‖ = 1 := by
  have hsq : ‖ex1X₀2‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem ex1N_apply_ex1X₀1 : Matrix.toEuclideanCLM (𝕜 := ℝ) ex1N ex1X₀1 = 0 := by
  ext i
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private theorem ex1N_apply_ex1X₀2 (i : Fin 2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ex1N ex1X₀2 i = if i = 0 then 1 else 0 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- `nilpotentOrder ex1N ex1X₀1 = 0`. -/
@[simp]
theorem nilpotentOrder_ex1X₀1 : nilpotentOrder ex1N ex1X₀1 = 0 := by
  rw [nilpotentOrder_def]
  apply Nat.le_zero.mp
  refine Finset.sup_le fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hzero : Matrix.toEuclideanCLM (𝕜 := ℝ) (ex1N ^ k) ex1X₀1 = 0 := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      rw [hk1, pow_succ, map_mul, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (ex1N ^ (k - 1))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ex1N ex1X₀1) = 0
      rw [ex1N_apply_ex1X₀1, map_zero]
    rw [ite_eq_right (not_not.mpr hzero)]

/-- `nilpotentOrder ex1N ex1X₀2 = 1`. -/
@[simp]
theorem nilpotentOrder_ex1X₀2 : nilpotentOrder ex1N ex1X₀2 = 1 := by
  have hm_le : nilpotencyClass ex1N ≤ 2 := nilpotencyClass_le_dim isNilpotent_ex1N
  have hd_lt : nilpotentOrder ex1N ex1X₀2 < nilpotencyClass ex1N :=
    nilpotentOrder_lt_nilpotencyClass isNilpotent_ex1N ex1X₀2_ne_zero
  have hd_ge : 1 ≤ nilpotentOrder ex1N ex1X₀2 := by
    by_contra hlt
    have h1 : nilpotentOrder ex1N ex1X₀2 < 1 := Nat.lt_of_not_le hlt
    have hzero := pow_toEuclideanCLM_eq_zero_of_lt isNilpotent_ex1N h1
    rw [pow_one] at hzero
    have hval : Matrix.toEuclideanCLM (𝕜 := ℝ) ex1N ex1X₀2 0 = 0 := by rw [hzero]; rfl
    rw [ex1N_apply_ex1X₀2] at hval
    norm_num at hval
  omega

/-- Closed-form spectral integral `Φ(y, ε; y₀)` for Section 4.1. -/
theorem ex1PhiInt (y₀ y ε : ℝ) :
    phiInt (fun s e ↦ s + e) (fun _ _ ↦ (1 : ℝ)) y₀ y ε =
      ε * (y - y₀) + (y ^ 2 - y₀ ^ 2) / 2 := by
  rw [phiInt_def]
  simp only [div_one]
  have hprim : ∀ s ∈ uIcc y₀ y, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + ε * t) (s + ε) s :=
    fun s _ ↦ (((hasDerivAt_pow 2 s).div_const 2).add ((hasDerivAt_id s).const_mul ε)).congr_deriv
      (by ring)
  have hcont : Continuous (fun s : ℝ ↦ s + ε) := continuous_id.add continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable y₀ y)
  rw [hint]
  ring

/-- Closed-form passage-time integral `Ψ(y, ε; y₀) = y - y₀` for Section 4.1. -/
theorem ex1PsiInt (y₀ y ε : ℝ) :
    psiInt (fun _ _ ↦ (1 : ℝ)) y₀ y ε = y - y₀ := by
  rw [psiInt_def]
  simp only [inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Instantiation of `SingleNilpotentSystem 2` for `\eqref{eq:example_1}` with `y₀ < 0` and first
initial vector `x₀^{(1)} = (1, 0)^T` (`Y = -y₀ + 1`). -/
noncomputable def ex1System1 (y₀ : ℝ) (hy₀ : y₀ < 0) : SingleNilpotentSystem 2 where
  lam y ε := y + ε
  g _ _ := 1
  N := ex1N
  y₀ := y₀
  Y := -y₀ + 1
  x₀ := ex1X₀1
  U := univ
  isOpen_U := isOpen_univ
  Icc_prod_zero_subset_U := subset_univ _
  contDiffOn_lam := (contDiff_fst.add contDiff_snd).contDiffOn
  contDiffOn_g := contDiff_const.contDiffOn
  y₀_lt_zero := hy₀
  zero_lt_Y := by linarith
  g_pos _ _ := by norm_num
  sign_lam _ _ := by simp only [add_zero]
  isNilpotent_N := isNilpotent_ex1N
  x₀_ne_zero := ex1X₀1_ne_zero
  phiInt_pos_Y := by
    rw [ex1PhiInt]
    nlinarith

/-- Instantiation of `SingleNilpotentSystem 2` for `\eqref{eq:example_1}` with `y₀ < 0` and second
initial vector `x₀^{(2)} = (0, 1)^T` (`Y = -y₀ + 1`). -/
noncomputable def ex1System2 (y₀ : ℝ) (hy₀ : y₀ < 0) : SingleNilpotentSystem 2 where
  lam y ε := y + ε
  g _ _ := 1
  N := ex1N
  y₀ := y₀
  Y := -y₀ + 1
  x₀ := ex1X₀2
  U := univ
  isOpen_U := isOpen_univ
  Icc_prod_zero_subset_U := subset_univ _
  contDiffOn_lam := (contDiff_fst.add contDiff_snd).contDiffOn
  contDiffOn_g := contDiff_const.contDiffOn
  y₀_lt_zero := hy₀
  zero_lt_Y := by linarith
  g_pos _ _ := by norm_num
  sign_lam _ _ := by simp only [add_zero]
  isNilpotent_N := isNilpotent_ex1N
  x₀_ne_zero := ex1X₀2_ne_zero
  phiInt_pos_Y := by
    rw [ex1PhiInt]
    nlinarith

@[simp] theorem ex1System1_lam (y₀ : ℝ) (hy₀ : y₀ < 0) :
    (ex1System1 y₀ hy₀).lam = fun y ε ↦ y + ε := by rfl
@[simp] theorem ex1System1_g (y₀ : ℝ) (hy₀ : y₀ < 0) :
    (ex1System1 y₀ hy₀).g = fun _ _ ↦ (1 : ℝ) := by rfl
@[simp] theorem ex1System1_N (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System1 y₀ hy₀).N = ex1N := by rfl
@[simp] theorem ex1System1_y₀ (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System1 y₀ hy₀).y₀ = y₀ := by rfl
@[simp] theorem ex1System1_Y (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System1 y₀ hy₀).Y = -y₀ + 1 := by rfl
@[simp] theorem ex1System1_x₀ (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System1 y₀ hy₀).x₀ = ex1X₀1 := by rfl

@[simp] theorem ex1System2_lam (y₀ : ℝ) (hy₀ : y₀ < 0) :
    (ex1System2 y₀ hy₀).lam = fun y ε ↦ y + ε := by rfl
@[simp] theorem ex1System2_g (y₀ : ℝ) (hy₀ : y₀ < 0) :
    (ex1System2 y₀ hy₀).g = fun _ _ ↦ (1 : ℝ) := by rfl
@[simp] theorem ex1System2_N (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System2 y₀ hy₀).N = ex1N := by rfl
@[simp] theorem ex1System2_y₀ (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System2 y₀ hy₀).y₀ = y₀ := by rfl
@[simp] theorem ex1System2_Y (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System2 y₀ hy₀).Y = -y₀ + 1 := by rfl
@[simp] theorem ex1System2_x₀ (y₀ : ℝ) (hy₀ : y₀ < 0) : (ex1System2 y₀ hy₀).x₀ = ex1X₀2 := by rfl

/-- Exact unperturbed exit point `y_E = -y₀` for `ex1System1`. -/
@[simp]
theorem ex1System1_exitPoint {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (ex1System1 y₀ hy₀).exitPoint = -y₀ := by
  symm
  refine (ex1System1 y₀ hy₀).exitPoint_eq ?_ ?_
  · simp only [ex1System1_y₀, ex1System1_Y, mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  · simp only [ex1System1_lam, ex1System1_g, ex1System1_y₀, ex1PhiInt]
    ring

/-- Exact unperturbed exit point `y_E = -y₀` for `ex1System2`. -/
@[simp]
theorem ex1System2_exitPoint {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (ex1System2 y₀ hy₀).exitPoint = -y₀ := by
  symm
  refine (ex1System2 y₀ hy₀).exitPoint_eq ?_ ?_
  · simp only [ex1System2_y₀, ex1System2_Y, mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  · simp only [ex1System2_lam, ex1System2_g, ex1System2_y₀, ex1PhiInt]
    ring

private theorem ex1ExpAction_ex1X₀1 (t : ℝ) : nilpotentExpAction ex1N t ex1X₀1 = ex1X₀1 := by
  rw [nilpotentExpAction_eq_sum_nilpotentOrder isNilpotent_ex1N t ex1X₀1,
    nilpotentOrder_ex1X₀1, Finset.sum_range_one]
  simp

private theorem ex1ExpAction_ex1X₀2 (t : ℝ) :
    nilpotentExpAction ex1N t ex1X₀2 = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then t else 1 := by
  rw [nilpotentExpAction_eq_sum_nilpotentOrder isNilpotent_ex1N t ex1X₀2,
    nilpotentOrder_ex1X₀2, Finset.sum_range_succ, Finset.sum_range_one]
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, pow_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_smul, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    ex1N_apply_ex1X₀2, Matrix.toEuclideanCLM_apply_apply, smul_eq_mul]
  fin_cases i <;> simp [Matrix.one_apply]

/-- Explicit first fast coordinate `x_1(y) = exp((y - y₀) + (y^2 - y₀^2) / (2ε))` for `ex1System1`
whenever `ε ≠ 0`. -/
theorem ex1System1_profile_coord0 {y₀ : ℝ} (hy₀ : y₀ < 0) (y : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    let sys := ex1System1 y₀ hy₀
    nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀ 0 =
      Real.exp ((y - y₀) + (y ^ 2 - y₀ ^ 2) / (2 * ε)) := by
  intro sys
  rw [nilpotentFastProfile_def, ex1System1_lam, ex1System1_g, ex1System1_N, ex1System1_y₀,
    ex1System1_x₀, ex1PhiInt, ex1PsiInt, ex1ExpAction_ex1X₀1, PiLp.smul_apply, smul_eq_mul,
    ex1X₀1_apply]
  simp only [↓reduceIte, mul_one]
  congr 1
  field_simp [hε]

/-- Exact vanishing of the second fast coordinate `x_2(y) = 0` for `ex1System1`. -/
theorem ex1System1_profile_coord1 {y₀ : ℝ} (hy₀ : y₀ < 0) (y ε : ℝ) :
    let sys := ex1System1 y₀ hy₀
    nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀ 1 = 0 := by
  intro sys
  rw [nilpotentFastProfile_def, ex1System1_N, ex1System1_x₀, ex1ExpAction_ex1X₀1,
    PiLp.smul_apply, smul_eq_mul, ex1X₀1_apply]
  simp

/-- Exact closed-form real exit point `y_E^ε = -y₀ - 2ε` for `ex1System1` on `0 < ε ≤ -y₀ / 4`
(and hence eventually as `ε → 0⁺`), recovering `y_E^ε = -y₀ + O(ε)`. -/
theorem ex1System1_trueExitPoint_eq_of_lt {y₀ : ℝ} (hy₀ : y₀ < 0) :
    ∀ᶠ ε in 𝓝[>] 0, (ex1System1 y₀ hy₀).trueExitPoint ε = -y₀ - 2 * ε := by
  let sys := ex1System1 y₀ hy₀
  let y₁ : ℝ := -y₀ / 2
  have hy₁ : y₁ ∈ Ioo 0 sys.exitPoint := by
    simp only [sys, ex1System1_exitPoint, y₁, mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  filter_upwards [sys.trueExitPoint_eq_on_Icc hy₁,
    Ioc_mem_nhdsGT (by linarith : 0 < -y₀ / 4)] with ε ⟨_, huniq⟩ ⟨hε1, hε2⟩
  symm
  refine huniq (-y₀ - 2 * ε) ?_ ?_
  · simp only [sys, ex1System1_Y, y₁, mem_Icc]
    exact ⟨by linarith, by linarith⟩
  have hnorm_prof : ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (-y₀ - 2 * ε) ε sys.x₀‖ =
      Real.exp (((-y₀ - 2 * ε) - y₀) + ((-y₀ - 2 * ε) ^ 2 - y₀ ^ 2) / (2 * ε)) := by
    have hsq : ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (-y₀ - 2 * ε) ε sys.x₀‖ ^ 2 =
        Real.exp (((-y₀ - 2 * ε) - y₀) + ((-y₀ - 2 * ε) ^ 2 - y₀ ^ 2) / (2 * ε)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (-y₀ - 2 * ε) ε sys.x₀ 0‖ ^ 2 +
          ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (-y₀ - 2 * ε) ε sys.x₀ 1‖ ^ 2 = _
      rw [ex1System1_profile_coord0 hy₀ (-y₀ - 2 * ε) hε1.ne',
        ex1System1_profile_coord1 hy₀ (-y₀ - 2 * ε) ε, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
  have harg : ((-y₀ - 2 * ε) - y₀) + ((-y₀ - 2 * ε) ^ 2 - y₀ ^ 2) / (2 * ε) = 0 := by
    field_simp [hε1.ne']
    ring
  rw [hnorm_prof, harg, Real.exp_zero, ex1System1_x₀, norm_ex1X₀1]

/-- First initial condition of Section 4.1 exhibits the classical `O(ε)` exit-point error. -/
theorem ex1System1_trueExitPoint_asymptotic {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (fun ε ↦ (ex1System1 y₀ hy₀).trueExitPoint ε - (-y₀)) =O[𝓝[>] 0] id := by
  simpa only [ex1System1_exitPoint hy₀] using
    (ex1System1 y₀ hy₀).isBigO_trueExitPoint_sub_exitPoint_of_nilpotentOrder_eq_zero
      nilpotentOrder_ex1X₀1

/-- Exact squared norm formula of `\eqref{eq:example_1}` for the second initial condition
`x₀^{(2)} = (0, 1)^T` whenever `ε ≠ 0`. -/
theorem ex1System2_norm_sq {y₀ : ℝ} (hy₀ : y₀ < 0) (y : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    let sys := ex1System2 y₀ hy₀
    ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ y ε sys.x₀‖ ^ 2 =
      Real.exp (2 * (y - y₀) + (y ^ 2 - y₀ ^ 2) / ε) * (1 + (y - y₀) ^ 2 / ε ^ 2) := by
  intro sys
  rw [nilpotentFastProfile_def, ex1System2_lam, ex1System2_g, ex1System2_N, ex1System2_y₀,
    ex1System2_x₀, ex1PhiInt, ex1PsiInt, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, ← Real.exp_nat_mul, ex1ExpAction_ex1X₀2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (y - y₀) / ε else 1) 0 =
      (y - y₀) / ε := by simp
  have h1 : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (y - y₀) / ε else 1) 1 = 1 := by simp
  change Real.exp (2 * ((ε * (y - y₀) + (y ^ 2 - y₀ ^ 2) / 2) / ε)) *
      (‖(WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (y - y₀) / ε else 1) 0‖ ^ 2 +
        ‖(WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (y - y₀) / ε else 1) 1‖ ^ 2) = _
  rw [h0, h1, Real.norm_eq_abs, sq_abs, norm_one, one_pow, div_pow]
  congr 1
  · congr 1
    field_simp [hε]
  · ring

private theorem tendsto_eps_mul_log_sq_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε * Real.log ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ ↦ Real.log ε * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h2 : Tendsto (fun ε : ℝ ↦ (Real.log ε * ε ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hsq : (ε ^ (1 / 2 : ℝ)) ^ 2 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  rw [mul_pow, hsq, mul_comm]

/-- Refined `o(ε)` asymptotic expansion of the real exit point for `x₀^{(2)} = (0, 1)^T`:
`y_E^ε = -y₀ - (ε / y₀) log ε - 2ε + (ε / y₀) log (-2 y₀) + o(ε)` as `ε → 0⁺`. -/
theorem ex1System2_trueExitPoint_isLittleO {y₀ : ℝ} (hy₀ : y₀ < 0) :
    (fun ε ↦ (ex1System2 y₀ hy₀).trueExitPoint ε -
      (-y₀ - (ε / y₀) * Real.log ε - 2 * ε + (ε / y₀) * Real.log (-2 * y₀))) =o[𝓝[>] 0] id := by
  let sys := ex1System2 y₀ hy₀
  let y_ε := sys.trueExitPoint
  have htend_y : Tendsto y_ε (𝓝[>] 0) (𝓝 (-y₀)) := by
    simpa only [sys, ex1System2_exitPoint hy₀] using (ex1System2 y₀ hy₀).tendsto_trueExitPoint
  have hy_sub_tend : Tendsto (fun ε ↦ y_ε ε - y₀) (𝓝[>] 0) (𝓝 (-2 * y₀)) := by
    simpa only [show -y₀ - y₀ = -2 * y₀ by ring] using htend_y.sub_const y₀
  have hpos_lim : 0 < -2 * y₀ := by linarith
  have hy_sub_pos : ∀ᶠ ε in 𝓝[>] 0, -y₀ < y_ε ε - y₀ :=
    hy_sub_tend (Ioi_mem_nhds (by linarith))
  have hbal_eq : ∀ᶠ ε in 𝓝[>] 0,
      y_ε ε - (-y₀) = -2 * ε +
        2 * ε * Real.log ε / (y_ε ε - y₀) -
        2 * ε * Real.log (y_ε ε - y₀) / (y_ε ε - y₀) -
        ε * Real.log (1 + ε ^ 2 / (y_ε ε - y₀) ^ 2) / (y_ε ε - y₀) := by
    filter_upwards [sys.norm_nilpotentFastProfile_trueExitPoint, hy_sub_pos,
      self_mem_nhdsWithin] with ε hnorm hy_sub (hε : 0 < ε)
    have hy_sub_gt : 0 < y_ε ε - y₀ := lt_trans (by linarith) hy_sub
    have hsq1 : ‖nilpotentFastProfile sys.lam sys.g sys.N sys.y₀ (y_ε ε) ε sys.x₀‖ ^ 2 = 1 := by
      rw [hnorm, ex1System2_x₀, norm_ex1X₀2, one_pow]
    rw [ex1System2_norm_sq hy₀ (y_ε ε) hε.ne'] at hsq1
    have hfac1 : 0 < 1 + (y_ε ε - y₀) ^ 2 / ε ^ 2 := by positivity
    have hlog1 := congrArg Real.log hsq1
    rw [Real.log_mul (Real.exp_ne_zero _) hfac1.ne', Real.log_exp, Real.log_one] at hlog1
    have hfac_prod : 1 + (y_ε ε - y₀) ^ 2 / ε ^ 2 =
        ((y_ε ε - y₀) / ε) ^ 2 * (1 + ε ^ 2 / (y_ε ε - y₀) ^ 2) := by
      field_simp [hε.ne', hy_sub_gt.ne']
      ring
    have hfac2 : 0 < 1 + ε ^ 2 / (y_ε ε - y₀) ^ 2 := by positivity
    have hlog_fac : Real.log (1 + (y_ε ε - y₀) ^ 2 / ε ^ 2) =
        2 * Real.log (y_ε ε - y₀) - 2 * Real.log ε +
          Real.log (1 + ε ^ 2 / (y_ε ε - y₀) ^ 2) := by
      rw [hfac_prod, Real.log_mul (pow_ne_zero 2 (div_pos hy_sub_gt hε).ne') hfac2.ne',
        Real.log_pow, Nat.cast_ofNat, Real.log_div hy_sub_gt.ne' hε.ne']
      ring
    rw [hlog_fac] at hlog1
    have hmul := congrArg (· * (ε / (y_ε ε - y₀))) hlog1
    rw [zero_mul] at hmul
    have halg : (2 * (y_ε ε - y₀) + (y_ε ε ^ 2 - y₀ ^ 2) / ε +
        (2 * Real.log (y_ε ε - y₀) - 2 * Real.log ε +
          Real.log (1 + ε ^ 2 / (y_ε ε - y₀) ^ 2))) * (ε / (y_ε ε - y₀)) =
        (y_ε ε + y₀) + 2 * ε - 2 * ε * Real.log ε / (y_ε ε - y₀) +
          2 * ε * Real.log (y_ε ε - y₀) / (y_ε ε - y₀) +
          ε * Real.log (1 + ε ^ 2 / (y_ε ε - y₀) ^ 2) / (y_ε ε - y₀) := by
      field_simp [hε.ne', hy_sub_gt.ne']
      ring
    rw [halg] at hmul
    linarith
  have hy_bigO : (fun ε ↦ y_ε ε - (-y₀)) =O[𝓝[>] 0] (fun ε ↦ ε * Real.log (1 / ε)) := by
    simpa only [sys, ex1System2_exitPoint hy₀] using
      (ex1System2 y₀ hy₀).isBigO_trueExitPoint_sub_exitPoint
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hy_bigO
  let fA : ℝ → ℝ := fun ε ↦ 2 * (y_ε ε - (-y₀)) * Real.log ε / (2 * y₀ * (y_ε ε - y₀))
  have hfA_tend : Tendsto fA (𝓝[>] 0) (𝓝 0) := by
    have hnum_tend : Tendsto (fun ε ↦ 2 * (y_ε ε - (-y₀)) * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have hmul_lim : Tendsto (fun ε : ℝ ↦ (2 * C) * (ε * Real.log ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using tendsto_eps_mul_log_sq_nhdsGT_zero.const_mul (2 * C)
      refine squeeze_zero_norm' ?_ hmul_lim
      filter_upwards [hC, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hCε ⟨hε1, hε2⟩
      have hε_lt1 : ε < 1 := hε2.trans_lt (by norm_num)
      have hlog_neg : Real.log ε ≤ 0 := Real.log_nonpos hε1.le hε_lt1.le
      have hC_nn : 0 ≤ C := by
        have := (norm_nonneg (y_ε ε - (-y₀))).trans hCε
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε1.le
          (Real.log_nonneg (one_le_one_div hε1 hε_lt1.le)))] at this
        by_contra hCn
        have hCn' : C < 0 := lt_of_not_ge hCn
        have hpos : 0 < ε * Real.log (1 / ε) :=
          mul_pos hε1 (Real.log_pos (one_lt_one_div hε1 hε_lt1))
        linarith [mul_neg_of_neg_of_pos hCn' hpos]
      have hnorm_prod : ‖ε * Real.log (1 / ε)‖ = -(ε * Real.log ε) := by
        rw [Real.norm_eq_abs, one_div, Real.log_inv, mul_neg, abs_neg,
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hε1.le hlog_neg)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonpos hlog_neg]
      rw [Real.norm_eq_abs, hnorm_prod] at hCε
      calc 2 * |y_ε ε - (-y₀)| * -Real.log ε
          ≤ 2 * (-(C * (ε * Real.log ε))) * -Real.log ε := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) zero_le_two)
              (neg_nonneg.mpr hlog_neg)
        _ = 2 * C * (ε * Real.log ε ^ 2) := by ring
    have hden_tend : Tendsto (fun ε ↦ 2 * y₀ * (y_ε ε - y₀)) (𝓝[>] 0)
        (𝓝 (2 * y₀ * (-2 * y₀))) := hy_sub_tend.const_mul (2 * y₀)
    have hden_ne : 2 * y₀ * (-2 * y₀) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have hq := hnum_tend.div hden_tend hden_ne
    rw [zero_div] at hq
    exact hq.congr fun _ ↦ rfl
  let fB : ℝ → ℝ := fun ε ↦ 2 * Real.log (y_ε ε - y₀) / (y_ε ε - y₀) + Real.log (-2 * y₀) / y₀
  have hfB_tend : Tendsto fB (𝓝[>] 0) (𝓝 0) := by
    have hlog_tend : Tendsto (fun ε ↦ Real.log (y_ε ε - y₀)) (𝓝[>] 0)
        (𝓝 (Real.log (-2 * y₀))) :=
      (Real.continuousAt_log hpos_lim.ne').tendsto.comp hy_sub_tend
    have hdiv_tend : Tendsto (fun ε ↦ 2 * Real.log (y_ε ε - y₀) / (y_ε ε - y₀)) (𝓝[>] 0)
        (𝓝 (2 * Real.log (-2 * y₀) / (-2 * y₀))) :=
      (hlog_tend.const_mul 2).div hy_sub_tend hpos_lim.ne'
    have hsum := hdiv_tend.add_const (Real.log (-2 * y₀) / y₀)
    have hzero : 2 * Real.log (-2 * y₀) / (-2 * y₀) + Real.log (-2 * y₀) / y₀ = 0 := by
      field_simp [hy₀.ne']
      ring
    rwa [hzero] at hsum
  let fC : ℝ → ℝ := fun ε ↦ Real.log (1 + ε ^ 2 / (y_ε ε - y₀) ^ 2) / (y_ε ε - y₀)
  have hfC_tend : Tendsto fC (𝓝[>] 0) (𝓝 0) := by
    have hsq_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, zero_pow (by norm_num : 2 ≠ 0)] using
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).pow 2
    have hden2 : Tendsto (fun ε ↦ (y_ε ε - y₀) ^ 2) (𝓝[>] 0) (𝓝 ((-2 * y₀) ^ 2)) :=
      hy_sub_tend.pow 2
    have harg_tend : Tendsto (fun ε ↦ 1 + ε ^ 2 / (y_ε ε - y₀) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Pi.div_apply, zero_div, add_zero] using
        (hsq_tend.div hden2 (pow_ne_zero 2 hpos_lim.ne')).const_add 1
    have hlog_tend : Tendsto (fun ε ↦ Real.log (1 + ε ^ 2 / (y_ε ε - y₀) ^ 2)) (𝓝[>] 0)
        (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp harg_tend
    have hq := hlog_tend.div hy_sub_tend hpos_lim.ne'
    rw [zero_div] at hq
    exact hq.congr fun _ ↦ rfl
  have hcoef_tend : Tendsto (fun ε ↦ fA ε - fB ε - fC ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero] using (hfA_tend.sub hfB_tend).sub hfC_tend
  have hprod_o : (fun ε ↦ (fA ε - fB ε - fC ε) * ε) =o[𝓝[>] 0] id := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.tendsto_nhds.mp hcoef_tend c hc] with ε hε
    rw [Real.dist_eq, sub_zero] at hε
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hε.le (abs_nonneg ε)
  refine hprod_o.congr' ?_ EventuallyEq.rfl
  filter_upwards [hbal_eq, hy_sub_pos] with ε hbal hy_sub
  have hy_sub_ne : y_ε ε - y₀ ≠ 0 := (lt_trans (by linarith) hy_sub).ne'
  have hA : fA ε * ε = 2 * ε * Real.log ε / (y_ε ε - y₀) + (ε / y₀) * Real.log ε := by
    dsimp only [fA]
    have hy0 : 2 * y₀ * (y_ε ε - y₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hy₀.ne) hy_sub_ne
    field_simp [hy₀.ne, hy_sub_ne, hy0]
    ring
  rw [show (ex1System2 y₀ hy₀).trueExitPoint ε -
      (-y₀ - (ε / y₀) * Real.log ε - 2 * ε + (ε / y₀) * Real.log (-2 * y₀)) =
      ((ex1System2 y₀ hy₀).trueExitPoint ε - (-y₀)) -
        (-(ε / y₀) * Real.log ε - 2 * ε + (ε / y₀) * Real.log (-2 * y₀)) by ring, hbal]
  have hBC : (fA ε - fB ε - fC ε) * ε = fA ε * ε - fB ε * ε - fC ε * ε := by ring
  rw [hBC, hA]
  dsimp only [fB, fC, y_ε, sys]
  ring

/-- Second initial condition of Section 4.1 strictly exceeds `O(ε)` error. -/
theorem ex1System2_not_isBigO_id {y₀ : ℝ} (hy₀ : y₀ < 0) :
    ¬ ((fun ε ↦ (ex1System2 y₀ hy₀).trueExitPoint ε - (-y₀)) =O[𝓝[>] 0] id) := by
  simpa only [ex1System2_exitPoint hy₀] using
    (ex1System2 y₀ hy₀).not_isBigO_trueExitPoint_sub_exitPoint_id_of_nilpotentOrder_pos
      (by simp)

end Example1

/-! ## Section 4.2: Competing spectral families and numerical validation (`\eqref{eq:example_2}`) -/

section Example2

/-- Block dimensions `(3, 2)` for `\eqref{eq:example_2}`. -/
def ex2Dim (j : Fin 2) : ℕ := if j = 0 then 3 else 2

/-- Block dimensions evaluate to `3` and `2`. -/
@[simp, grind =] theorem ex2Dim_zero : ex2Dim 0 = 3 := by rfl
@[simp, grind =] theorem ex2Dim_one : ex2Dim 1 = 2 := by rfl

/-- Superdiagonal nilpotent Jordan shift `N_j` of size `ex2Dim j × ex2Dim j`. -/
noncomputable def ex2N (j : Fin 2) : Matrix (Fin (ex2Dim j)) (Fin (ex2Dim j)) ℝ :=
  Matrix.of fun a b ↦ if (a : ℕ) + 1 = (b : ℕ) then (1 : ℝ) else 0

/-- Coordinate evaluation of `ex2N`. -/
@[simp, grind =]
theorem ex2N_apply (j : Fin 2) (a b : Fin (ex2Dim j)) :
    ex2N j a b = if (a : ℕ) + 1 = (b : ℕ) then (1 : ℝ) else 0 := by rfl

/-- Initial state `(0, 0, 1)^T` on block `0` and `(0, 1)^T` on block `1`. -/
noncomputable def ex2X₀Block (j : Fin 2) : EuclideanSpace ℝ (Fin (ex2Dim j)) :=
  WithLp.toLp 2 fun a ↦ if (a : ℕ) + 1 = ex2Dim j then (1 : ℝ) else 0

/-- Coordinate evaluation of `ex2X₀Block`. -/
@[simp, grind =]
theorem ex2X₀Block_apply (j : Fin 2) (a : Fin (ex2Dim j)) :
    ex2X₀Block j a = if (a : ℕ) + 1 = ex2Dim j then (1 : ℝ) else 0 := by rfl

/-- Total initial state `x₀ = (x_{1,0}, x_{2,0})` for `\eqref{eq:example_2}`. -/
noncomputable def ex2X₀ : PiLp 2 fun j : Fin 2 ↦ EuclideanSpace ℝ (Fin (ex2Dim j)) :=
  WithLp.toLp 2 ex2X₀Block

/-- Block evaluation of `ex2X₀`. -/
@[simp, grind =]
theorem ex2X₀_apply (j : Fin 2) : ex2X₀ j = ex2X₀Block j := by rfl

private theorem ex2N_zero_pow_three : ex2N 0 ^ 3 = 0 := by
  ext a b
  change (ex2N 0 ^ 2 * ex2N 0) a b = 0
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Matrix.mul_apply]
  have h1 : ∑ d : Fin (ex2Dim 0), ex2N 0 a d * ex2N 0 d c = 0 ∨ (a : ℕ) + 2 = (c : ℕ) := by
    by_cases h : (a : ℕ) + 2 = (c : ℕ)
    · exact Or.inr h
    · left
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp only [ex2N_apply]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
  rcases h1 with h0 | hac
  · rw [h0, zero_mul]
  · simp only [ex2N_apply]
    split_ifs with hcb
    · have : (b : ℕ) < 3 := by simpa only [ex2Dim_zero] using b.isLt
      omega
    · simp

private theorem ex2N_one_pow_two : ex2N 1 ^ 2 = 0 := by
  ext a b
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  simp only [ex2N_apply]
  split_ifs with h1 h2
  · have : (b : ℕ) < 2 := by simpa only [ex2Dim_one] using b.isLt
    omega
  · simp
  · simp
  · simp

private theorem isNilpotent_ex2N (j : Fin 2) : IsNilpotent (ex2N j) := by
  fin_cases j
  · exact ⟨3, ex2N_zero_pow_three⟩
  · exact ⟨2, ex2N_one_pow_two⟩

private theorem ex2X₀Block_zero_ne_zero : ex2X₀Block 0 ≠ 0 := by
  intro h
  have h2 : ex2X₀Block 0 ⟨2, by rw [ex2Dim_zero]; norm_num⟩ = 0 := by rw [h]; rfl
  simp [ex2X₀Block_apply, ex2Dim_zero] at h2

private theorem ex2X₀Block_one_ne_zero : ex2X₀Block 1 ≠ 0 := by
  intro h
  have h1 : ex2X₀Block 1 ⟨1, by rw [ex2Dim_one]; norm_num⟩ = 0 := by rw [h]; rfl
  simp [ex2X₀Block_apply, ex2Dim_one] at h1

private theorem ex2X₀Block_ne_zero (j : Fin 2) : ex2X₀Block j ≠ 0 := by
  fin_cases j
  · exact ex2X₀Block_zero_ne_zero
  · exact ex2X₀Block_one_ne_zero

private theorem ex2X₀_ne_zero : ex2X₀ ≠ 0 := by
  intro h
  have h0 : ex2X₀ 0 = 0 := by rw [h]; rfl
  exact ex2X₀Block_zero_ne_zero (by simpa using h0)

private theorem ex2N_zero_sq_x₀_apply :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 2) (ex2X₀Block 0)
      ⟨0, by rw [ex2Dim_zero]; norm_num⟩ = 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply, sq]
  change ∑ x : Fin (ex2Dim 0),
    (∑ y : Fin (ex2Dim 0),
      ex2N 0 ⟨0, by rw [ex2Dim_zero]; norm_num⟩ y * ex2N 0 y x) * ex2X₀Block 0 x = 1
  rw [Finset.sum_eq_single ⟨2, by rw [ex2Dim_zero]; norm_num⟩]
  · rw [Finset.sum_eq_single ⟨1, by rw [ex2Dim_zero]; norm_num⟩]
    · simp [ex2N_apply, ex2X₀Block_apply, ex2Dim_zero]
    · intro y _ hy
      have hyn : (y : ℕ) ≠ 1 := fun h ↦ hy (Fin.ext h)
      simp only [ex2N_apply]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro x _ hx
    have hxn : (x : ℕ) ≠ 2 := fun h ↦ hx (Fin.ext h)
    simp [ex2X₀Block_apply, ex2Dim_zero, hxn]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private theorem ex2N_one_x₀_apply :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 1) (ex2X₀Block 1)
      ⟨0, by rw [ex2Dim_one]; norm_num⟩ = 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply]
  change ∑ x : Fin (ex2Dim 1),
    ex2N 1 ⟨0, by rw [ex2Dim_one]; norm_num⟩ x * ex2X₀Block 1 x = 1
  rw [Finset.sum_eq_single ⟨1, by rw [ex2Dim_one]; norm_num⟩]
  · simp [ex2N_apply, ex2X₀Block_apply, ex2Dim_one]
  · intro x _ hx
    have hxn : (x : ℕ) ≠ 1 := fun h ↦ hx (Fin.ext h)
    simp [ex2X₀Block_apply, ex2Dim_one, hxn]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Nilpotent order of block `0` in Section 4.2 is `d_1 = 2`. -/
@[simp]
theorem ex2_nilpotentOrder_zero : nilpotentOrder (ex2N 0) (ex2X₀Block 0) = 2 := by
  have hm_le : nilpotencyClass (ex2N 0) ≤ 3 := by
    simpa only [ex2Dim_zero] using nilpotencyClass_le_dim (isNilpotent_ex2N 0)
  have hd_lt : nilpotentOrder (ex2N 0) (ex2X₀Block 0) < nilpotencyClass (ex2N 0) :=
    nilpotentOrder_lt_nilpotencyClass (isNilpotent_ex2N 0) ex2X₀Block_zero_ne_zero
  have hd_ge : 2 ≤ nilpotentOrder (ex2N 0) (ex2X₀Block 0) := by
    by_contra hlt
    have hzero := pow_toEuclideanCLM_eq_zero_of_lt (isNilpotent_ex2N 0) (Nat.lt_of_not_le hlt)
    have hval : Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 2) (ex2X₀Block 0)
        ⟨0, by rw [ex2Dim_zero]; norm_num⟩ = 0 := by
      rw [hzero]; rfl
    rw [ex2N_zero_sq_x₀_apply] at hval
    norm_num at hval
  omega

/-- Nilpotent order of block `1` in Section 4.2 is `d_2 = 1`. -/
@[simp]
theorem ex2_nilpotentOrder_one : nilpotentOrder (ex2N 1) (ex2X₀Block 1) = 1 := by
  have hm_le : nilpotencyClass (ex2N 1) ≤ 2 := by
    simpa only [ex2Dim_one] using nilpotencyClass_le_dim (isNilpotent_ex2N 1)
  have hd_lt : nilpotentOrder (ex2N 1) (ex2X₀Block 1) < nilpotencyClass (ex2N 1) :=
    nilpotentOrder_lt_nilpotencyClass (isNilpotent_ex2N 1) ex2X₀Block_one_ne_zero
  have hd_ge : 1 ≤ nilpotentOrder (ex2N 1) (ex2X₀Block 1) := by
    by_contra hlt
    have hzero := pow_toEuclideanCLM_eq_zero_of_lt (isNilpotent_ex2N 1) (Nat.lt_of_not_le hlt)
    rw [pow_one] at hzero
    have hval : Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 1) (ex2X₀Block 1)
        ⟨0, by rw [ex2Dim_one]; norm_num⟩ = 0 := by
      rw [hzero]; rfl
    rw [ex2N_one_x₀_apply] at hval
    norm_num at hval
  omega

/-- Closed-form unperturbed balance integral `Φ_1(y, 0; -1) = (y^2 - 1) / 2`. -/
theorem ex2PhiInt_zero (y : ℝ) :
    phiInt (fun s e ↦ s + e) (fun _ e ↦ 1 + e) (-1) y 0 = (y ^ 2 - 1) / 2 := by
  rw [phiInt_def]
  simp only [add_zero, div_one]
  have hprim : ∀ s ∈ uIcc (-1 : ℝ) y, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s :=
    fun s _ ↦ ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (continuous_id.intervalIntegrable (-1) y)
  rw [hint]
  ring

/-- Closed-form unperturbed balance integral `Φ_2(y, 0; -1) = y^2 - 1 + (y + 1) / 4`. -/
theorem ex2PhiInt_one (y : ℝ) :
    phiInt (fun s e ↦ 2 * s + 1 / 4 - e) (fun _ e ↦ 1 + e) (-1) y 0 =
      y ^ 2 - 1 + (y + 1) / 4 := by
  rw [phiInt_def]
  simp only [add_zero, sub_zero, div_one]
  have hprim : ∀ s ∈ uIcc (-1 : ℝ) y,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 + t / 4) (2 * s + 1 / 4) s :=
    fun s _ ↦ ((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).div_const 4)).congr_deriv (by ring)
  have hcont : Continuous (fun s : ℝ ↦ 2 * s + 1 / 4) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (hcont.intervalIntegrable (-1) y)
  rw [hint]
  ring

/-- Instantiation of `CompetingNilpotentSystem 2 ex2Dim` for `\eqref{eq:example_2}` on `[-1, Y]`
for any `Y > 3 / 4`. -/
noncomputable def ex2System (Y : ℝ) (hY : 3 / 4 < Y) :
    CompetingNilpotentSystem 2 ex2Dim where
  lam j y ε := if j = 0 then y + ε else 2 * y + 1 / 4 - ε
  g _ ε := 1 + ε
  N := ex2N
  μ j := if j = 0 then 0 else -1 / 8
  y₀ := -1
  Y := Y
  x₀ := ex2X₀
  U := univ
  isOpen_U := isOpen_univ
  Icc_prod_zero_subset_U := subset_univ _
  contDiffOn_lam j := by
    fin_cases j
    · change ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + p.2) univ
      exact (contDiff_fst.add contDiff_snd).contDiffOn
    · change ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ 2 * p.1 + 1 / 4 - p.2) univ
      exact (((contDiff_const.mul contDiff_fst).add contDiff_const).sub
        contDiff_snd).contDiffOn
  contDiffOn_g := (contDiff_const.add contDiff_snd).contDiffOn
  y₀_lt_μ j := by fin_cases j <;> norm_num
  y₀_lt_Y := by linarith
  g_pos _ _ := by norm_num
  sign_lam j y _ := by
    fin_cases j
    · simp
    · change Real.sign (2 * y + 1 / 4 - 0) = Real.sign (y - (-1 / 8))
      rw [sub_zero]
      rcases lt_trichotomy (y - (-1 / 8)) 0 with h | h | h
      · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg h]
      · rw [show 2 * y + 1 / 4 = 0 by linarith, h, Real.sign_zero]
      · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos h]
  isNilpotent_N := isNilpotent_ex2N
  x₀_ne_zero := ex2X₀_ne_zero
  exists_phiInt_pos_Y := by
    refine ⟨1, by simpa using ex2X₀Block_one_ne_zero, ?_⟩
    change 0 < phiInt (fun s e ↦ 2 * s + 1 / 4 - e) (fun _ e ↦ 1 + e) (-1) Y 0
    rw [ex2PhiInt_one]
    nlinarith

/-- Default Section 4.2 system on `[-1, 2]`. -/
noncomputable def ex2Default : CompetingNilpotentSystem 2 ex2Dim :=
  ex2System 2 (by norm_num)

@[simp] theorem ex2System_lam (Y : ℝ) (hY : 3 / 4 < Y) :
    (ex2System Y hY).lam = fun j y ε ↦ if j = 0 then y + ε else 2 * y + 1 / 4 - ε := by rfl
@[simp] theorem ex2System_g (Y : ℝ) (hY : 3 / 4 < Y) :
    (ex2System Y hY).g = fun _ ε ↦ 1 + ε := by rfl
@[simp] theorem ex2System_N (Y : ℝ) (hY : 3 / 4 < Y) : (ex2System Y hY).N = ex2N := by rfl
@[simp] theorem ex2System_μ (Y : ℝ) (hY : 3 / 4 < Y) :
    (ex2System Y hY).μ = fun j ↦ if j = 0 then (0 : ℝ) else -1 / 8 := by rfl
@[simp] theorem ex2System_y₀ (Y : ℝ) (hY : 3 / 4 < Y) : (ex2System Y hY).y₀ = -1 := by rfl
@[simp] theorem ex2System_Y (Y : ℝ) (hY : 3 / 4 < Y) : (ex2System Y hY).Y = Y := by rfl
@[simp] theorem ex2System_x₀ (Y : ℝ) (hY : 3 / 4 < Y) : (ex2System Y hY).x₀ = ex2X₀ := by rfl

@[simp] theorem ex2Default_eq : ex2Default = ex2System 2 (by norm_num) := by rfl

/-- Both spectral blocks of `ex2System` are active. -/
@[simp]
theorem ex2System_activeBlocks {Y : ℝ} (hY : 3 / 4 < Y) :
    (ex2System Y hY).activeBlocks = Finset.univ := by
  ext j
  simp [ex2X₀Block_ne_zero j]

/-- Exact evaluation of `Φ_1(y, 0; -1)` on `ex2System`. -/
theorem ex2System_phiInt_zero {Y : ℝ} (hY : 3 / 4 < Y) (y : ℝ) :
    phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 =
      (y ^ 2 - 1) / 2 := by
  have hlam0 : (ex2System Y hY).lam 0 = fun s e ↦ s + e := by ext s e; simp
  rw [hlam0, ex2System_g, ex2System_y₀, ex2PhiInt_zero]

/-- Exact evaluation of `Φ_2(y, 0; -1)` on `ex2System`. -/
theorem ex2System_phiInt_one {Y : ℝ} (hY : 3 / 4 < Y) (y : ℝ) :
    phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 =
      y ^ 2 - 1 + (y + 1) / 4 := by
  have hlam1 : (ex2System Y hY).lam 1 = fun s e ↦ 2 * s + 1 / 4 - e := by ext s e; simp
  rw [hlam1, ex2System_g, ex2System_y₀, ex2PhiInt_one]

/-- Comparison of the two unperturbed balance integrals on `(-1, 1 / 2)`: `Φ_2 < Φ_1`. -/
theorem ex2System_phiInt_one_lt_zero {Y : ℝ} (hY : 3 / 4 < Y) {y : ℝ}
    (hy : y ∈ Ioo (-1) (1 / 2)) :
    phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 <
      phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 := by
  rw [ex2System_phiInt_zero hY, ex2System_phiInt_one hY]
  nlinarith [hy.1, hy.2]

/-- Comparison of the two unperturbed balance integrals for `1 / 2 < y`: `Φ_1 < Φ_2`. -/
theorem ex2System_phiInt_zero_lt_one {Y : ℝ} (hY : 3 / 4 < Y) {y : ℝ} (hy : 1 / 2 < y) :
    phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 <
      phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 := by
  rw [ex2System_phiInt_zero hY, ex2System_phiInt_one hY]
  nlinarith

/-- Piecewise formula for `phiMax` on `[-1, 1 / 2)`: equals `Φ_1(y, 0; -1) = (y^2 - 1) / 2`. -/
theorem ex2System_phiMax_lt {Y : ℝ} (hY : 3 / 4 < Y) {y : ℝ} (hy₁ : -1 ≤ y) (hy₂ : y < 1 / 2) :
    (ex2System Y hY).phiMax y = (y ^ 2 - 1) / 2 := by
  rw [(ex2System Y hY).phiMax_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    fin_cases j
    · change phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 ≤ _
      rw [ex2System_phiInt_zero hY]
    · change phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 ≤ _
      rw [ex2System_phiInt_one hY]
      nlinarith
  · have hle := Finset.le_sup' (f := fun j ↦
        phiInt ((ex2System Y hY).lam j) (ex2System Y hY).g (ex2System Y hY).y₀ y 0)
      ((ex2System_activeBlocks hY).symm ▸ Finset.mem_univ (0 : Fin 2))
    rwa [ex2System_phiInt_zero hY] at hle

/-- Piecewise formula for `phiMax` on `[1 / 2, ∞)`: equals `Φ_2(y, 0; -1) = y^2 - 1 + (y + 1) / 4`.
-/
theorem ex2System_phiMax_ge {Y : ℝ} (hY : 3 / 4 < Y) {y : ℝ} (hy : 1 / 2 ≤ y) :
    (ex2System Y hY).phiMax y = y ^ 2 - 1 + (y + 1) / 4 := by
  rw [(ex2System Y hY).phiMax_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    fin_cases j
    · change phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 ≤ _
      rw [ex2System_phiInt_zero hY]
      nlinarith
    · change phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀ y 0 ≤ _
      rw [ex2System_phiInt_one hY]
  · have hle := Finset.le_sup' (f := fun j ↦
        phiInt ((ex2System Y hY).lam j) (ex2System Y hY).g (ex2System Y hY).y₀ y 0)
      ((ex2System_activeBlocks hY).symm ▸ Finset.mem_univ (1 : Fin 2))
    rwa [ex2System_phiInt_one hY] at hle

/-- Exact unperturbed exit point `y_E = 3 / 4` for `ex2System`. -/
@[simp]
theorem ex2System_exitPoint {Y : ℝ} (hY : 3 / 4 < Y) :
    (ex2System Y hY).exitPoint = 3 / 4 := by
  symm
  refine (ex2System Y hY).exitPoint_eq ?_ ?_
  · simp only [ex2System_y₀, ex2System_Y, mem_Ioo]
    exact ⟨by norm_num, hY⟩
  · rw [ex2System_phiMax_ge hY (by norm_num)]
    norm_num

/-- Block `1` is the unique dominant branch at `y_E = 3 / 4` in Section 4.2. -/
@[simp]
theorem ex2System_dominantBlocks {Y : ℝ} (hY : 3 / 4 < Y) :
    (ex2System Y hY).dominantBlocks = {1} := by
  refine (ex2System Y hY).dominantBlocks_eq_singleton_of_unique (j_star := 1) (by simp)
    fun j _ hj ↦ ?_
  fin_cases j
  · change phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀
        (ex2System Y hY).exitPoint 0 <
      phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀
        (ex2System Y hY).exitPoint 0
    rw [ex2System_exitPoint hY, ex2System_phiInt_zero hY, ex2System_phiInt_one hY]
    norm_num
  · exact absurd rfl hj

/-- Exact leading exit-shift coefficient `4 / 7` in Section 4.2. -/
@[simp]
theorem ex2System_exitShiftCoeff {Y : ℝ} (hY : 3 / 4 < Y) :
    (ex2System Y hY).exitShiftCoeff = 4 / 7 := by
  rw [(ex2System Y hY).exitShiftCoeff_of_unique_dominant (j_star := 1) (by simp)
    fun j _ hj ↦ by
      fin_cases j
      · change phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀
            (ex2System Y hY).exitPoint 0 <
          phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀
            (ex2System Y hY).exitPoint 0
        rw [ex2System_exitPoint hY, ex2System_phiInt_zero hY, ex2System_phiInt_one hY]
        norm_num
      · exact absurd rfl hj]
  simp only [ex2System_N, ex2System_x₀, ex2X₀_apply, ex2_nilpotentOrder_one, Nat.cast_one,
    one_mul, ex2System_exitPoint hY, ex2System_g, add_zero, ex2System_lam, sub_zero]
  norm_num

private theorem abs_log_eq_log_inv_eventually :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |Real.log ε| = Real.log (1 / ε) := by
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε ⟨hε1, hε2⟩
  rw [abs_of_nonpos (Real.log_nonpos hε1.le hε2), one_div, Real.log_inv]

/-- Exit-point asymptotic `y_E^ε = 3 / 4 - (4 / 7) ε |log ε| + O(ε)` (and with `log (1 / ε)`)
for Section 4.2. -/
theorem ex2System_trueExitPoint_asymptotic {Y : ℝ} (hY : 3 / 4 < Y) :
    (fun ε ↦ (ex2System Y hY).trueExitPoint ε -
        (3 / 4 - (4 / 7) * ε * Real.log (1 / ε))) =O[𝓝[>] 0] id ∧
    (fun ε ↦ (ex2System Y hY).trueExitPoint ε -
        (3 / 4 - (4 / 7) * ε * |Real.log ε|)) =O[𝓝[>] 0] id ∧
    ¬ ((fun ε ↦ (ex2System Y hY).trueExitPoint ε - 3 / 4) =O[𝓝[>] 0] id) := by
  have hlog := (ex2System Y hY).trueExitPoint_asymptotic
  rw [ex2System_exitPoint hY, ex2System_exitShiftCoeff hY] at hlog
  refine ⟨hlog, ?_, ?_⟩
  · refine hlog.congr' ?_ EventuallyEq.rfl
    filter_upwards [abs_log_eq_log_inv_eventually] with ε hε
    rw [hε]
  · simpa only [ex2System_exitPoint hY] using
      (ex2System Y hY).trueExitPoint_not_isBigO_id_of_exists_order_pos
        ⟨1, by simp [ex2System_dominantBlocks hY], by simp⟩

private theorem ex2System_half_mem_Ioo {Y : ℝ} (hY : 3 / 4 < Y) :
    (1 / 2 : ℝ) ∈ Ioo (ex2System Y hY).y₀ (ex2System Y hY).Y := by
  simp only [ex2System_y₀, ex2System_Y, mem_Ioo]
  exact ⟨by norm_num, by linarith⟩

private theorem ex2System_phiInt_half_eq {Y : ℝ} (hY : 3 / 4 < Y) :
    phiInt ((ex2System Y hY).lam 0) (ex2System Y hY).g (ex2System Y hY).y₀ (1 / 2) 0 =
      phiInt ((ex2System Y hY).lam 1) (ex2System Y hY).g (ex2System Y hY).y₀ (1 / 2) 0 := by
  simp only [ex2System_phiInt_zero hY, ex2System_phiInt_one hY]
  norm_num

/-- Switching-point asymptotic `y_{sw}^ε = 1 / 2 + (4 / 3) ε |log ε| + O(ε)` (and with
`log (1 / ε)`) near `y_c = 1 / 2` in Section 4.2. -/
theorem ex2System_switchingPoint_asymptotic {Y : ℝ} (hY : 3 / 4 < Y) :
    let sys := ex2System Y hY
    (fun ε ↦ sys.switchingPoint 0 1 (1 / 2) ε -
        (1 / 2 + (4 / 3) * ε * Real.log (1 / ε))) =O[𝓝[>] 0] id ∧
    (fun ε ↦ sys.switchingPoint 0 1 (1 / 2) ε -
        (1 / 2 + (4 / 3) * ε * |Real.log ε|)) =O[𝓝[>] 0] id ∧
    ¬ ((fun ε ↦ sys.switchingPoint 0 1 (1 / 2) ε - 1 / 2) =O[𝓝[>] 0] id) := by
  intro sys
  have hy_c := ex2System_half_mem_Ioo hY
  have hcross := ex2System_phiInt_half_eq hY
  have htrans : sys.lam 0 (1 / 2) 0 ≠ sys.lam 1 (1 / 2) 0 := by
    simp only [sys, ex2System_lam]
    norm_num
  have hsw := sys.switchingPoint_asymptotic (i := 0) (j := 1) (by simp [sys]) (by simp [sys])
    hy_c hcross htrans
  have hcoeff : -(((nilpotentOrder (sys.N 0) (sys.x₀ 0) : ℝ) -
      (nilpotentOrder (sys.N 1) (sys.x₀ 1) : ℝ)) * sys.g (1 / 2) 0 /
      (sys.lam 0 (1 / 2) 0 - sys.lam 1 (1 / 2) 0)) = 4 / 3 := by
    simp only [sys, ex2System_N, ex2System_x₀, ex2X₀_apply, ex2_nilpotentOrder_zero,
      ex2_nilpotentOrder_one, Nat.cast_ofNat, Nat.cast_one, ex2System_g, add_zero,
      ex2System_lam, ↓reduceIte, sub_zero]
    norm_num
  have hlog : (fun ε ↦ sys.switchingPoint 0 1 (1 / 2) ε -
      (1 / 2 + (4 / 3) * ε * Real.log (1 / ε))) =O[𝓝[>] 0] id := by
    refine hsw.congr_left fun ε ↦ ?_
    rw [← hcoeff]
    ring
  refine ⟨hlog, ?_, ?_⟩
  · refine hlog.congr' ?_ EventuallyEq.rfl
    filter_upwards [abs_log_eq_log_inv_eventually] with ε hε
    rw [hε]
  · refine sys.switchingPoint_not_isBigO_id_of_orders_ne (i := 0) (j := 1)
      (by simp [sys]) (by simp [sys]) hy_c hcross htrans ?_
    simp [sys]

/-- Sharp dominance reversal across `y_{sw}^ε` in a neighborhood of `1 / 2` for `ex2System`:
`‖x_2(y)‖ < ‖x_1(y)‖` for `y < y_{sw}^ε` and `‖x_1(y)‖ < ‖x_2(y)‖` for `y_{sw}^ε < y`. -/
theorem ex2System_dominance_reversal_near_half {Y : ℝ} (hY : 3 / 4 < Y) :
    let sys := ex2System Y hY
    let r_sw := sys.switchingRadius 0 1 (1 / 2)
    0 < r_sw ∧
    ∀ᶠ ε in 𝓝[>] 0,
      ∀ y ∈ Icc (1 / 2 - r_sw) (1 / 2 + r_sw),
        (y < sys.switchingPoint 0 1 (1 / 2) ε →
          ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖ <
            ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖) ∧
        (sys.switchingPoint 0 1 (1 / 2) ε < y →
          ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖ <
            ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖) := by
  intro sys r_sw
  have hy_c := ex2System_half_mem_Ioo hY
  have hcross := ex2System_phiInt_half_eq hY
  have hlt : sys.lam 0 (1 / 2) 0 < sys.lam 1 (1 / 2) 0 := by
    simp only [sys, ex2System_lam]
    norm_num
  refine ⟨(sys.switchingRadius_spec (i := 0) (j := 1) (by simp [sys]) (by simp [sys])
    hy_c hcross hlt.ne).1, ?_⟩
  exact sys.norm_lt_norm_across_switchingPoint_of_gt (i := 0) (j := 1)
    (by simp [sys]) (by simp [sys]) hy_c hcross hlt

/-- For every `y ∈ (-1, 1 / 2)`, block `1` (`x_1`) exponentially dominates block `2` (`x_2`) as
`ε → 0⁺`. -/
theorem ex2System_dominance_before_half {Y : ℝ} (hY : 3 / 4 < Y) {y : ℝ}
    (hy : y ∈ Ioo (-1) (1 / 2)) :
    let sys := ex2System Y hY
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖ /
        ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖)
      (𝓝[>] 0) atTop := by
  intro sys
  have hy_Ioc : y ∈ Ioc sys.y₀ sys.Y := by
    simp only [sys, ex2System_y₀, ex2System_Y, mem_Ioc]
    exact ⟨hy.1, by linarith [hy.2]⟩
  exact sys.norm_ratio_tendsto_atTop_of_phiInt_lt (i := 0) (j := 1)
    (by simp [sys]) (by simp [sys]) hy_Ioc (ex2System_phiInt_one_lt_zero hY hy)

/-- For every `y > 1 / 2`, block `2` (`x_2`) exponentially dominates block `1` (`x_1`) as
`ε → 0⁺`. -/
theorem ex2System_dominance_after_half {y : ℝ} (hy : 1 / 2 < y) :
    let Y := max 1 (y + 1)
    let sys := ex2System Y (by linarith [le_max_left (1 : ℝ) (y + 1)])
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖ /
        ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖)
      (𝓝[>] 0) (𝓝 0) := by
  intro Y sys
  have hY : 3 / 4 < Y := by linarith [le_max_left (1 : ℝ) (y + 1)]
  have hy_Ioc : y ∈ Ioc sys.y₀ sys.Y := by
    simp only [sys, ex2System_y₀, ex2System_Y, mem_Ioc]
    exact ⟨by linarith, by linarith [le_max_right (1 : ℝ) (y + 1)]⟩
  exact sys.norm_ratio_tendsto_zero_of_phiInt_lt (i := 0) (j := 1)
    (by simp [sys]) (by simp [sys]) hy_Ioc (ex2System_phiInt_zero_lt_one hY hy)

/-- At the spectral crossing `y = 1 / 2`, `‖x_1(1 / 2)‖ / ‖x_2(1 / 2)‖ ~ K ε⁻¹` for some `K > 0`,
and in particular diverges to `+∞` as `ε → 0⁺`. -/
theorem ex2System_ratio_at_half {Y : ℝ} (hY : 3 / 4 < Y) :
    let sys := ex2System Y hY
    (∃ K > 0, Tendsto
      (fun ε ↦ (‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ (1 / 2) ε (sys.x₀ 0)‖ /
          ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ (1 / 2) ε (sys.x₀ 1)‖) /
        (K * ε⁻¹))
      (𝓝[>] 0) (𝓝 1)) ∧
    Tendsto
      (fun ε ↦ ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ (1 / 2) ε (sys.x₀ 0)‖ /
        ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ (1 / 2) ε (sys.x₀ 1)‖)
      (𝓝[>] 0) atTop := by
  intro sys
  have hy_Ioc : (1 / 2 : ℝ) ∈ Ioc sys.y₀ sys.Y := Ioo_subset_Ioc_self (ex2System_half_mem_Ioo hY)
  have hcross := ex2System_phiInt_half_eq hY
  have hord : nilpotentOrder (sys.N 1) (sys.x₀ 1) < nilpotentOrder (sys.N 0) (sys.x₀ 0) := by
    simp [sys]
  have hC0 : 0 < asympNormCoeff (sys.lam 0) sys.g (sys.N 0) sys.y₀ (1 / 2) (sys.x₀ 0) :=
    asympNormCoeff_pos (sys.lam 0) (sys.N 0) sys.continuousOn_g_zero sys.g_pos hy_Ioc
      (by simp [sys, ex2X₀Block_zero_ne_zero])
  have hC1 : 0 < asympNormCoeff (sys.lam 1) sys.g (sys.N 1) sys.y₀ (1 / 2) (sys.x₀ 1) :=
    asympNormCoeff_pos (sys.lam 1) (sys.N 1) sys.continuousOn_g_zero sys.g_pos hy_Ioc
      (by simp [sys, ex2X₀Block_one_ne_zero])
  refine ⟨⟨asympNormCoeff (sys.lam 0) sys.g (sys.N 0) sys.y₀ (1 / 2) (sys.x₀ 0) /
      asympNormCoeff (sys.lam 1) sys.g (sys.N 1) sys.y₀ (1 / 2) (sys.x₀ 1),
      div_pos hC0 hC1, ?_⟩,
    sys.norm_ratio_tendsto_atTop_of_phiInt_eq_of_order_lt (i := 0) (j := 1)
      (by simp [sys]) (by simp [sys]) hy_Ioc hcross hord⟩
  have hrat := sys.norm_ratio_asymptotic (i := 0) (j := 1) (by simp [sys]) (by simp [sys]) hy_Ioc
  refine hrat.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
  have hd_sub : -((nilpotentOrder (sys.N 0) (sys.x₀ 0) : ℤ) -
      (nilpotentOrder (sys.N 1) (sys.x₀ 1) : ℤ)) = (-1 : ℤ) := by
    simp [sys]
  rw [hcross, sub_self, zero_div, Real.exp_zero, mul_one, hd_sub, zpow_neg_one]

private theorem ex2N_zero_x₀_apply (a : Fin (ex2Dim 0)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0) (ex2X₀Block 0) a =
      if (a : ℕ) = 1 then (1 : ℝ) else 0 := by
  rw [Matrix.toEuclideanCLM_apply_apply]
  change ∑ x : Fin (ex2Dim 0), ex2N 0 a x * ex2X₀Block 0 x = _
  rw [Finset.sum_eq_single ⟨2, by rw [ex2Dim_zero]; norm_num⟩]
  · simp only [ex2N_apply, ex2X₀Block_apply, ex2Dim_zero, Nat.reduceAdd, ↓reduceIte, mul_one]
    split_ifs <;> simp_all
  · intro x _ hx
    have hxn : (x : ℕ) ≠ 2 := fun h ↦ hx (Fin.ext h)
    simp [ex2X₀Block_apply, ex2Dim_zero, hxn]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private theorem norm_sq_ex2ExpAction_zero (t : ℝ) :
    ‖nilpotentExpAction (ex2N 0) t (ex2X₀Block 0)‖ ^ 2 = t ^ 4 / 4 + t ^ 2 + 1 := by
  rw [nilpotentExpAction_eq_sum_nilpotentOrder (isNilpotent_ex2N 0) t (ex2X₀Block 0),
    ex2_nilpotentOrder_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0_pow : Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 0) (ex2X₀Block 0) = ex2X₀Block 0 := by
    ext a
    rw [pow_zero, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have h1_pow : (ex2N 0 ^ 1) = ex2N 0 := pow_one _
  have h2_pow : Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 2) (ex2X₀Block 0) =
      WithLp.toLp 2 fun a : Fin (ex2Dim 0) ↦ if (a : ℕ) = 0 then (1 : ℝ) else 0 := by
    ext a
    rcases a with ⟨k, hk⟩
    have hk3 : k < 3 := by simpa only [ex2Dim_zero] using hk
    interval_cases k
    · exact ex2N_zero_sq_x₀_apply
    · change Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 2) (ex2X₀Block 0)
          ⟨1, by rw [ex2Dim_zero]; norm_num⟩ = 0
      rw [Matrix.toEuclideanCLM_apply_apply, sq]
      change ∑ x : Fin (ex2Dim 0), (∑ y : Fin (ex2Dim 0), ex2N 0 ⟨1, _⟩ y * ex2N 0 y x) *
        ex2X₀Block 0 x = 0
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx3 : (x : ℕ) < 3 := by simpa only [ex2Dim_zero] using x.isLt
      rw [Finset.sum_eq_zero fun y _ ↦ ?_, zero_mul]
      have hy3 : (y : ℕ) < 3 := by simpa only [ex2Dim_zero] using y.isLt
      simp only [ex2N_apply]; split_ifs <;> simp_all; omega
    · change Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 2) (ex2X₀Block 0)
          ⟨2, by rw [ex2Dim_zero]; norm_num⟩ = 0
      rw [Matrix.toEuclideanCLM_apply_apply, sq]
      change ∑ x : Fin (ex2Dim 0), (∑ y : Fin (ex2Dim 0), ex2N 0 ⟨2, _⟩ y * ex2N 0 y x) *
        ex2X₀Block 0 x = 0
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx3 : (x : ℕ) < 3 := by simpa only [ex2Dim_zero] using x.isLt
      rw [Finset.sum_eq_zero fun y _ ↦ ?_, zero_mul]
      have hy3 : (y : ℕ) < 3 := by simpa only [ex2Dim_zero] using y.isLt
      simp only [ex2N_apply]; split_ifs <;> simp_all
  have hsum : (∑ a : Fin (ex2Dim 0),
      ‖((t ^ 0 / (Nat.factorial 0 : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 0) (ex2X₀Block 0) +
        (t ^ 1 / (Nat.factorial 1 : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 1) (ex2X₀Block 0) +
        (t ^ 2 / (Nat.factorial 2 : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0 ^ 2) (ex2X₀Block 0)) a‖ ^ 2) =
      t ^ 4 / 4 + t ^ 2 + 1 := by
    rw [h0_pow, h1_pow, h2_pow]
    have hfin : ∀ a : Fin (ex2Dim 0),
        ‖((t ^ 0 / (Nat.factorial 0 : ℝ)) • ex2X₀Block 0 +
          (t ^ 1 / (Nat.factorial 1 : ℝ)) •
            Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 0) (ex2X₀Block 0) +
          (t ^ 2 / (Nat.factorial 2 : ℝ)) • WithLp.toLp 2
            (fun b : Fin (ex2Dim 0) ↦ if (b : ℕ) = 0 then (1 : ℝ) else 0)) a‖ ^ 2 =
          if (a : ℕ) = 0 then t ^ 4 / 4 else if (a : ℕ) = 1 then t ^ 2 else 1 := by
      intro a
      rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ex2X₀Block_apply, ex2N_zero_x₀_apply]
      have ha3 : (a : ℕ) < 3 := by simpa only [ex2Dim_zero] using a.isLt
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one,
        Nat.factorial_one, ex2Dim_zero]
      rcases a with ⟨k, hk⟩
      interval_cases k <;> simp [Nat.factorial]; ring
    simp_rw [hfin]
    have he : (∑ x : Fin (ex2Dim 0),
          if (x : ℕ) = 0 then t ^ 4 / 4 else if (x : ℕ) = 1 then t ^ 2 else 1) =
        ∑ b : Fin 3, if (b : ℕ) = 0 then t ^ 4 / 4 else if (b : ℕ) = 1 then t ^ 2 else 1 :=
      Fintype.sum_equiv (finCongr ex2Dim_zero) _ _ fun _ ↦ rfl
    rw [he, Fin.sum_univ_three]
    norm_num
  rw [EuclideanSpace.norm_sq_eq]
  exact hsum

private theorem norm_sq_ex2ExpAction_one (t : ℝ) :
    ‖nilpotentExpAction (ex2N 1) t (ex2X₀Block 1)‖ ^ 2 = t ^ 2 + 1 := by
  rw [nilpotentExpAction_eq_sum_nilpotentOrder (isNilpotent_ex2N 1) t (ex2X₀Block 1),
    ex2_nilpotentOrder_one, Finset.sum_range_succ, Finset.sum_range_one]
  have h0_pow : Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 1 ^ 0) (ex2X₀Block 1) = ex2X₀Block 1 := by
    ext a
    rw [pow_zero, Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have h1_pow : (ex2N 1 ^ 1) = ex2N 1 := pow_one _
  rw [h0_pow, h1_pow, EuclideanSpace.norm_sq_eq]
  have hfin : ∀ a : Fin (ex2Dim 1),
      ‖((t ^ 0 / (Nat.factorial 0 : ℝ)) • ex2X₀Block 1 +
        (t ^ 1 / (Nat.factorial 1 : ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 1) (ex2X₀Block 1)) a‖ ^ 2 =
        if (a : ℕ) = 0 then t ^ 2 else 1 := by
    intro a
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      ex2X₀Block_apply]
    have ha2 : (a : ℕ) < 2 := by simpa only [ex2Dim_one] using a.isLt
    rcases a with ⟨k, hk⟩
    interval_cases k
    · change ‖(t ^ 0 / (Nat.factorial 0 : ℝ)) * _ + (t ^ 1 / (Nat.factorial 1 : ℝ)) *
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 1) (ex2X₀Block 1)
            ⟨0, by rw [ex2Dim_one]; norm_num⟩‖ ^ 2 = t ^ 2
      rw [ex2N_one_x₀_apply]
      simp [ex2Dim_one]
    · change ‖(t ^ 0 / (Nat.factorial 0 : ℝ)) * _ + (t ^ 1 / (Nat.factorial 1 : ℝ)) *
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 1) (ex2X₀Block 1)
            ⟨1, by rw [ex2Dim_one]; norm_num⟩‖ ^ 2 = 1
      have h10 : Matrix.toEuclideanCLM (𝕜 := ℝ) (ex2N 1) (ex2X₀Block 1)
          ⟨1, by rw [ex2Dim_one]; norm_num⟩ = 0 := by
        rw [Matrix.toEuclideanCLM_apply_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hx2 : (x : ℕ) < 2 := by simpa only [ex2Dim_one] using x.isLt
        simp only [ex2N_apply]; split_ifs <;> simp_all
      rw [h10]
      simp [ex2Dim_one]
  simp_rw [hfin]
  have he : (∑ x : Fin (ex2Dim 1), if (x : ℕ) = 0 then t ^ 2 else 1) =
      ∑ b : Fin 2, if (b : ℕ) = 0 then t ^ 2 else 1 :=
    Fintype.sum_equiv (finCongr ex2Dim_one) _ _ fun _ ↦ rfl
  rw [he, Fin.sum_univ_two]
  norm_num

/-- For every `y ∈ (-1, 1 / 2]` and every `ε > 0`, `‖x_2(y)‖ < ‖x_1(y)‖` in `ex2System`: in
particular, no switching points occur on `(-1, 1 / 2]` near `y₀ = -1`. -/
theorem ex2System_no_switching_on_Ioc_half {Y : ℝ} (hY : 3 / 4 < Y) {y : ℝ}
    (hy : y ∈ Ioc (-1) (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    let sys := ex2System Y hY
    ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖ <
      ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖ := by
  intro sys
  have hpsi : psiInt sys.g sys.y₀ y ε = (y + 1) / (1 + ε) := by
    rw [ex2System_g, ex2System_y₀, psiInt_def]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
    ring
  have hphi0 : phiInt (sys.lam 0) sys.g sys.y₀ y ε =
      ((y ^ 2 - 1) / 2 + ε * (y + 1)) / (1 + ε) := by
    have hlam0 : sys.lam 0 = fun s e ↦ s + e := by ext s e; simp [sys]
    rw [hlam0, ex2System_g, ex2System_y₀, phiInt_def]
    have hprim : ∀ s ∈ uIcc (-1 : ℝ) y,
        HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2 + ε * t) / (1 + ε)) ((s + ε) / (1 + ε)) s :=
      fun s _ ↦ (((hasDerivAt_pow 2 s).div_const 2).add
        ((hasDerivAt_id s).const_mul ε)).div_const (1 + ε) |>.congr_deriv (by ring)
    have hcont : Continuous (fun s : ℝ ↦ (s + ε) / (1 + ε)) :=
      (continuous_id.add continuous_const).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable (-1) y)]
    ring
  have hphi1 : phiInt (sys.lam 1) sys.g sys.y₀ y ε =
      (y ^ 2 - 1 + (y + 1) / 4 - ε * (y + 1)) / (1 + ε) := by
    have hlam1 : sys.lam 1 = fun s e ↦ 2 * s + 1 / 4 - e := by ext s e; simp [sys]
    rw [hlam1, ex2System_g, ex2System_y₀, phiInt_def]
    have hprim : ∀ s ∈ uIcc (-1 : ℝ) y,
        HasDerivAt (fun t : ℝ ↦ (t ^ 2 + (1 / 4 - ε) * t) / (1 + ε))
          ((2 * s + 1 / 4 - ε) / (1 + ε)) s :=
      fun s _ ↦ (((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul (1 / 4 - ε))).div_const
        (1 + ε)).congr_deriv (by ring)
    have hcont : Continuous (fun s : ℝ ↦ (2 * s + 1 / 4 - ε) / (1 + ε)) :=
      (((continuous_const.mul continuous_id).add continuous_const).sub
        continuous_const).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable (-1) y)]
    ring
  have hphi_lt : phiInt (sys.lam 1) sys.g sys.y₀ y ε < phiInt (sys.lam 0) sys.g sys.y₀ y ε := by
    rw [hphi0, hphi1]
    refine div_lt_div_of_pos_right ?_ (by linarith)
    nlinarith [hy.1, hy.2]
  have ht_pos : 0 < psiInt sys.g sys.y₀ y ε / ε := by
    rw [hpsi]
    exact div_pos (div_pos (by linarith [hy.1]) (by linarith)) hε
  have hexp_lt : Real.exp (2 * phiInt (sys.lam 1) sys.g sys.y₀ y ε / ε) <
      Real.exp (2 * phiInt (sys.lam 0) sys.g sys.y₀ y ε / ε) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hphi_lt two_pos) hε)
  have hact_lt :
      ‖nilpotentExpAction (sys.N 1) (psiInt sys.g sys.y₀ y ε / ε) (sys.x₀ 1)‖ ^ 2 <
        ‖nilpotentExpAction (sys.N 0) (psiInt sys.g sys.y₀ y ε / ε) (sys.x₀ 0)‖ ^ 2 := by
    simp only [sys, ex2System_N, ex2System_x₀, ex2X₀_apply]
    rw [norm_sq_ex2ExpAction_zero, norm_sq_ex2ExpAction_one]
    have hpow4 : 0 < (psiInt sys.g sys.y₀ y ε / ε) ^ 4 / 4 := by positivity
    linarith
  have hsq_lt : ‖nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)‖ ^ 2 <
      ‖nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0)‖ ^ 2 := by
    rw [nilpotentFastProfile_def, nilpotentFastProfile_def, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    rw [mul_div_assoc', mul_div_assoc']
    exact mul_lt_mul' hexp_lt.le hact_lt (by positivity) (Real.exp_pos _)
  nlinarith [norm_nonneg (nilpotentFastProfile (sys.lam 1) sys.g (sys.N 1) sys.y₀ y ε (sys.x₀ 1)),
    norm_nonneg (nilpotentFastProfile (sys.lam 0) sys.g (sys.N 0) sys.y₀ y ε (sys.x₀ 0))]

end Example2

end Papers.arxiv_2610_15670
