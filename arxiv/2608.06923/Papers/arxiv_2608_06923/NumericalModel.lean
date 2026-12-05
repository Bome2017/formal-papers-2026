module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_06923.Defs
public import Papers.arxiv_2608_06923.TransferStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 5: 3D Moving-Box Model, Operators, and Off-Diagonal Domain Erratum

Formalizes the deterministic sets, moving feasible box, and second- and first-stage operators
of the Section 5 (`sec:numerical_analysis`) three-dimensional numerical DSVI system of Chen, Guo,
Guo, and Wang (`arXiv:2608.06923`):

- Moving-box sets and geometry: `T_num`, `X_num`, `YBar_num`, `Ξ_box_num` (`Ξ_box_num_def`,
  `isCompact_Ξ_box_num`), `center_num` (`continuous_center_num_prod`), `radius_num`, `Y_num`,
  `isAdmissibleStateSet_X_num`, `isAdmissibleResponseSet_Y_num`,
  `isAdmissibleResponseSet_Y_num_box`, `hasHausdorffLipschitz_Y_num`, and
  `hasHausdorffLipschitz_Y_num_box`.
- Second-stage operators and off-diagonal domain erratum: `clamp2`, `d_y_num`, `F_num_lit`,
  `R_num_lit`, `F_num`, `R_num`, `not_global_lipschitz_F_num_lit`, `not_hasAssumptionA2_F_num_lit`,
  `not_global_lipschitz_R_num_lit`, `not_hasAssumptionA1_R_num_lit`, `F_num_eq_lit_on_YBar`,
  `R_num_eq_lit_on_YBar`, `isSecondStageVISol_num_iff_lit`, `F_num_lit_lipschitzOn_YBar`,
  `R_num_lit_lipschitzOn_YBar`, `hasAssumptionA1_R_num`, `hasAssumptionA1_R_num_box`,
  `hasAssumptionA2_F_num`, `hasAssumptionA2_F_num_box`, and `norm_secondStageOp_num_le_hundred`.
- First-stage feedback mapping: `Φ_num` (`Φ_num_def`), `continuous_Φ_num`, `norm_Φ_num_sub_le`,
  and `norm_Φ_num_zero_le`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2608_06923

/-! ### Elementary Calculus and Box Helpers -/

section Helpers

private lemma abs_apply_le_norm {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma abs_sub_apply_le_norm {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |u i - v i| ≤ ‖u - v‖ := by simpa only [PiLp.sub_apply] using abs_apply_le_norm (u - v) i

private lemma norm_eucl3_le_sum (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  rw [← Real.sqrt_sq (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)),
    EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_; rw [Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  rw [← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2)]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]

private lemma sq_le_of_abs_le {a M : ℝ} (h : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hb : ∀ x : ℝ, ‖(1 : ℝ) / Real.cosh x ^ 2‖ ≤ 1 := fun x ↦ by
    have hsq : 1 ≤ Real.cosh x ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq x, sq_nonneg (Real.sinh x)]
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]; exact hsq
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_tanh x).hasDerivWithinAt) (fun x _ ↦ hb x)
    (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

private lemma tanh_sub_mul_nonneg (a b : ℝ) : 0 ≤ (Real.tanh a - Real.tanh b) * (a - b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.tanh_strictMono.monotone h)) (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (Real.tanh_strictMono.monotone h)) (sub_nonneg.mpr h)

private lemma clamp2_cases_eq (r : ℝ) :
    max (-2 : ℝ) (min 2 r) = if r ≤ -2 then -2 else if 2 ≤ r then 2 else r := by
  split_ifs with h1 h2
  · rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1]
  · rw [min_eq_left h2, max_eq_right (by norm_num)]
  · push Not at h1 h2; rw [min_eq_right h2.le, max_eq_right h1.le]

/-- Symmetric clamping of a real coordinate to `[-2, 2]`. -/
def clamp2 (r : ℝ) : ℝ := max (-2) (min 2 r)
/-- Definitional unfolding of `clamp2`. -/
lemma clamp2_def (r : ℝ) : clamp2 r = max (-2) (min 2 r) := by rfl
/-- On `[-2, 2]`, `clamp2` acts as the identity. -/
lemma clamp2_eq_self {r : ℝ} (hr : r ∈ Set.Icc (-2 : ℝ) 2) : clamp2 r = r := by
  rw [clamp2_def, min_eq_right hr.2, max_eq_right hr.1]
/-- Global bound `|clamp2 r| ≤ 2`. -/
lemma abs_clamp2_le (r : ℝ) : |clamp2 r| ≤ 2 := by
  rw [clamp2_def, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
/-- `clamp2` is globally `1`-Lipschitz on `ℝ`. -/
lemma abs_clamp2_sub_clamp2_le (a b : ℝ) : |clamp2 a - clamp2 b| ≤ |a - b| := by
  rw [clamp2_def, clamp2_def, clamp2_cases_eq, clamp2_cases_eq]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma continuous_clamp2 : Continuous clamp2 := by
  rw [show clamp2 = fun r : ℝ ↦ max (-2) (min 2 r) from funext clamp2_def]
  exact continuous_const.max (continuous_const.min continuous_id)

private lemma abs_mul_le (a : ℝ) {b M : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ M) : |a * b| ≤ a * M := by
  rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hb ha

private lemma abs_mul_le_self (a : ℝ) {b : ℝ} (ha : 0 ≤ a) (hb : |b| ≤ 1) : |a * b| ≤ a :=
  (abs_mul_le a ha hb).trans_eq (mul_one a)

private lemma abs_mul_tanh_sub_le (c : ℝ) (hc : 0 ≤ c) (a b : ℝ) :
    |c * Real.tanh a - c * Real.tanh b| ≤ c * |a - b| := by
  rw [← mul_sub]; exact abs_mul_le c hc (abs_tanh_sub_tanh_le _ _)

private lemma abs_mul_clamp2_sub_le {c₁ c₂ cM : ℝ} (hcM : 0 ≤ cM) (hc₂ : |c₂| ≤ cM)
    (a₁ a₂ : ℝ) : |c₁ * clamp2 a₁ - c₂ * clamp2 a₂| ≤ 2 * |c₁ - c₂| + cM * |a₁ - a₂| := by
  rw [show c₁ * clamp2 a₁ - c₂ * clamp2 a₂ =
    (c₁ - c₂) * clamp2 a₁ + c₂ * (clamp2 a₁ - clamp2 a₂) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (abs_clamp2_le a₁) (abs_nonneg _)).trans_eq
    (mul_comm _ _)) (mul_le_mul hc₂ (abs_clamp2_sub_clamp2_le a₁ a₂) (abs_nonneg _) hcM)

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add4_le a b c d, abs_add_le (a + b + c + d) e]

private lemma abs_sin_lin3_sub_le (A a b c : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (x₁ x₂ y₁ y₂ z₁ z₂ : ℝ) :
    |A * (Real.sin (a * x₁ + b * y₁ + c * z₁) - Real.sin (a * x₂ + b * y₂ + c * z₂))| ≤
      (A * a) * |x₁ - x₂| + (A * b) * |y₁ - y₂| + (A * c) * |z₁ - z₂| := by
  rw [abs_mul, abs_of_nonneg hA]
  have harg : |(a * x₁ + b * y₁ + c * z₁) - (a * x₂ + b * y₂ + c * z₂)| ≤
      a * |x₁ - x₂| + b * |y₁ - y₂| + c * |z₁ - z₂| := by
    rw [show (a * x₁ + b * y₁ + c * z₁) - (a * x₂ + b * y₂ + c * z₂) =
      a * (x₁ - x₂) + b * (y₁ - y₂) + c * (z₁ - z₂) by ring]
    have := abs_mul_le a ha (le_rfl : |x₁ - x₂| ≤ |x₁ - x₂|)
    have := abs_mul_le b hb (le_rfl : |y₁ - y₂| ≤ |y₁ - y₂|)
    have := abs_mul_le c hc (le_rfl : |z₁ - z₂| ≤ |z₁ - z₂|)
    linarith [abs_add_le (a * (x₁ - x₂) + b * (y₁ - y₂)) (c * (z₁ - z₂)),
      abs_add_le (a * (x₁ - x₂)) (b * (y₁ - y₂))]
  exact (mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans harg) hA).trans_eq (by ring)

private lemma diag3_norm_le {a₀ a₁ a₂ D : ℝ} (hD : 0 ≤ D)
    (ha₀ : |a₀| ≤ D) (ha₁ : |a₁| ≤ D) (ha₂ : |a₂| ≤ D) (u : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ![a₀ * u 0, a₁ * u 1, a₂ * u 2]‖ ≤ D * ‖u‖ := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq {a : ℝ} (ha : |a| ≤ D) (t : ℝ) : (a * t) ^ 2 ≤ D ^ 2 * t ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq_le_of_abs_le ha) (sq_nonneg _)
  change (a₀ * u 0) ^ 2 + (a₁ * u 1) ^ 2 + (a₂ * u 2) ^ 2 ≤ D ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)
  linarith [hsq ha₀ (u 0), hsq ha₁ (u 1), hsq ha₂ (u 2)]

private lemma isCompact_box {k : ℕ} (a b : Fin k → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin k) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  have himg : (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) ''
      Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin k) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
    ext x; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq]
    exact ⟨fun ⟨f, hf, hfx⟩ i ↦ hfx ▸ hf i, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩
  rw [← himg]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma convex_box {k : ℕ} (a b : Fin k → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin k) | ∀ i, x i ∈ Set.Icc (a i) (b i)} :=
  fun _ hu _ hv _ _ hc hd hcd i ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      convex_Icc (a i) (b i) (hu i) (hv i) hc hd hcd

private lemma isClosed_box {k : ℕ} (a b : Fin k → ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin k) | ∀ i, x i ∈ Set.Icc (a i) (b i)} :=
  (isCompact_box a b).isClosed

end Helpers

/-! ### Section 5 Sets, Moving Box, and Mappings -/

section MovingBoxAndSets

/-- Time horizon $T = 12$ in Section 5 (`sec:numerical_analysis`). -/
def T_num : ℝ := 12
lemma T_num_def : T_num = 12 := by rfl

/-- First-stage compact convex state constraint set $\mathcal{X} = [-2.4, 2.4]^3$. -/
def X_num : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, x i ∈ Set.Icc (-2.4) 2.4}
lemma X_num_def :
    X_num = {x : EuclideanSpace ℝ (Fin 3) | ∀ i, x i ∈ Set.Icc (-2.4) 2.4} := by rfl
@[simp, grind =] lemma mem_X_num_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ X_num ↔ ∀ i, x i ∈ Set.Icc (-2.4) 2.4 := by rfl
/-- `X_num` is compact. -/
theorem isCompact_X_num : IsCompact X_num := by rw [X_num_def]; exact isCompact_box _ _
/-- `X_num` is closed. -/
theorem isClosed_X_num : IsClosed X_num := isCompact_X_num.isClosed
/-- `X_num` is convex over `ℝ`. -/
theorem convex_X_num : Convex ℝ X_num := by rw [X_num_def]; exact convex_box _ _
/-- `X_num` is nonempty. -/
theorem nonempty_X_num : X_num.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
/-- `X_num` satisfies `IsAdmissibleStateSet`. -/
theorem isAdmissibleStateSet_X_num : IsAdmissibleStateSet X_num :=
  isAdmissibleStateSet_iff.mpr ⟨nonempty_X_num, isClosed_X_num, convex_X_num⟩

/-- Compact envelope $\overline{\mathcal{Y}} = [-2, 2]^3$ for the second-stage feasible box. -/
def YBar_num : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ i, y i ∈ Set.Icc (-2) 2}
lemma YBar_num_def :
    YBar_num = {y : EuclideanSpace ℝ (Fin 3) | ∀ i, y i ∈ Set.Icc (-2) 2} := by rfl
@[simp, grind =] lemma mem_YBar_num_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ YBar_num ↔ ∀ i, y i ∈ Set.Icc (-2) 2 := by rfl
/-- `YBar_num` is compact. -/
theorem isCompact_YBar_num : IsCompact YBar_num := by rw [YBar_num_def]; exact isCompact_box _ _
/-- `YBar_num` is nonempty. -/
theorem nonempty_YBar_num : YBar_num.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Compact exogenous range box $\Xi = [-3, 3]^2$. -/
def Ξ_box_num : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i, ξ i ∈ Set.Icc (-3) 3}
/-- Definitional unfolding of `Ξ_box_num`. -/
lemma Ξ_box_num_def :
    Ξ_box_num = {ξ : EuclideanSpace ℝ (Fin 2) | ∀ i, ξ i ∈ Set.Icc (-3) 3} := by rfl
@[simp, grind =] lemma mem_Ξ_box_num_iff {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ Ξ_box_num ↔ ∀ i, ξ i ∈ Set.Icc (-3) 3 := by rfl
/-- `Ξ_box_num` is compact. -/
theorem isCompact_Ξ_box_num : IsCompact Ξ_box_num := by rw [Ξ_box_num_def]; exact isCompact_box _ _
/-- `Ξ_box_num` is nonempty. -/
theorem nonempty_Ξ_box_num : Ξ_box_num.Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Moving box center $c(t, \xi)$ in Section 5. -/
noncomputable def center_num (_t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0.65 * Real.tanh (ξ 0), 0.65 * Real.tanh (ξ 1), 0.60 * Real.tanh (ξ 0 - ξ 1)]
lemma center_num_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : center_num t ξ = WithLp.toLp 2
    ![0.65 * Real.tanh (ξ 0), 0.65 * Real.tanh (ξ 1), 0.60 * Real.tanh (ξ 0 - ξ 1)] := by rfl
@[simp, grind =] lemma center_num_apply_zero (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    center_num t ξ 0 = 0.65 * Real.tanh (ξ 0) := by rfl
@[simp, grind =] lemma center_num_apply_one (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    center_num t ξ 1 = 0.65 * Real.tanh (ξ 1) := by rfl
@[simp, grind =] lemma center_num_apply_two (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    center_num t ξ 2 = 0.60 * Real.tanh (ξ 0 - ξ 1) := by rfl

/-- Moving box half-width $r = (1.30, 1.25, 1.30)^\top$. -/
noncomputable def radius_num : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1.30, 1.25, 1.30]
lemma radius_num_def : radius_num = WithLp.toLp 2 ![1.30, 1.25, 1.30] := by rfl
@[simp, grind =] lemma radius_num_apply_zero : radius_num 0 = 1.30 := by rfl
@[simp, grind =] lemma radius_num_apply_one : radius_num 1 = 1.25 := by rfl
@[simp, grind =] lemma radius_num_apply_two : radius_num 2 = 1.30 := by rfl

/-- Second-stage moving box $\mathcal{Y}(t, \xi) = [c(t, \xi) - r, c(t, \xi) + r]$. -/
noncomputable def Y_num (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i, y i ∈ Set.Icc (center_num t ξ i - radius_num i) (center_num t ξ i + radius_num i)}
lemma Y_num_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : Y_num t ξ =
    {y : EuclideanSpace ℝ (Fin 3) | ∀ i,
      y i ∈ Set.Icc (center_num t ξ i - radius_num i) (center_num t ξ i + radius_num i)} := by rfl
@[simp, grind =] lemma mem_Y_num_iff {t : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    {y : EuclideanSpace ℝ (Fin 3)} : y ∈ Y_num t ξ ↔ ∀ i,
      y i ∈ Set.Icc (center_num t ξ i - radius_num i) (center_num t ξ i + radius_num i) := by rfl

/-- Joint continuity of the moving box center `(t, ξ) ↦ center_num t ξ`. -/
lemma continuous_center_num_prod :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ center_num p.1 p.2) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ center_num p.1 p.2) = fun p ↦ WithLp.toLp 2
      ![center_num p.1 p.2 0, center_num p.1 p.2 1, center_num p.1 p.2 2] from by
    ext p i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hξ (j : Fin 2) : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_snd
  fin_cases i
  · exact continuous_const.mul (Real.continuous_tanh.comp (hξ 0))
  · exact continuous_const.mul (Real.continuous_tanh.comp (hξ 1))
  · exact continuous_const.mul (Real.continuous_tanh.comp ((hξ 0).sub (hξ 1)))

/-- `Y_num` is an admissible response set inside `YBar_num` globally on `Set.univ`. -/
theorem isAdmissibleResponseSet_Y_num : IsAdmissibleResponseSet 12 Set.univ Y_num YBar_num := by
  refine isAdmissibleResponseSet_iff.mpr ⟨isCompact_YBar_num, nonempty_YBar_num, fun t _ ξ _ ↦ ?_⟩
  have hr_nn : ∀ i : Fin 3, 0 ≤ radius_num i := fun i ↦ by
    fin_cases i
    · exact show (0 : ℝ) ≤ 1.30 by norm_num
    · exact show (0 : ℝ) ≤ 1.25 by norm_num
    · exact show (0 : ℝ) ≤ 1.30 by norm_num
  have hsub : Y_num t ξ ⊆ YBar_num := fun y hy i ↦ by
    have h0 := abs_lt.mp (Real.abs_tanh_lt_one (ξ 0))
    have h1 := abs_lt.mp (Real.abs_tanh_lt_one (ξ 1))
    have h2 := abs_lt.mp (Real.abs_tanh_lt_one (ξ 0 - ξ 1))
    have hyi := (mem_Y_num_iff.mp hy) i
    fin_cases i
    · have h' : 0.65 * Real.tanh (ξ 0) - 1.30 ≤ y 0 ∧ y 0 ≤ 0.65 * Real.tanh (ξ 0) + 1.30 := hyi
      change -2 ≤ y 0 ∧ y 0 ≤ 2; exact ⟨by linarith, by linarith⟩
    · have h' : 0.65 * Real.tanh (ξ 1) - 1.25 ≤ y 1 ∧ y 1 ≤ 0.65 * Real.tanh (ξ 1) + 1.25 := hyi
      change -2 ≤ y 1 ∧ y 1 ≤ 2; exact ⟨by linarith, by linarith⟩
    · have h' : 0.60 * Real.tanh (ξ 0 - ξ 1) - 1.30 ≤ y 2 ∧
          y 2 ≤ 0.60 * Real.tanh (ξ 0 - ξ 1) + 1.30 := hyi
      change -2 ≤ y 2 ∧ y 2 ≤ 2; exact ⟨by linarith, by linarith⟩
  exact ⟨⟨center_num t ξ, fun i ↦ ⟨by linarith [hr_nn i], by linarith [hr_nn i]⟩⟩,
    isClosed_box _ _, convex_box _ _, hsub⟩

/-- `Y_num` restricted to `Ξ_box_num` is also admissible inside `YBar_num`. -/
theorem isAdmissibleResponseSet_Y_num_box :
    IsAdmissibleResponseSet 12 Ξ_box_num Y_num YBar_num := by
  have h := isAdmissibleResponseSet_iff.mp isAdmissibleResponseSet_Y_num
  exact isAdmissibleResponseSet_iff.mpr ⟨h.1, h.2.1, fun t ht ξ _ ↦ h.2.2 t ht ξ trivial⟩

/-- `Y_num` is Hausdorff-Lipschitz in `ξ` with constant `2` globally on `Set.univ`. -/
theorem hasHausdorffLipschitz_Y_num : HasHausdorffLipschitz 12 Set.univ Y_num 2 := by
  refine hasHausdorffLipschitz_iff.mpr ⟨by norm_num, fun t _ ξ₁ _ ξ₂ _ ↦ ?_⟩
  have hcen : ‖center_num t ξ₁ - center_num t ξ₂‖ ≤ 2 * ‖ξ₁ - ξ₂‖ := by
    have h0 := abs_mul_tanh_sub_le 0.65 (by norm_num) (ξ₁ 0) (ξ₂ 0)
    have h1 := abs_mul_tanh_sub_le 0.65 (by norm_num) (ξ₁ 1) (ξ₂ 1)
    have h2 : |0.60 * Real.tanh (ξ₁ 0 - ξ₁ 1) - 0.60 * Real.tanh (ξ₂ 0 - ξ₂ 1)| ≤
        0.60 * (|ξ₁ 0 - ξ₂ 0| + |ξ₁ 1 - ξ₂ 1|) := by
      refine (abs_mul_tanh_sub_le 0.60 (by norm_num) _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [show (ξ₁ 0 - ξ₁ 1) - (ξ₂ 0 - ξ₂ 1) = (ξ₁ 0 - ξ₂ 0) - (ξ₁ 1 - ξ₂ 1) by ring]
      exact abs_sub _ _
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      center_num_apply_zero, center_num_apply_one, center_num_apply_two]
    have s0 : (0.65 * Real.tanh (ξ₁ 0) - 0.65 * Real.tanh (ξ₂ 0)) ^ 2 ≤
        0.4225 * (ξ₁ 0 - ξ₂ 0) ^ 2 := (sq_le_of_abs_le h0).trans_eq (by rw [mul_pow, sq_abs]; ring)
    have s1 : (0.65 * Real.tanh (ξ₁ 1) - 0.65 * Real.tanh (ξ₂ 1)) ^ 2 ≤
        0.4225 * (ξ₁ 1 - ξ₂ 1) ^ 2 := (sq_le_of_abs_le h1).trans_eq (by rw [mul_pow, sq_abs]; ring)
    have hc : (|ξ₁ 0 - ξ₂ 0| + |ξ₁ 1 - ξ₂ 1|) ^ 2 ≤
        2 * ((ξ₁ 0 - ξ₂ 0) ^ 2 + (ξ₁ 1 - ξ₂ 1) ^ 2) := by
      nlinarith [sq_nonneg (|ξ₁ 0 - ξ₂ 0| - |ξ₁ 1 - ξ₂ 1|),
        sq_abs (ξ₁ 0 - ξ₂ 0), sq_abs (ξ₁ 1 - ξ₂ 1)]
    have s2 : (0.60 * Real.tanh (ξ₁ 0 - ξ₁ 1) - 0.60 * Real.tanh (ξ₂ 0 - ξ₂ 1)) ^ 2 ≤
        0.72 * ((ξ₁ 0 - ξ₂ 0) ^ 2 + (ξ₁ 1 - ξ₂ 1) ^ 2) := by
      refine (sq_le_of_abs_le h2).trans ?_
      calc (0.60 * (|ξ₁ 0 - ξ₂ 0| + |ξ₁ 1 - ξ₂ 1|)) ^ 2
          = 0.36 * (|ξ₁ 0 - ξ₂ 0| + |ξ₁ 1 - ξ₂ 1|) ^ 2 := by ring
        _ ≤ 0.36 * (2 * ((ξ₁ 0 - ξ₂ 0) ^ 2 + (ξ₁ 1 - ξ₂ 1) ^ 2)) := by linarith [hc]
        _ = 0.72 * ((ξ₁ 0 - ξ₂ 0) ^ 2 + (ξ₁ 1 - ξ₂ 1) ^ 2) := by ring
    linarith [sq_nonneg (ξ₁ 0 - ξ₂ 0), sq_nonneg (ξ₁ 1 - ξ₂ 1)]
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (by norm_num) (norm_nonneg _))
    (fun y hy ↦ ⟨y + (center_num t ξ₂ - center_num t ξ₁), fun i ↦ ?_, ?_⟩)
    (fun z hz ↦ ⟨z + (center_num t ξ₁ - center_num t ξ₂), fun i ↦ ?_, ?_⟩)
  · have hyi := (mem_Y_num_iff.mp hy) i
    simp only [PiLp.add_apply, PiLp.sub_apply, Set.mem_Icc] at hyi ⊢
    exact ⟨by linarith, by linarith⟩
  · rw [dist_eq_norm, show y - (y + (center_num t ξ₂ - center_num t ξ₁)) =
      center_num t ξ₁ - center_num t ξ₂ by abel]; exact hcen
  · have hzi := (mem_Y_num_iff.mp hz) i
    simp only [PiLp.add_apply, PiLp.sub_apply, Set.mem_Icc] at hzi ⊢
    exact ⟨by linarith, by linarith⟩
  · rw [dist_eq_norm, show z - (z + (center_num t ξ₁ - center_num t ξ₂)) =
      center_num t ξ₂ - center_num t ξ₁ by abel, norm_sub_rev]; exact hcen

/-- `Y_num` restricted to `Ξ_box_num` is Hausdorff-Lipschitz with constant `2`. -/
theorem hasHausdorffLipschitz_Y_num_box : HasHausdorffLipschitz 12 Ξ_box_num Y_num 2 := by
  have h := hasHausdorffLipschitz_iff.mp hasHausdorffLipschitz_Y_num
  exact hasHausdorffLipschitz_iff.mpr ⟨h.1, fun t ht ξ₁ _ ξ₂ _ ↦ h.2 t ht ξ₁ trivial ξ₂ trivial⟩

end MovingBoxAndSets

/-! ### Second-Stage Mappings `F_num_lit`, `R_num_lit`, `F_num`, `R_num` and Domain Erratum -/

section SecondStageMappings

/-- Coupling direction vector $d_{\mathbf{y}} = (0.80, -0.45, 0.35)^\top$. -/
noncomputable def d_y_num : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0.80, -0.45, 0.35]
lemma d_y_num_def : d_y_num = WithLp.toLp 2 ![0.80, -0.45, 0.35] := by rfl
@[simp, grind =] lemma d_y_num_apply_zero : d_y_num 0 = 0.80 := by rfl
@[simp, grind =] lemma d_y_num_apply_one : d_y_num 1 = -0.45 := by rfl
@[simp, grind =] lemma d_y_num_apply_two : d_y_num 2 = 0.35 := by rfl

private lemma norm_d_y_num_le_one : ‖d_y_num‖ ≤ 1 := by
  rw [← Real.sqrt_one, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_three]; simp [Real.norm_eq_abs]; norm_num

private lemma inner_d_y_num_eq (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ d_y_num y = 0.80 * y 0 - 0.45 * y 1 + 0.35 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [d_y_num_apply_zero, d_y_num_apply_one, d_y_num_apply_two, RCLike.inner_apply,
    conj_trivial]; ring

/-- Literal Section 5 second-stage operator $F_{\mathrm{lit}}(t, \xi, \mathbf{x}, \mathbf{y})$. -/
noncomputable def F_num_lit (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s := 0.30 * Real.tanh (inner ℝ d_y_num y)
  WithLp.toLp 2
    ![2.70 * y 0 + 0.10 * Real.cos (0.30 * t) * y 1 - 0.08 * Real.tanh (ξ 0) * y 2 + s * 0.80 +
        0.25 * Real.tanh (x 0 + ξ 0),
      0.10 * Real.cos (0.30 * t) * y 0 + 2.68 * y 1 + 0.08 * Real.sin (ξ 1) * y 2 + s * (-0.45) +
        0.25 * Real.tanh (x 1 + ξ 1),
      -0.08 * Real.tanh (ξ 0) * y 0 + 0.08 * Real.sin (ξ 1) * y 1 + 2.72 * y 2 + s * 0.35 +
        0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)]
lemma F_num_lit_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3)) :
    F_num_lit t ξ x y = let s := 0.30 * Real.tanh (inner ℝ d_y_num y); WithLp.toLp 2
      ![2.70 * y 0 + 0.10 * Real.cos (0.30 * t) * y 1 - 0.08 * Real.tanh (ξ 0) * y 2 + s * 0.80 +
          0.25 * Real.tanh (x 0 + ξ 0),
        0.10 * Real.cos (0.30 * t) * y 0 + 2.68 * y 1 + 0.08 * Real.sin (ξ 1) * y 2 +
          s * (-0.45) + 0.25 * Real.tanh (x 1 + ξ 1),
        -0.08 * Real.tanh (ξ 0) * y 0 + 0.08 * Real.sin (ξ 1) * y 1 + 2.72 * y 2 + s * 0.35 +
          0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)] := by rfl
@[simp, grind =] lemma F_num_lit_apply_zero (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : F_num_lit t ξ x y 0 = 2.70 * y 0 +
      0.10 * Real.cos (0.30 * t) * y 1 - 0.08 * Real.tanh (ξ 0) * y 2 +
      0.30 * Real.tanh (inner ℝ d_y_num y) * 0.80 + 0.25 * Real.tanh (x 0 + ξ 0) := by rfl
@[simp, grind =] lemma F_num_lit_apply_one (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : F_num_lit t ξ x y 1 = 0.10 * Real.cos (0.30 * t) * y 0 +
      2.68 * y 1 + 0.08 * Real.sin (ξ 1) * y 2 +
      0.30 * Real.tanh (inner ℝ d_y_num y) * (-0.45) + 0.25 * Real.tanh (x 1 + ξ 1) := by rfl
@[simp, grind =] lemma F_num_lit_apply_two (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : F_num_lit t ξ x y 2 = -0.08 * Real.tanh (ξ 0) * y 0 +
      0.08 * Real.sin (ξ 1) * y 1 + 2.72 * y 2 +
      0.30 * Real.tanh (inner ℝ d_y_num y) * 0.35 + 0.22 * Real.tanh (x 2 + ξ 0 - ξ 1) := by rfl

/-- Clamped Section 5 second-stage operator $F(t, \xi, \mathbf{x}, \mathbf{y})$ matching
`F_num_lit` on `YBar_num` and globally Lipschitz in $(\xi, \mathbf{x}, \mathbf{y})$. -/
noncomputable def F_num (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s := 0.30 * Real.tanh (inner ℝ d_y_num y)
  WithLp.toLp 2
    ![2.70 * y 0 + 0.10 * Real.cos (0.30 * t) * y 1 - 0.08 * Real.tanh (ξ 0) * clamp2 (y 2) +
        s * 0.80 + 0.25 * Real.tanh (x 0 + ξ 0),
      0.10 * Real.cos (0.30 * t) * y 0 + 2.68 * y 1 + 0.08 * Real.sin (ξ 1) * clamp2 (y 2) +
        s * (-0.45) + 0.25 * Real.tanh (x 1 + ξ 1),
      -0.08 * Real.tanh (ξ 0) * clamp2 (y 0) + 0.08 * Real.sin (ξ 1) * clamp2 (y 1) + 2.72 * y 2 +
        s * 0.35 + 0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)]
lemma F_num_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3)) :
    F_num t ξ x y = let s := 0.30 * Real.tanh (inner ℝ d_y_num y); WithLp.toLp 2
      ![2.70 * y 0 + 0.10 * Real.cos (0.30 * t) * y 1 - 0.08 * Real.tanh (ξ 0) * clamp2 (y 2) +
          s * 0.80 + 0.25 * Real.tanh (x 0 + ξ 0),
        0.10 * Real.cos (0.30 * t) * y 0 + 2.68 * y 1 + 0.08 * Real.sin (ξ 1) * clamp2 (y 2) +
          s * (-0.45) + 0.25 * Real.tanh (x 1 + ξ 1),
        -0.08 * Real.tanh (ξ 0) * clamp2 (y 0) + 0.08 * Real.sin (ξ 1) * clamp2 (y 1) +
          2.72 * y 2 + s * 0.35 + 0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)] := by rfl
@[simp, grind =] lemma F_num_apply_zero (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : F_num t ξ x y 0 = 2.70 * y 0 +
      0.10 * Real.cos (0.30 * t) * y 1 - 0.08 * Real.tanh (ξ 0) * clamp2 (y 2) +
      0.30 * Real.tanh (inner ℝ d_y_num y) * 0.80 + 0.25 * Real.tanh (x 0 + ξ 0) := by rfl
@[simp, grind =] lemma F_num_apply_one (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : F_num t ξ x y 1 = 0.10 * Real.cos (0.30 * t) * y 0 +
      2.68 * y 1 + 0.08 * Real.sin (ξ 1) * clamp2 (y 2) +
      0.30 * Real.tanh (inner ℝ d_y_num y) * (-0.45) + 0.25 * Real.tanh (x 1 + ξ 1) := by rfl
@[simp, grind =] lemma F_num_apply_two (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : F_num t ξ x y 2 = -0.08 * Real.tanh (ξ 0) * clamp2 (y 0) +
      0.08 * Real.sin (ξ 1) * clamp2 (y 1) + 2.72 * y 2 +
      0.30 * Real.tanh (inner ℝ d_y_num y) * 0.35 + 0.22 * Real.tanh (x 2 + ξ 0 - ξ 1) := by rfl

/-- Literal Section 5 history-dependent operator $R_{\mathrm{lit}}(s, \xi, \mathbf{x}, \mathbf{y})$.
-/
noncomputable def R_num_lit (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let u := 0.12 * Real.tanh (inner ℝ d_y_num y)
  WithLp.toLp 2
    ![0.60 * y 0 + 0.03 * Real.sin (0.25 * s) * y 1 - 0.03 * Real.tanh (ξ 0) * y 2 + u * 0.80 +
        (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0)),
      0.03 * Real.sin (0.25 * s) * y 0 + 0.62 * y 1 + 0.03 * Real.cos (ξ 1) * y 2 + u * (-0.45) +
        (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1)),
      -0.03 * Real.tanh (ξ 0) * y 0 + 0.03 * Real.cos (ξ 1) * y 1 + 0.61 * y 2 + u * 0.35 +
        (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1))]
lemma R_num_lit_def (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3)) :
    R_num_lit s ξ x y = let u := 0.12 * Real.tanh (inner ℝ d_y_num y); WithLp.toLp 2
      ![0.60 * y 0 + 0.03 * Real.sin (0.25 * s) * y 1 - 0.03 * Real.tanh (ξ 0) * y 2 + u * 0.80 +
          (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0)),
        0.03 * Real.sin (0.25 * s) * y 0 + 0.62 * y 1 + 0.03 * Real.cos (ξ 1) * y 2 +
          u * (-0.45) + (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1)),
        -0.03 * Real.tanh (ξ 0) * y 0 + 0.03 * Real.cos (ξ 1) * y 1 + 0.61 * y 2 + u * 0.35 +
          (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1))] := by rfl
@[simp, grind =] lemma R_num_lit_apply_zero (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : R_num_lit s ξ x y 0 = 0.60 * y 0 +
      0.03 * Real.sin (0.25 * s) * y 1 - 0.03 * Real.tanh (ξ 0) * y 2 +
      0.12 * Real.tanh (inner ℝ d_y_num y) * 0.80 +
      (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0)) := by rfl
@[simp, grind =] lemma R_num_lit_apply_one (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : R_num_lit s ξ x y 1 = 0.03 * Real.sin (0.25 * s) * y 0 +
      0.62 * y 1 + 0.03 * Real.cos (ξ 1) * y 2 + 0.12 * Real.tanh (inner ℝ d_y_num y) * (-0.45) +
      (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1)) := by rfl
@[simp, grind =] lemma R_num_lit_apply_two (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : R_num_lit s ξ x y 2 = -0.03 * Real.tanh (ξ 0) * y 0 +
      0.03 * Real.cos (ξ 1) * y 1 + 0.61 * y 2 + 0.12 * Real.tanh (inner ℝ d_y_num y) * 0.35 +
      (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1)) := by rfl

/-- Clamped Section 5 history-dependent operator $R(s, \xi, \mathbf{x}, \mathbf{y})$ matching
`R_num_lit` on `YBar_num` and satisfying global `HasAssumptionA1`. -/
noncomputable def R_num (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let u := 0.12 * Real.tanh (inner ℝ d_y_num y)
  WithLp.toLp 2
    ![0.60 * y 0 + 0.03 * Real.sin (0.25 * s) * y 1 - 0.03 * Real.tanh (ξ 0) * clamp2 (y 2) +
        u * 0.80 + (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0)),
      0.03 * Real.sin (0.25 * s) * y 0 + 0.62 * y 1 + 0.03 * Real.cos (ξ 1) * clamp2 (y 2) +
        u * (-0.45) + (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1)),
      -0.03 * Real.tanh (ξ 0) * clamp2 (y 0) + 0.03 * Real.cos (ξ 1) * clamp2 (y 1) +
        0.61 * y 2 + u * 0.35 + (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1))]
lemma R_num_def (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3)) :
    R_num s ξ x y = let u := 0.12 * Real.tanh (inner ℝ d_y_num y); WithLp.toLp 2
      ![0.60 * y 0 + 0.03 * Real.sin (0.25 * s) * y 1 - 0.03 * Real.tanh (ξ 0) * clamp2 (y 2) +
          u * 0.80 + (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0)),
        0.03 * Real.sin (0.25 * s) * y 0 + 0.62 * y 1 + 0.03 * Real.cos (ξ 1) * clamp2 (y 2) +
          u * (-0.45) + (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1)),
        -0.03 * Real.tanh (ξ 0) * clamp2 (y 0) + 0.03 * Real.cos (ξ 1) * clamp2 (y 1) +
          0.61 * y 2 + u * 0.35 + (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1))] :=
  by rfl
@[simp, grind =] lemma R_num_apply_zero (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : R_num s ξ x y 0 = 0.60 * y 0 +
      0.03 * Real.sin (0.25 * s) * y 1 - 0.03 * Real.tanh (ξ 0) * clamp2 (y 2) +
      0.12 * Real.tanh (inner ℝ d_y_num y) * 0.80 +
      (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0)) := by rfl
@[simp, grind =] lemma R_num_apply_one (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : R_num s ξ x y 1 = 0.03 * Real.sin (0.25 * s) * y 0 +
      0.62 * y 1 + 0.03 * Real.cos (ξ 1) * clamp2 (y 2) +
      0.12 * Real.tanh (inner ℝ d_y_num y) * (-0.45) +
      (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1)) := by rfl
@[simp, grind =] lemma R_num_apply_two (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : R_num s ξ x y 2 =
      -0.03 * Real.tanh (ξ 0) * clamp2 (y 0) + 0.03 * Real.cos (ξ 1) * clamp2 (y 1) +
      0.61 * y 2 + 0.12 * Real.tanh (inner ℝ d_y_num y) * 0.35 +
      (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1)) := by rfl

/-- `F_num` agrees identically with the literal formula `F_num_lit` for all `y ∈ YBar_num`. -/
theorem F_num_eq_lit_on_YBar (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ YBar_num) :
    F_num t ξ x y = F_num_lit t ξ x y := by
  rw [F_num_def, F_num_lit_def]
  simp only [clamp2_eq_self (hy 0), clamp2_eq_self (hy 1), clamp2_eq_self (hy 2)]

/-- `R_num` agrees identically with the literal formula `R_num_lit` for all `y ∈ YBar_num`. -/
theorem R_num_eq_lit_on_YBar (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ YBar_num) :
    R_num s ξ x y = R_num_lit s ξ x y := by
  rw [R_num_def, R_num_lit_def]
  simp only [clamp2_eq_self (hy 0), clamp2_eq_self (hy 1), clamp2_eq_self (hy 2)]

/-- Every second-stage variational inequality over `Y_num t (γ t)` has identical solutions under
the clamped operators `(R_num, F_num)` and the literal operators `(R_num_lit, F_num_lit)`. -/
theorem isSecondStageVISol_num_iff_lit (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) :
    IsSecondStageVISol R_num F_num Y_num t γ x y ↔
      IsSecondStageVISol R_num_lit F_num_lit Y_num t γ x y := by
  have hYsub : Y_num t (γ t) ⊆ YBar_num := by
    have h0 := (isAdmissibleResponseSet_iff.mp isAdmissibleResponseSet_Y_num).2.2
      0 ⟨le_rfl, by norm_num⟩ (γ t) trivial
    simpa [Y_num, center_num] using h0.2.2.2
  rw [isSecondStageVISol_iff, isSecondStageVISol_iff]
  refine and_congr_right fun hy ↦ ?_
  have hyB : y ∈ YBar_num := hYsub hy
  have hop : secondStageOp R_num F_num t γ x y = secondStageOp R_num_lit F_num_lit t γ x y := by
    rw [secondStageOp_def, secondStageOp_def, F_num_eq_lit_on_YBar t (γ t) x hyB]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ R_num_eq_lit_on_YBar s (γ s) x hyB
  rw [hop]

private noncomputable def op3 (a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β : ℝ) (φ : ℝ → ℝ) (b₀ b₁ b₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s := β * Real.tanh (inner ℝ d_y_num y)
  WithLp.toLp 2 ![a₀ * y 0 + d₀₁ * y 1 + c₀₂ * φ (y 2) + s * 0.80 + b₀,
    d₀₁ * y 0 + a₁ * y 1 + c₁₂ * φ (y 2) + s * (-0.45) + b₁,
    c₀₂ * φ (y 0) + c₁₂ * φ (y 1) + a₂ * y 2 + s * 0.35 + b₂]
@[simp] private lemma op3_apply_zero (a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β : ℝ) (φ : ℝ → ℝ)
    (b₀ b₁ b₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : op3 a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β φ b₀ b₁ b₂ y 0 =
      a₀ * y 0 + d₀₁ * y 1 + c₀₂ * φ (y 2) + β * Real.tanh (inner ℝ d_y_num y) * 0.80 + b₀ := rfl
@[simp] private lemma op3_apply_one (a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β : ℝ) (φ : ℝ → ℝ)
    (b₀ b₁ b₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : op3 a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β φ b₀ b₁ b₂ y 1 =
      d₀₁ * y 0 + a₁ * y 1 + c₁₂ * φ (y 2) + β * Real.tanh (inner ℝ d_y_num y) * (-0.45) + b₁ := rfl
@[simp] private lemma op3_apply_two (a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β : ℝ) (φ : ℝ → ℝ)
    (b₀ b₁ b₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : op3 a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β φ b₀ b₁ b₂ y 2 =
      c₀₂ * φ (y 0) + c₁₂ * φ (y 1) + a₂ * y 2 +
        β * Real.tanh (inner ℝ d_y_num y) * 0.35 + b₂ := rfl

private lemma F_num_eq_op3 (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3)) :
    F_num t ξ x y = op3 2.70 2.68 2.72 (0.10 * Real.cos (0.30 * t)) (-(0.08 * Real.tanh (ξ 0)))
      (0.08 * Real.sin (ξ 1)) 0.30 clamp2 (0.25 * Real.tanh (x 0 + ξ 0))
      (0.25 * Real.tanh (x 1 + ξ 1)) (0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)) y := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma F_num_lit_eq_op3 (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : F_num_lit t ξ x y =
      op3 2.70 2.68 2.72 (0.10 * Real.cos (0.30 * t)) (-(0.08 * Real.tanh (ξ 0)))
        (0.08 * Real.sin (ξ 1)) 0.30 id (0.25 * Real.tanh (x 0 + ξ 0))
        (0.25 * Real.tanh (x 1 + ξ 1)) (0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)) y := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma R_num_eq_op3 (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3)) :
    R_num s ξ x y = op3 0.60 0.62 0.61 (0.03 * Real.sin (0.25 * s)) (-(0.03 * Real.tanh (ξ 0)))
      (0.03 * Real.cos (ξ 1)) 0.12 clamp2 (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0))
      (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1))
      (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1)) y := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma R_num_lit_eq_op3 (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : R_num_lit s ξ x y =
      op3 0.60 0.62 0.61 (0.03 * Real.sin (0.25 * s)) (-(0.03 * Real.tanh (ξ 0)))
        (0.03 * Real.cos (ξ 1)) 0.12 id (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0))
        (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1))
        (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1)) y := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma op3_coord0_diff_gt {a₀ a₁ a₂ d c c₁₂_1 c₁₂_2 β b₀₁ b₀₂ b₁₁ b₁₂ b₂₁ b₂₂ L : ℝ}
    (hc : 0 < c) (hb : b₀₂ ≤ b₀₁) :
    let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ξ₂ : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -(max L 0 + 1) / (c * Real.tanh 1)]
    ξ₁ ∈ Ξ_box_num ∧ ξ₂ ∈ Ξ_box_num ∧ L * ‖ξ₁ - ξ₂‖ <
      ‖op3 a₀ a₁ a₂ d (-(c * Real.tanh 1)) c₁₂_1 β id b₀₁ b₁₁ b₂₁ y -
       op3 a₀ a₁ a₂ d (-(c * Real.tanh 0)) c₁₂_2 β id b₀₂ b₁₂ b₂₂ y‖ := by
  have ht1 : 0 < Real.tanh 1 := by
    simpa only [Real.tanh_zero] using Real.tanh_strictMono (zero_lt_one' ℝ)
  let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]; let ξ₂ : EuclideanSpace ℝ (Fin 2) := 0
  let M : ℝ := -(max L 0 + 1) / (c * Real.tanh 1)
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, M]
  have hξ₁ : ξ₁ ∈ Ξ_box_num := fun i ↦ by
    fin_cases i; · exact show (1 : ℝ) ∈ Set.Icc (-3) 3 by norm_num
    · exact show (0 : ℝ) ∈ Set.Icc (-3) 3 by norm_num
  have hξ₂ : ξ₂ ∈ Ξ_box_num := fun _ ↦ by
    simp only [ξ₂, PiLp.zero_apply, Set.mem_Icc]; exact ⟨by norm_num, by norm_num⟩
  have hdist : ‖ξ₁ - ξ₂‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [ξ₁]
  refine ⟨hξ₁, hξ₂, ?_⟩; rw [hdist, mul_one]
  have h0 : (op3 a₀ a₁ a₂ d (-(c * Real.tanh 1)) c₁₂_1 β id b₀₁ b₁₁ b₂₁ y -
      op3 a₀ a₁ a₂ d (-(c * Real.tanh 0)) c₁₂_2 β id b₀₂ b₁₂ b₂₂ y) 0 =
      (max L 0 + 1) + (b₀₁ - b₀₂) := by
    have hM : -(c * Real.tanh 1) * M = max L 0 + 1 := by dsimp [M]; field_simp [hc.ne', ht1.ne']
    have ey0 : y 0 = 0 := rfl; have ey1 : y 1 = 0 := rfl; have ey2 : y 2 = M := rfl
    rw [PiLp.sub_apply, op3_apply_zero, op3_apply_zero, ey0, ey1, ey2, Real.tanh_zero]
    dsimp only [id_eq]; linarith
  have hlt : L < |(op3 a₀ a₁ a₂ d (-(c * Real.tanh 1)) c₁₂_1 β id b₀₁ b₁₁ b₂₁ y -
      op3 a₀ a₁ a₂ d (-(c * Real.tanh 0)) c₁₂_2 β id b₀₂ b₁₂ b₂₂ y) 0| := by
    rw [h0, abs_of_pos (by linarith [le_max_right L 0])]; linarith [le_max_left L 0]
  exact hlt.trans_le (abs_apply_le_norm _ 0)

/-- `F_num_lit` fails global Lipschitz continuity in `ξ` uniformly over `y ∈ ℝ^3`, even on
`Ξ_box_num` at `t = 0`, `x = 0`. -/
theorem not_global_lipschitz_F_num_lit (L : ℝ) :
    ∃ ξ₁ ∈ Ξ_box_num, ∃ ξ₂ ∈ Ξ_box_num, ∃ y : EuclideanSpace ℝ (Fin 3),
      L * ‖ξ₁ - ξ₂‖ < ‖F_num_lit 0 ξ₁ 0 y - F_num_lit 0 ξ₂ 0 y‖ := by
  let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]; let ξ₂ : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -(max L 0 + 1) / (0.08 * Real.tanh 1)]
  have e₁ : ξ₁ 0 = 1 := rfl; have e₂ : ξ₂ 0 = 0 := rfl
  have e0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
  have hb : (0.25 : ℝ) * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 0 + ξ₂ 0) ≤
      0.25 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 0 + ξ₁ 0) := by
    rw [e0, e₁, e₂, zero_add, zero_add]
    exact mul_le_mul_of_nonneg_left (Real.tanh_strictMono.monotone zero_le_one) (by norm_num)
  obtain ⟨hξ₁, hξ₂, hlt⟩ := op3_coord0_diff_gt (a₀ := 2.70) (a₁ := 2.68) (a₂ := 2.72)
    (d := 0.10 * Real.cos (0.30 * 0)) (c := 0.08) (c₁₂_1 := 0.08 * Real.sin (ξ₁ 1))
    (c₁₂_2 := 0.08 * Real.sin (ξ₂ 1)) (β := 0.30)
    (b₁₁ := 0.25 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 1 + ξ₁ 1))
    (b₁₂ := 0.25 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 1 + ξ₂ 1))
    (b₂₁ := 0.22 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 2 + ξ₁ 0 - ξ₁ 1))
    (b₂₂ := 0.22 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 2 + ξ₂ 0 - ξ₂ 1)) (L := L)
    (by norm_num) hb
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, y, ?_⟩
  rw [F_num_lit_eq_op3, F_num_lit_eq_op3]; simpa only [e₁, e₂] using hlt

/-- `F_num_lit` cannot satisfy `HasAssumptionA2` on any domain containing `Ξ_box_num`. -/
theorem not_hasAssumptionA2_F_num_lit {Ξ : Set (EuclideanSpace ℝ (Fin 2))} (hΞ : Ξ_box_num ⊆ Ξ)
    (ℓF : ℝ → ℝ) (mF : ℝ) : ¬ HasAssumptionA2 12 Ξ F_num_lit ℓF mF := by
  intro hA2; obtain ⟨_, _, _, _, hlip, _⟩ := hasAssumptionA2_iff.mp hA2
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, y, hlt⟩ := not_global_lipschitz_F_num_lit (ℓF 0)
  have h := hlip 0 ⟨le_rfl, by norm_num⟩ ξ₁ (hΞ hξ₁) ξ₂ (hΞ hξ₂) 0 0 y y
  simp only [sub_self, norm_zero, add_zero] at h; linarith

/-- `R_num_lit` fails global Lipschitz continuity in `ξ` uniformly over `y ∈ ℝ^3`, even on
`Ξ_box_num` at `s = 0`, `x = 0`. -/
theorem not_global_lipschitz_R_num_lit (L : ℝ) :
    ∃ ξ₁ ∈ Ξ_box_num, ∃ ξ₂ ∈ Ξ_box_num, ∃ y : EuclideanSpace ℝ (Fin 3),
      L * ‖ξ₁ - ξ₂‖ < ‖R_num_lit 0 ξ₁ 0 y - R_num_lit 0 ξ₂ 0 y‖ := by
  let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]; let ξ₂ : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -(max L 0 + 1) / (0.03 * Real.tanh 1)]
  have e₁ : ξ₁ 0 = 1 := rfl; have e₂ : ξ₂ 0 = 0 := rfl
  have hb : 0.14 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 0) + 0.14 * Real.tanh (ξ₂ 0) ≤
      0.14 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 0) + 0.14 * Real.tanh (ξ₁ 0) := by
    rw [e₁, e₂]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.tanh_strictMono.monotone zero_le_one) (by norm_num))
  obtain ⟨hξ₁, hξ₂, hlt⟩ := op3_coord0_diff_gt (a₀ := 0.60) (a₁ := 0.62) (a₂ := 0.61)
    (d := 0.03 * Real.sin (0.25 * 0)) (c := 0.03) (c₁₂_1 := 0.03 * Real.cos (ξ₁ 1))
    (c₁₂_2 := 0.03 * Real.cos (ξ₂ 1)) (β := 0.12)
    (b₁₁ := 0.14 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 1) + 0.14 * Real.tanh (ξ₁ 1))
    (b₁₂ := 0.14 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 1) + 0.14 * Real.tanh (ξ₂ 1))
    (b₂₁ := 0.12 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 2) + 0.12 * Real.tanh (ξ₁ 0 - ξ₁ 1))
    (b₂₂ := 0.12 * Real.tanh ((0 : EuclideanSpace ℝ (Fin 3)) 2) + 0.12 * Real.tanh (ξ₂ 0 - ξ₂ 1))
    (L := L) (by norm_num) hb
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, y, ?_⟩
  rw [R_num_lit_eq_op3, R_num_lit_eq_op3]; simpa only [e₁, e₂] using hlt

/-- `R_num_lit` cannot satisfy `HasAssumptionA1` on any domain containing `Ξ_box_num`. -/
theorem not_hasAssumptionA1_R_num_lit {Ξ : Set (EuclideanSpace ℝ (Fin 2))} (hΞ : Ξ_box_num ⊆ Ξ)
    (YBar : Set (EuclideanSpace ℝ (Fin 3))) (ℓR : ℝ → ℝ) :
    ¬ HasAssumptionA1 12 Ξ YBar R_num_lit ℓR := by
  intro hA1; obtain ⟨_, _, _, _, _, hlip⟩ := hasAssumptionA1_iff.mp hA1
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, y, hlt⟩ := not_global_lipschitz_R_num_lit (ℓR 0)
  have h := hlip 0 ⟨le_rfl, by norm_num⟩ ξ₁ (hΞ hξ₁) ξ₂ (hΞ hξ₂) 0 0 y y
  simp only [sub_self, norm_zero, add_zero] at h; linarith

private lemma quad3_lower_bound
    {a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ t_term m r₀₁ r₀₂ r₁₂ u₀ u₁ u₂ v₀ v₁ v₂ : ℝ}
    (ht : 0 ≤ t_term * (0.80 * u₀ - 0.45 * u₁ + 0.35 * u₂))
    (hr₀₁ : 0 ≤ r₀₁) (hr₀₂ : 0 ≤ r₀₂) (hr₁₂ : 0 ≤ r₁₂)
    (hd : |d₀₁| ≤ r₀₁) (hc₀ : |c₀₂| ≤ r₀₂) (hc₁ : |c₁₂| ≤ r₁₂)
    (hv₀ : |v₀| ≤ |u₀|) (hv₁ : |v₁| ≤ |u₁|) (hv₂ : |v₂| ≤ |u₂|)
    (hm₀ : m ≤ a₀ - r₀₁ - r₀₂) (hm₁ : m ≤ a₁ - r₀₁ - r₁₂) (hm₂ : m ≤ a₂ - r₀₂ - r₁₂) :
    m * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) ≤ (a₀ * u₀ + d₀₁ * u₁ + c₀₂ * v₂ + t_term * 0.80) * u₀ +
      (d₀₁ * u₀ + a₁ * u₁ + c₁₂ * v₂ + t_term * (-0.45)) * u₁ +
      (c₀₂ * v₀ + c₁₂ * v₁ + a₂ * u₂ + t_term * 0.35) * u₂ := by
  have hpair {c r u v x y : ℝ} (hr : 0 ≤ r) (hc : |c| ≤ r) (hx : |x| ≤ |u|) (hy : |y| ≤ |v|) :
      |c * (y * u + x * v)| ≤ r * (u ^ 2 + v ^ 2) := calc
    |c * (y * u + x * v)| = |c| * |y * u + x * v| := abs_mul _ _
    _ ≤ r * (|y| * |u| + |x| * |v|) :=
        mul_le_mul hc ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) (abs_nonneg _) hr
    _ ≤ r * (|v| * |u| + |u| * |v|) := by gcongr
    _ ≤ r * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]) hr
  have h01 := hpair hr₀₁ hd (le_rfl : |u₀| ≤ |u₀|) (le_rfl : |u₁| ≤ |u₁|)
  have h02 := hpair hr₀₂ hc₀ hv₀ hv₂; have h12 := hpair hr₁₂ hc₁ hv₁ hv₂
  rw [show (a₀ * u₀ + d₀₁ * u₁ + c₀₂ * v₂ + t_term * 0.80) * u₀ +
      (d₀₁ * u₀ + a₁ * u₁ + c₁₂ * v₂ + t_term * (-0.45)) * u₁ +
      (c₀₂ * v₀ + c₁₂ * v₁ + a₂ * u₂ + t_term * 0.35) * u₂ =
      (a₀ - r₀₁ - r₀₂) * u₀ ^ 2 + (a₁ - r₀₁ - r₁₂) * u₁ ^ 2 + (a₂ - r₀₂ - r₁₂) * u₂ ^ 2 +
      (r₀₁ * (u₀ ^ 2 + u₁ ^ 2) + d₀₁ * (u₁ * u₀ + u₀ * u₁)) +
      (r₀₂ * (u₀ ^ 2 + u₂ ^ 2) + c₀₂ * (v₂ * u₀ + v₀ * u₂)) +
      (r₁₂ * (u₁ ^ 2 + u₂ ^ 2) + c₁₂ * (v₂ * u₁ + v₁ * u₂)) +
      t_term * (0.80 * u₀ - 0.45 * u₁ + 0.35 * u₂) by ring]
  linarith [mul_le_mul_of_nonneg_right hm₀ (sq_nonneg u₀),
    mul_le_mul_of_nonneg_right hm₁ (sq_nonneg u₁), mul_le_mul_of_nonneg_right hm₂ (sq_nonneg u₂),
    (abs_le.mp h01).1, (abs_le.mp h02).1, (abs_le.mp h12).1, ht]

private lemma op3_inner_ge
    {a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β m r₀₁ r₀₂ r₁₂ b₀ b₁ b₂ : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hr₀₁ : 0 ≤ r₀₁) (hr₀₂ : 0 ≤ r₀₂) (hr₁₂ : 0 ≤ r₁₂)
    (hd : |d₀₁| ≤ r₀₁) (hc₀ : |c₀₂| ≤ r₀₂) (hc₁ : |c₁₂| ≤ r₁₂)
    (hφ : ∀ a b, |φ a - φ b| ≤ |a - b|)
    (hm₀ : m ≤ a₀ - r₀₁ - r₀₂) (hm₁ : m ≤ a₁ - r₀₁ - r₁₂) (hm₂ : m ≤ a₂ - r₀₂ - r₁₂)
    (y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    m * ‖y₁ - y₂‖ ^ 2 ≤ inner ℝ (op3 a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β φ b₀ b₁ b₂ y₁ -
      op3 a₀ a₁ a₂ d₀₁ c₀₂ c₁₂ β φ b₀ b₁ b₂ y₂) (y₁ - y₂) := by
  have hu_sq : ‖y₁ - y₂‖ ^ 2 = (y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2 + (y₁ 2 - y₂ 2) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have htanh : 0 ≤ β * (Real.tanh (inner ℝ d_y_num y₁) - Real.tanh (inner ℝ d_y_num y₂)) *
      (0.80 * (y₁ 0 - y₂ 0) - 0.45 * (y₁ 1 - y₂ 1) + 0.35 * (y₁ 2 - y₂ 2)) := by
    rw [show 0.80 * (y₁ 0 - y₂ 0) - 0.45 * (y₁ 1 - y₂ 1) + 0.35 * (y₁ 2 - y₂ 2) =
        inner ℝ d_y_num y₁ - inner ℝ d_y_num y₂ by
      rw [inner_d_y_num_eq, inner_d_y_num_eq]; ring, mul_assoc]
    exact mul_nonneg hβ (tanh_sub_mul_nonneg _ _)
  have hq := quad3_lower_bound htanh hr₀₁ hr₀₂ hr₁₂ hd hc₀ hc₁ (hφ (y₁ 0) (y₂ 0))
    (hφ (y₁ 1) (y₂ 1)) (hφ (y₁ 2) (y₂ 2)) hm₀ hm₁ hm₂
  rw [hu_sq]; refine hq.trans_eq ?_; symm; rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    op3_apply_zero, op3_apply_one, op3_apply_two]; ring

private lemma op3_F_inner_ge (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3))
    {φ : ℝ → ℝ} (hφ : ∀ a b, |φ a - φ b| ≤ |a - b|) (y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    2 * ‖y₁ - y₂‖ ^ 2 ≤ inner ℝ (op3 2.70 2.68 2.72 (0.10 * Real.cos (0.30 * t))
      (-(0.08 * Real.tanh (ξ 0))) (0.08 * Real.sin (ξ 1)) 0.30 φ (0.25 * Real.tanh (x 0 + ξ 0))
      (0.25 * Real.tanh (x 1 + ξ 1)) (0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)) y₁ -
      op3 2.70 2.68 2.72 (0.10 * Real.cos (0.30 * t)) (-(0.08 * Real.tanh (ξ 0)))
      (0.08 * Real.sin (ξ 1)) 0.30 φ (0.25 * Real.tanh (x 0 + ξ 0))
      (0.25 * Real.tanh (x 1 + ξ 1)) (0.22 * Real.tanh (x 2 + ξ 0 - ξ 1)) y₂) (y₁ - y₂) :=
  op3_inner_ge (r₀₁ := 0.10) (r₀₂ := 0.08) (r₁₂ := 0.08) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (abs_mul_le_self 0.10 (by norm_num) (Real.abs_cos_le_one _))
    ((abs_neg _).trans_le (abs_mul_le_self 0.08 (by norm_num) (Real.abs_tanh_lt_one _).le))
    (abs_mul_le_self 0.08 (by norm_num) (Real.abs_sin_le_one _)) hφ
    (by norm_num) (by norm_num) (by norm_num) y₁ y₂

private lemma op3_R_inner_ge (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3))
    {φ : ℝ → ℝ} (hφ : ∀ a b, |φ a - φ b| ≤ |a - b|) (y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ inner ℝ (op3 0.60 0.62 0.61 (0.03 * Real.sin (0.25 * s)) (-(0.03 * Real.tanh (ξ 0)))
      (0.03 * Real.cos (ξ 1)) 0.12 φ (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0))
      (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1))
      (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1)) y₁ -
      op3 0.60 0.62 0.61 (0.03 * Real.sin (0.25 * s)) (-(0.03 * Real.tanh (ξ 0)))
      (0.03 * Real.cos (ξ 1)) 0.12 φ (0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0))
      (0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1))
      (0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1)) y₂) (y₁ - y₂) := by
  rw [← zero_mul (‖y₁ - y₂‖ ^ 2)]
  exact op3_inner_ge (r₀₁ := 0.03) (r₀₂ := 0.03) (r₁₂ := 0.03) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (abs_mul_le_self 0.03 (by norm_num) (Real.abs_sin_le_one _))
    ((abs_neg _).trans_le (abs_mul_le_self 0.03 (by norm_num) (Real.abs_tanh_lt_one _).le))
    (abs_mul_le_self 0.03 (by norm_num) (Real.abs_cos_le_one _)) hφ
    (by norm_num) (by norm_num) (by norm_num) y₁ y₂

/-- `F_num` is `2`-strongly monotone in `y` on all of `ℝ^3`. -/
theorem isStronglyMonotoneOperatorOn_F_num (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 2 (fun y ↦ F_num t ξ x y) := fun y₁ _ y₂ _ ↦
  by simp_rw [F_num_eq_op3]; exact op3_F_inner_ge t ξ x abs_clamp2_sub_clamp2_le y₁ y₂

/-- Literal `F_num_lit` is also `2`-strongly monotone in `y` on all of `ℝ^3`. -/
theorem isStronglyMonotoneOperatorOn_F_num_lit (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 2 (fun y ↦ F_num_lit t ξ x y) :=
  fun y₁ _ y₂ _ ↦ by simp_rw [F_num_lit_eq_op3]; exact op3_F_inner_ge t ξ x (fun _ _ ↦ le_rfl) y₁ y₂

/-- `R_num` is monotone in `y` on all of `ℝ^3`. -/
theorem isMonotoneOperatorOn_R_num (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (fun y ↦ R_num s ξ x y) := fun y₁ _ y₂ _ ↦ by
  simp_rw [R_num_eq_op3]; exact op3_R_inner_ge s ξ x abs_clamp2_sub_clamp2_le y₁ y₂

/-- Literal `R_num_lit` is also monotone in `y` on all of `ℝ^3`. -/
theorem isMonotoneOperatorOn_R_num_lit (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    GameTheory.IsMonotoneOperatorOn Set.univ (fun y ↦ R_num_lit s ξ x y) := fun y₁ _ y₂ _ ↦ by
  simp_rw [R_num_lit_eq_op3]; exact op3_R_inner_ge s ξ x (fun _ _ ↦ le_rfl) y₁ y₂

private lemma continuous_op3 {Q : Type*} [TopologicalSpace Q] {a₀ a₁ a₂ β : ℝ}
    {d c₀ c₁ b₀ b₁ b₂ : Q → ℝ} {φ : ℝ → ℝ} {y : Q → EuclideanSpace ℝ (Fin 3)}
    (hd : Continuous d) (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hb₀ : Continuous b₀)
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) (hφ : Continuous φ) (hy : Continuous y) :
    Continuous (fun p : Q ↦ op3 a₀ a₁ a₂ (d p) (c₀ p) (c₁ p) β φ (b₀ p) (b₁ p) (b₂ p) (y p)) := by
  have hs : Continuous (fun p : Q ↦ β * Real.tanh (inner ℝ d_y_num (y p))) :=
    continuous_const.mul (Real.continuous_tanh.comp (continuous_const.inner hy))
  have hyi (j : Fin 3) : Continuous (fun p : Q ↦ y p j) := (PiLp.continuous_apply 2 _ j).comp hy
  rw [show (fun p : Q ↦ op3 a₀ a₁ a₂ (d p) (c₀ p) (c₁ p) β φ (b₀ p) (b₁ p) (b₂ p) (y p)) =
      fun p : Q ↦ WithLp.toLp 2
        ![op3 a₀ a₁ a₂ (d p) (c₀ p) (c₁ p) β φ (b₀ p) (b₁ p) (b₂ p) (y p) 0,
          op3 a₀ a₁ a₂ (d p) (c₀ p) (c₁ p) β φ (b₀ p) (b₁ p) (b₂ p) (y p) 1,
          op3 a₀ a₁ a₂ (d p) (c₀ p) (c₁ p) β φ (b₀ p) (b₁ p) (b₂ p) (y p) 2] from by
    ext p i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simp only [op3_apply_zero]; exact ((((continuous_const.mul (hyi 0)).add (hd.mul (hyi 1))).add
      (hc₀.mul (hφ.comp (hyi 2)))).add (hs.mul continuous_const)).add hb₀
  · simp only [op3_apply_one]; exact ((((hd.mul (hyi 0)).add (continuous_const.mul (hyi 1))).add
      (hc₁.mul (hφ.comp (hyi 2)))).add (hs.mul continuous_const)).add hb₁
  · simp only [op3_apply_two]; exact ((((hc₀.mul (hφ.comp (hyi 0))).add
      (hc₁.mul (hφ.comp (hyi 1)))).add (continuous_const.mul (hyi 2))).add
      (hs.mul continuous_const)).add hb₂

private lemma continuous_F_num : Continuous
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) ↦ F_num p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Q := ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  simp_rw [F_num_eq_op3]
  have hξ (j : Fin 2) : Continuous (fun p : Q ↦ p.2.1 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
  have hx (j : Fin 3) : Continuous (fun p : Q ↦ p.2.2.1 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact continuous_op3
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))
    (continuous_const.mul (Real.continuous_tanh.comp (hξ 0))).neg
    (continuous_const.mul (Real.continuous_sin.comp (hξ 1)))
    (continuous_const.mul (Real.continuous_tanh.comp ((hx 0).add (hξ 0))))
    (continuous_const.mul (Real.continuous_tanh.comp ((hx 1).add (hξ 1))))
    (continuous_const.mul (Real.continuous_tanh.comp (((hx 2).add (hξ 0)).sub (hξ 1))))
    continuous_clamp2 (continuous_snd.comp (continuous_snd.comp continuous_snd))

private lemma continuous_R_num : Continuous
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) ↦ R_num p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Q := ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  simp_rw [R_num_eq_op3]
  have hξ (j : Fin 2) : Continuous (fun p : Q ↦ p.2.1 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
  have hx (j : Fin 3) : Continuous (fun p : Q ↦ p.2.2.1 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  exact continuous_op3
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst)))
    (continuous_const.mul (Real.continuous_tanh.comp (hξ 0))).neg
    (continuous_const.mul (Real.continuous_cos.comp (hξ 1)))
    ((continuous_const.mul (Real.continuous_tanh.comp (hx 0))).add
      (continuous_const.mul (Real.continuous_tanh.comp (hξ 0))))
    ((continuous_const.mul (Real.continuous_tanh.comp (hx 1))).add
      (continuous_const.mul (Real.continuous_tanh.comp (hξ 1))))
    ((continuous_const.mul (Real.continuous_tanh.comp (hx 2))).add
      (continuous_const.mul (Real.continuous_tanh.comp ((hξ 0).sub (hξ 1)))))
    continuous_clamp2 (continuous_snd.comp (continuous_snd.comp continuous_snd))

private lemma op3_sub_norm_le {a₀ a₁ a₂ D d dM c₀₁ c₀₂ c₁₁ c₁₂ cM β b₀₁ b₀₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℝ}
    (hD : 0 ≤ D) (ha₀ : |a₀| ≤ D) (ha₁ : |a₁| ≤ D) (ha₂ : |a₂| ≤ D)
    (hdM : 0 ≤ dM) (hd : |d| ≤ dM) (hcM : 0 ≤ cM) (hc₀₂ : |c₀₂| ≤ cM) (hc₁₂ : |c₁₂| ≤ cM)
    (hβ : 0 ≤ β) (y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖op3 a₀ a₁ a₂ d c₀₁ c₁₁ β clamp2 b₀₁ b₁₁ b₂₁ y₁ -
        op3 a₀ a₁ a₂ d c₀₂ c₁₂ β clamp2 b₀₂ b₁₂ b₂₂ y₂‖ ≤
      (D + 2 * dM + 4 * cM + 1.60 * β) * ‖y₁ - y₂‖ +
        4 * |c₀₁ - c₀₂| + 4 * |c₁₁ - c₁₂| + |b₀₁ - b₀₂| + |b₁₁ - b₁₂| + |b₂₁ - b₂₂| := by
  let diag : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![a₀ * (y₁ 0 - y₂ 0), a₁ * (y₁ 1 - y₂ 1), a₂ * (y₁ 2 - y₂ 2)]
  let rest : EuclideanSpace ℝ (Fin 3) := (op3 a₀ a₁ a₂ d c₀₁ c₁₁ β clamp2 b₀₁ b₁₁ b₂₁ y₁ -
      op3 a₀ a₁ a₂ d c₀₂ c₁₂ β clamp2 b₀₂ b₁₂ b₂₂ y₂) - diag
  have hdiag := diag3_norm_le hD ha₀ ha₁ ha₂ (y₁ - y₂)
  let Δs := β * (Real.tanh (inner ℝ d_y_num y₁) - Real.tanh (inner ℝ d_y_num y₂))
  have hΔs : |Δs| ≤ β * ‖y₁ - y₂‖ := abs_mul_le β hβ ((abs_tanh_sub_tanh_le _ _).trans (by
    rw [← inner_sub_right]; exact (abs_real_inner_le_norm d_y_num (y₁ - y₂)).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_d_y_num_le_one)))
  have ay (i : Fin 3) := abs_sub_apply_le_norm y₁ y₂ i
  have hcc (c₁ c₂ : ℝ) (hc : |c₂| ≤ cM) (i : Fin 3) :
      |c₁ * clamp2 (y₁ i) - c₂ * clamp2 (y₂ i)| ≤ 2 * |c₁ - c₂| + cM * ‖y₁ - y₂‖ :=
    (abs_mul_clamp2_sub_le hcM hc _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ay i) hcM))
  have hdd (i : Fin 3) : |d * (y₁ i - y₂ i)| ≤ dM * ‖y₁ - y₂‖ := by
    rw [abs_mul]; exact mul_le_mul hd (ay i) (abs_nonneg _) hdM
  have hs_mul (w : ℝ) : |Δs * w| ≤ |w| * β * ‖y₁ - y₂‖ := by
    rw [abs_mul, mul_comm]; exact (mul_le_mul_of_nonneg_left hΔs (abs_nonneg w)).trans_eq (by ring)
  have hr0 : |rest 0| ≤ dM * ‖y₁ - y₂‖ + (2 * |c₀₁ - c₀₂| + cM * ‖y₁ - y₂‖) +
      0.80 * β * ‖y₁ - y₂‖ + |b₀₁ - b₀₂| := by
    rw [show rest 0 = d * (y₁ 1 - y₂ 1) + (c₀₁ * clamp2 (y₁ 2) - c₀₂ * clamp2 (y₂ 2)) +
        Δs * 0.80 + (b₀₁ - b₀₂) by
      change (op3 a₀ a₁ a₂ d c₀₁ c₁₁ β clamp2 b₀₁ b₁₁ b₂₁ y₁ 0 -
        op3 a₀ a₁ a₂ d c₀₂ c₁₂ β clamp2 b₀₂ b₁₂ b₂₂ y₂ 0) - a₀ * (y₁ 0 - y₂ 0) = _
      rw [op3_apply_zero, op3_apply_zero]; ring]
    exact (abs_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add (hdd 1)
      (hcc c₀₁ c₀₂ hc₀₂ 2)) ((hs_mul 0.80).trans_eq (by rw [abs_of_nonneg (by norm_num)]))) le_rfl)
  have hr1 : |rest 1| ≤ dM * ‖y₁ - y₂‖ + (2 * |c₁₁ - c₁₂| + cM * ‖y₁ - y₂‖) +
      0.45 * β * ‖y₁ - y₂‖ + |b₁₁ - b₁₂| := by
    rw [show rest 1 = d * (y₁ 0 - y₂ 0) + (c₁₁ * clamp2 (y₁ 2) - c₁₂ * clamp2 (y₂ 2)) +
        Δs * (-0.45) + (b₁₁ - b₁₂) by
      change (op3 a₀ a₁ a₂ d c₀₁ c₁₁ β clamp2 b₀₁ b₁₁ b₂₁ y₁ 1 -
        op3 a₀ a₁ a₂ d c₀₂ c₁₂ β clamp2 b₀₂ b₁₂ b₂₂ y₂ 1) - a₁ * (y₁ 1 - y₂ 1) = _
      rw [op3_apply_one, op3_apply_one]; ring]
    exact (abs_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add (hdd 0)
      (hcc c₁₁ c₁₂ hc₁₂ 2)) ((hs_mul (-0.45)).trans_eq
        (by rw [abs_neg, abs_of_nonneg (by norm_num)]))) le_rfl)
  have hr2 : |rest 2| ≤ (2 * |c₀₁ - c₀₂| + cM * ‖y₁ - y₂‖) +
      (2 * |c₁₁ - c₁₂| + cM * ‖y₁ - y₂‖) + 0.35 * β * ‖y₁ - y₂‖ + |b₂₁ - b₂₂| := by
    rw [show rest 2 = (c₀₁ * clamp2 (y₁ 0) - c₀₂ * clamp2 (y₂ 0)) +
        (c₁₁ * clamp2 (y₁ 1) - c₁₂ * clamp2 (y₂ 1)) + Δs * 0.35 + (b₂₁ - b₂₂) by
      change (op3 a₀ a₁ a₂ d c₀₁ c₁₁ β clamp2 b₀₁ b₁₁ b₂₁ y₁ 2 -
        op3 a₀ a₁ a₂ d c₀₂ c₁₂ β clamp2 b₀₂ b₁₂ b₂₂ y₂ 2) - a₂ * (y₁ 2 - y₂ 2) = _
      rw [op3_apply_two, op3_apply_two]; ring]
    exact (abs_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add (hcc c₀₁ c₀₂ hc₀₂ 0)
      (hcc c₁₁ c₁₂ hc₁₂ 1)) ((hs_mul 0.35).trans_eq (by rw [abs_of_nonneg (by norm_num)]))) le_rfl)
  rw [show op3 a₀ a₁ a₂ d c₀₁ c₁₁ β clamp2 b₀₁ b₁₁ b₂₁ y₁ -
      op3 a₀ a₁ a₂ d c₀₂ c₁₂ β clamp2 b₀₂ b₁₂ b₂₂ y₂ = diag + rest by simp [rest]]
  exact (norm_add_le diag rest).trans ((add_le_add hdiag
    ((norm_eucl3_le_sum rest).trans (add_le_add (add_le_add hr0 hr1) hr2))).trans_eq (by ring))

private lemma op3_norm_le {a₀ a₁ a₂ d dM c₀ c₁ cM β b₀ b₁ b₂ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hdM : 0 ≤ dM) (hd : |d| ≤ dM) (hcM : 0 ≤ cM)
    (hc₀ : |c₀| ≤ cM) (hc₁ : |c₁| ≤ cM) (hβ : 0 ≤ β) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ YBar_num) : ‖op3 a₀ a₁ a₂ d c₀ c₁ β clamp2 b₀ b₁ b₂ y‖ ≤
      2 * (a₀ + a₁ + a₂) + 4 * dM + 8 * cM + 1.60 * β + |b₀| + |b₁| + |b₂| := by
  have hyi (i : Fin 3) : |y i| ≤ 2 := abs_le.mpr (hy i)
  have hdy (i : Fin 3) : |d * y i| ≤ dM * 2 := by
    rw [abs_mul]; exact mul_le_mul hd (hyi i) (abs_nonneg _) hdM
  have hcy (c : ℝ) (hc : |c| ≤ cM) (i : Fin 3) : |c * clamp2 (y i)| ≤ cM * 2 := by
    rw [abs_mul]; exact mul_le_mul hc (abs_clamp2_le _) (abs_nonneg _) hcM
  have hs_mul (w : ℝ) : |β * Real.tanh (inner ℝ d_y_num y) * w| ≤ |w| * β := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left
      (abs_mul_le_self β hβ (Real.abs_tanh_lt_one _).le) (abs_nonneg w)
  have hr0 : |op3 a₀ a₁ a₂ d c₀ c₁ β clamp2 b₀ b₁ b₂ y 0| ≤
      2 * a₀ + 2 * dM + 2 * cM + 0.80 * β + |b₀| := by
    rw [op3_apply_zero]; have := abs_mul_le a₀ ha₀ (hyi 0)
    have := (hs_mul 0.80).trans_eq (by rw [abs_of_nonneg (by norm_num)])
    exact (abs_add5_le _ _ _ _ _).trans (by linarith [hdy 1, hcy c₀ hc₀ 2])
  have hr1 : |op3 a₀ a₁ a₂ d c₀ c₁ β clamp2 b₀ b₁ b₂ y 1| ≤
      2 * dM + 2 * a₁ + 2 * cM + 0.45 * β + |b₁| := by
    rw [op3_apply_one]; have := abs_mul_le a₁ ha₁ (hyi 1)
    have := (hs_mul (-0.45)).trans_eq (by rw [abs_neg, abs_of_nonneg (by norm_num)])
    exact (abs_add5_le _ _ _ _ _).trans (by linarith [hdy 0, hcy c₁ hc₁ 2])
  have hr2 : |op3 a₀ a₁ a₂ d c₀ c₁ β clamp2 b₀ b₁ b₂ y 2| ≤
      2 * cM + 2 * cM + 2 * a₂ + 0.35 * β + |b₂| := by
    rw [op3_apply_two]; have := abs_mul_le a₂ ha₂ (hyi 2)
    have := (hs_mul 0.35).trans_eq (by rw [abs_of_nonneg (by norm_num)])
    exact (abs_add5_le _ _ _ _ _).trans (by linarith [hcy c₀ hc₀ 0, hcy c₁ hc₁ 1])
  exact (norm_eucl3_le_sum _).trans ((add_le_add (add_le_add hr0 hr1) hr2).trans_eq (by ring))

private lemma norm_F_num_sub_le (t : ℝ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖F_num t ξ₁ x₁ y₁ - F_num t ξ₂ x₂ y₂‖ ≤ 6 * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  simp_rw [F_num_eq_op3]
  have hbase := op3_sub_norm_le (a₀ := 2.70) (a₁ := 2.68) (a₂ := 2.72) (D := 2.72)
    (d := 0.10 * Real.cos (0.30 * t)) (dM := 0.10) (c₀₁ := -(0.08 * Real.tanh (ξ₁ 0)))
    (c₀₂ := -(0.08 * Real.tanh (ξ₂ 0))) (c₁₁ := 0.08 * Real.sin (ξ₁ 1))
    (c₁₂ := 0.08 * Real.sin (ξ₂ 1)) (cM := 0.08) (β := 0.30)
    (b₀₁ := 0.25 * Real.tanh (x₁ 0 + ξ₁ 0)) (b₀₂ := 0.25 * Real.tanh (x₂ 0 + ξ₂ 0))
    (b₁₁ := 0.25 * Real.tanh (x₁ 1 + ξ₁ 1)) (b₁₂ := 0.25 * Real.tanh (x₂ 1 + ξ₂ 1))
    (b₂₁ := 0.22 * Real.tanh (x₁ 2 + ξ₁ 0 - ξ₁ 1)) (b₂₂ := 0.22 * Real.tanh (x₂ 2 + ξ₂ 0 - ξ₂ 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abs_mul_le_self 0.10 (by norm_num) (Real.abs_cos_le_one _)) (by norm_num)
    ((abs_neg _).trans_le (abs_mul_le_self 0.08 (by norm_num) (Real.abs_tanh_lt_one _).le))
    (abs_mul_le_self 0.08 (by norm_num) (Real.abs_sin_le_one _)) (by norm_num) y₁ y₂
  have aξ := abs_sub_apply_le_norm ξ₁ ξ₂; have ax := abs_sub_apply_le_norm x₁ x₂
  have hc0 : |-(0.08 * Real.tanh (ξ₁ 0)) - -(0.08 * Real.tanh (ξ₂ 0))| ≤ 0.08 * ‖ξ₁ - ξ₂‖ := by
    rw [show -(0.08 * Real.tanh (ξ₁ 0)) - -(0.08 * Real.tanh (ξ₂ 0)) =
      -(0.08 * Real.tanh (ξ₁ 0) - 0.08 * Real.tanh (ξ₂ 0)) by ring, abs_neg]
    exact (abs_mul_tanh_sub_le 0.08 (by norm_num) _ _).trans (mul_le_mul_of_nonneg_left (aξ 0)
      (by norm_num))
  have hc1 : |0.08 * Real.sin (ξ₁ 1) - 0.08 * Real.sin (ξ₂ 1)| ≤ 0.08 * ‖ξ₁ - ξ₂‖ := by
    rw [← mul_sub]; exact (abs_mul_le 0.08 (by norm_num) (Real.abs_sin_sub_sin_le _ _)).trans
      (mul_le_mul_of_nonneg_left (aξ 1) (by norm_num))
  have hb01 (i : Fin 2) : |0.25 * Real.tanh (x₁ i.castSucc + ξ₁ i) -
      0.25 * Real.tanh (x₂ i.castSucc + ξ₂ i)| ≤ 0.25 * ‖x₁ - x₂‖ + 0.25 * ‖ξ₁ - ξ₂‖ := by
    refine (abs_mul_tanh_sub_le 0.25 (by norm_num) _ _).trans ?_
    rw [show x₁ i.castSucc + ξ₁ i - (x₂ i.castSucc + ξ₂ i) =
      (x₁ i.castSucc - x₂ i.castSucc) + (ξ₁ i - ξ₂ i) by ring]
    linarith [(abs_add_le (x₁ i.castSucc - x₂ i.castSucc) (ξ₁ i - ξ₂ i)).trans
      (add_le_add (ax i.castSucc) (aξ i))]
  have hb0 : |0.25 * Real.tanh (x₁ 0 + ξ₁ 0) - 0.25 * Real.tanh (x₂ 0 + ξ₂ 0)| ≤
      0.25 * ‖x₁ - x₂‖ + 0.25 * ‖ξ₁ - ξ₂‖ := by simpa using hb01 0
  have hb1 : |0.25 * Real.tanh (x₁ 1 + ξ₁ 1) - 0.25 * Real.tanh (x₂ 1 + ξ₂ 1)| ≤
      0.25 * ‖x₁ - x₂‖ + 0.25 * ‖ξ₁ - ξ₂‖ := by simpa using hb01 1
  have hb2 : |0.22 * Real.tanh (x₁ 2 + ξ₁ 0 - ξ₁ 1) - 0.22 * Real.tanh (x₂ 2 + ξ₂ 0 - ξ₂ 1)| ≤
      0.22 * ‖x₁ - x₂‖ + 0.44 * ‖ξ₁ - ξ₂‖ := by
    refine (abs_mul_tanh_sub_le 0.22 (by norm_num) _ _).trans ?_
    rw [show x₁ 2 + ξ₁ 0 - ξ₁ 1 - (x₂ 2 + ξ₂ 0 - ξ₂ 1) =
      (x₁ 2 - x₂ 2) + ((ξ₁ 0 - ξ₂ 0) - (ξ₁ 1 - ξ₂ 1)) by ring]
    linarith [(abs_add_le (x₁ 2 - x₂ 2) ((ξ₁ 0 - ξ₂ 0) - (ξ₁ 1 - ξ₂ 1))).trans
      (add_le_add (ax 2) ((abs_sub _ _).trans (add_le_add (aξ 0) (aξ 1))))]
  linarith [hbase, hc0, hc1, hb0, hb1, hb2, norm_nonneg (y₁ - y₂), norm_nonneg (x₁ - x₂),
    norm_nonneg (ξ₁ - ξ₂)]

/-- Literal `F_num_lit` is Lipschitz with constant `6` when restricted to `YBar_num`. -/
theorem F_num_lit_lipschitzOn_YBar (t : ℝ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) {y₁ y₂ : EuclideanSpace ℝ (Fin 3)}
    (hy₁ : y₁ ∈ YBar_num) (hy₂ : y₂ ∈ YBar_num) :
    ‖F_num_lit t ξ₁ x₁ y₁ - F_num_lit t ξ₂ x₂ y₂‖ ≤ 6 * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  rw [← F_num_eq_lit_on_YBar t ξ₁ x₁ hy₁, ← F_num_eq_lit_on_YBar t ξ₂ x₂ hy₂]
  exact norm_F_num_sub_le t ξ₁ ξ₂ x₁ x₂ y₁ y₂

private lemma norm_R_num_sub_le (s : ℝ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖R_num s ξ₁ x₁ y₁ - R_num s ξ₂ x₂ y₂‖ ≤ 3 * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  simp_rw [R_num_eq_op3]
  have hbase := op3_sub_norm_le (a₀ := 0.60) (a₁ := 0.62) (a₂ := 0.61) (D := 0.62)
    (d := 0.03 * Real.sin (0.25 * s)) (dM := 0.03) (c₀₁ := -(0.03 * Real.tanh (ξ₁ 0)))
    (c₀₂ := -(0.03 * Real.tanh (ξ₂ 0))) (c₁₁ := 0.03 * Real.cos (ξ₁ 1))
    (c₁₂ := 0.03 * Real.cos (ξ₂ 1)) (cM := 0.03) (β := 0.12)
    (b₀₁ := 0.14 * Real.tanh (x₁ 0) + 0.14 * Real.tanh (ξ₁ 0))
    (b₀₂ := 0.14 * Real.tanh (x₂ 0) + 0.14 * Real.tanh (ξ₂ 0))
    (b₁₁ := 0.14 * Real.tanh (x₁ 1) + 0.14 * Real.tanh (ξ₁ 1))
    (b₁₂ := 0.14 * Real.tanh (x₂ 1) + 0.14 * Real.tanh (ξ₂ 1))
    (b₂₁ := 0.12 * Real.tanh (x₁ 2) + 0.12 * Real.tanh (ξ₁ 0 - ξ₁ 1))
    (b₂₂ := 0.12 * Real.tanh (x₂ 2) + 0.12 * Real.tanh (ξ₂ 0 - ξ₂ 1))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (abs_mul_le_self 0.03 (by norm_num) (Real.abs_sin_le_one _)) (by norm_num)
    ((abs_neg _).trans_le (abs_mul_le_self 0.03 (by norm_num) (Real.abs_tanh_lt_one _).le))
    (abs_mul_le_self 0.03 (by norm_num) (Real.abs_cos_le_one _)) (by norm_num) y₁ y₂
  have aξ := abs_sub_apply_le_norm ξ₁ ξ₂; have ax := abs_sub_apply_le_norm x₁ x₂
  have hc0 : |-(0.03 * Real.tanh (ξ₁ 0)) - -(0.03 * Real.tanh (ξ₂ 0))| ≤ 0.03 * ‖ξ₁ - ξ₂‖ := by
    rw [show -(0.03 * Real.tanh (ξ₁ 0)) - -(0.03 * Real.tanh (ξ₂ 0)) =
      -(0.03 * Real.tanh (ξ₁ 0) - 0.03 * Real.tanh (ξ₂ 0)) by ring, abs_neg]
    exact (abs_mul_tanh_sub_le 0.03 (by norm_num) _ _).trans (mul_le_mul_of_nonneg_left (aξ 0)
      (by norm_num))
  have hc1 : |0.03 * Real.cos (ξ₁ 1) - 0.03 * Real.cos (ξ₂ 1)| ≤ 0.03 * ‖ξ₁ - ξ₂‖ := by
    rw [← mul_sub]; exact (abs_mul_le 0.03 (by norm_num) (Real.abs_cos_sub_cos_le _ _)).trans
      (mul_le_mul_of_nonneg_left (aξ 1) (by norm_num))
  have hb01 (i : Fin 2) : |(0.14 * Real.tanh (x₁ i.castSucc) + 0.14 * Real.tanh (ξ₁ i)) -
      (0.14 * Real.tanh (x₂ i.castSucc) + 0.14 * Real.tanh (ξ₂ i))| ≤
      0.14 * ‖x₁ - x₂‖ + 0.14 * ‖ξ₁ - ξ₂‖ := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ((abs_mul_tanh_sub_le 0.14 (by norm_num) _ _).trans
      (mul_le_mul_of_nonneg_left (ax i.castSucc) (by norm_num)))
      ((abs_mul_tanh_sub_le 0.14 (by norm_num) _ _).trans (mul_le_mul_of_nonneg_left (aξ i)
        (by norm_num))))
  have hb0 : |(0.14 * Real.tanh (x₁ 0) + 0.14 * Real.tanh (ξ₁ 0)) -
      (0.14 * Real.tanh (x₂ 0) + 0.14 * Real.tanh (ξ₂ 0))| ≤
      0.14 * ‖x₁ - x₂‖ + 0.14 * ‖ξ₁ - ξ₂‖ := by simpa using hb01 0
  have hb1 : |(0.14 * Real.tanh (x₁ 1) + 0.14 * Real.tanh (ξ₁ 1)) -
      (0.14 * Real.tanh (x₂ 1) + 0.14 * Real.tanh (ξ₂ 1))| ≤
      0.14 * ‖x₁ - x₂‖ + 0.14 * ‖ξ₁ - ξ₂‖ := by simpa using hb01 1
  have hb2 : |(0.12 * Real.tanh (x₁ 2) + 0.12 * Real.tanh (ξ₁ 0 - ξ₁ 1)) -
      (0.12 * Real.tanh (x₂ 2) + 0.12 * Real.tanh (ξ₂ 0 - ξ₂ 1))| ≤
      0.12 * ‖x₁ - x₂‖ + 0.24 * ‖ξ₁ - ξ₂‖ := by
    rw [add_sub_add_comm]
    have ht12 := abs_mul_tanh_sub_le 0.12 (by norm_num) (ξ₁ 0 - ξ₁ 1) (ξ₂ 0 - ξ₂ 1)
    rw [show ξ₁ 0 - ξ₁ 1 - (ξ₂ 0 - ξ₂ 1) = (ξ₁ 0 - ξ₂ 0) - (ξ₁ 1 - ξ₂ 1) by ring] at ht12
    have := ht12.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (aξ 0) (aξ 1)))
      (by norm_num))
    have := (abs_mul_tanh_sub_le 0.12 (by norm_num) (x₁ 2) (x₂ 2)).trans
      (mul_le_mul_of_nonneg_left (ax 2) (by norm_num))
    exact (abs_add_le _ _).trans (by linarith)
  linarith [hbase, hc0, hc1, hb0, hb1, hb2, norm_nonneg (y₁ - y₂), norm_nonneg (x₁ - x₂),
    norm_nonneg (ξ₁ - ξ₂)]

/-- Literal `R_num_lit` is Lipschitz with constant `3` when restricted to `YBar_num`. -/
theorem R_num_lit_lipschitzOn_YBar (s : ℝ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) {y₁ y₂ : EuclideanSpace ℝ (Fin 3)}
    (hy₁ : y₁ ∈ YBar_num) (hy₂ : y₂ ∈ YBar_num) :
    ‖R_num_lit s ξ₁ x₁ y₁ - R_num_lit s ξ₂ x₂ y₂‖ ≤ 3 * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  rw [← R_num_eq_lit_on_YBar s ξ₁ x₁ hy₁, ← R_num_eq_lit_on_YBar s ξ₂ x₂ hy₂]
  exact norm_R_num_sub_le s ξ₁ ξ₂ x₁ x₂ y₁ y₂

private lemma norm_R_num_le_six (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ YBar_num) :
    ‖R_num s ξ x y‖ ≤ 6 := by
  rw [R_num_eq_op3]
  have hbase := op3_norm_le (a₀ := 0.60) (a₁ := 0.62) (a₂ := 0.61)
    (d := 0.03 * Real.sin (0.25 * s)) (dM := 0.03) (c₀ := -(0.03 * Real.tanh (ξ 0)))
    (c₁ := 0.03 * Real.cos (ξ 1)) (cM := 0.03) (β := 0.12)
    (b₀ := 0.14 * Real.tanh (x 0) + 0.14 * Real.tanh (ξ 0))
    (b₁ := 0.14 * Real.tanh (x 1) + 0.14 * Real.tanh (ξ 1))
    (b₂ := 0.12 * Real.tanh (x 2) + 0.12 * Real.tanh (ξ 0 - ξ 1)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (abs_mul_le_self 0.03 (by norm_num) (Real.abs_sin_le_one _))
    (by norm_num)
    ((abs_neg _).trans_le (abs_mul_le_self 0.03 (by norm_num) (Real.abs_tanh_lt_one _).le))
    (abs_mul_le_self 0.03 (by norm_num) (Real.abs_cos_le_one _)) (by norm_num) hy
  have hba (c : ℝ) (hc : 0 ≤ c) (u v : ℝ) : |c * Real.tanh u + c * Real.tanh v| ≤ c + c :=
    (abs_add_le _ _).trans (add_le_add (abs_mul_le_self c hc (Real.abs_tanh_lt_one _).le)
      (abs_mul_le_self c hc (Real.abs_tanh_lt_one _).le))
  linarith [hba 0.14 (by norm_num) (x 0) (ξ 0), hba 0.14 (by norm_num) (x 1) (ξ 1),
    hba 0.12 (by norm_num) (x 2) (ξ 0 - ξ 1)]

/-- Uniform operator bound `‖secondStageOp R_num F_num t (extendPath _ γ) x y‖ ≤ 100` for
`t ∈ [0, 12]` and `y ∈ YBar_num`. -/
lemma norm_secondStageOp_num_le_hundred (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 12)
    (γ : PathSpace 12 Ξ_box_num) (x : EuclideanSpace ℝ (Fin 3))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ YBar_num) :
    ‖secondStageOp R_num F_num t (extendPath (by norm_num) γ) x y‖ ≤ 100 := by
  let v := extendPath (by norm_num) γ t
  have hF : ‖F_num t v x y‖ ≤ 21 := by
    rw [F_num_eq_op3]
    have hbase := op3_norm_le (a₀ := 2.70) (a₁ := 2.68) (a₂ := 2.72)
      (d := 0.10 * Real.cos (0.30 * t)) (dM := 0.10) (c₀ := -(0.08 * Real.tanh (v 0)))
      (c₁ := 0.08 * Real.sin (v 1)) (cM := 0.08) (β := 0.30) (b₀ := 0.25 * Real.tanh (x 0 + v 0))
      (b₁ := 0.25 * Real.tanh (x 1 + v 1)) (b₂ := 0.22 * Real.tanh (x 2 + v 0 - v 1))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (abs_mul_le_self 0.10 (by norm_num) (Real.abs_cos_le_one _)) (by norm_num)
      ((abs_neg _).trans_le (abs_mul_le_self 0.08 (by norm_num) (Real.abs_tanh_lt_one _).le))
      (abs_mul_le_self 0.08 (by norm_num) (Real.abs_sin_le_one _)) (by norm_num) hy
    linarith [abs_mul_le_self 0.25 (by norm_num) (Real.abs_tanh_lt_one (x 0 + v 0)).le,
      abs_mul_le_self 0.25 (by norm_num) (Real.abs_tanh_lt_one (x 1 + v 1)).le,
      abs_mul_le_self 0.22 (by norm_num) (Real.abs_tanh_lt_one (x 2 + v 0 - v 1)).le]
  have hint := intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun s _ ↦ norm_R_num_le_six s (extendPath (by norm_num) γ s) x hy)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (6 : ℝ)) volume 0 t)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  rw [secondStageOp_def]; exact (norm_add_le _ _).trans (by nlinarith [ht.2])

/-- `R_num` satisfies Assumption 1(A1) globally on `Set.univ` with `ℓR = fun _ ↦ 3`. -/
theorem hasAssumptionA1_R_num : HasAssumptionA1 12 Set.univ YBar_num R_num (fun _ ↦ 3) :=
  hasAssumptionA1_iff.mpr ⟨continuous_R_num.continuousOn,
    fun t _ ξ _ x ↦ isMonotoneOperatorOn_R_num t ξ x, fun _ _ ↦ ⟨fun _ ↦ 6,
    integrableOn_const (hs := measure_Icc_lt_top.ne), fun _ _ ↦ by norm_num,
    fun s _ ξ _ x _ y hy ↦ norm_R_num_le_six s ξ x hy⟩,
    integrableOn_const (hs := measure_Icc_lt_top.ne), fun _ _ ↦ by norm_num,
    fun s _ ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂ ↦ norm_R_num_sub_le s ξ₁ ξ₂ x₁ x₂ y₁ y₂⟩

/-- `R_num` satisfies Assumption 1(A1) on `Ξ_box_num` with `ℓR = fun _ ↦ 3`. -/
theorem hasAssumptionA1_R_num_box : HasAssumptionA1 12 Ξ_box_num YBar_num R_num (fun _ ↦ 3) := by
  obtain ⟨hc, hm, hbdd, hli, hln, hlip⟩ := hasAssumptionA1_iff.mp hasAssumptionA1_R_num
  refine hasAssumptionA1_iff.mpr ⟨hc.mono (Set.prod_mono le_rfl (Set.prod_mono
    (Set.subset_univ _) le_rfl)), fun t ht ξ _ x ↦ hm t ht ξ trivial x, fun K hK ↦ ?_, hli, hln,
    fun s hs ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂ ↦ hlip s hs ξ₁ trivial ξ₂ trivial x₁ x₂ y₁ y₂⟩
  obtain ⟨aR, haRi, haRn, haRle⟩ := hbdd K hK
  exact ⟨aR, haRi, haRn, fun s hs ξ _ x hx y hy ↦ haRle s hs ξ trivial x hx y hy⟩

/-- `F_num` satisfies Assumption 1(A2) globally on `Set.univ` with `ℓF = fun _ ↦ 6` and `mF = 2`.
-/
theorem hasAssumptionA2_F_num : HasAssumptionA2 12 Set.univ F_num (fun _ ↦ 6) 2 :=
  hasAssumptionA2_iff.mpr ⟨continuous_F_num.continuousOn,
    integrableOn_const (hs := measure_Icc_lt_top.ne), fun _ _ ↦ by norm_num, by norm_num,
    fun t _ ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂ ↦ norm_F_num_sub_le t ξ₁ ξ₂ x₁ x₂ y₁ y₂,
    fun t _ ξ _ x ↦ isStronglyMonotoneOperatorOn_F_num t ξ x⟩

/-- `F_num` satisfies Assumption 1(A2) on `Ξ_box_num` with `ℓF = fun _ ↦ 6` and `mF = 2`. -/
theorem hasAssumptionA2_F_num_box : HasAssumptionA2 12 Ξ_box_num F_num (fun _ ↦ 6) 2 := by
  obtain ⟨hc, hli, hln, hmF, hlip, hsm⟩ := hasAssumptionA2_iff.mp hasAssumptionA2_F_num
  exact hasAssumptionA2_iff.mpr ⟨hc.mono (Set.prod_mono le_rfl (Set.prod_mono
    (Set.subset_univ _) le_rfl)), hli, hln, hmF,
    fun t ht ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂ ↦ hlip t ht ξ₁ trivial ξ₂ trivial x₁ x₂ y₁ y₂,
    fun t ht ξ _ x ↦ hsm t ht ξ trivial x⟩

/-- First-stage feedback mapping $\Phi(t, \xi, \mathbf{x}, \mathbf{y})$ in Section 5. -/
noncomputable def Φ_num (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![0.45 * Real.sin (2 * Real.pi * t / 12) +
        0.90 * Real.sin (0.45 * x 0 + 0.75 * y 0 + 0.85 * ξ 0),
      0.42 * Real.cos (2 * Real.pi * t / 12) +
        0.88 * Real.sin (0.45 * x 1 + 0.75 * y 1 + 0.85 * ξ 1),
      0.44 * Real.sin (2 * Real.pi * t / 12 + Real.pi / 3) +
        0.86 * Real.sin (0.45 * x 2 + 0.75 * y 2 + 0.70 * (ξ 0 - ξ 1))]
/-- Definitional unfolding of `Φ_num`. -/
lemma Φ_num_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3)) :
    Φ_num t ξ x y = WithLp.toLp 2
      ![0.45 * Real.sin (2 * Real.pi * t / 12) +
          0.90 * Real.sin (0.45 * x 0 + 0.75 * y 0 + 0.85 * ξ 0),
        0.42 * Real.cos (2 * Real.pi * t / 12) +
          0.88 * Real.sin (0.45 * x 1 + 0.75 * y 1 + 0.85 * ξ 1),
        0.44 * Real.sin (2 * Real.pi * t / 12 + Real.pi / 3) +
          0.86 * Real.sin (0.45 * x 2 + 0.75 * y 2 + 0.70 * (ξ 0 - ξ 1))] := by rfl
@[simp, grind =] lemma Φ_num_apply_zero (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : Φ_num t ξ x y 0 = 0.45 * Real.sin (2 * Real.pi * t / 12) +
      0.90 * Real.sin (0.45 * x 0 + 0.75 * y 0 + 0.85 * ξ 0) := by rfl
@[simp, grind =] lemma Φ_num_apply_one (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : Φ_num t ξ x y 1 = 0.42 * Real.cos (2 * Real.pi * t / 12) +
      0.88 * Real.sin (0.45 * x 1 + 0.75 * y 1 + 0.85 * ξ 1) := by rfl
@[simp, grind =] lemma Φ_num_apply_two (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 3)) : Φ_num t ξ x y 2 =
      0.44 * Real.sin (2 * Real.pi * t / 12 + Real.pi / 3) +
      0.86 * Real.sin (0.45 * x 2 + 0.75 * y 2 + 0.70 * (ξ 0 - ξ 1)) := by rfl

/-- Joint continuity of `Φ_num` in `(t, ξ, x, y)`. -/
lemma continuous_Φ_num : Continuous
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) ↦ Φ_num p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Q := ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  rw [show (fun p : Q ↦ Φ_num p.1 p.2.1 p.2.2.1 p.2.2.2) = fun p : Q ↦ WithLp.toLp 2
      ![Φ_num p.1 p.2.1 p.2.2.1 p.2.2.2 0, Φ_num p.1 p.2.1 p.2.2.1 p.2.2.2 1,
        Φ_num p.1 p.2.1 p.2.2.1 p.2.2.2 2] from by ext p i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hξ (j : Fin 2) : Continuous (fun p : Q ↦ p.2.1 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp continuous_snd)
  have hx (j : Fin 3) : Continuous (fun p : Q ↦ p.2.2.1 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hy (j : Fin 3) : Continuous (fun p : Q ↦ p.2.2.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  fin_cases i
  · simp only [Φ_num_apply_zero]; exact (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_fst).div_const 12))).add (continuous_const.mul
      (Real.continuous_sin.comp (((continuous_const.mul (hx 0)).add
        (continuous_const.mul (hy 0))).add (continuous_const.mul (hξ 0)))))
  · simp only [Φ_num_apply_one]; exact (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_fst).div_const 12))).add (continuous_const.mul
      (Real.continuous_sin.comp (((continuous_const.mul (hx 1)).add
        (continuous_const.mul (hy 1))).add (continuous_const.mul (hξ 1)))))
  · simp only [Φ_num_apply_two]; exact (continuous_const.mul (Real.continuous_sin.comp
      (((continuous_const.mul continuous_fst).div_const 12).add continuous_const))).add
      (continuous_const.mul (Real.continuous_sin.comp (((continuous_const.mul (hx 2)).add
        (continuous_const.mul (hy 2))).add (continuous_const.mul ((hξ 0).sub (hξ 1))))))

private lemma abs_trig_sin_lin3_le (c₀ A a b c : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (x₁ x₂ y₁ y₂ z₁ z₂ : ℝ) :
    |(c₀ + A * Real.sin (a * x₁ + b * y₁ + c * z₁)) -
      (c₀ + A * Real.sin (a * x₂ + b * y₂ + c * z₂))| ≤
      (A * a) * |x₁ - x₂| + (A * b) * |y₁ - y₂| + (A * c) * |z₁ - z₂| := by
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  exact abs_sin_lin3_sub_le A a b c hA ha hb hc x₁ x₂ y₁ y₂ z₁ z₂

/-- Global Lipschitz estimate for `Φ_num` in `(ξ, x, y)` with constant `3`. -/
lemma norm_Φ_num_sub_le (t : ℝ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2))
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖Φ_num t ξ₁ x₁ y₁ - Φ_num t ξ₂ x₂ y₂‖ ≤ 3 * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have aξ := abs_sub_apply_le_norm ξ₁ ξ₂; have ax := abs_sub_apply_le_norm x₁ x₂
  have ay := abs_sub_apply_le_norm y₁ y₂
  have hc0 : |(Φ_num t ξ₁ x₁ y₁ - Φ_num t ξ₂ x₂ y₂) 0| ≤
      0.405 * ‖x₁ - x₂‖ + 0.675 * ‖y₁ - y₂‖ + 0.765 * ‖ξ₁ - ξ₂‖ := by
    rw [PiLp.sub_apply, Φ_num_apply_zero, Φ_num_apply_zero]
    linarith [abs_trig_sin_lin3_le (0.45 * Real.sin (2 * Real.pi * t / 12)) 0.90 0.45 0.75 0.85
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (x₁ 0) (x₂ 0) (y₁ 0) (y₂ 0)
      (ξ₁ 0) (ξ₂ 0), ax 0, ay 0, aξ 0]
  have hc1 : |(Φ_num t ξ₁ x₁ y₁ - Φ_num t ξ₂ x₂ y₂) 1| ≤
      0.396 * ‖x₁ - x₂‖ + 0.660 * ‖y₁ - y₂‖ + 0.748 * ‖ξ₁ - ξ₂‖ := by
    rw [PiLp.sub_apply, Φ_num_apply_one, Φ_num_apply_one]
    linarith [abs_trig_sin_lin3_le (0.42 * Real.cos (2 * Real.pi * t / 12)) 0.88 0.45 0.75 0.85
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (x₁ 1) (x₂ 1) (y₁ 1) (y₂ 1)
      (ξ₁ 1) (ξ₂ 1), ax 1, ay 1, aξ 1]
  have hc2 : |(Φ_num t ξ₁ x₁ y₁ - Φ_num t ξ₂ x₂ y₂) 2| ≤
      0.387 * ‖x₁ - x₂‖ + 0.645 * ‖y₁ - y₂‖ + 1.204 * ‖ξ₁ - ξ₂‖ := by
    rw [PiLp.sub_apply, Φ_num_apply_two, Φ_num_apply_two]
    have h := abs_trig_sin_lin3_le (0.44 * Real.sin (2 * Real.pi * t / 12 + Real.pi / 3))
      0.86 0.45 0.75 0.70 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (x₁ 2) (x₂ 2) (y₁ 2) (y₂ 2) (ξ₁ 0 - ξ₁ 1) (ξ₂ 0 - ξ₂ 1)
    rw [show ξ₁ 0 - ξ₁ 1 - (ξ₂ 0 - ξ₂ 1) = (ξ₁ 0 - ξ₂ 0) - (ξ₁ 1 - ξ₂ 1) by ring] at h
    have := (abs_sub (ξ₁ 0 - ξ₂ 0) (ξ₁ 1 - ξ₂ 1)).trans (add_le_add (aξ 0) (aξ 1))
    linarith [ax 2, ay 2]
  refine (norm_eucl3_le_sum _).trans ?_
  linarith [norm_nonneg (ξ₁ - ξ₂), norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]

/-- Uniform norm bound `‖Φ_num t v 0 0‖ ≤ 3`. -/
lemma norm_Φ_num_zero_le (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖Φ_num t v 0 0‖ ≤ 3 := by
  have h0 : |Φ_num t v 0 0 0| ≤ 1.35 := by
    rw [Φ_num_apply_zero]; exact (abs_add_le _ _).trans (add_le_add (abs_mul_le 0.45 (by norm_num)
      (Real.abs_sin_le_one _)) (abs_mul_le 0.90 (by norm_num) (Real.abs_sin_le_one _)) |>.trans_eq
      (by norm_num))
  have h1 : |Φ_num t v 0 0 1| ≤ 1.30 := by
    rw [Φ_num_apply_one]; exact (abs_add_le _ _).trans (add_le_add (abs_mul_le 0.42 (by norm_num)
      (Real.abs_cos_le_one _)) (abs_mul_le 0.88 (by norm_num) (Real.abs_sin_le_one _)) |>.trans_eq
      (by norm_num))
  have h2 : |Φ_num t v 0 0 2| ≤ 1.30 := by
    rw [Φ_num_apply_two]; exact (abs_add_le _ _).trans (add_le_add (abs_mul_le 0.44 (by norm_num)
      (Real.abs_sin_le_one _)) (abs_mul_le 0.86 (by norm_num) (Real.abs_sin_le_one _)) |>.trans_eq
      (by norm_num))
  refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  linarith [sq_le_of_abs_le h0, sq_le_of_abs_le h1, sq_le_of_abs_le h2]

end SecondStageMappings

end Papers.arxiv_2608_06923
