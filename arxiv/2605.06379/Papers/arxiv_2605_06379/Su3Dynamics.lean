module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "Systematic
   Extraction of Exact Yang-Mills Solutions via Algebraic Tensor Ring Decomposition",
   arXiv:2605.06379 (v1), https://arxiv.org/abs/2605.06379. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_06379.LieSu3
public import Papers.arxiv_2605_06379.TensorRingAlgebra
public import Papers.arxiv_2605_06379.YangMillsDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Dynamical Generation of Cartan Fields and Four-Branch `SU(3)` Yang-Mills Dynamics

Formalization of Section V (`\label{sec:su3_dynamics}`) of `Ring-Method-v4.tex` and Section III
(`\label{sec:sm_su3_dynamics}`) of `R-M-SM-v2.tex` (`arXiv:2605.06379v1`):
spatial Cartan ansatz `su3TimeAnsatz` and polar parameterization `su3PolarAnsatz`, exact field
strengths and kinetic cancellation, the primary Gauss ideal `su3GaussIdeal` and its four-branch
bifurcation, and exact Yang-Mills equivalences, conserved energies, and global `jacobiCn` wave
solutions across Branches A, B, C, and D.
-/

public section

namespace Papers.arxiv_2605_06379

open LieAlgebra.Unitary
open scoped Matrix Matrix.Norms.Elementwise Topology Papers.arxiv_2605_06379

/-! ### Spatial Cartan ansatz and polar parameterization -/

/-- Time-dependent `su(3)` Cartan/V-spin/U-spin gauge connection ansatz. -/
noncomputable def su3TimeAnsatz (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) :
    Fin 4 → (Fin 4 → ℝ) → su (Fin 3) :=
  fun μ x ↦ match μ with
  | 0 => c0 (x 0) • su3Gen 2 + Γ (x 0) • su3Gen 7
  | 1 => c1 (x 0) • su3Gen 3 + c2 (x 0) • su3Gen 4
  | 2 => c3 (x 0) • su3Gen 5 + c4 (x 0) • su3Gen 6
  | 3 => K1 (x 0) • su3Gen 2 + K2 (x 0) • su3Gen 7

theorem su3TimeAnsatz_def (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) :
    su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 = fun μ x ↦ match μ with
      | 0 => c0 (x 0) • su3Gen 2 + Γ (x 0) • su3Gen 7
      | 1 => c1 (x 0) • su3Gen 3 + c2 (x 0) • su3Gen 4
      | 2 => c3 (x 0) • su3Gen 5 + c4 (x 0) • su3Gen 6
      | 3 => K1 (x 0) • su3Gen 2 + K2 (x 0) • su3Gen 7 := by unfold su3TimeAnsatz; rfl

@[simp] theorem su3TimeAnsatz_apply (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 μ x = match μ with
      | 0 => c0 (x 0) • su3Gen 2 + Γ (x 0) • su3Gen 7
      | 1 => c1 (x 0) • su3Gen 3 + c2 (x 0) • su3Gen 4
      | 2 => c3 (x 0) • su3Gen 5 + c4 (x 0) • su3Gen 6
      | 3 => K1 (x 0) • su3Gen 2 + K2 (x 0) • su3Gen 7 := by rw [su3TimeAnsatz_def]

/-- Effective V-spin temporal Cartan coupling `c̃_V = (1/2) c₀ + (√3/2) Γ`. -/
noncomputable def su3TildeCV (c0 Γ : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ (1 / 2) * c0 t + (Real.sqrt 3 / 2) * Γ t
theorem su3TildeCV_def (c0 Γ : ℝ → ℝ) :
    su3TildeCV c0 Γ = fun t ↦ (1 / 2) * c0 t + (Real.sqrt 3 / 2) * Γ t := by
  unfold su3TildeCV; rfl
@[simp] theorem su3TildeCV_apply (c0 Γ : ℝ → ℝ) (t : ℝ) :
    su3TildeCV c0 Γ t = 2⁻¹ * c0 t + (Real.sqrt 3 / 2) * Γ t := by
  rw [su3TildeCV_def]; simp

/-- Effective U-spin temporal Cartan coupling `c̃_U = -(1/2) c₀ + (√3/2) Γ`. -/
noncomputable def su3TildeCU (c0 Γ : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ -(1 / 2) * c0 t + (Real.sqrt 3 / 2) * Γ t
theorem su3TildeCU_def (c0 Γ : ℝ → ℝ) :
    su3TildeCU c0 Γ = fun t ↦ -(1 / 2) * c0 t + (Real.sqrt 3 / 2) * Γ t := by
  unfold su3TildeCU; rfl
@[simp] theorem su3TildeCU_apply (c0 Γ : ℝ → ℝ) (t : ℝ) :
    su3TildeCU c0 Γ t = -(2⁻¹ * c0 t) + (Real.sqrt 3 / 2) * Γ t := by
  rw [su3TildeCU_def]; simp

/-- Effective V-spin spatial Cartan coupling `K̃_V = (1/2) K₁ + (√3/2) K₂`. -/
noncomputable def su3TildeKV (K1 K2 : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ (1 / 2) * K1 t + (Real.sqrt 3 / 2) * K2 t
theorem su3TildeKV_def (K1 K2 : ℝ → ℝ) :
    su3TildeKV K1 K2 = fun t ↦ (1 / 2) * K1 t + (Real.sqrt 3 / 2) * K2 t := by
  unfold su3TildeKV; rfl
@[simp] theorem su3TildeKV_apply (K1 K2 : ℝ → ℝ) (t : ℝ) :
    su3TildeKV K1 K2 t = 2⁻¹ * K1 t + (Real.sqrt 3 / 2) * K2 t := by
  rw [su3TildeKV_def]; simp

/-- Effective U-spin spatial Cartan coupling `K̃_U = -(1/2) K₁ + (√3/2) K₂`. -/
noncomputable def su3TildeKU (K1 K2 : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ -(1 / 2) * K1 t + (Real.sqrt 3 / 2) * K2 t
theorem su3TildeKU_def (K1 K2 : ℝ → ℝ) :
    su3TildeKU K1 K2 = fun t ↦ -(1 / 2) * K1 t + (Real.sqrt 3 / 2) * K2 t := by
  unfold su3TildeKU; rfl
@[simp] theorem su3TildeKU_apply (K1 K2 : ℝ → ℝ) (t : ℝ) :
    su3TildeKU K1 K2 t = -(2⁻¹ * K1 t) + (Real.sqrt 3 / 2) * K2 t := by
  rw [su3TildeKU_def]; simp

/-- Polar first Cartesian component `R(t) cos θ(t)`. -/
noncomputable def su3PolarX (R θ : ℝ → ℝ) : ℝ → ℝ := fun t ↦ R t * Real.cos (θ t)
theorem su3PolarX_def (R θ : ℝ → ℝ) : su3PolarX R θ = fun t ↦ R t * Real.cos (θ t) := by
  unfold su3PolarX; rfl
@[simp] theorem su3PolarX_apply (R θ : ℝ → ℝ) (t : ℝ) :
    su3PolarX R θ t = R t * Real.cos (θ t) := by rw [su3PolarX_def]

/-- Polar second Cartesian component `R(t) sin θ(t)`. -/
noncomputable def su3PolarY (R θ : ℝ → ℝ) : ℝ → ℝ := fun t ↦ R t * Real.sin (θ t)
theorem su3PolarY_def (R θ : ℝ → ℝ) : su3PolarY R θ = fun t ↦ R t * Real.sin (θ t) := by
  unfold su3PolarY; rfl
@[simp] theorem su3PolarY_apply (R θ : ℝ → ℝ) (t : ℝ) :
    su3PolarY R θ t = R t * Real.sin (θ t) := by rw [su3PolarY_def]

/-- Polar parameterization of the `su(3)` spatial Cartan ansatz. -/
noncomputable def su3PolarAnsatz (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) :
    Fin 4 → (Fin 4 → ℝ) → su (Fin 3) :=
  su3TimeAnsatz c0 Γ (su3PolarX R_V θ_V) (su3PolarY R_V θ_V)
    (su3PolarX R_U θ_U) (su3PolarY R_U θ_U) K1 K2
theorem su3PolarAnsatz_def (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) :
    su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 = su3TimeAnsatz c0 Γ
      (su3PolarX R_V θ_V) (su3PolarY R_V θ_V) (su3PolarX R_U θ_U) (su3PolarY R_U θ_U) K1 K2 := by
  unfold su3PolarAnsatz; rfl
@[simp] theorem su3PolarAnsatz_apply (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) (μ : Fin 4)
    (x : Fin 4 → ℝ) : su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 μ x = match μ with
      | 0 => c0 (x 0) • su3Gen 2 + Γ (x 0) • su3Gen 7
      | 1 => (R_V (x 0) * Real.cos (θ_V (x 0))) • su3Gen 3 +
          (R_V (x 0) * Real.sin (θ_V (x 0))) • su3Gen 4
      | 2 => (R_U (x 0) * Real.cos (θ_U (x 0))) • su3Gen 5 +
          (R_U (x 0) * Real.sin (θ_U (x 0))) • su3Gen 6
      | 3 => K1 (x 0) • su3Gen 2 + K2 (x 0) • su3Gen 7 := by
  rw [su3PolarAnsatz_def]; simp

/-! ### Private polar calculus, `su(3)` bracket, and derivative helpers -/

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ μ : Fin 4, P μ | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3

private lemma deriv_linear_comb (a b : ℝ) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun t ↦ a * f t + b * g t) = fun t ↦ a * deriv f t + b * deriv g t :=
  funext fun t ↦ (((hf t).hasDerivAt.const_mul a).add ((hg t).hasDerivAt.const_mul b)).deriv

private lemma deriv_const_mul_eq (c : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun t ↦ c * f t) = fun t ↦ c * deriv f t :=
  funext fun t ↦ ((hf t).hasDerivAt.const_mul c).deriv

private lemma deriv_deriv_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (t : ℝ) :
    deriv (deriv (fun s ↦ c * f s)) t = c * deriv (deriv f) t := by
  rw [deriv_const_mul_eq c hf, deriv_const_mul_eq c hf']

private lemma su3PolarX_zero (θ : ℝ → ℝ) : su3PolarX 0 θ = 0 := by ext t; simp
private lemma su3PolarY_zero (θ : ℝ → ℝ) : su3PolarY 0 θ = 0 := by ext t; simp

private lemma su3PolarX_sq_add_su3PolarY_sq (R θ : ℝ → ℝ) (t : ℝ) :
    su3PolarX R θ t ^ 2 + su3PolarY R θ t ^ 2 = R t ^ 2 := by
  rw [su3PolarX_apply, su3PolarY_apply]
  linear_combination R t ^ 2 * Real.cos_sq_add_sin_sq (θ t)

private lemma hasDerivAt_su3PolarX {R θ : ℝ → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ R t) (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (su3PolarX R θ)
      (deriv R t * Real.cos (θ t) - R t * deriv θ t * Real.sin (θ t)) t := by
  rw [su3PolarX_def]
  exact (hR.hasDerivAt.mul ((Real.hasDerivAt_cos (θ t)).comp t hθ.hasDerivAt)).congr_deriv
    (by simp only [Function.comp_apply]; ring)

private lemma hasDerivAt_su3PolarY {R θ : ℝ → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ R t) (hθ : DifferentiableAt ℝ θ t) :
    HasDerivAt (su3PolarY R θ)
      (deriv R t * Real.sin (θ t) + R t * deriv θ t * Real.cos (θ t)) t := by
  rw [su3PolarY_def]
  exact (hR.hasDerivAt.mul ((Real.hasDerivAt_sin (θ t)).comp t hθ.hasDerivAt)).congr_deriv
    (by simp only [Function.comp_apply]; ring)

private lemma polar_ang_mom {R θ : ℝ → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ R t) (hθ : DifferentiableAt ℝ θ t) :
    su3PolarX R θ t * deriv (su3PolarY R θ) t - su3PolarY R θ t * deriv (su3PolarX R θ) t =
      R t ^ 2 * deriv θ t := by
  rw [su3PolarX_apply, su3PolarY_apply, (hasDerivAt_su3PolarX hR hθ).deriv,
    (hasDerivAt_su3PolarY hR hθ).deriv]
  linear_combination R t ^ 2 * deriv θ t * Real.cos_sq_add_sin_sq (θ t)

private lemma differentiableAt_coord_zero {a : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha : DifferentiableAt ℝ a (x 0)) : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ a (y 0)) x :=
  ha.comp x ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt)

private lemma bracket_cartan_v (a b v1 v2 : ℝ) :
    ⁅a • su3Gen 2 + b • su3Gen 7, v1 • su3Gen 3 + v2 • su3Gen 4⁆ =
      -(((1 / 2) * a + (Real.sqrt 3 / 2) * b) * v2) • su3Gen 3 +
        (((1 / 2) * a + (Real.sqrt 3 / 2) * b) * v1) • su3Gen 4 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, su3Gen_bracket_2_3, su3Gen_bracket_2_4,
    su3Gen_bracket_7_3, su3Gen_bracket_7_4]; module

private lemma bracket_cartan_u (a b u1 u2 : ℝ) :
    ⁅a • su3Gen 2 + b • su3Gen 7, u1 • su3Gen 5 + u2 • su3Gen 6⁆ =
      -((-(1 / 2) * a + (Real.sqrt 3 / 2) * b) * u2) • su3Gen 5 +
        ((-(1 / 2) * a + (Real.sqrt 3 / 2) * b) * u1) • su3Gen 6 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, su3Gen_bracket_2_5, su3Gen_bracket_2_6,
    su3Gen_bracket_7_5, su3Gen_bracket_7_6]; module

private lemma bracket_cartan_cartan (a1 b1 a2 b2 : ℝ) :
    ⁅a1 • su3Gen 2 + b1 • su3Gen 7, a2 • su3Gen 2 + b2 • su3Gen 7⁆ = 0 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, su3Gen_bracket_2_7,
    su3Gen_bracket_7_2, smul_zero, add_zero]

private lemma bracket_v_v (v1 v2 w1 w2 : ℝ) :
    ⁅v1 • su3Gen 3 + v2 • su3Gen 4, w1 • su3Gen 3 + w2 • su3Gen 4⁆ =
      (v1 * w2 - v2 * w1) • su3YV := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, su3Gen_bracket_3_4,
    su3Gen_bracket_4_3, smul_zero, zero_add, add_zero, smul_neg]; module

private lemma bracket_u_u (u1 u2 w1 w2 : ℝ) :
    ⁅u1 • su3Gen 5 + u2 • su3Gen 6, w1 • su3Gen 5 + w2 • su3Gen 6⁆ =
      (u1 * w2 - u2 * w1) • su3YU := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, su3Gen_bracket_5_6,
    su3Gen_bracket_6_5, smul_zero, zero_add, add_zero, smul_neg]; module

private lemma bracket_v_u (v1 v2 u1 u2 : ℝ) :
    ⁅v1 • su3Gen 3 + v2 • su3Gen 4, u1 • su3Gen 5 + u2 • su3Gen 6⁆ =
      ((1 / 2) * (v1 * u2 - v2 * u1)) • su3Gen 0 +
        ((1 / 2) * (v1 * u1 + v2 * u2)) • su3Gen 1 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, su3Gen_bracket_3_5, su3Gen_bracket_3_6,
    su3Gen_bracket_4_5, su3Gen_bracket_4_6]; module

private lemma bracket_u_i (u1 u2 α β : ℝ) :
    ⁅u1 • su3Gen 5 + u2 • su3Gen 6, α • su3Gen 0 + β • su3Gen 1⁆ =
      ((1 / 2) * (u1 * β + u2 * α)) • su3Gen 3 +
        ((1 / 2) * (u2 * β - u1 * α)) • su3Gen 4 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, su3Gen_bracket_5_0, su3Gen_bracket_5_1,
    su3Gen_bracket_6_0, su3Gen_bracket_6_1]; module

private lemma bracket_v_i (v1 v2 α β : ℝ) :
    ⁅v1 • su3Gen 3 + v2 • su3Gen 4, α • su3Gen 0 + β • su3Gen 1⁆ =
      ((1 / 2) * (v2 * α - v1 * β)) • su3Gen 5 +
        (-(1 / 2) * (v1 * α + v2 * β)) • su3Gen 6 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, su3Gen_bracket_3_0, su3Gen_bracket_3_1,
    su3Gen_bracket_4_0, su3Gen_bracket_4_1]; module

private lemma bracket_u_vu (R_V θ_V R_U θ_U : ℝ → ℝ) (t : ℝ) :
    ⁅su3PolarX R_U θ_U t • su3Gen 5 + su3PolarY R_U θ_U t • su3Gen 6,
      -(((1 / 2) * (su3PolarX R_V θ_V t * su3PolarY R_U θ_U t -
          su3PolarY R_V θ_V t * su3PolarX R_U θ_U t)) • su3Gen 0 +
        ((1 / 2) * (su3PolarX R_V θ_V t * su3PolarX R_U θ_U t +
          su3PolarY R_V θ_V t * su3PolarY R_U θ_U t)) • su3Gen 1)⁆ =
      -((1 / 4) * R_U t ^ 2 * R_V t * Real.cos (θ_V t)) • su3Gen 3 -
        ((1 / 4) * R_U t ^ 2 * R_V t * Real.sin (θ_V t)) • su3Gen 4 := by
  rw [neg_add, ← neg_smul, ← neg_smul, bracket_u_i]
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
  simp only [su3PolarX_apply, su3PolarY_apply]
  congr 1 <;> congr 1
  · linear_combination -(1 / 4) * R_U t ^ 2 * R_V t * Real.cos (θ_V t) *
      Real.cos_sq_add_sin_sq (θ_U t)
  · linear_combination -(1 / 4) * R_U t ^ 2 * R_V t * Real.sin (θ_V t) *
      Real.cos_sq_add_sin_sq (θ_U t)

private lemma bracket_v_vu (R_V θ_V R_U θ_U : ℝ → ℝ) (t : ℝ) :
    ⁅su3PolarX R_V θ_V t • su3Gen 3 + su3PolarY R_V θ_V t • su3Gen 4,
      ((1 / 2) * (su3PolarX R_V θ_V t * su3PolarY R_U θ_U t -
          su3PolarY R_V θ_V t * su3PolarX R_U θ_U t)) • su3Gen 0 +
        ((1 / 2) * (su3PolarX R_V θ_V t * su3PolarX R_U θ_U t +
          su3PolarY R_V θ_V t * su3PolarY R_U θ_U t)) • su3Gen 1⁆ =
      -((1 / 4) * R_V t ^ 2 * R_U t * Real.cos (θ_U t)) • su3Gen 5 -
        ((1 / 4) * R_V t ^ 2 * R_U t * Real.sin (θ_U t)) • su3Gen 6 := by
  rw [bracket_v_i]; conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
  simp only [su3PolarX_apply, su3PolarY_apply]
  congr 1 <;> congr 1
  · linear_combination -(1 / 4) * R_V t ^ 2 * R_U t * Real.cos (θ_U t) *
      Real.cos_sq_add_sin_sq (θ_V t)
  · linear_combination -(1 / 4) * R_V t ^ 2 * R_U t * Real.sin (θ_U t) *
      Real.cos_sq_add_sin_sq (θ_V t)

private lemma su3TimeAnsatz_fun0 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) :
    su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 0 = fun y ↦ c0 (y 0) • su3Gen 2 + Γ (y 0) • su3Gen 7 :=
  funext fun y ↦ by simp
private lemma su3TimeAnsatz_fun1 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) :
    su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 1 = fun y ↦ c1 (y 0) • su3Gen 3 + c2 (y 0) • su3Gen 4 :=
  funext fun y ↦ by simp
private lemma su3TimeAnsatz_fun2 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) :
    su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 2 = fun y ↦ c3 (y 0) • su3Gen 5 + c4 (y 0) • su3Gen 6 :=
  funext fun y ↦ by simp
private lemma su3TimeAnsatz_fun3 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) :
    su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 3 = fun y ↦ K1 (y 0) • su3Gen 2 + K2 (y 0) • su3Gen 7 :=
  funext fun y ↦ by simp

private lemma partialDeriv_time_pair {T1 T2 : su (Fin 3)} {a b : ℝ → ℝ} {x : Fin 4 → ℝ}
    (ha : DifferentiableAt ℝ a (x 0)) (hb : DifferentiableAt ℝ b (x 0)) :
    partialDeriv 0 (fun y ↦ a (y 0) • T1 + b (y 0) • T2) x =
      deriv a (x 0) • T1 + deriv b (x 0) • T2 := by
  rw [partialDeriv_add ((differentiableAt_coord_zero ha).smul_const T1)
      ((differentiableAt_coord_zero hb).smul_const T2),
    partialDeriv_smul_const (differentiableAt_coord_zero ha) T1,
    partialDeriv_smul_const (differentiableAt_coord_zero hb) T2,
    partialDeriv_comp_coord_self 0 a x, partialDeriv_comp_coord_self 0 b x]

private lemma partialDeriv_ne_zero_time_pair {T1 T2 : su (Fin 3)} {a b : ℝ → ℝ}
    {μ : Fin 4} (hμ : μ ≠ 0) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ a (y 0) • T1 + b (y 0) • T2) x = 0 :=
  partialDeriv_comp_coord_ne hμ (fun s ↦ a s • T1 + b s • T2) x

private lemma su3TimeAnsatz_dep (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) (μ : Fin 4) (y : Fin 4 → ℝ) :
    su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 μ y =
      su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 μ (fun _ ↦ y 0) := by fin_cases μ <;> simp

private lemma su3PolarAnsatz_dep (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) (μ : Fin 4)
    (y : Fin 4 → ℝ) : su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 μ y =
      su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 μ (fun _ ↦ y 0) := by
  rw [su3PolarAnsatz_def]; exact su3TimeAnsatz_dep c0 Γ _ _ _ _ K1 K2 μ y

private lemma ymContravariantField_space (A : Fin 4 → (Fin 4 → ℝ) → su (Fin 3))
    {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) (x : Fin 4 → ℝ) :
    ymContravariantField A μ ν x = ymFieldStrength A μ ν x := by
  rw [ymContravariantField_eq, minkowskiEta_diag_ne_zero hμ, minkowskiEta_diag_ne_zero hν]; norm_num

private lemma ymContravariantField_zero_space (A : Fin 4 → (Fin 4 → ℝ) → su (Fin 3))
    {ν : Fin 4} (hν : ν ≠ 0) (x : Fin 4 → ℝ) :
    ymContravariantField A 0 ν x = -ymFieldStrength A 0 ν x := by
  rw [ymContravariantField_eq, minkowskiEta_zero_zero, minkowskiEta_diag_ne_zero hν]; norm_num

private lemma ymContravariantField_space_zero (A : Fin 4 → (Fin 4 → ℝ) → su (Fin 3))
    {μ : Fin 4} (hμ : μ ≠ 0) (x : Fin 4 → ℝ) :
    ymContravariantField A μ 0 x = ymFieldStrength A 0 μ x := by
  rw [ymContravariantField_eq, minkowskiEta_diag_ne_zero hμ, minkowskiEta_zero_zero,
    ymFieldStrength_swap]; norm_num

private lemma partialDeriv_ymContravariantField_self (A : Fin 4 → (Fin 4 → ℝ) → su (Fin 3))
    (μ : Fin 4) (x : Fin 4 → ℝ) : partialDeriv μ (ymContravariantField A μ μ) x = 0 := by
  rw [show ymContravariantField A μ μ = 0 from funext fun y ↦ ymContravariantField_self _ μ y,
    partialDeriv_zero]

private lemma partialDeriv_time_const_of_ne_zero (A : Fin 4 → (Fin 4 → ℝ) → su (Fin 3))
    (hdep : ∀ μ y, A μ y = A μ (fun _ ↦ y 0)) {μ : Fin 4} (hμ : μ ≠ 0) (ν : Fin 4)
    (x : Fin 4 → ℝ) : partialDeriv μ (ymContravariantField A μ ν) x = 0 := by
  let f : ℝ → su (Fin 3) := fun s ↦ ymContravariantField A μ ν (fun _ ↦ s)
  have hcf : ymContravariantField A μ ν = fun y ↦ f (y 0) := funext fun y ↦ by
    have hp : ∀ α β : Fin 4, partialDeriv α (A β) y = partialDeriv α (A β) (fun _ ↦ y 0) :=
      fun α β ↦ by
      let g : ℝ → su (Fin 3) := fun s ↦ A β (fun _ ↦ s)
      rw [show A β = fun z ↦ g (z 0) from funext (hdep β)]
      by_cases hα : α = 0 <;> simp [hα]
    simp only [f, ymContravariantField_eq, ymFieldStrength_def, hp, hdep μ y, hdep ν y]
  rw [hcf]; exact partialDeriv_comp_coord_ne hμ f x

private lemma lie_cartan_partialDeriv_cartan (K1 K2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ⁅K1 (x 0) • su3Gen 2 + K2 (x 0) • su3Gen 7,
      partialDeriv 0 (fun y : Fin 4 → ℝ ↦ K1 (y 0) • su3Gen 2 + K2 (y 0) • su3Gen 7) x⁆ = 0 := by
  let g : ℝ → su (Fin 3) := fun s ↦ K1 s • su3Gen 2 + K2 s • su3Gen 7
  change ⁅g (x 0), partialDeriv 0 (fun y ↦ g (y 0)) x⁆ = 0
  rw [partialDeriv_comp_coord_self 0 g x]
  change ⁅g (x 0), deriv g (x 0)⁆ = 0
  by_cases hd : DifferentiableAt ℝ g (x 0)
  · let A : Matrix (Fin 3) (Fin 3) ℂ := (g (x 0) : Matrix (Fin 3) (Fin 3) ℂ)
    let L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun B ↦ A * B - B * A
        map_add' := fun B C ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun r B ↦ by simp [smul_sub] }
    let ad : su (Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
      (⟨L, L.continuous_of_finiteDimensional⟩ :
        Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ).comp (suValCLM (Fin 3))
    have had : ∀ Y : su (Fin 3),
        ad Y = ((⁅g (x 0), Y⁆ : su (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ) := fun Y ↦ by
      dsimp only [ad, L, A]; rw [ContinuousLinearMap.comp_apply, suValCLM_apply]; rfl
    have hc := (ad.hasFDerivAt.comp_hasDerivAt (x 0) hd.hasDerivAt).deriv
    have h0 : ad ∘ g = fun _ ↦ 0 := funext fun s ↦ by
      rw [Function.comp_apply, had, bracket_cartan_cartan, ZeroMemClass.coe_zero]
    apply Subtype.ext
    erw [← had, ← hc, h0, deriv_const, ZeroMemClass.coe_zero]
  · have hdz : deriv g (x 0) = 0 := deriv_zero_of_not_differentiableAt hd
    rw [hdz, lie_zero]

private lemma su3_v_combo_eq_zero_iff (a b : ℝ) :
    a • su3Gen 3 + b • su3Gen 4 = 0 ↔ a = 0 ∧ b = 0 := by
  simpa using su3_combo8_eq_zero_iff 0 0 0 a b 0 0 0

private lemma su3_u_combo_eq_zero_iff (a b : ℝ) :
    a • su3Gen 5 + b • su3Gen 6 = 0 ↔ a = 0 ∧ b = 0 := by
  simpa using su3_combo8_eq_zero_iff 0 0 0 0 0 a b 0

private lemma su3_polar_combo_zero_iff {T1 T2 : su (Fin 3)}
    (hT : ∀ a b : ℝ, a • T1 + b • T2 = 0 ↔ a = 0 ∧ b = 0) (M θ : ℝ) :
    -(M * Real.cos θ) • T1 - (M * Real.sin θ) • T2 = 0 ↔ M = 0 := by
  rw [show -(M * Real.cos θ) • T1 - (M * Real.sin θ) • T2 =
      (-(M * Real.cos θ)) • T1 + (-(M * Real.sin θ)) • T2 by module, hT]
  refine ⟨fun ⟨hc, hs⟩ ↦ sq_eq_zero_iff.mp ?_, by rintro rfl; simp⟩
  linear_combination -(M * Real.cos θ) * hc - M * Real.sin θ * hs -
    M ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma traceBilinForm_su3_pair (a b : Fin 8) (hab : a ≠ b) (u v : ℝ) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3)
        ((u • su3Gen a + v • su3Gen b : su (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ)
        ((u • su3Gen a + v • su3Gen b : su (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ) =
      (1 / 2) * (u ^ 2 + v ^ 2) := by
  rw [AddMemClass.coe_add, SetLike.val_smul, SetLike.val_smul]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    traceBilinForm_su3Gen, hab, hab.symm, ↓reduceIte]
  ring

private lemma su3_rot_vec_eq (k x y : ℝ) (T1 T2 : su (Fin 3)) :
    (k * x) • T2 - (k * y) • T1 = (-(k * y)) • T1 + (k * x) • T2 := by module

private lemma traceBilinForm_su3_rot (a b : Fin 8) (hab : a ≠ b) (k : ℝ)
    (R θ : ℝ → ℝ) (t : ℝ) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3)
        (((k * su3PolarX R θ t) • su3Gen b - (k * su3PolarY R θ t) • su3Gen a : su (Fin 3)) :
          Matrix (Fin 3) (Fin 3) ℂ)
        (((k * su3PolarX R θ t) • su3Gen b - (k * su3PolarY R θ t) • su3Gen a : su (Fin 3)) :
          Matrix (Fin 3) (Fin 3) ℂ) = (1 / 2) * (k ^ 2 * R t ^ 2) := by
  rw [su3_rot_vec_eq, traceBilinForm_su3_pair a b hab]
  linear_combination (1 / 2) * k ^ 2 * su3PolarX_sq_add_su3PolarY_sq R θ t

private lemma partialDeriv_neg_polar_pair {T1 T2 : su (Fin 3)} {R θ : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hR' : DifferentiableAt ℝ (deriv R) (x 0)) (hθ : DifferentiableAt ℝ θ (x 0)) :
    partialDeriv 0 (fun y ↦ (-(deriv R (y 0) * Real.cos (θ (y 0)))) • T1 +
      (-(deriv R (y 0) * Real.sin (θ (y 0)))) • T2) x =
      -(deriv (deriv R) (x 0) * Real.cos (θ (x 0)) -
          deriv R (x 0) * deriv θ (x 0) * Real.sin (θ (x 0))) • T1 -
        (deriv (deriv R) (x 0) * Real.sin (θ (x 0)) +
          deriv R (x 0) * deriv θ (x 0) * Real.cos (θ (x 0))) • T2 := by
  rw [partialDeriv_time_pair (a := fun s ↦ -(deriv R s * Real.cos (θ s)))
      (b := fun s ↦ -(deriv R s * Real.sin (θ s)))
      (hR'.mul (Real.differentiableAt_cos.comp (x 0) hθ)).neg
      (hR'.mul (Real.differentiableAt_sin.comp (x 0) hθ)).neg,
    deriv.fun_neg, deriv.fun_neg, ← su3PolarX_def, ← su3PolarY_def,
    (hasDerivAt_su3PolarX hR' hθ).deriv, (hasDerivAt_su3PolarY hR' hθ).deriv]
  module

private lemma su3TildeKV_elliptic_id (f : ℝ → ℝ) (t : ℝ) :
    su3TildeKV (fun s ↦ (1 / 2) * f s) (fun s ↦ (Real.sqrt 3 / 2) * f s) t = f t := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [su3TildeKV_def]; dsimp only; linear_combination (1 / 4) * f t * hsq

private lemma su3TildeKU_elliptic_id (f : ℝ → ℝ) (t : ℝ) :
    su3TildeKU (fun s ↦ -(1 / 2) * f s) (fun s ↦ (Real.sqrt 3 / 2) * f s) t = f t := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [su3TildeKU_def]; dsimp only; linear_combination (1 / 4) * f t * hsq

/-! ### Field strengths and kinetic cancellation -/

/-- Exact `F_{01}` field strength for `su3TimeAnsatz`. -/
theorem ymFieldStrength_su3TimeAnsatz_01 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hc1 : DifferentiableAt ℝ c1 (x 0)) (hc2 : DifferentiableAt ℝ c2 (x 0)) :
    ymFieldStrength (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 0 1 x =
      (deriv c1 (x 0) - su3TildeCV c0 Γ (x 0) * c2 (x 0)) • su3Gen 3 +
        (deriv c2 (x 0) + su3TildeCV c0 Γ (x 0) * c1 (x 0)) • su3Gen 4 := by
  rw [ymFieldStrength_def, su3TimeAnsatz_fun1, su3TimeAnsatz_fun0, partialDeriv_time_pair hc1 hc2,
    partialDeriv_ne_zero_time_pair (by decide : (1 : Fin 4) ≠ 0), sub_zero]
  dsimp only; rw [bracket_cartan_v, su3TildeCV_def]; module

/-- Exact `F_{02}` field strength for `su3TimeAnsatz`. -/
theorem ymFieldStrength_su3TimeAnsatz_02 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hc3 : DifferentiableAt ℝ c3 (x 0)) (hc4 : DifferentiableAt ℝ c4 (x 0)) :
    ymFieldStrength (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 0 2 x =
      (deriv c3 (x 0) - su3TildeCU c0 Γ (x 0) * c4 (x 0)) • su3Gen 5 +
        (deriv c4 (x 0) + su3TildeCU c0 Γ (x 0) * c3 (x 0)) • su3Gen 6 := by
  rw [ymFieldStrength_def, su3TimeAnsatz_fun2, su3TimeAnsatz_fun0, partialDeriv_time_pair hc3 hc4,
    partialDeriv_ne_zero_time_pair (by decide : (2 : Fin 4) ≠ 0), sub_zero]
  dsimp only; rw [bracket_cartan_u, su3TildeCU_def]; module

/-- Exact `F_{03}` field strength for `su3TimeAnsatz`. -/
theorem ymFieldStrength_su3TimeAnsatz_03 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hK1 : DifferentiableAt ℝ K1 (x 0)) (hK2 : DifferentiableAt ℝ K2 (x 0)) :
    ymFieldStrength (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 0 3 x =
      deriv K1 (x 0) • su3Gen 2 + deriv K2 (x 0) • su3Gen 7 := by
  rw [ymFieldStrength_def, su3TimeAnsatz_fun3, su3TimeAnsatz_fun0, partialDeriv_time_pair hK1 hK2,
    partialDeriv_ne_zero_time_pair (by decide : (3 : Fin 4) ≠ 0), sub_zero]
  dsimp only; rw [bracket_cartan_cartan, add_zero]

/-- Exact `F_{12} = [A_x, A_y]` I-spin commutator field strength for `su3TimeAnsatz`. -/
theorem ymFieldStrength_su3TimeAnsatz_12 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymFieldStrength (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 1 2 x =
      ((1 / 2) * (c1 (x 0) * c4 (x 0) - c2 (x 0) * c3 (x 0))) • su3Gen 0 +
        ((1 / 2) * (c1 (x 0) * c3 (x 0) + c2 (x 0) * c4 (x 0))) • su3Gen 1 := by
  rw [ymFieldStrength_def, su3TimeAnsatz_fun2, su3TimeAnsatz_fun1,
    partialDeriv_ne_zero_time_pair (by decide : (1 : Fin 4) ≠ 0),
    partialDeriv_ne_zero_time_pair (by decide : (2 : Fin 4) ≠ 0), sub_zero, zero_add]
  dsimp only; rw [bracket_v_u]

/-- Exact `F_{31}` field strength for `su3TimeAnsatz`. -/
theorem ymFieldStrength_su3TimeAnsatz_31 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymFieldStrength (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 3 1 x =
      (su3TildeKV K1 K2 (x 0) * c1 (x 0)) • su3Gen 4 -
        (su3TildeKV K1 K2 (x 0) * c2 (x 0)) • su3Gen 3 := by
  rw [ymFieldStrength_def, su3TimeAnsatz_fun1, su3TimeAnsatz_fun3,
    partialDeriv_ne_zero_time_pair (by decide : (3 : Fin 4) ≠ 0),
    partialDeriv_ne_zero_time_pair (by decide : (1 : Fin 4) ≠ 0), sub_zero, zero_add]
  dsimp only; rw [bracket_cartan_v, su3TildeKV_def]; module

/-- Exact `F_{32}` field strength for `su3TimeAnsatz`. -/
theorem ymFieldStrength_su3TimeAnsatz_32 (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymFieldStrength (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 3 2 x =
      (su3TildeKU K1 K2 (x 0) * c3 (x 0)) • su3Gen 6 -
        (su3TildeKU K1 K2 (x 0) * c4 (x 0)) • su3Gen 5 := by
  rw [ymFieldStrength_def, su3TimeAnsatz_fun2, su3TimeAnsatz_fun3,
    partialDeriv_ne_zero_time_pair (by decide : (3 : Fin 4) ≠ 0),
    partialDeriv_ne_zero_time_pair (by decide : (2 : Fin 4) ≠ 0), sub_zero, zero_add]
  dsimp only; rw [bracket_cartan_u, su3TildeKU_def]; module

/-- Polar V-spin `F_{01}` field strength before locking. -/
theorem ymFieldStrength_su3PolarAnsatz_01 (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hRV : DifferentiableAt ℝ R_V (x 0)) (hθV : DifferentiableAt ℝ θ_V (x 0)) :
    ymFieldStrength (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 1 x =
      (deriv R_V (x 0) * Real.cos (θ_V (x 0)) -
          R_V (x 0) * (deriv θ_V (x 0) + su3TildeCV c0 Γ (x 0)) * Real.sin (θ_V (x 0))) •
          su3Gen 3 +
        (deriv R_V (x 0) * Real.sin (θ_V (x 0)) +
          R_V (x 0) * (deriv θ_V (x 0) + su3TildeCV c0 Γ (x 0)) * Real.cos (θ_V (x 0))) •
          su3Gen 4 := by
  rw [su3PolarAnsatz_def, ymFieldStrength_su3TimeAnsatz_01 c0 Γ _ _ _ _ K1 K2
    (hasDerivAt_su3PolarX hRV hθV).differentiableAt (hasDerivAt_su3PolarY hRV hθV).differentiableAt,
    (hasDerivAt_su3PolarX hRV hθV).deriv, (hasDerivAt_su3PolarY hRV hθV).deriv,
    su3PolarX_apply, su3PolarY_apply]
  congr 1 <;> congr 1 <;> ring

/-- Polar U-spin `F_{02}` field strength before locking. -/
theorem ymFieldStrength_su3PolarAnsatz_02 (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hRU : DifferentiableAt ℝ R_U (x 0)) (hθU : DifferentiableAt ℝ θ_U (x 0)) :
    ymFieldStrength (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 2 x =
      (deriv R_U (x 0) * Real.cos (θ_U (x 0)) -
          R_U (x 0) * (deriv θ_U (x 0) + su3TildeCU c0 Γ (x 0)) * Real.sin (θ_U (x 0))) •
          su3Gen 5 +
        (deriv R_U (x 0) * Real.sin (θ_U (x 0)) +
          R_U (x 0) * (deriv θ_U (x 0) + su3TildeCU c0 Γ (x 0)) * Real.cos (θ_U (x 0))) •
          su3Gen 6 := by
  rw [su3PolarAnsatz_def, ymFieldStrength_su3TimeAnsatz_02 c0 Γ _ _ _ _ K1 K2
    (hasDerivAt_su3PolarX hRU hθU).differentiableAt (hasDerivAt_su3PolarY hRU hθU).differentiableAt,
    (hasDerivAt_su3PolarX hRU hθU).deriv, (hasDerivAt_su3PolarY hRU hθU).deriv,
    su3PolarX_apply, su3PolarY_apply]
  congr 1 <;> congr 1 <;> ring

/-- Kinetic cancellation in the V-spin sector (`su3TildeCV = -deriv θ_V`). -/
theorem su3_kinetic_cancellation_F01 (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hRV : DifferentiableAt ℝ R_V (x 0)) (hθV : DifferentiableAt ℝ θ_V (x 0))
    (hlock : su3TildeCV c0 Γ (x 0) = -deriv θ_V (x 0)) :
    ymFieldStrength (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 1 x =
      (deriv R_V (x 0) * Real.cos (θ_V (x 0))) • su3Gen 3 +
        (deriv R_V (x 0) * Real.sin (θ_V (x 0))) • su3Gen 4 := by
  rw [ymFieldStrength_su3PolarAnsatz_01 c0 Γ R_V θ_V R_U θ_U K1 K2 hRV hθV, hlock]; simp

/-- Kinetic cancellation in the U-spin sector (`su3TildeCU = -deriv θ_U`). -/
theorem su3_kinetic_cancellation_F02 (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hRU : DifferentiableAt ℝ R_U (x 0)) (hθU : DifferentiableAt ℝ θ_U (x 0))
    (hlock : su3TildeCU c0 Γ (x 0) = -deriv θ_U (x 0)) :
    ymFieldStrength (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 2 x =
      (deriv R_U (x 0) * Real.cos (θ_U (x 0))) • su3Gen 5 +
        (deriv R_U (x 0) * Real.sin (θ_U (x 0))) • su3Gen 6 := by
  rw [ymFieldStrength_su3PolarAnsatz_02 c0 Γ R_V θ_V R_U θ_U K1 K2 hRU hθU, hlock]; simp

/-! ### Gauss law ideal, Cartan algebraic locking, and four-branch bifurcation -/

/-- Exact temporal Yang-Mills current (Gauss law, `ν = 0`) for `su3TimeAnsatz`. -/
theorem ymCurrent_su3TimeAnsatz_zero (c0 Γ c1 c2 c3 c4 K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hc1 : DifferentiableAt ℝ c1 (x 0)) (hc2 : DifferentiableAt ℝ c2 (x 0))
    (hc3 : DifferentiableAt ℝ c3 (x 0)) (hc4 : DifferentiableAt ℝ c4 (x 0)) :
    ymCurrent (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 0 x =
      ((c1 (x 0) * deriv c2 (x 0) - c2 (x 0) * deriv c1 (x 0)) +
          su3TildeCV c0 Γ (x 0) * (c1 (x 0) ^ 2 + c2 (x 0) ^ 2)) • su3YV +
        ((c3 (x 0) * deriv c4 (x 0) - c4 (x 0) * deriv c3 (x 0)) +
          su3TildeCU c0 Γ (x 0) * (c3 (x 0) ^ 2 + c4 (x 0) ^ 2)) • su3YU := by
  have hdep := su3TimeAnsatz_dep c0 Γ c1 c2 c3 c4 K1 K2
  have hbr3 : ⁅su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2 3 x,
      ymFieldStrength (su3TimeAnsatz c0 Γ c1 c2 c3 c4 K1 K2) 0 3 x⁆ = 0 := by
    rw [ymFieldStrength_def, su3TimeAnsatz_fun0, su3TimeAnsatz_fun3,
      partialDeriv_ne_zero_time_pair (by decide : (3 : Fin 4) ≠ 0), sub_zero]
    dsimp only; rw [bracket_cartan_cartan, add_zero]
    exact lie_cartan_partialDeriv_cartan K1 K2 x
  rw [ymCurrent_def, Fin.sum_univ_four, partialDeriv_ymContravariantField_self,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (1 : Fin 4) ≠ 0) 0 x,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (2 : Fin 4) ≠ 0) 0 x,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (3 : Fin 4) ≠ 0) 0 x,
    ymContravariantField_space_zero _ (by decide : (1 : Fin 4) ≠ 0),
    ymContravariantField_space_zero _ (by decide : (2 : Fin 4) ≠ 0),
    ymContravariantField_space_zero _ (by decide : (3 : Fin 4) ≠ 0),
    ymFieldStrength_su3TimeAnsatz_01 c0 Γ c1 c2 c3 c4 K1 K2 hc1 hc2,
    ymFieldStrength_su3TimeAnsatz_02 c0 Γ c1 c2 c3 c4 K1 K2 hc3 hc4, hbr3]
  simp only [ymContravariantField_self, lie_zero, add_zero, zero_add, su3TimeAnsatz_apply]
  rw [bracket_v_v, bracket_u_u]
  congr 1 <;> congr 1 <;> ring

/-- Exact temporal Yang-Mills current (Gauss law, `ν = 0`) for `su3PolarAnsatz`. -/
theorem ymCurrent_su3PolarAnsatz_zero (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hRV : DifferentiableAt ℝ R_V (x 0)) (hθV : DifferentiableAt ℝ θ_V (x 0))
    (hRU : DifferentiableAt ℝ R_U (x 0)) (hθU : DifferentiableAt ℝ θ_U (x 0)) :
    ymCurrent (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 x =
      (R_V (x 0) ^ 2 * (deriv θ_V (x 0) + su3TildeCV c0 Γ (x 0))) • su3YV +
        (R_U (x 0) ^ 2 * (deriv θ_U (x 0) + su3TildeCU c0 Γ (x 0))) • su3YU := by
  rw [su3PolarAnsatz_def, ymCurrent_su3TimeAnsatz_zero c0 Γ _ _ _ _ K1 K2
    (hasDerivAt_su3PolarX hRV hθV).differentiableAt (hasDerivAt_su3PolarY hRV hθV).differentiableAt
    (hasDerivAt_su3PolarX hRU hθU).differentiableAt (hasDerivAt_su3PolarY hRU hθU).differentiableAt,
    polar_ang_mom hRV hθV, polar_ang_mom hRU hθU, su3PolarX_sq_add_su3PolarY_sq,
    su3PolarX_sq_add_su3PolarY_sq]
  congr 1 <;> congr 1 <;> ring

/-- Gauss current when the U-spin sector is dormant (`R_U = 0`, no `θ_U` regularity). -/
theorem ymCurrent_su3PolarAnsatz_zero_of_RU_zero (c0 Γ R_V θ_V θ_U K1 K2 : ℝ → ℝ)
    {x : Fin 4 → ℝ} (hRV : DifferentiableAt ℝ R_V (x 0)) (hθV : DifferentiableAt ℝ θ_V (x 0)) :
    ymCurrent (su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2) 0 x =
      (R_V (x 0) ^ 2 * (deriv θ_V (x 0) + su3TildeCV c0 Γ (x 0))) • su3YV := by
  rw [show su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2 = su3PolarAnsatz c0 Γ R_V θ_V 0 0 K1 K2 by
      funext μ y; simp,
    ymCurrent_su3PolarAnsatz_zero c0 Γ R_V θ_V 0 0 K1 K2 hRV hθV
      (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ))]
  simp

/-- Gauss current when the V-spin sector is dormant (`R_V = 0`, no `θ_V` regularity). -/
theorem ymCurrent_su3PolarAnsatz_zero_of_RV_zero (c0 Γ θ_V R_U θ_U K1 K2 : ℝ → ℝ)
    {x : Fin 4 → ℝ} (hRU : DifferentiableAt ℝ R_U (x 0)) (hθU : DifferentiableAt ℝ θ_U (x 0)) :
    ymCurrent (su3PolarAnsatz c0 Γ 0 θ_V R_U θ_U K1 K2) 0 x =
      (R_U (x 0) ^ 2 * (deriv θ_U (x 0) + su3TildeCU c0 Γ (x 0))) • su3YU := by
  rw [show su3PolarAnsatz c0 Γ 0 θ_V R_U θ_U K1 K2 = su3PolarAnsatz c0 Γ 0 0 R_U θ_U K1 K2 by
      funext μ y; simp,
    ymCurrent_su3PolarAnsatz_zero c0 Γ 0 0 R_U θ_U K1 K2
      (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ)) hRU hθU]
  simp

/-- Unconditional vanishing of the Gauss current when `R_V = 0` and `R_U = 0`. -/
theorem ymCurrent_su3PolarAnsatz_zero_of_zero (c0 Γ θ_V θ_U K1 K2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymCurrent (su3PolarAnsatz c0 Γ 0 θ_V 0 θ_U K1 K2) 0 x = 0 := by
  rw [show su3PolarAnsatz c0 Γ 0 θ_V 0 θ_U K1 K2 = su3PolarAnsatz c0 Γ 0 0 0 θ_U K1 K2 by
      funext μ y; simp,
    ymCurrent_su3PolarAnsatz_zero_of_RU_zero c0 Γ 0 0 θ_U K1 K2
      (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ))]
  simp

/-- Linear independence of the V-spin and U-spin Cartan generators `{Y_V, Y_U}` in `su(3)`. -/
theorem linearIndependent_su3YV_su3YU : LinearIndependent ℝ ![su3YV, su3YU] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, su3YV_def, su3YU_def]
    at hc
  have hcomb : ((1 / 2) * (c 0 - c 1)) • su3Gen 2 +
      ((Real.sqrt 3 / 2) * (c 0 + c 1)) • su3Gen 7 = 0 := by rw [← hc]; module
  obtain ⟨h1, h2⟩ := (su3Cartan_combo_eq_zero_iff _ _).mp hcomb
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hc_sub : c 0 - c 1 = 0 := by linarith
  have hc_add : c 0 + c 1 = 0 := (mul_eq_zero.mp h2).resolve_left (div_ne_zero hs two_ne_zero)
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith

/-- Coordinate-vanishing equivalence for `{Y_V, Y_U}` combinations. -/
theorem su3YV_su3YU_combo_eq_zero_iff (a b : ℝ) :
    a • su3YV + b • su3YU = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hli := Fintype.linearIndependent_iff.mp linearIndependent_su3YV_su3YU ![a, b]
    (by simpa [Fin.sum_univ_two] using h)
  exact ⟨hli 0, hli 1⟩

/-- Primary algebraic Gauss ideal `I_Gauss`: `R_V² (θ̇_V + c̃_V) = 0 ∧ R_U² (θ̇_U + c̃_U) = 0`. -/
def su3GaussIdeal (c0 Γ R_V θ_V R_U θ_U : ℝ → ℝ) (t : ℝ) : Prop :=
  R_V t ^ 2 * (deriv θ_V t + su3TildeCV c0 Γ t) = 0 ∧
    R_U t ^ 2 * (deriv θ_U t + su3TildeCU c0 Γ t) = 0

theorem su3GaussIdeal_iff (c0 Γ R_V θ_V R_U θ_U : ℝ → ℝ) (t : ℝ) :
    su3GaussIdeal c0 Γ R_V θ_V R_U θ_U t ↔
      R_V t ^ 2 * (deriv θ_V t + su3TildeCV c0 Γ t) = 0 ∧
        R_U t ^ 2 * (deriv θ_U t + su3TildeCU c0 Γ t) = 0 := by unfold su3GaussIdeal; rfl

/-- Exact equivalence between the temporal Yang-Mills equation and `su3GaussIdeal`. -/
theorem ymCurrent_su3PolarAnsatz_zero_eq_zero_iff (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ)
    {x : Fin 4 → ℝ} (hRV : DifferentiableAt ℝ R_V (x 0)) (hθV : DifferentiableAt ℝ θ_V (x 0))
    (hRU : DifferentiableAt ℝ R_U (x 0)) (hθU : DifferentiableAt ℝ θ_U (x 0)) :
    ymCurrent (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 x = 0 ↔
      su3GaussIdeal c0 Γ R_V θ_V R_U θ_U (x 0) := by
  rw [ymCurrent_su3PolarAnsatz_zero c0 Γ R_V θ_V R_U θ_U K1 K2 hRV hθV hRU hθU,
    su3YV_su3YU_combo_eq_zero_iff, su3GaussIdeal_iff]

/-- Algebraic Cartan locking equivalence between `(c̃_V, c̃_U)` and `(c₀, Γ)`. -/
theorem su3Cartan_locking_iff (c0 Γ θ_V θ_U : ℝ → ℝ) (t : ℝ) :
    (su3TildeCV c0 Γ t = -deriv θ_V t ∧ su3TildeCU c0 Γ t = -deriv θ_U t) ↔
      (c0 t = -(deriv θ_V t - deriv θ_U t) ∧
        Γ t = -(1 / Real.sqrt 3) * (deriv θ_V t + deriv θ_U t)) := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [su3TildeCV_def, su3TildeCU_def]; dsimp only
  constructor
  · rintro ⟨hV, hU⟩; refine ⟨by linarith, ?_⟩; field_simp [hs]; linarith
  · rintro ⟨hc0, hΓ⟩; rw [hc0, hΓ]; constructor <;> · field_simp [hs]; linarith [hsq]

/-- Exhaustive four-branch algebraic bifurcation of `su3GaussIdeal` at `t`. -/
theorem su3GaussIdeal_bifurcation (c0 Γ R_V θ_V R_U θ_U : ℝ → ℝ) (t : ℝ) :
    su3GaussIdeal c0 Γ R_V θ_V R_U θ_U t ↔
      (R_V t = 0 ∧ R_U t = 0) ∨
      (R_V t ≠ 0 ∧ R_U t = 0 ∧ su3TildeCV c0 Γ t = -deriv θ_V t) ∨
      (R_V t = 0 ∧ R_U t ≠ 0 ∧ su3TildeCU c0 Γ t = -deriv θ_U t) ∨
      (R_V t ≠ 0 ∧ R_U t ≠ 0 ∧ c0 t = -(deriv θ_V t - deriv θ_U t) ∧
        Γ t = -(1 / Real.sqrt 3) * (deriv θ_V t + deriv θ_U t)) := by
  rw [su3GaussIdeal_iff]
  constructor
  · rintro ⟨hV, hU⟩
    have hV' := (mul_eq_zero.mp hV).imp sq_eq_zero_iff.mp eq_neg_of_add_eq_zero_right
    have hU' := (mul_eq_zero.mp hU).imp sq_eq_zero_iff.mp eq_neg_of_add_eq_zero_right
    by_cases hv0 : R_V t = 0 <;> by_cases hu0 : R_U t = 0
    · exact Or.inl ⟨hv0, hu0⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hv0, hu0, hU'.resolve_left hu0⟩))
    · exact Or.inr (Or.inl ⟨hv0, hu0, hV'.resolve_left hv0⟩)
    · have hlock := (su3Cartan_locking_iff c0 Γ θ_V θ_U t).mp
        ⟨hV'.resolve_left hv0, hU'.resolve_left hu0⟩
      exact Or.inr (Or.inr (Or.inr ⟨hv0, hu0, hlock.1, hlock.2⟩))
  · rintro (⟨hv, hu⟩ | ⟨_, hu, hV⟩ | ⟨hv, _, hU⟩ | ⟨_, _, hc0, hΓ⟩)
    · simp [hv, hu]
    · exact ⟨by rw [hV, add_neg_cancel, mul_zero], by simp [hu]⟩
    · exact ⟨by simp [hv], by rw [hU, add_neg_cancel, mul_zero]⟩
    · obtain ⟨hV, hU⟩ := (su3Cartan_locking_iff c0 Γ θ_V θ_U t).mpr ⟨hc0, hΓ⟩
      exact ⟨by rw [hV, add_neg_cancel, mul_zero], by rw [hU, add_neg_cancel, mul_zero]⟩

/-! ### Spatial Yang-Mills currents (`ν = 1, 2, 3`) -/

/-- Exact `ν = 1` Yang-Mills current under V-spin kinetic cancellation `su3TildeCV = -deriv θ_V`.
Includes the exact `[A_x, A_y]` I-spin commutator contribution `+(1/4) R_U² R_V`. -/
theorem ymCurrent_su3PolarAnsatz_one (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hRV : Differentiable ℝ R_V) (hRV' : DifferentiableAt ℝ (deriv R_V) (x 0))
    (hθV : Differentiable ℝ θ_V) (hlock : ∀ t, su3TildeCV c0 Γ t = -deriv θ_V t) :
    ymCurrent (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 1 x =
      -((deriv (deriv R_V) (x 0) +
          (su3TildeKV K1 K2 (x 0) ^ 2 + (1 / 4) * R_U (x 0) ^ 2) * R_V (x 0)) *
          Real.cos (θ_V (x 0))) • su3Gen 3 -
        ((deriv (deriv R_V) (x 0) +
          (su3TildeKV K1 K2 (x 0) ^ 2 + (1 / 4) * R_U (x 0) ^ 2) * R_V (x 0)) *
          Real.sin (θ_V (x 0))) • su3Gen 4 := by
  have hdep := su3PolarAnsatz_dep c0 Γ R_V θ_V R_U θ_U K1 K2
  have hcf0 : ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 1 =
      fun y ↦ (-(deriv R_V (y 0) * Real.cos (θ_V (y 0)))) • su3Gen 3 +
        (-(deriv R_V (y 0) * Real.sin (θ_V (y 0)))) • su3Gen 4 := funext fun y ↦ by
    rw [ymContravariantField_zero_space _ (by decide), su3_kinetic_cancellation_F01 c0 Γ R_V θ_V R_U
      θ_U K1 K2 (hRV (y 0)) (hθV (y 0)) (hlock (y 0))]; module
  have hpd0 := hcf0 ▸ partialDeriv_neg_polar_pair (T1 := su3Gen 3) (T2 := su3Gen 4) hRV' (hθV (x 0))
  have hbr0 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 0 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 1 x⁆ =
      (su3TildeCV c0 Γ (x 0) * deriv R_V (x 0) * Real.sin (θ_V (x 0))) • su3Gen 3 -
        (su3TildeCV c0 Γ (x 0) * deriv R_V (x 0) * Real.cos (θ_V (x 0))) • su3Gen 4 := by
    rw [hcf0, su3PolarAnsatz_def, su3TimeAnsatz_apply, bracket_cartan_v, su3TildeCV_def]; module
  have hbr2 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 2 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 2 1 x⁆ =
      -((1 / 4) * R_U (x 0) ^ 2 * R_V (x 0) * Real.cos (θ_V (x 0))) • su3Gen 3 -
        ((1 / 4) * R_U (x 0) ^ 2 * R_V (x 0) * Real.sin (θ_V (x 0))) • su3Gen 4 := by
    rw [ymContravariantField_space _ (by decide) (by decide), ymFieldStrength_swap,
      su3PolarAnsatz_def, ymFieldStrength_su3TimeAnsatz_12, su3TimeAnsatz_apply]
    exact bracket_u_vu R_V θ_V R_U θ_U (x 0)
  have hbr3 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 3 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 3 1 x⁆ =
      -(su3TildeKV K1 K2 (x 0) ^ 2 * R_V (x 0) * Real.cos (θ_V (x 0))) • su3Gen 3 -
        (su3TildeKV K1 K2 (x 0) ^ 2 * R_V (x 0) * Real.sin (θ_V (x 0))) • su3Gen 4 := by
    rw [ymContravariantField_space _ (by decide) (by decide), su3PolarAnsatz_def,
      ymFieldStrength_su3TimeAnsatz_31, su3TimeAnsatz_apply, su3_rot_vec_eq, bracket_cartan_v,
      su3TildeKV_def, su3PolarX_apply, su3PolarY_apply]; module
  rw [ymCurrent_def, Fin.sum_univ_four, partialDeriv_ymContravariantField_self,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (2 : Fin 4) ≠ 0) 1 x,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (3 : Fin 4) ≠ 0) 1 x]
  simp only [ymContravariantField_self, lie_zero, add_zero, zero_add, hpd0, hbr0, hbr2, hbr3,
    hlock (x 0)]; module

/-- Exact `ν = 2` Yang-Mills current under U-spin kinetic cancellation `su3TildeCU = -deriv θ_U`.
Includes the exact `[A_x, A_y]` I-spin commutator contribution `+(1/4) R_V² R_U`. -/
theorem ymCurrent_su3PolarAnsatz_two (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hRU : Differentiable ℝ R_U) (hRU' : DifferentiableAt ℝ (deriv R_U) (x 0))
    (hθU : Differentiable ℝ θ_U) (hlock : ∀ t, su3TildeCU c0 Γ t = -deriv θ_U t) :
    ymCurrent (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 2 x =
      -((deriv (deriv R_U) (x 0) +
          (su3TildeKU K1 K2 (x 0) ^ 2 + (1 / 4) * R_V (x 0) ^ 2) * R_U (x 0)) *
          Real.cos (θ_U (x 0))) • su3Gen 5 -
        ((deriv (deriv R_U) (x 0) +
          (su3TildeKU K1 K2 (x 0) ^ 2 + (1 / 4) * R_V (x 0) ^ 2) * R_U (x 0)) *
          Real.sin (θ_U (x 0))) • su3Gen 6 := by
  have hdep := su3PolarAnsatz_dep c0 Γ R_V θ_V R_U θ_U K1 K2
  have hcf0 : ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 2 =
      fun y ↦ (-(deriv R_U (y 0) * Real.cos (θ_U (y 0)))) • su3Gen 5 +
        (-(deriv R_U (y 0) * Real.sin (θ_U (y 0)))) • su3Gen 6 := funext fun y ↦ by
    rw [ymContravariantField_zero_space _ (by decide), su3_kinetic_cancellation_F02 c0 Γ R_V θ_V R_U
      θ_U K1 K2 (hRU (y 0)) (hθU (y 0)) (hlock (y 0))]; module
  have hpd0 := hcf0 ▸ partialDeriv_neg_polar_pair (T1 := su3Gen 5) (T2 := su3Gen 6) hRU' (hθU (x 0))
  have hbr0 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 0 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 2 x⁆ =
      (su3TildeCU c0 Γ (x 0) * deriv R_U (x 0) * Real.sin (θ_U (x 0))) • su3Gen 5 -
        (su3TildeCU c0 Γ (x 0) * deriv R_U (x 0) * Real.cos (θ_U (x 0))) • su3Gen 6 := by
    rw [hcf0, su3PolarAnsatz_def, su3TimeAnsatz_apply, bracket_cartan_u, su3TildeCU_def]; module
  have hbr1 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 1 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 1 2 x⁆ =
      -((1 / 4) * R_V (x 0) ^ 2 * R_U (x 0) * Real.cos (θ_U (x 0))) • su3Gen 5 -
        ((1 / 4) * R_V (x 0) ^ 2 * R_U (x 0) * Real.sin (θ_U (x 0))) • su3Gen 6 := by
    rw [ymContravariantField_space _ (by decide) (by decide), su3PolarAnsatz_def,
      ymFieldStrength_su3TimeAnsatz_12, su3TimeAnsatz_apply]
    exact bracket_v_vu R_V θ_V R_U θ_U (x 0)
  have hbr3 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 3 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 3 2 x⁆ =
      -(su3TildeKU K1 K2 (x 0) ^ 2 * R_U (x 0) * Real.cos (θ_U (x 0))) • su3Gen 5 -
        (su3TildeKU K1 K2 (x 0) ^ 2 * R_U (x 0) * Real.sin (θ_U (x 0))) • su3Gen 6 := by
    rw [ymContravariantField_space _ (by decide) (by decide), su3PolarAnsatz_def,
      ymFieldStrength_su3TimeAnsatz_32, su3TimeAnsatz_apply, su3_rot_vec_eq, bracket_cartan_u,
      su3TildeKU_def, su3PolarX_apply, su3PolarY_apply]; module
  rw [ymCurrent_def, Fin.sum_univ_four, partialDeriv_ymContravariantField_self,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (1 : Fin 4) ≠ 0) 2 x,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (3 : Fin 4) ≠ 0) 2 x]
  simp only [ymContravariantField_self, lie_zero, add_zero, zero_add, hpd0, hbr0, hbr1, hbr3,
    hlock (x 0)]; module

/-- Unconditional vanishing of the `ν = 1` current when `R_V = 0`. -/
theorem ymCurrent_su3PolarAnsatz_one_of_RV_zero (c0 Γ θ_V R_U θ_U K1 K2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymCurrent (su3PolarAnsatz c0 Γ 0 θ_V R_U θ_U K1 K2) 1 x = 0 := by
  have hzero : ∀ μ : Fin 4,
      ymContravariantField (su3PolarAnsatz c0 Γ 0 θ_V R_U θ_U K1 K2) μ 1 = 0 :=
    fin4_cases (funext fun y ↦ by rw [ymContravariantField_eq, su3PolarAnsatz_def, su3PolarX_zero,
        su3PolarY_zero, ymFieldStrength_su3TimeAnsatz_01 c0 Γ 0 0 _ _ K1 K2
          (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ))]; simp)
      (funext fun y ↦ by simp)
      (funext fun y ↦ by rw [ymContravariantField_eq, ymFieldStrength_swap, su3PolarAnsatz_def,
        su3PolarX_zero, su3PolarY_zero, ymFieldStrength_su3TimeAnsatz_12]; simp)
      (funext fun y ↦ by rw [ymContravariantField_eq, su3PolarAnsatz_def, su3PolarX_zero,
        su3PolarY_zero, ymFieldStrength_su3TimeAnsatz_31]; simp)
  rw [ymCurrent_def]
  exact Finset.sum_eq_zero fun μ _ ↦ by
    rw [hzero μ, partialDeriv_zero, Pi.zero_apply, lie_zero, add_zero]

/-- Unconditional vanishing of the `ν = 2` current when `R_U = 0`. -/
theorem ymCurrent_su3PolarAnsatz_two_of_RU_zero (c0 Γ R_V θ_V θ_U K1 K2 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    ymCurrent (su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2) 2 x = 0 := by
  have hzero : ∀ μ : Fin 4,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2) μ 2 = 0 :=
    fin4_cases (funext fun y ↦ by rw [ymContravariantField_eq, su3PolarAnsatz_def, su3PolarX_zero,
        su3PolarY_zero, ymFieldStrength_su3TimeAnsatz_02 c0 Γ _ _ 0 0 K1 K2
          (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ))]; simp)
      (funext fun y ↦ by rw [ymContravariantField_eq, su3PolarAnsatz_def, su3PolarX_zero,
        su3PolarY_zero, ymFieldStrength_su3TimeAnsatz_12]; simp)
      (funext fun y ↦ by simp)
      (funext fun y ↦ by rw [ymContravariantField_eq, su3PolarAnsatz_def, su3PolarX_zero,
        su3PolarY_zero, ymFieldStrength_su3TimeAnsatz_32]; simp)
  rw [ymCurrent_def]
  exact Finset.sum_eq_zero fun μ _ ↦ by
    rw [hzero μ, partialDeriv_zero, Pi.zero_apply, lie_zero, add_zero]

/-- Exact spatial Cartan Yang-Mills current (`ν = 3`) for `su3PolarAnsatz`. -/
theorem ymCurrent_su3PolarAnsatz_three (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ) {x : Fin 4 → ℝ}
    (hK1 : Differentiable ℝ K1) (hK1' : DifferentiableAt ℝ (deriv K1) (x 0))
    (hK2 : Differentiable ℝ K2) (hK2' : DifferentiableAt ℝ (deriv K2) (x 0)) :
    ymCurrent (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 3 x =
      -(deriv (deriv K1) (x 0) + (1 / 2) * R_V (x 0) ^ 2 * su3TildeKV K1 K2 (x 0) -
          (1 / 2) * R_U (x 0) ^ 2 * su3TildeKU K1 K2 (x 0)) • su3Gen 2 -
        (deriv (deriv K2) (x 0) + (Real.sqrt 3 / 2) * R_V (x 0) ^ 2 * su3TildeKV K1 K2 (x 0) +
          (Real.sqrt 3 / 2) * R_U (x 0) ^ 2 * su3TildeKU K1 K2 (x 0)) • su3Gen 7 := by
  have hdep := su3PolarAnsatz_dep c0 Γ R_V θ_V R_U θ_U K1 K2
  have hcf0 : ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 3 =
      fun y ↦ (-deriv K1 (y 0)) • su3Gen 2 + (-deriv K2 (y 0)) • su3Gen 7 := funext fun y ↦ by
    rw [ymContravariantField_zero_space _ (by decide), su3PolarAnsatz_def,
      ymFieldStrength_su3TimeAnsatz_03 c0 Γ _ _ _ _ K1 K2 (hK1 (y 0)) (hK2 (y 0))]; module
  have hpd0 : partialDeriv 0
      (ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 3) x =
      -(deriv (deriv K1) (x 0)) • su3Gen 2 - (deriv (deriv K2) (x 0)) • su3Gen 7 := by
    rw [hcf0, partialDeriv_time_pair (a := fun s ↦ -deriv K1 s) (b := fun s ↦ -deriv K2 s)
      hK1'.neg hK2'.neg, deriv.fun_neg, deriv.fun_neg]; module
  have hbr0 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 0 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 3 x⁆ = 0 := by
    rw [hcf0, su3PolarAnsatz_def, su3TimeAnsatz_apply, bracket_cartan_cartan]
  have hbr1 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 1 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 1 3 x⁆ =
      -(R_V (x 0) ^ 2 * su3TildeKV K1 K2 (x 0)) • su3YV := by
    rw [ymContravariantField_space _ (by decide) (by decide), ymFieldStrength_swap,
      su3PolarAnsatz_def, ymFieldStrength_su3TimeAnsatz_31, su3TimeAnsatz_apply, lie_neg,
      su3_rot_vec_eq, bracket_v_v, ← neg_smul]
    congr 1
    linear_combination -su3TildeKV K1 K2 (x 0) * su3PolarX_sq_add_su3PolarY_sq R_V θ_V (x 0)
  have hbr2 : ⁅su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2 2 x,
      ymContravariantField (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 2 3 x⁆ =
      -(R_U (x 0) ^ 2 * su3TildeKU K1 K2 (x 0)) • su3YU := by
    rw [ymContravariantField_space _ (by decide) (by decide), ymFieldStrength_swap,
      su3PolarAnsatz_def, ymFieldStrength_su3TimeAnsatz_32, su3TimeAnsatz_apply, lie_neg,
      su3_rot_vec_eq, bracket_u_u, ← neg_smul]
    congr 1
    linear_combination -su3TildeKU K1 K2 (x 0) * su3PolarX_sq_add_su3PolarY_sq R_U θ_U (x 0)
  rw [ymCurrent_def, Fin.sum_univ_four, partialDeriv_ymContravariantField_self,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (1 : Fin 4) ≠ 0) 3 x,
    partialDeriv_time_const_of_ne_zero _ hdep (by decide : (2 : Fin 4) ≠ 0) 3 x]
  simp only [ymContravariantField_self, lie_zero, add_zero, zero_add, hpd0, hbr0, hbr1, hbr2,
    su3YV_def, su3YU_def]; module

/-! ### Four-branch Yang-Mills equivalences, conserved energies, and `jacobiCn` solutions -/

/-- **Branch A** (`R_V = 0, R_U = 0`): decoupled linear Cartan fields `K₁'' = K₂'' = 0`. -/
theorem isYangMillsSolution_su3BranchA_iff (c0 Γ θ_V θ_U K1 K2 : ℝ → ℝ)
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2)) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ 0 θ_V 0 θ_U K1 K2) ↔
      ∀ t : ℝ, deriv (deriv K1) t = 0 ∧ deriv (deriv K2) t = 0 := by
  rw [isYangMillsSolution_iff]; constructor
  · intro hYM t
    have h3 := hYM (fun _ ↦ t) 3
    rw [ymCurrent_su3PolarAnsatz_three c0 Γ 0 θ_V 0 θ_U K1 K2 hK1 (hK1' t) hK2 (hK2' t)] at h3
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero, sub_zero] at h3
    obtain ⟨hk1, hk2⟩ := (su3Cartan_combo_eq_zero_iff (-deriv (deriv K1) t)
      (-deriv (deriv K2) t)).mp (by rw [← h3]; module)
    exact ⟨by linarith, by linarith⟩
  · refine fun hODE x ↦ fin4_cases (ymCurrent_su3PolarAnsatz_zero_of_zero _ _ _ _ _ _ x)
      (ymCurrent_su3PolarAnsatz_one_of_RV_zero _ _ _ _ _ _ _ x)
      (ymCurrent_su3PolarAnsatz_two_of_RU_zero _ _ _ _ _ _ _ x) ?_
    rw [ymCurrent_su3PolarAnsatz_three c0 Γ 0 θ_V 0 θ_U K1 K2 hK1 (hK1' (x 0)) hK2 (hK2' (x 0))]
    obtain ⟨hk1, hk2⟩ := hODE (x 0); simp [hk1, hk2]

/-- **Branch B** (`R_U = 0`) ODE sufficiency without `R_V ≠ 0` (covers zeros of `jacobiCn`). -/
theorem isYangMillsSolution_su3BranchB_of_odes (c0 Γ R_V θ_V θ_U K1 K2 : ℝ → ℝ)
    (hRV : Differentiable ℝ R_V) (hRV' : Differentiable ℝ (deriv R_V))
    (hθV : Differentiable ℝ θ_V)
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2))
    (hODE : ∀ t : ℝ, su3TildeCV c0 Γ t = -deriv θ_V t ∧
      deriv (deriv R_V) t + su3TildeKV K1 K2 t ^ 2 * R_V t = 0 ∧
      deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t = 0 ∧
      deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t = 0) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2) := by
  rw [isYangMillsSolution_iff]; refine fun x ↦ fin4_cases ?_ ?_
    (ymCurrent_su3PolarAnsatz_two_of_RU_zero _ _ _ _ _ _ _ x) ?_
  · rw [ymCurrent_su3PolarAnsatz_zero_of_RU_zero c0 Γ R_V θ_V θ_U K1 K2 (hRV (x 0)) (hθV (x 0)),
      (hODE (x 0)).1]; simp
  · rw [ymCurrent_su3PolarAnsatz_one c0 Γ R_V θ_V 0 θ_U K1 K2 hRV (hRV' (x 0)) hθV
      (fun t ↦ (hODE t).1), Pi.zero_apply, zero_pow two_ne_zero, mul_zero, add_zero,
      (hODE (x 0)).2.1]; simp
  · rw [ymCurrent_su3PolarAnsatz_three c0 Γ R_V θ_V 0 θ_U K1 K2 hK1 (hK1' (x 0)) hK2 (hK2' (x 0))]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, sub_zero, add_zero]
    rw [(hODE (x 0)).2.2.1, (hODE (x 0)).2.2.2]; simp

/-- **Branch B** (`R_U = 0`, `∀ t, R_V t ≠ 0`) exact Yang-Mills equivalence. -/
theorem isYangMillsSolution_su3BranchB_iff (c0 Γ R_V θ_V θ_U K1 K2 : ℝ → ℝ)
    (hRV_ne : ∀ t : ℝ, R_V t ≠ 0)
    (hRV : Differentiable ℝ R_V) (hRV' : Differentiable ℝ (deriv R_V))
    (hθV : Differentiable ℝ θ_V)
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2)) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2) ↔
      ∀ t : ℝ, su3TildeCV c0 Γ t = -deriv θ_V t ∧
        deriv (deriv R_V) t + su3TildeKV K1 K2 t ^ 2 * R_V t = 0 ∧
        deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t = 0 ∧
        deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t = 0 := by
  refine ⟨fun hYM t ↦ ?_, isYangMillsSolution_su3BranchB_of_odes c0 Γ R_V θ_V θ_U K1 K2
    hRV hRV' hθV hK1 hK1' hK2 hK2'⟩
  rw [isYangMillsSolution_iff] at hYM
  have hlock : ∀ s, su3TildeCV c0 Γ s = -deriv θ_V s := fun s ↦ by
    have hs := hYM (fun _ ↦ s) 0
    rw [ymCurrent_su3PolarAnsatz_zero_of_RU_zero c0 Γ R_V θ_V θ_U K1 K2 (hRV s) (hθV s)] at hs
    have hs' := (su3YV_su3YU_combo_eq_zero_iff _ 0).mp (by rw [hs, zero_smul, add_zero])
    exact eq_neg_of_add_eq_zero_right
      ((mul_eq_zero.mp hs'.1).resolve_left (pow_ne_zero 2 (hRV_ne s)))
  have h1 := hYM (fun _ ↦ t) 1
  rw [ymCurrent_su3PolarAnsatz_one c0 Γ R_V θ_V 0 θ_U K1 K2 hRV (hRV' t) hθV hlock,
    su3_polar_combo_zero_iff su3_v_combo_eq_zero_iff] at h1
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h1
  have h3 := hYM (fun _ ↦ t) 3
  rw [ymCurrent_su3PolarAnsatz_three c0 Γ R_V θ_V 0 θ_U K1 K2 hK1 (hK1' t) hK2 (hK2' t)] at h3
  obtain ⟨hk1, hk2⟩ := (su3Cartan_combo_eq_zero_iff
    (-(deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t))
    (-(deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t))).mp
    (by rw [← h3]; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, mul_zero, sub_zero, add_zero]; module)
  exact ⟨hlock t, h1, by linarith, by linarith⟩

/-- Branch B `x²y²` chaotic oscillator subsystem for `(R_V, K̃_V)`. -/
theorem su3BranchB_oscillator {R_V K1 K2 : ℝ → ℝ}
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2))
    (hk1 : ∀ t, deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t = 0)
    (hk2 : ∀ t, deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t = 0)
    (t : ℝ) : deriv (deriv (su3TildeKV K1 K2)) t + R_V t ^ 2 * su3TildeKV K1 K2 t = 0 := by
  have hd2 : deriv (deriv (su3TildeKV K1 K2)) t =
      (1 / 2) * deriv (deriv K1) t + (Real.sqrt 3 / 2) * deriv (deriv K2) t := by
    rw [su3TildeKV_def, deriv_linear_comb _ _ hK1 hK2]
    exact congrFun (deriv_linear_comb _ _ hK1' hK2') t
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hd2]; linear_combination (1 / 2) * hk1 t + (Real.sqrt 3 / 2) * hk2 t -
    (1 / 4) * R_V t ^ 2 * su3TildeKV K1 K2 t * hsq

/-- Conserved `x²y²` oscillator energy in Branches B and C. -/
noncomputable def su3BranchBEnergy (R K : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * deriv R t ^ 2 + (1 / 2) * deriv K t ^ 2 + (1 / 2) * K t ^ 2 * R t ^ 2
theorem su3BranchBEnergy_def (R K : ℝ → ℝ) : su3BranchBEnergy R K = fun t ↦
    (1 / 2) * deriv R t ^ 2 + (1 / 2) * deriv K t ^ 2 + (1 / 2) * K t ^ 2 * R t ^ 2 := by
  unfold su3BranchBEnergy; rfl
@[simp] theorem su3BranchBEnergy_apply (R K : ℝ → ℝ) (t : ℝ) : su3BranchBEnergy R K t =
    2⁻¹ * deriv R t ^ 2 + 2⁻¹ * deriv K t ^ 2 + 2⁻¹ * K t ^ 2 * R t ^ 2 := by
  rw [su3BranchBEnergy_def]; simp

/-- Time-derivative vanishing of `su3BranchBEnergy` along the `x²y²` oscillator flow. -/
theorem deriv_su3BranchBEnergy_eq_zero {R K : ℝ → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ R t) (hR' : DifferentiableAt ℝ (deriv R) t)
    (hK : DifferentiableAt ℝ K t) (hK' : DifferentiableAt ℝ (deriv K) t)
    (hodeR : deriv (deriv R) t + K t ^ 2 * R t = 0)
    (hodeK : deriv (deriv K) t + R t ^ 2 * K t = 0) :
    deriv (su3BranchBEnergy R K) t = 0 := by
  have hd := (((hR'.hasDerivAt.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
    ((hK'.hasDerivAt.fun_pow 2).const_mul (1 / 2 : ℝ))).fun_add
    (((hK.hasDerivAt.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_mul (hR.hasDerivAt.fun_pow 2))
  rw [su3BranchBEnergy_def, hd.deriv]; linear_combination deriv R t * hodeR + deriv K t * hodeK

/-- Exact conservation `E_B(t) = E_B(0)` for the `x²y²` oscillator subsystem. -/
theorem su3BranchBEnergy_eq_const {R K : ℝ → ℝ}
    (hR : Differentiable ℝ R) (hR' : Differentiable ℝ (deriv R))
    (hK : Differentiable ℝ K) (hK' : Differentiable ℝ (deriv K))
    (hodeR : ∀ t, deriv (deriv R) t + K t ^ 2 * R t = 0)
    (hodeK : ∀ t, deriv (deriv K) t + R t ^ 2 * K t = 0) (t : ℝ) :
    su3BranchBEnergy R K t = su3BranchBEnergy R K 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ by
      rw [su3BranchBEnergy_def]
      exact ((((hR' s).fun_pow 2).const_mul _).fun_add (((hK' s).fun_pow 2).const_mul _)).fun_add
        ((((hK s).fun_pow 2).const_mul _).fun_mul ((hR s).fun_pow 2)))
    (fun s ↦ deriv_su3BranchBEnergy_eq_zero (hR s) (hR' s) (hK s) (hK' s) (hodeR s) (hodeK s)) t 0

/-- Global 4D `IsYangMillsSolution` for the Branch B Jacobi elliptic wave `R_V = K̃_V = cn`. -/
theorem isYangMillsSolution_su3BranchB_elliptic (c0 Γ θ_V θ_U : ℝ → ℝ) (A : ℝ)
    (hθV : Differentiable ℝ θ_V) (hlock : ∀ t, su3TildeCV c0 Γ t = -deriv θ_V t) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ (ellipticWaveProfile 1 A) θ_V 0 θ_U
      (fun t ↦ (1 / 2) * ellipticWaveProfile 1 A t)
      (fun t ↦ (Real.sqrt 3 / 2) * ellipticWaveProfile 1 A t)) := by
  set f := ellipticWaveProfile 1 A
  have hf := differentiable_ellipticWaveProfile 1 A
  have hf' := differentiable_deriv_ellipticWaveProfile zero_le_one A
  refine isYangMillsSolution_su3BranchB_of_odes c0 Γ f θ_V θ_U _ _ hf hf' hθV (hf.const_mul _)
    (by rw [deriv_const_mul_eq _ hf]; exact hf'.const_mul _) (hf.const_mul _)
    (by rw [deriv_const_mul_eq _ hf]; exact hf'.const_mul _) fun t ↦ ?_
  have hdd := deriv_deriv_ellipticWaveProfile_eq zero_le_one A t
  refine ⟨hlock t, by rw [su3TildeKV_elliptic_id, hdd]; ring, ?_, ?_⟩
  · rw [su3TildeKV_elliptic_id, deriv_deriv_const_mul _ hf hf', hdd]; ring
  · rw [su3TildeKV_elliptic_id, deriv_deriv_const_mul _ hf hf', hdd]; ring

/-- Constant energy `E_B = (1/2) A⁴` of the Branch B Jacobi elliptic solution. -/
theorem su3BranchBEnergy_elliptic (A t : ℝ) :
    su3BranchBEnergy (ellipticWaveProfile 1 A)
      (su3TildeKV (fun s ↦ (1 / 2) * ellipticWaveProfile 1 A s)
        (fun s ↦ (Real.sqrt 3 / 2) * ellipticWaveProfile 1 A s)) t = (1 / 2) * A ^ 4 := by
  rw [show su3TildeKV (fun s ↦ (1 / 2) * ellipticWaveProfile 1 A s)
      (fun s ↦ (Real.sqrt 3 / 2) * ellipticWaveProfile 1 A s) = ellipticWaveProfile 1 A from
    funext (su3TildeKV_elliptic_id _), su3BranchBEnergy_def]
  dsimp only; linarith [deriv_sq_ellipticWaveProfile_eq zero_le_one A t]

/-- Everywhere-valid covariant charge relation `R_V² (θ̇_V + c̃_V) = 0` on Branch B. -/
theorem su3BranchB_covariantCharge_eq_zero (c0 Γ R_V θ_V θ_U K1 K2 : ℝ → ℝ)
    (hRV : Differentiable ℝ R_V) (hθV : Differentiable ℝ θ_V)
    (hYM : IsYangMillsSolution (su3PolarAnsatz c0 Γ R_V θ_V 0 θ_U K1 K2)) (t : ℝ) :
    R_V t ^ 2 * (deriv θ_V t + su3TildeCV c0 Γ t) = 0 := by
  have h0 := (isYangMillsSolution_iff _).mp hYM (fun _ ↦ t) 0
  rw [ymCurrent_su3PolarAnsatz_zero_of_RU_zero c0 Γ R_V θ_V θ_U K1 K2 (hRV t) (hθV t)] at h0
  exact ((su3YV_su3YU_combo_eq_zero_iff _ 0).mp (by rw [h0, zero_smul, add_zero])).1

/-- Constant macroscopic isospin charge specialization `θ̇_V = Q / R_V²` on `{t | R_V t ≠ 0}`. -/
theorem su3BranchB_constCharge_of_deriv {c0 Γ R_V θ_V : ℝ → ℝ} {Q : ℝ}
    (hQ : ∀ t, R_V t ^ 2 * deriv θ_V t = Q)
    (hlock : ∀ t, su3TildeCV c0 Γ t = -deriv θ_V t) {t : ℝ} (ht : R_V t ≠ 0) :
    deriv θ_V t = Q / R_V t ^ 2 ∧ su3TildeCV c0 Γ t = -Q / R_V t ^ 2 := by
  have hd : deriv θ_V t = Q / R_V t ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 ht)).mpr (by rw [mul_comm]; exact hQ t)
  exact ⟨hd, by rw [hlock t, hd, neg_div]⟩

/-- Existence of a `C¹` phase `θ_V` realizing any constant charge `Q` whenever `R_V ≠ 0`. -/
theorem su3BranchB_exists_constCharge_phase {R_V : ℝ → ℝ}
    (hcont : Continuous R_V) (hRV : ∀ t, R_V t ≠ 0) (Q : ℝ) :
    ∃ θ_V : ℝ → ℝ, ContDiff ℝ 1 θ_V ∧
      ∀ t, R_V t ^ 2 * deriv θ_V t = Q ∧ deriv θ_V t = Q / R_V t ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Q / R_V s ^ 2
  let θ_V : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hg : Continuous g := continuous_const.div (hcont.pow 2) (fun s ↦ pow_ne_zero 2 (hRV s))
  have hda : ∀ t, HasDerivAt θ_V (g t) t := fun t ↦ intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hderiv : deriv θ_V = g := funext fun t ↦ (hda t).deriv
  refine ⟨θ_V, contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hda t).differentiableAt, hderiv ▸ hg⟩,
    fun t ↦ ⟨?_, congrFun hderiv t⟩⟩
  rw [congrFun hderiv t, mul_div_cancel₀ Q (pow_ne_zero 2 (hRV t))]

/-- **Branch C** (`R_V = 0`, U-spin sector) ODE sufficiency without `R_U ≠ 0`. -/
theorem isYangMillsSolution_su3BranchC_of_odes (c0 Γ θ_V R_U θ_U K1 K2 : ℝ → ℝ)
    (hRU : Differentiable ℝ R_U) (hRU' : Differentiable ℝ (deriv R_U))
    (hθU : Differentiable ℝ θ_U)
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2))
    (hODE : ∀ t : ℝ, su3TildeCU c0 Γ t = -deriv θ_U t ∧
      deriv (deriv R_U) t + su3TildeKU K1 K2 t ^ 2 * R_U t = 0 ∧
      deriv (deriv K1) t - (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0 ∧
      deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ 0 θ_V R_U θ_U K1 K2) := by
  rw [isYangMillsSolution_iff]; refine fun x ↦ fin4_cases ?_
    (ymCurrent_su3PolarAnsatz_one_of_RV_zero _ _ _ _ _ _ _ x) ?_ ?_
  · rw [ymCurrent_su3PolarAnsatz_zero_of_RV_zero c0 Γ θ_V R_U θ_U K1 K2 (hRU (x 0)) (hθU (x 0)),
      (hODE (x 0)).1]; simp
  · rw [ymCurrent_su3PolarAnsatz_two c0 Γ 0 θ_V R_U θ_U K1 K2 hRU (hRU' (x 0)) hθU
      (fun t ↦ (hODE t).1), Pi.zero_apply, zero_pow two_ne_zero, mul_zero, add_zero,
      (hODE (x 0)).2.1]; simp
  · rw [ymCurrent_su3PolarAnsatz_three c0 Γ 0 θ_V R_U θ_U K1 K2 hK1 (hK1' (x 0)) hK2 (hK2' (x 0))]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, add_zero]
    rw [(hODE (x 0)).2.2.1, (hODE (x 0)).2.2.2]; simp

/-- **Branch C** (`R_V = 0`, `∀ t, R_U t ≠ 0`) exact Yang-Mills equivalence. -/
theorem isYangMillsSolution_su3BranchC_iff (c0 Γ θ_V R_U θ_U K1 K2 : ℝ → ℝ)
    (hRU_ne : ∀ t : ℝ, R_U t ≠ 0)
    (hRU : Differentiable ℝ R_U) (hRU' : Differentiable ℝ (deriv R_U))
    (hθU : Differentiable ℝ θ_U)
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2)) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ 0 θ_V R_U θ_U K1 K2) ↔
      ∀ t : ℝ, su3TildeCU c0 Γ t = -deriv θ_U t ∧
        deriv (deriv R_U) t + su3TildeKU K1 K2 t ^ 2 * R_U t = 0 ∧
        deriv (deriv K1) t - (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0 ∧
        deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0 := by
  refine ⟨fun hYM t ↦ ?_, isYangMillsSolution_su3BranchC_of_odes c0 Γ θ_V R_U θ_U K1 K2
    hRU hRU' hθU hK1 hK1' hK2 hK2'⟩
  rw [isYangMillsSolution_iff] at hYM
  have hlock : ∀ s, su3TildeCU c0 Γ s = -deriv θ_U s := fun s ↦ by
    have hs := hYM (fun _ ↦ s) 0
    rw [ymCurrent_su3PolarAnsatz_zero_of_RV_zero c0 Γ θ_V R_U θ_U K1 K2 (hRU s) (hθU s)] at hs
    have hs' := (su3YV_su3YU_combo_eq_zero_iff 0 _).mp (by rw [hs, zero_smul, zero_add])
    exact eq_neg_of_add_eq_zero_right
      ((mul_eq_zero.mp hs'.2).resolve_left (pow_ne_zero 2 (hRU_ne s)))
  have h2 := hYM (fun _ ↦ t) 2
  rw [ymCurrent_su3PolarAnsatz_two c0 Γ 0 θ_V R_U θ_U K1 K2 hRU (hRU' t) hθU hlock,
    su3_polar_combo_zero_iff su3_u_combo_eq_zero_iff] at h2
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h2
  have h3 := hYM (fun _ ↦ t) 3
  rw [ymCurrent_su3PolarAnsatz_three c0 Γ 0 θ_V R_U θ_U K1 K2 hK1 (hK1' t) hK2 (hK2' t)] at h3
  obtain ⟨hk1, hk2⟩ := (su3Cartan_combo_eq_zero_iff
    (-(deriv (deriv K1) t - (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t))
    (-(deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t))).mp
    (by rw [← h3]; simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, mul_zero, add_zero]; module)
  exact ⟨hlock t, h2, by linarith, by linarith⟩

/-- Branch C `x²y²` oscillator subsystem for `(R_U, K̃_U)`. -/
theorem su3BranchC_oscillator {R_U K1 K2 : ℝ → ℝ}
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2))
    (hk1 : ∀ t, deriv (deriv K1) t - (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0)
    (hk2 : ∀ t, deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0)
    (t : ℝ) : deriv (deriv (su3TildeKU K1 K2)) t + R_U t ^ 2 * su3TildeKU K1 K2 t = 0 := by
  have hd2 : deriv (deriv (su3TildeKU K1 K2)) t =
      -(1 / 2) * deriv (deriv K1) t + (Real.sqrt 3 / 2) * deriv (deriv K2) t := by
    rw [su3TildeKU_def, deriv_linear_comb _ _ hK1 hK2]
    exact congrFun (deriv_linear_comb _ _ hK1' hK2') t
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [hd2]; linear_combination -(1 / 2) * hk1 t + (Real.sqrt 3 / 2) * hk2 t -
    (1 / 4) * R_U t ^ 2 * su3TildeKU K1 K2 t * hsq

/-- Exact energy conservation along Branch C solutions. -/
theorem su3BranchCEnergy_eq_const {R_U K1 K2 : ℝ → ℝ}
    (hRU : Differentiable ℝ R_U) (hRU' : Differentiable ℝ (deriv R_U))
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2))
    (hR : ∀ t, deriv (deriv R_U) t + su3TildeKU K1 K2 t ^ 2 * R_U t = 0)
    (hk1 : ∀ t, deriv (deriv K1) t - (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0)
    (hk2 : ∀ t, deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0)
    (t : ℝ) :
    su3BranchBEnergy R_U (su3TildeKU K1 K2) t = su3BranchBEnergy R_U (su3TildeKU K1 K2) 0 :=
  su3BranchBEnergy_eq_const hRU hRU'
    (fun s ↦ by rw [su3TildeKU_def]; exact ((hK1 s).const_mul _).add ((hK2 s).const_mul _))
    (by rw [su3TildeKU_def, deriv_linear_comb _ _ hK1 hK2]
        exact (hK1'.const_mul _).add (hK2'.const_mul _))
    hR (su3BranchC_oscillator hK1 hK1' hK2 hK2' hk1 hk2) t

/-- Global 4D `IsYangMillsSolution` for the Branch C Jacobi elliptic wave `R_U = K̃_U = cn`. -/
theorem isYangMillsSolution_su3BranchC_elliptic (c0 Γ θ_V θ_U : ℝ → ℝ) (A : ℝ)
    (hθU : Differentiable ℝ θ_U) (hlock : ∀ t, su3TildeCU c0 Γ t = -deriv θ_U t) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ 0 θ_V (ellipticWaveProfile 1 A) θ_U
      (fun t ↦ -(1 / 2) * ellipticWaveProfile 1 A t)
      (fun t ↦ (Real.sqrt 3 / 2) * ellipticWaveProfile 1 A t)) := by
  set f := ellipticWaveProfile 1 A
  have hf := differentiable_ellipticWaveProfile 1 A
  have hf' := differentiable_deriv_ellipticWaveProfile zero_le_one A
  refine isYangMillsSolution_su3BranchC_of_odes c0 Γ θ_V f θ_U _ _ hf hf' hθU (hf.const_mul _)
    (by rw [deriv_const_mul_eq _ hf]; exact hf'.const_mul _) (hf.const_mul _)
    (by rw [deriv_const_mul_eq _ hf]; exact hf'.const_mul _) fun t ↦ ?_
  have hdd := deriv_deriv_ellipticWaveProfile_eq zero_le_one A t
  refine ⟨hlock t, by rw [su3TildeKU_elliptic_id, hdd]; ring, ?_, ?_⟩
  · rw [su3TildeKU_elliptic_id, deriv_deriv_const_mul _ hf hf', hdd]; ring
  · rw [su3TildeKU_elliptic_id, deriv_deriv_const_mul _ hf hf', hdd]; ring

/-- **Branch D** (repaired, including `[A_x, A_y]` commutator terms `+(1/4) R_U² R_V` and
`+(1/4) R_V² R_U`) ODE sufficiency without nonvanishing assumptions. -/
theorem isYangMillsSolution_su3BranchD_of_odes (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ)
    (hRV : Differentiable ℝ R_V) (hRV' : Differentiable ℝ (deriv R_V))
    (hθV : Differentiable ℝ θ_V)
    (hRU : Differentiable ℝ R_U) (hRU' : Differentiable ℝ (deriv R_U))
    (hθU : Differentiable ℝ θ_U)
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2))
    (hODE : ∀ t : ℝ,
      c0 t = -(deriv θ_V t - deriv θ_U t) ∧
      Γ t = -(1 / Real.sqrt 3) * (deriv θ_V t + deriv θ_U t) ∧
      deriv (deriv R_V) t + (su3TildeKV K1 K2 t ^ 2 + (1 / 4) * R_U t ^ 2) * R_V t = 0 ∧
      deriv (deriv R_U) t + (su3TildeKU K1 K2 t ^ 2 + (1 / 4) * R_V t ^ 2) * R_U t = 0 ∧
      deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t -
        (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0 ∧
      deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t +
        (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) := by
  have hlock : ∀ t, su3TildeCV c0 Γ t = -deriv θ_V t ∧ su3TildeCU c0 Γ t = -deriv θ_U t :=
    fun t ↦ (su3Cartan_locking_iff c0 Γ θ_V θ_U t).mpr ⟨(hODE t).1, (hODE t).2.1⟩
  rw [isYangMillsSolution_iff]; refine fun x ↦ fin4_cases ?_ ?_ ?_ ?_
  · rw [ymCurrent_su3PolarAnsatz_zero c0 Γ R_V θ_V R_U θ_U K1 K2
      (hRV (x 0)) (hθV (x 0)) (hRU (x 0)) (hθU (x 0)), (hlock (x 0)).1, (hlock (x 0)).2]; simp
  · rw [ymCurrent_su3PolarAnsatz_one c0 Γ R_V θ_V R_U θ_U K1 K2 hRV (hRV' (x 0)) hθV
      (fun t ↦ (hlock t).1), (hODE (x 0)).2.2.1]; simp
  · rw [ymCurrent_su3PolarAnsatz_two c0 Γ R_V θ_V R_U θ_U K1 K2 hRU (hRU' (x 0)) hθU
      (fun t ↦ (hlock t).2), (hODE (x 0)).2.2.2.1]; simp
  · rw [ymCurrent_su3PolarAnsatz_three c0 Γ R_V θ_V R_U θ_U K1 K2 hK1 (hK1' (x 0)) hK2 (hK2' (x 0)),
      (hODE (x 0)).2.2.2.2.1, (hODE (x 0)).2.2.2.2.2]; simp

/-- **Branch D** (`∀ t, R_V t ≠ 0 ∧ R_U t ≠ 0`) exact repaired Yang-Mills equivalence including
the `[A_x, A_y]` I-spin commutator terms `+(1/4) R_U² R_V` and `+(1/4) R_V² R_U`. -/
theorem isYangMillsSolution_su3BranchD_iff (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ)
    (hne : ∀ t : ℝ, R_V t ≠ 0 ∧ R_U t ≠ 0)
    (hRV : Differentiable ℝ R_V) (hRV' : Differentiable ℝ (deriv R_V))
    (hθV : Differentiable ℝ θ_V)
    (hRU : Differentiable ℝ R_U) (hRU' : Differentiable ℝ (deriv R_U))
    (hθU : Differentiable ℝ θ_U)
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2)) :
    IsYangMillsSolution (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) ↔
      ∀ t : ℝ,
        c0 t = -(deriv θ_V t - deriv θ_U t) ∧
        Γ t = -(1 / Real.sqrt 3) * (deriv θ_V t + deriv θ_U t) ∧
        deriv (deriv R_V) t + (su3TildeKV K1 K2 t ^ 2 + (1 / 4) * R_U t ^ 2) * R_V t = 0 ∧
        deriv (deriv R_U) t + (su3TildeKU K1 K2 t ^ 2 + (1 / 4) * R_V t ^ 2) * R_U t = 0 ∧
        deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t -
          (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0 ∧
        deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t +
          (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0 := by
  refine ⟨fun hYM t ↦ ?_, isYangMillsSolution_su3BranchD_of_odes c0 Γ R_V θ_V R_U θ_U K1 K2
    hRV hRV' hθV hRU hRU' hθU hK1 hK1' hK2 hK2'⟩
  rw [isYangMillsSolution_iff] at hYM
  have hlock : ∀ s, su3TildeCV c0 Γ s = -deriv θ_V s ∧ su3TildeCU c0 Γ s = -deriv θ_U s :=
    fun s ↦ by
    have hs := hYM (fun _ ↦ s) 0
    rw [ymCurrent_su3PolarAnsatz_zero_eq_zero_iff c0 Γ R_V θ_V R_U θ_U K1 K2
      (hRV s) (hθV s) (hRU s) (hθU s), su3GaussIdeal_iff] at hs
    exact ⟨eq_neg_of_add_eq_zero_right
        ((mul_eq_zero.mp hs.1).resolve_left (pow_ne_zero 2 (hne s).1)),
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hs.2).resolve_left (pow_ne_zero 2 (hne s).2))⟩
  have hcartan := (su3Cartan_locking_iff c0 Γ θ_V θ_U t).mp (hlock t)
  have h1 := hYM (fun _ ↦ t) 1
  rw [ymCurrent_su3PolarAnsatz_one c0 Γ R_V θ_V R_U θ_U K1 K2 hRV (hRV' t) hθV
    (fun s ↦ (hlock s).1), su3_polar_combo_zero_iff su3_v_combo_eq_zero_iff] at h1
  have h2 := hYM (fun _ ↦ t) 2
  rw [ymCurrent_su3PolarAnsatz_two c0 Γ R_V θ_V R_U θ_U K1 K2 hRU (hRU' t) hθU
    (fun s ↦ (hlock s).2), su3_polar_combo_zero_iff su3_u_combo_eq_zero_iff] at h2
  have h3 := hYM (fun _ ↦ t) 3
  rw [ymCurrent_su3PolarAnsatz_three c0 Γ R_V θ_V R_U θ_U K1 K2 hK1 (hK1' t) hK2 (hK2' t)] at h3
  obtain ⟨hk1, hk2⟩ := (su3Cartan_combo_eq_zero_iff
    (-(deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t -
        (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t))
    (-(deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t +
        (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t))).mp (by rw [← h3]; module)
  exact ⟨hcartan.1, hcartan.2, h1, h2, by linarith, by linarith⟩

/-- Exact conserved energy functional for Branch D, including `+(1/8) R_V² R_U²` from `F₁₂`. -/
noncomputable def su3BranchDEnergy (R_V R_U K1 K2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (deriv R_V t ^ 2 + deriv R_U t ^ 2 + deriv K1 t ^ 2 + deriv K2 t ^ 2 +
    su3TildeKV K1 K2 t ^ 2 * R_V t ^ 2 + su3TildeKU K1 K2 t ^ 2 * R_U t ^ 2) +
    (1 / 8) * R_V t ^ 2 * R_U t ^ 2
theorem su3BranchDEnergy_def (R_V R_U K1 K2 : ℝ → ℝ) : su3BranchDEnergy R_V R_U K1 K2 = fun t ↦
    (1 / 2) * (deriv R_V t ^ 2 + deriv R_U t ^ 2 + deriv K1 t ^ 2 + deriv K2 t ^ 2 +
      su3TildeKV K1 K2 t ^ 2 * R_V t ^ 2 + su3TildeKU K1 K2 t ^ 2 * R_U t ^ 2) +
      (1 / 8) * R_V t ^ 2 * R_U t ^ 2 := by unfold su3BranchDEnergy; rfl
@[simp] theorem su3BranchDEnergy_apply (R_V R_U K1 K2 : ℝ → ℝ) (t : ℝ) :
    su3BranchDEnergy R_V R_U K1 K2 t =
      2⁻¹ * (deriv R_V t ^ 2 + deriv R_U t ^ 2 + deriv K1 t ^ 2 + deriv K2 t ^ 2 +
        (2⁻¹ * K1 t + Real.sqrt 3 / 2 * K2 t) ^ 2 * R_V t ^ 2 +
        (-(2⁻¹ * K1 t) + Real.sqrt 3 / 2 * K2 t) ^ 2 * R_U t ^ 2) +
        8⁻¹ * R_V t ^ 2 * R_U t ^ 2 := by
  rw [su3BranchDEnergy_def]; simp

/-- Exact equality `T₀₀ = su3BranchDEnergy` for locked polar configurations. -/
theorem ymEnergyMomentum_00_su3PolarAnsatz (c0 Γ R_V θ_V R_U θ_U K1 K2 : ℝ → ℝ)
    {x : Fin 4 → ℝ} (hRV : DifferentiableAt ℝ R_V (x 0)) (hθV : DifferentiableAt ℝ θ_V (x 0))
    (hRU : DifferentiableAt ℝ R_U (x 0)) (hθU : DifferentiableAt ℝ θ_U (x 0))
    (hK1 : DifferentiableAt ℝ K1 (x 0)) (hK2 : DifferentiableAt ℝ K2 (x 0))
    (hlockV : su3TildeCV c0 Γ (x 0) = -deriv θ_V (x 0))
    (hlockU : su3TildeCU c0 Γ (x 0) = -deriv θ_U (x 0)) :
    ymEnergyMomentum (su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2) 0 0 x =
      su3BranchDEnergy R_V R_U K1 K2 (x 0) := by
  let A := su3PolarAnsatz c0 Γ R_V θ_V R_U θ_U K1 K2
  have h01 : traceBilinForm (Fin 3) (ymFieldStrength A 0 1 x : Matrix (Fin 3) _ ℂ)
      (ymFieldStrength A 0 1 x : Matrix (Fin 3) _ ℂ) = (1 / 2) * deriv R_V (x 0) ^ 2 := by
    rw [su3_kinetic_cancellation_F01 c0 Γ R_V θ_V R_U θ_U K1 K2 hRV hθV hlockV,
      traceBilinForm_su3_pair 3 4 (by decide)]
    linear_combination (1 / 2) * deriv R_V (x 0) ^ 2 * Real.cos_sq_add_sin_sq (θ_V (x 0))
  have h02 : traceBilinForm (Fin 3) (ymFieldStrength A 0 2 x : Matrix (Fin 3) _ ℂ)
      (ymFieldStrength A 0 2 x : Matrix (Fin 3) _ ℂ) = (1 / 2) * deriv R_U (x 0) ^ 2 := by
    rw [su3_kinetic_cancellation_F02 c0 Γ R_V θ_V R_U θ_U K1 K2 hRU hθU hlockU,
      traceBilinForm_su3_pair 5 6 (by decide)]
    linear_combination (1 / 2) * deriv R_U (x 0) ^ 2 * Real.cos_sq_add_sin_sq (θ_U (x 0))
  have h03 : traceBilinForm (Fin 3) (ymFieldStrength A 0 3 x : Matrix (Fin 3) _ ℂ)
      (ymFieldStrength A 0 3 x : Matrix (Fin 3) _ ℂ) =
      (1 / 2) * (deriv K1 (x 0) ^ 2 + deriv K2 (x 0) ^ 2) := by
    rw [show A = su3TimeAnsatz c0 Γ _ _ _ _ K1 K2 from su3PolarAnsatz_def _ _ _ _ _ _ _ _,
      ymFieldStrength_su3TimeAnsatz_03 c0 Γ _ _ _ _ K1 K2 hK1 hK2,
      traceBilinForm_su3_pair 2 7 (by decide)]
  have h12 : traceBilinForm (Fin 3) (ymFieldStrength A 1 2 x : Matrix (Fin 3) _ ℂ)
      (ymFieldStrength A 1 2 x : Matrix (Fin 3) _ ℂ) = (1 / 8) * R_V (x 0) ^ 2 * R_U (x 0) ^ 2 := by
    rw [show A = su3TimeAnsatz c0 Γ _ _ _ _ K1 K2 from su3PolarAnsatz_def _ _ _ _ _ _ _ _,
      ymFieldStrength_su3TimeAnsatz_12, traceBilinForm_su3_pair 0 1 (by decide)]
    linear_combination (1 / 8) * (su3PolarX_sq_add_su3PolarY_sq R_V θ_V (x 0) *
      (su3PolarX R_U θ_U (x 0) ^ 2 + su3PolarY R_U θ_U (x 0) ^ 2) +
      R_V (x 0) ^ 2 * su3PolarX_sq_add_su3PolarY_sq R_U θ_U (x 0))
  have h13 : traceBilinForm (Fin 3) (ymFieldStrength A 1 3 x : Matrix (Fin 3) _ ℂ)
      (ymFieldStrength A 1 3 x : Matrix (Fin 3) _ ℂ) =
      (1 / 2) * (su3TildeKV K1 K2 (x 0) ^ 2 * R_V (x 0) ^ 2) := by
    rw [ymFieldStrength_swap, NegMemClass.coe_neg, map_neg, LinearMap.map_neg, LinearMap.neg_apply,
      neg_neg, show A = su3TimeAnsatz c0 Γ _ _ _ _ K1 K2 from su3PolarAnsatz_def _ _ _ _ _ _ _ _,
      ymFieldStrength_su3TimeAnsatz_31]
    exact traceBilinForm_su3_rot 3 4 (by decide) _ R_V θ_V (x 0)
  have h23 : traceBilinForm (Fin 3) (ymFieldStrength A 2 3 x : Matrix (Fin 3) _ ℂ)
      (ymFieldStrength A 2 3 x : Matrix (Fin 3) _ ℂ) =
      (1 / 2) * (su3TildeKU K1 K2 (x 0) ^ 2 * R_U (x 0) ^ 2) := by
    rw [ymFieldStrength_swap, NegMemClass.coe_neg, map_neg, LinearMap.map_neg, LinearMap.neg_apply,
      neg_neg, show A = su3TimeAnsatz c0 Γ _ _ _ _ K1 K2 from su3PolarAnsatz_def _ _ _ _ _ _ _ _,
      ymFieldStrength_su3TimeAnsatz_32]
    exact traceBilinForm_su3_rot 5 6 (by decide) _ R_U θ_U (x 0)
  change ymEnergyMomentum A 0 0 x = su3BranchDEnergy R_V R_U K1 K2 (x 0)
  rw [ymEnergyMomentum_00_eq, h01, h02, h03, h12, h13, h23, su3BranchDEnergy_def]; dsimp only; ring

/-- Time-derivative vanishing of `su3BranchDEnergy` along repaired Branch D solutions. -/
theorem deriv_su3BranchDEnergy_eq_zero {R_V R_U K1 K2 : ℝ → ℝ} {t : ℝ}
    (hRV : DifferentiableAt ℝ R_V t) (hRV' : DifferentiableAt ℝ (deriv R_V) t)
    (hRU : DifferentiableAt ℝ R_U t) (hRU' : DifferentiableAt ℝ (deriv R_U) t)
    (hK1 : DifferentiableAt ℝ K1 t) (hK1' : DifferentiableAt ℝ (deriv K1) t)
    (hK2 : DifferentiableAt ℝ K2 t) (hK2' : DifferentiableAt ℝ (deriv K2) t)
    (hodeV : deriv (deriv R_V) t + (su3TildeKV K1 K2 t ^ 2 + (1 / 4) * R_U t ^ 2) * R_V t = 0)
    (hodeU : deriv (deriv R_U) t + (su3TildeKU K1 K2 t ^ 2 + (1 / 4) * R_V t ^ 2) * R_U t = 0)
    (hode1 : deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t -
      (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0)
    (hode2 : deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t +
      (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0) :
    deriv (su3BranchDEnergy R_V R_U K1 K2) t = 0 := by
  have hKV : HasDerivAt (su3TildeKV K1 K2)
      ((1 / 2) * deriv K1 t + (Real.sqrt 3 / 2) * deriv K2 t) t := by
    rw [su3TildeKV_def]; exact (hK1.hasDerivAt.const_mul _).fun_add (hK2.hasDerivAt.const_mul _)
  have hKU : HasDerivAt (su3TildeKU K1 K2)
      (-(1 / 2) * deriv K1 t + (Real.sqrt 3 / 2) * deriv K2 t) t := by
    rw [su3TildeKU_def]; exact (hK1.hasDerivAt.const_mul _).fun_add (hK2.hasDerivAt.const_mul _)
  have ht := (((((((hRV'.hasDerivAt.fun_pow 2).fun_add (hRU'.hasDerivAt.fun_pow 2)).fun_add
      (hK1'.hasDerivAt.fun_pow 2)).fun_add (hK2'.hasDerivAt.fun_pow 2)).fun_add
      ((hKV.fun_pow 2).fun_mul (hRV.hasDerivAt.fun_pow 2))).fun_add
      ((hKU.fun_pow 2).fun_mul (hRU.hasDerivAt.fun_pow 2))).const_mul (1 / 2 : ℝ)).fun_add
    (((hRV.hasDerivAt.fun_pow 2).const_mul (1 / 8 : ℝ)).fun_mul (hRU.hasDerivAt.fun_pow 2))
  rw [su3BranchDEnergy_def, ht.deriv]
  linear_combination deriv R_V t * hodeV + deriv R_U t * hodeU + deriv K1 t * hode1 +
    deriv K2 t * hode2

/-- Exact energy conservation `E_D(t) = E_D(0)` for repaired Branch D solutions. -/
theorem su3BranchDEnergy_eq_const {R_V R_U K1 K2 : ℝ → ℝ}
    (hRV : Differentiable ℝ R_V) (hRV' : Differentiable ℝ (deriv R_V))
    (hRU : Differentiable ℝ R_U) (hRU' : Differentiable ℝ (deriv R_U))
    (hK1 : Differentiable ℝ K1) (hK1' : Differentiable ℝ (deriv K1))
    (hK2 : Differentiable ℝ K2) (hK2' : Differentiable ℝ (deriv K2))
    (hodeV : ∀ t, deriv (deriv R_V) t + (su3TildeKV K1 K2 t ^ 2 + (1 / 4) * R_U t ^ 2) * R_V t = 0)
    (hodeU : ∀ t, deriv (deriv R_U) t + (su3TildeKU K1 K2 t ^ 2 + (1 / 4) * R_V t ^ 2) * R_U t = 0)
    (hode1 : ∀ t, deriv (deriv K1) t + (1 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t -
      (1 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0)
    (hode2 : ∀ t, deriv (deriv K2) t + (Real.sqrt 3 / 2) * R_V t ^ 2 * su3TildeKV K1 K2 t +
      (Real.sqrt 3 / 2) * R_U t ^ 2 * su3TildeKU K1 K2 t = 0) (t : ℝ) :
    su3BranchDEnergy R_V R_U K1 K2 t = su3BranchDEnergy R_V R_U K1 K2 0 := by
  have hKV : Differentiable ℝ (su3TildeKV K1 K2) := fun s ↦ by
    rw [su3TildeKV_def]; exact ((hK1 s).const_mul _).add ((hK2 s).const_mul _)
  have hKU : Differentiable ℝ (su3TildeKU K1 K2) := fun s ↦ by
    rw [su3TildeKU_def]; exact ((hK1 s).const_mul _).add ((hK2 s).const_mul _)
  exact is_const_of_deriv_eq_zero (fun s ↦ by
      rw [su3BranchDEnergy_def]
      exact (((((((((hRV' s).fun_pow 2).fun_add ((hRU' s).fun_pow 2)).fun_add
        ((hK1' s).fun_pow 2)).fun_add ((hK2' s).fun_pow 2)).fun_add
        (((hKV s).fun_pow 2).fun_mul ((hRV s).fun_pow 2))).fun_add
        (((hKU s).fun_pow 2).fun_mul ((hRU s).fun_pow 2))).const_mul _).fun_add
        ((((hRV s).fun_pow 2).const_mul _).fun_mul ((hRU s).fun_pow 2))))
    (fun s ↦ deriv_su3BranchDEnergy_eq_zero (hRV s) (hRV' s) (hRU s) (hRU' s) (hK1 s) (hK1' s)
      (hK2 s) (hK2' s) (hodeV s) (hodeU s) (hode1 s) (hode2 s)) t 0

/-- Exact symmetric Branch D 4D `IsYangMillsSolution` realized by `ellipticWaveProfile (3 / 2) A`
with `R_V = R_U = f`, `K₁ = 0`, `K₂ = √(5/3) f`. -/
theorem isYangMillsSolution_su3BranchD_elliptic (θ_V θ_U : ℝ → ℝ) (A : ℝ)
    (hθV : Differentiable ℝ θ_V) (hθU : Differentiable ℝ θ_U) :
    IsYangMillsSolution (su3PolarAnsatz
      (fun t ↦ -(deriv θ_V t - deriv θ_U t))
      (fun t ↦ -(1 / Real.sqrt 3) * (deriv θ_V t + deriv θ_U t))
      (ellipticWaveProfile (3 / 2) A) θ_V (ellipticWaveProfile (3 / 2) A) θ_U
      0 (fun t ↦ Real.sqrt (5 / 3) * ellipticWaveProfile (3 / 2) A t)) := by
  set f := ellipticWaveProfile (3 / 2) A
  have hf := differentiable_ellipticWaveProfile (3 / 2) A
  have hf' := differentiable_deriv_ellipticWaveProfile (by norm_num : (0 : ℝ) ≤ 3 / 2) A
  refine isYangMillsSolution_su3BranchD_of_odes _ _ f θ_V f θ_U 0 _ hf hf' hθV hf hf' hθU
    (differentiable_const 0) (by simp) (hf.const_mul _)
    (by rw [deriv_const_mul_eq _ hf]; exact hf'.const_mul _) fun t ↦ ?_
  have hKV : su3TildeKV 0 (fun s ↦ Real.sqrt (5 / 3) * f s) t =
      (Real.sqrt 3 / 2) * Real.sqrt (5 / 3) * f t := by
    rw [su3TildeKV_def]; dsimp only; rw [Pi.zero_apply]; ring
  have hKU : su3TildeKU 0 (fun s ↦ Real.sqrt (5 / 3) * f s) t =
      (Real.sqrt 3 / 2) * Real.sqrt (5 / 3) * f t := by
    rw [su3TildeKU_def]; dsimp only; rw [Pi.zero_apply]; ring
  have hdd := deriv_deriv_ellipticWaveProfile_eq (by norm_num : (0 : ℝ) ≤ 3 / 2) A t
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h54 : (Real.sqrt 3 / 2 * Real.sqrt (5 / 3)) ^ 2 = 5 / 4 := by
    rw [mul_pow, div_pow, hs3, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨rfl, rfl, ?_, ?_, by rw [hKV, hKU]; simp, ?_⟩
  · rw [hKV, hdd, mul_pow, h54]; ring
  · rw [hKU, hdd, mul_pow, h54]; ring
  · rw [hKV, hKU, deriv_deriv_const_mul _ hf hf', hdd]
    calc Real.sqrt (5 / 3) * (-(3 / 2) * f t ^ 3) +
          Real.sqrt 3 / 2 * f t ^ 2 * (Real.sqrt 3 / 2 * Real.sqrt (5 / 3) * f t) +
          Real.sqrt 3 / 2 * f t ^ 2 * (Real.sqrt 3 / 2 * Real.sqrt (5 / 3) * f t)
        = Real.sqrt (5 / 3) * (-(3 / 2) + Real.sqrt 3 ^ 2 / 2) * f t ^ 3 := by ring
      _ = 0 := by rw [hs3]; ring

end Papers.arxiv_2605_06379
