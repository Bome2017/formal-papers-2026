module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_03407.MeanReachability

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact

/-!
# Coupled Hamilton-Jacobi PDE System and Speed-Maximization Reduction

Formalization of the variable-speed expression and angle-dependent Hamilton-Jacobi objective,
smoothness and minimum attainment over `[0, 2π)`, the speed-maximization reduction, and the
time-independent and time-dependent coupled Hamilton-Jacobi PDE systems governing minimal ensemble
mean reachability time and member travel times for Jonathan Valyou, Jeremy Brandman, and Sanghyun
Lee, *Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
approach* (`arXiv:2607.03407v1`), verified under standard Lean axioms.

## Main declarations

- **Hamilton-Jacobi objective, smoothness, and attainment**:
  `Papers.arxiv_2607_03407.hjVariableSpeedObj`, `Papers.arxiv_2607_03407.hjObjective`,
  `Papers.arxiv_2607_03407.hjObjective_eq_mul_inv_sum`,
  `Papers.arxiv_2607_03407.contDiff_hjObjective`,
  `Papers.arxiv_2607_03407.exists_isMinOn_Ico_hjObjective`,
  `Papers.arxiv_2607_03407.hjHamiltonian`, `Papers.arxiv_2607_03407.isLeast_hjHamiltonian`,
  `Papers.arxiv_2607_03407.isLeast_hjObjective_Ico_iff`,
  `Papers.arxiv_2607_03407.isLeast_hjObjective_Ico_zero_iff_forall`.
- **Speed-maximization reduction**:
  `Papers.arxiv_2607_03407.hjVariableSpeedObj_scale_le`,
  `Papers.arxiv_2607_03407.hjVariableSpeedObj_ge_zero_iff_hjObjective_ge_zero`,
  `Papers.arxiv_2607_03407.isLeast_hjVariableSpeedObj_of_eq_zero`.
- **Coupled Hamilton-Jacobi PDE systems**:
  `Papers.arxiv_2607_03407.hjObjective_nonneg_of_hasGradientAt_indep`,
  `Papers.arxiv_2607_03407.hamiltonJacobi_system_indep`,
  `Papers.arxiv_2607_03407.hamiltonJacobi_system_indep_gradient`,
  `Papers.arxiv_2607_03407.hjObjective_nonneg_of_hasGradientAt_timeDep`,
  `Papers.arxiv_2607_03407.hamiltonJacobi_system_timeDep`,
  `Papers.arxiv_2607_03407.hamiltonJacobi_system_timeDep_gradient`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):
- Section 2.5 (`\label{subsec:HJ}`, `\eqref{eqn:unc-hj}`, `\eqref{eqn:bc-hj}`, Remark 1):
  variable-speed pre-maximization reduction, time-independent Hamilton-Jacobi PDE, and source
  boundary condition.
- Section 2.6 (`\eqref{eqn:HJ}`): coupled time-dependent Hamilton-Jacobi PDE and member
  travel-time transport equations.

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2607_03407

/-! ### 1. Variable-speed expression, Hamiltonian objective, smoothness, and attainment -/

section HamiltonianObjective

variable {n : ℕ}

/-- Variable-speed pre-maximization expression
`-⟪grad_u, s j • polarUnitVec θ⟫_ℝ + ∑ i, p i * (s j / s i)` for reference index `j : Fin n`. -/
noncomputable def hjVariableSpeedObj (p : Fin n → ℝ) (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (θ : ℝ) (s : Fin n → ℝ) : ℝ :=
  -⟪grad_u, s j • polarUnitVec θ⟫_ℝ + ∑ i : Fin n, p i * (s j / s i)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.hjVariableSpeedObj`. -/
theorem hjVariableSpeedObj_def (p : Fin n → ℝ) (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (θ : ℝ) (s : Fin n → ℝ) :
    hjVariableSpeedObj p grad_u j θ s =
      -⟪grad_u, s j • polarUnitVec θ⟫_ℝ + ∑ i : Fin n, p i * (s j / s i) := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.hjVariableSpeedObj`. -/
@[simp, grind =]
lemma hjVariableSpeedObj_apply (p : Fin n → ℝ) (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (θ : ℝ) (s : Fin n → ℝ) :
    hjVariableSpeedObj p grad_u j θ s =
      -⟪grad_u, s j • polarUnitVec θ⟫_ℝ + ∑ i : Fin n, p i * (s j / s i) := by rfl

/-- Angle-dependent Hamilton-Jacobi objective with reference model index `j : Fin n`, ensemble
weights `p`, current vectors `vcAtX`, maximum propulsion speed `sMax`, and gradient `grad_u`. -/
noncomputable def hjObjective (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) : ℝ :=
  -⟪grad_u, maxGroundSpeed θ (vcAtX j) sMax • polarUnitVec θ⟫_ℝ +
    ∑ i : Fin n, p i * (maxGroundSpeed θ (vcAtX j) sMax / maxGroundSpeed θ (vcAtX i) sMax)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.hjObjective`. -/
theorem hjObjective_def (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjObjective p vcAtX sMax grad_u j θ =
      -⟪grad_u, maxGroundSpeed θ (vcAtX j) sMax • polarUnitVec θ⟫_ℝ +
        ∑ i : Fin n,
          p i * (maxGroundSpeed θ (vcAtX j) sMax / maxGroundSpeed θ (vcAtX i) sMax) := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.hjObjective`. -/
@[simp, grind =]
lemma hjObjective_apply (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjObjective p vcAtX sMax grad_u j θ =
      -⟪grad_u, maxGroundSpeed θ (vcAtX j) sMax • polarUnitVec θ⟫_ℝ +
        ∑ i : Fin n,
          p i * (maxGroundSpeed θ (vcAtX j) sMax / maxGroundSpeed θ (vcAtX i) sMax) := by rfl

/-- Specialization of `hjVariableSpeedObj` to `maxGroundSpeed` yields `hjObjective`. -/
theorem hjObjective_eq_hjVariableSpeedObj (p : Fin n → ℝ)
    (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjObjective p vcAtX sMax grad_u j θ =
      hjVariableSpeedObj p grad_u j θ (fun i ↦ maxGroundSpeed θ (vcAtX i) sMax) := by rfl

/-- Factored representation of `Papers.arxiv_2607_03407.hjObjective` separating the reference
ground speed `maxGroundSpeed θ (vcAtX j) sMax`. -/
theorem hjObjective_eq_mul_inv_sum (p : Fin n → ℝ)
    (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjObjective p vcAtX sMax grad_u j θ = maxGroundSpeed θ (vcAtX j) sMax *
      (-⟪grad_u, polarUnitVec θ⟫_ℝ + ∑ i : Fin n, p i * (maxGroundSpeed θ (vcAtX i) sMax)⁻¹) := by
  rw [hjObjective_apply, mul_add, inner_smul_right, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]; ring)

/-- `Papers.arxiv_2607_03407.hjObjective` depends on `θ` only through `polarUnitVec θ`. -/
theorem hjObjective_eq_of_polarUnitVec_eq (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) {θ₁ θ₂ : ℝ}
    (h : polarUnitVec θ₁ = polarUnitVec θ₂) :
    hjObjective p vcAtX sMax grad_u j θ₁ = hjObjective p vcAtX sMax grad_u j θ₂ := by
  have hspd : ∀ i, maxGroundSpeed θ₁ (vcAtX i) sMax = maxGroundSpeed θ₂ (vcAtX i) sMax :=
    fun i ↦ maxGroundSpeed_eq_of_polarUnitVec_eq (vcAtX i) sMax h
  simp only [hjObjective_apply, h, hspd]

/-- `Papers.arxiv_2607_03407.hjObjective` is `2π`-periodic in the heading angle `θ`. -/
theorem hjObjective_add_two_pi (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjObjective p vcAtX sMax grad_u j (θ + 2 * Real.pi) = hjObjective p vcAtX sMax grad_u j θ :=
  hjObjective_eq_of_polarUnitVec_eq p vcAtX sMax grad_u j (polarUnitVec_add_two_pi θ)

/-- Global `C^m` smoothness (`m : WithTop ℕ∞`, including `C^∞`) of `hjObjective` in `θ` under
subcritical currents `∀ i, ‖vcAtX i‖ < sMax`. -/
theorem contDiff_hjObjective (p : Fin n → ℝ) {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) {m : WithTop ℕ∞}
    (hvc : ∀ i, ‖vcAtX i‖ < sMax) :
    ContDiff ℝ m (hjObjective p vcAtX sMax grad_u j) := by
  rw [funext (hjObjective_def p vcAtX sMax grad_u j)]
  exact ((contDiff_const.inner ℝ
      ((contDiff_maxGroundSpeed_theta (hvc j)).smul contDiff_polarUnitVec)).neg).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul
      ((contDiff_maxGroundSpeed_theta (hvc j)).div (contDiff_maxGroundSpeed_theta (hvc i))
        fun θ ↦ (maxGroundSpeed_pos_of_norm_lt θ (hvc i)).ne'))

/-- Continuity of `θ ↦ hjObjective p vcAtX sMax grad_u j θ` under `∀ i, ‖vcAtX i‖ < sMax`. -/
theorem continuous_hjObjective (p : Fin n → ℝ) {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (hvc : ∀ i, ‖vcAtX i‖ < sMax) :
    Continuous (hjObjective p vcAtX sMax grad_u j) :=
  (contDiff_hjObjective p grad_u j (m := 0) hvc).continuous

/-- Global minimum attainment on `Ico 0 (2 * Real.pi)` when `∀ i, ‖vcAtX i‖ < sMax`. -/
theorem exists_isMinOn_Ico_hjObjective (p : Fin n → ℝ)
    {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (hvc : ∀ i, ‖vcAtX i‖ < sMax) :
    ∃ θ_star ∈ Ico 0 (2 * Real.pi),
      (∀ θ : ℝ, hjObjective p vcAtX sMax grad_u j θ_star ≤ hjObjective p vcAtX sMax grad_u j θ) ∧
      IsLeast (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * Real.pi))
        (hjObjective p vcAtX sMax grad_u j θ_star) := by
  obtain ⟨θ₀, _, hmin⟩ := (isCompact_Icc (a := 0) (b := 2 * Real.pi)).exists_isMinOn
    ⟨0, left_mem_Icc.mpr (by linarith [Real.pi_pos])⟩
    (continuous_hjObjective p grad_u j hvc).continuousOn
  obtain ⟨θ_star, hθ_mem, hθ_dir⟩ := exists_polarUnitVec_eq_of_norm_eq_one (norm_polarUnitVec θ₀)
  have hf_eq := hjObjective_eq_of_polarUnitVec_eq p vcAtX sMax grad_u j hθ_dir
  have hglobal : ∀ θ : ℝ,
      hjObjective p vcAtX sMax grad_u j θ_star ≤ hjObjective p vcAtX sMax grad_u j θ := fun θ ↦ by
    obtain ⟨θ', hθ'_mem, hθ'_dir⟩ := exists_polarUnitVec_eq_of_norm_eq_one (norm_polarUnitVec θ)
    rw [hf_eq, ← hjObjective_eq_of_polarUnitVec_eq p vcAtX sMax grad_u j hθ'_dir]
    exact hmin (Ico_subset_Icc_self hθ'_mem)
  exact ⟨θ_star, hθ_mem, hglobal, ⟨⟨θ_star, hθ_mem, rfl⟩, fun _ ⟨θ, _, h⟩ ↦ h ▸ hglobal θ⟩⟩

/-- Hamilton-Jacobi Hamiltonian value `sInf (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * π))`
over heading angles in `[0, 2π)`. -/
noncomputable def hjHamiltonian (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) : ℝ :=
  sInf (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * Real.pi))

/-- Definitional unfolding of `Papers.arxiv_2607_03407.hjHamiltonian`. -/
theorem hjHamiltonian_def (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    hjHamiltonian p vcAtX sMax grad_u j =
      sInf (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * Real.pi)) := by rfl

/-- Under `∀ i, ‖vcAtX i‖ < sMax`, `hjHamiltonian` is the least element of the image of
`Ico 0 (2 * Real.pi)` under `hjObjective`. -/
theorem isLeast_hjHamiltonian (p : Fin n → ℝ) {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (hvc : ∀ i, ‖vcAtX i‖ < sMax) :
    IsLeast (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * Real.pi))
      (hjHamiltonian p vcAtX sMax grad_u j) := by
  obtain ⟨_, _, _, hleast⟩ := exists_isMinOn_Ico_hjObjective p grad_u j hvc
  rwa [hjHamiltonian_def, hleast.csInf_eq]

/-- Equivalence between `hjHamiltonian = 0` with attainment on `Ico 0 (2 * Real.pi)` and
`IsLeast (hjObjective ... '' Ico 0 (2 * Real.pi)) 0` under `∀ i, ‖vcAtX i‖ < sMax`. -/
theorem isLeast_hjObjective_Ico_iff (p : Fin n → ℝ) {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (hvc : ∀ i, ‖vcAtX i‖ < sMax) :
    (hjHamiltonian p vcAtX sMax grad_u j = 0 ∧
        ∃ θ_star ∈ Ico 0 (2 * Real.pi), hjObjective p vcAtX sMax grad_u j θ_star = 0) ↔
      IsLeast (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * Real.pi)) 0 := by
  refine ⟨fun ⟨hH, _⟩ ↦ hH ▸ isLeast_hjHamiltonian p grad_u j hvc, fun hl ↦ ?_⟩
  obtain ⟨θ_star, hθ_mem, hθ_eq⟩ := hl.1
  exact ⟨by rw [hjHamiltonian_def, hl.csInf_eq], θ_star, hθ_mem, hθ_eq⟩

/-- Characterization of `IsLeast (hjObjective ... '' Ico 0 (2 * Real.pi)) 0` via global
nonnegativity on `ℝ` and zero attainment on `Ico 0 (2 * Real.pi)`. -/
theorem isLeast_hjObjective_Ico_zero_iff_forall (p : Fin n → ℝ)
    (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) :
    IsLeast (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * Real.pi)) 0 ↔
      (∀ θ : ℝ, 0 ≤ hjObjective p vcAtX sMax grad_u j θ) ∧
        ∃ θ_star ∈ Ico 0 (2 * Real.pi), hjObjective p vcAtX sMax grad_u j θ_star = 0 := by
  refine ⟨fun ⟨⟨θ_star, hθ_mem, hθ_eq⟩, hlb⟩ ↦ ⟨fun θ ↦ ?_, θ_star, hθ_mem, hθ_eq⟩,
    fun ⟨hnn, θ_star, hθ_mem, hθ_eq⟩ ↦ ⟨⟨θ_star, hθ_mem, hθ_eq⟩, fun _ ⟨θ, _, h⟩ ↦ h ▸ hnn θ⟩⟩
  obtain ⟨θ', hθ'_mem, hθ'_dir⟩ := exists_polarUnitVec_eq_of_norm_eq_one (norm_polarUnitVec θ)
  rw [← hjObjective_eq_of_polarUnitVec_eq p vcAtX sMax grad_u j hθ'_dir]
  exact hlb ⟨θ', hθ'_mem, rfl⟩

end HamiltonianObjective

/-! ### 2. Speed-maximization reduction -/

section SpeedMaximization

variable {n : ℕ}

/-- Monotonicity and scaling inequality for `hjVariableSpeedObj` over `0 < s i ≤ sMax_i i`. -/
theorem hjVariableSpeedObj_scale_le {p : Fin n → ℝ} (hp : IsProbDist p)
    (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ)
    {s sMax_i : Fin n → ℝ} (hsMax : ∀ i, 0 < sMax_i i) (hs : ∀ i, 0 < s i ∧ s i ≤ sMax_i i) :
    (s j / sMax_i j) * hjVariableSpeedObj p grad_u j θ sMax_i ≤
      hjVariableSpeedObj p grad_u j θ s := by
  have hsm_ne : sMax_i j ≠ 0 := (hsMax j).ne'
  have hlin : (s j / sMax_i j) * (-⟪grad_u, sMax_i j • polarUnitVec θ⟫_ℝ) =
      -⟪grad_u, s j • polarUnitVec θ⟫_ℝ := by simp only [inner_smul_right]; field_simp [hsm_ne]
  have hsum : (s j / sMax_i j) * ∑ i : Fin n, p i * (sMax_i j / sMax_i i) ≤
      ∑ i : Fin n, p i * (s j / s i) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show (s j / sMax_i j) * (p i * (sMax_i j / sMax_i i)) = p i * (s j / sMax_i i) by
      field_simp [hsm_ne, (hsMax i).ne']]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (hs j).1.le (hs i).1 (hs i).2) (hp.nonneg i)
  rw [hjVariableSpeedObj_apply, hjVariableSpeedObj_apply, mul_add, hlin]; linarith

/-- Nonnegativity of `hjVariableSpeedObj` over all admissible speed vectors `0 < s i ≤ s_{i,max}`
is equivalent to nonnegativity of `hjObjective` at the maximal ground speeds. -/
theorem hjVariableSpeedObj_ge_zero_iff_hjObjective_ge_zero {p : Fin n → ℝ} (hp : IsProbDist p)
    {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (θ : ℝ) (hvc : ∀ i, ‖vcAtX i‖ < sMax) :
    (∀ s : Fin n → ℝ, (∀ i, 0 < s i ∧ s i ≤ maxGroundSpeed θ (vcAtX i) sMax) →
        0 ≤ hjVariableSpeedObj p grad_u j θ s) ↔
      0 ≤ hjObjective p vcAtX sMax grad_u j θ := by
  have hsMax : ∀ i, 0 < maxGroundSpeed θ (vcAtX i) sMax :=
    fun i ↦ maxGroundSpeed_pos_of_norm_lt θ (hvc i)
  rw [hjObjective_eq_hjVariableSpeedObj]
  exact ⟨fun h ↦ h _ fun i ↦ ⟨hsMax i, le_rfl⟩, fun h s hs ↦
    (mul_nonneg (div_nonneg (hs j).1.le (hsMax j).le) h).trans
      (hjVariableSpeedObj_scale_le hp grad_u j θ hsMax hs)⟩

/-- When `hjVariableSpeedObj` vanishes at `sMax_i`, `0` is the least value of `hjVariableSpeedObj`
over `{s : Fin n → ℝ | ∀ i, 0 < s i ∧ s i ≤ sMax_i i}`, attained at `s = sMax_i`. -/
theorem isLeast_hjVariableSpeedObj_of_eq_zero {p : Fin n → ℝ} (hp : IsProbDist p)
    (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) {sMax_i : Fin n → ℝ}
    (hsMax : ∀ i, 0 < sMax_i i) (hzero : hjVariableSpeedObj p grad_u j θ sMax_i = 0) :
    IsLeast (hjVariableSpeedObj p grad_u j θ ''
      {s : Fin n → ℝ | ∀ i, 0 < s i ∧ s i ≤ sMax_i i}) 0 :=
  ⟨⟨sMax_i, fun i ↦ ⟨hsMax i, le_rfl⟩, hzero⟩, fun _ ⟨s, hs, h⟩ ↦ by
    have hle := hjVariableSpeedObj_scale_le hp grad_u j θ hsMax hs
    rwa [hzero, mul_zero, h] at hle⟩

end SpeedMaximization

/-! ### 3. Coupled Hamilton-Jacobi PDE system -/

section HamiltonJacobiDerivation

private lemma tendsto_sum_fin {n : ℕ} {α : Type*} {l : Filter α} (s : Finset (Fin n))
    {f : Fin n → α → ℝ} {a : Fin n → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_all_finset {n : ℕ} {α : Type*} {l : Filter α} (s : Finset (Fin n))
    {P : Fin n → α → Prop} (h : ∀ i ∈ s, ∀ᶠ x in l, P i x) :
    ∀ᶠ x in l, ∀ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ i hi ↦ by simp at hi
  | @insert k t hk ih =>
    filter_upwards [h k (Finset.mem_insert_self k t),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with x hkx htx i hi
    exact (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hkx) (htx i)

private lemma exists_backward_segment_subset {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hΩ : Ω ∈ 𝓝 x) (θ : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω := by
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  refine ⟨δ₁ / 2, half_pos hδ₁, fun δ hδ ↦
    ((convex_ball x δ₁).segment_subset ?_ (Metric.mem_ball_self hδ₁)).trans hball⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hδ.1.le, norm_polarUnitVec, mul_one]; linarith [hδ.2, hδ₁]

private lemma tendsto_ray_left (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Tendsto (fun δ : ℝ ↦ x - δ • polarUnitVec θ) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun δ : ℝ ↦ x - δ • polarUnitVec θ) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have h0 : Tendsto (fun δ : ℝ ↦ x - δ • polarUnitVec θ) (𝓝 0) (𝓝 (x - (0 : ℝ) • polarUnitVec θ)) :=
    hc.continuousAt.tendsto
  rw [zero_smul, sub_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_div_of_hasGradientAt_ray
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasGradientAt f g x) (θ : ℝ) :
    Tendsto (fun δ : ℝ ↦ (f (x - δ • polarUnitVec θ) - f x) / δ)
      (𝓝[>] 0) (𝓝 (-⟪g, polarUnitVec θ⟫_ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine ((hasGradientAt_iff_tendsto.mp hf).comp (tendsto_ray_left x θ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  dsimp only [Function.comp_def]
  have hsub : (x - δ • polarUnitVec θ) - x = (-δ) • polarUnitVec θ := by
    rw [sub_sub_cancel_left, neg_smul]
  have hnorm : ‖(x - δ • polarUnitVec θ) - x‖ = δ := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ, norm_polarUnitVec, mul_one]
  rw [hnorm, hsub, inner_smul_right, Real.dist_eq, Real.norm_eq_abs,
    ← abs_of_pos (inv_pos.mpr hδ), ← abs_mul]
  congr 1; field_simp [hδ.ne']

private lemma curve_len_sub_eq_integral {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : UnitSpeedPath Ω) {s : ℝ} (hs : s ∈ Icc 0 γ.len) :
    γ.curve γ.len - γ.curve s = ∫ σ in s..γ.len, polarUnitVec (γ.angle σ) := by
  have hint1 : IntervalIntegrable (fun σ ↦ polarUnitVec (γ.angle σ)) volume 0 s :=
    γ.intervalIntegrable_polarUnitVec.mono_set (by
      rw [uIcc_of_le γ.len_nonneg]; exact uIcc_subset_Icc (left_mem_Icc.mpr γ.len_nonneg) hs)
  have hint2 : IntervalIntegrable (fun σ ↦ polarUnitVec (γ.angle σ)) volume s γ.len :=
    γ.intervalIntegrable_polarUnitVec.mono_set (by
      rw [uIcc_of_le γ.len_nonneg]; exact uIcc_subset_Icc hs (right_mem_Icc.mpr γ.len_nonneg))
  have hfull := γ.integral_polarUnitVec_eq_sub
  have htake := (γ.take s hs.1 hs.2).integral_polarUnitVec_eq_sub
  simp only [UnitSpeedPath.take_len, UnitSpeedPath.take_angle, UnitSpeedPath.take_curve] at htake
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [hfull, htake] at hsplit
  ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) hsplit
  simp only [PiLp.add_apply, PiLp.sub_apply] at hk ⊢; linarith

private lemma tendsto_curve_tail_div {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : UnitSpeedPath Ω) (hlen : 0 < γ.len) {θ_star : ℝ}
    (hθ : Tendsto γ.angle (𝓝[<] γ.len) (𝓝 θ_star)) :
    Tendsto (fun s : ℝ ↦ (γ.len - s)⁻¹ • (γ.curve γ.len - γ.curve s))
      (𝓝[<] γ.len) (𝓝 (polarUnitVec θ_star)) := by
  have hu_tend := continuous_polarUnitVec.continuousAt.tendsto.comp hθ
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨s₀, hs₀_lt, hs₀_sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Metric.tendsto_nhds.mp hu_tend (ε / 2) (half_pos hε)) (Ico_mem_nhdsLT hlen))
  filter_upwards [Ico_mem_nhdsLT hs₀_lt] with s hs_in
  have hs_Icc : s ∈ Icc 0 γ.len := Ico_subset_Icc_self (hs₀_sub hs_in).2
  have hlen_s_pos : 0 < γ.len - s := sub_pos.mpr hs_in.2
  have hint2 : IntervalIntegrable (fun σ ↦ polarUnitVec (γ.angle σ)) volume s γ.len :=
    γ.intervalIntegrable_polarUnitVec.mono_set (by
      rw [uIcc_of_le γ.len_nonneg]; exact uIcc_subset_Icc hs_Icc (right_mem_Icc.mpr γ.len_nonneg))
  have hdiff_eq : (γ.len - s)⁻¹ • (γ.curve γ.len - γ.curve s) - polarUnitVec θ_star =
      (γ.len - s)⁻¹ • ∫ σ in s..γ.len, (polarUnitVec (γ.angle σ) - polarUnitVec θ_star) := by
    rw [curve_len_sub_eq_integral γ hs_Icc,
      intervalIntegral.integral_sub hint2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, smul_smul, inv_mul_cancel₀ hlen_s_pos.ne',
      one_smul]
  have hne_len : ∀ᵐ σ : ℝ, σ ≠ γ.len := by simp [ae_iff, measure_singleton]
  have hpt : ∀ᵐ σ : ℝ,
      σ ∈ Ioc s γ.len → ‖polarUnitVec (γ.angle σ) - polarUnitVec θ_star‖ ≤ ε / 2 := by
    filter_upwards [hne_len] with σ hσ_ne hσ_mem
    simpa only [← dist_eq_norm] using
      (hs₀_sub ⟨hs_in.1.trans hσ_mem.1.le, hσ_mem.2.lt_of_ne hσ_ne⟩).1.le
  have hnorm_int : ‖∫ σ in s..γ.len, (polarUnitVec (γ.angle σ) - polarUnitVec θ_star)‖ ≤
      (γ.len - s) * (ε / 2) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.norm_integral_le_of_norm_le hs_in.2.le hpt
        (intervalIntegrable_const (μ := volume))
  rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlen_s_pos.le)]
  calc (γ.len - s)⁻¹ * ‖∫ σ in s..γ.len, (polarUnitVec (γ.angle σ) - polarUnitVec θ_star)‖
    _ ≤ (γ.len - s)⁻¹ * ((γ.len - s) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hlen_s_pos.le)
    _ = ε / 2 := inv_mul_cancel_left₀ hlen_s_pos.ne' (ε / 2)
    _ < ε := half_lt_self hε

private lemma tendsto_sub_div_of_hasGradientAt_path {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {g : EuclideanSpace ℝ (Fin 2)}
    (γ : UnitSpeedPath Ω) (hlen : 0 < γ.len) {θ_star : ℝ}
    (hθ : Tendsto γ.angle (𝓝[<] γ.len) (𝓝 θ_star)) (hf : HasGradientAt f g (γ.curve γ.len)) :
    Tendsto (fun s : ℝ ↦ (f (γ.curve γ.len) - f (γ.curve s)) / (γ.len - s))
      (𝓝[<] γ.len) (𝓝 ⟪g, polarUnitVec θ_star⟫_ℝ) := by
  set x := γ.curve γ.len
  let rem : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ f y - f x - ⟪g, y - x⟫_ℝ
  have hcurve_tend : Tendsto γ.curve (𝓝[<] γ.len) (𝓝 x) :=
    (γ.continuousOn_curve γ.len ⟨γ.len_nonneg, le_rfl⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (mem_of_superset (Ico_mem_nhdsLT hlen) Ico_subset_Icc_self)))
  have hrem_div : Tendsto (fun s : ℝ ↦ rem (γ.curve s) / (γ.len - s)) (𝓝[<] γ.len) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((hasGradientAt_iff_tendsto.mp hf).comp hcurve_tend)
    filter_upwards [Ico_mem_nhdsLT hlen] with s hs
    have hlen_s_pos : 0 < γ.len - s := sub_pos.mpr hs.2
    have hchord : ‖γ.curve s - x‖ ≤ γ.len - s := by
      rw [norm_sub_rev, curve_len_sub_eq_integral γ ⟨hs.1, hs.2.le⟩]
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
        intervalIntegral.norm_integral_le_of_norm_le hs.2.le
          (Eventually.of_forall fun σ _ ↦ (norm_polarUnitVec (γ.angle σ)).le)
          (intervalIntegrable_const (μ := volume))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlen_s_pos, ← Real.norm_eq_abs]
    by_cases hy : γ.curve s = x
    · simp [rem, hy]
    · have hny : 0 < ‖γ.curve s - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      calc ‖rem (γ.curve s)‖ / (γ.len - s)
        _ = (‖γ.curve s - x‖ / (γ.len - s)) * (‖γ.curve s - x‖⁻¹ * ‖rem (γ.curve s)‖) := by
            field_simp [hny.ne', hlen_s_pos.ne']
        _ ≤ 1 * (‖γ.curve s - x‖⁻¹ * ‖rem (γ.curve s)‖) :=
            mul_le_mul_of_nonneg_right ((div_le_one hlen_s_pos).mpr hchord) (by positivity)
        _ = ‖γ.curve s - x‖⁻¹ * ‖rem (γ.curve s)‖ := one_mul _
  have hdiff := ((innerSL ℝ g).continuous.continuousAt.tendsto.comp
    (tendsto_curve_tail_div γ hlen hθ)).sub hrem_div
  rw [sub_zero, innerSL_apply_apply] at hdiff; refine hdiff.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hlen] with s hs
  have hlen_s_ne : γ.len - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  dsimp only [Function.comp_def, rem]
  rw [innerSL_apply_apply, inner_smul_right, show x - γ.curve s = -(γ.curve s - x) by abel,
    inner_neg_right]; field_simp [hlen_s_ne]; ring

private lemma hj_attainment_and_transport_of_tail {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {p : Fin n → ℝ}
    {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (hvc_lt : ∀ i, ‖vcAtX i‖ < sMax)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x grad_u : EuclideanSpace ℝ (Fin 2)}
    (hu : HasGradientAt u grad_u x) (hsub : ∀ θ : ℝ, 0 ≤ hjObjective p vcAtX sMax grad_u 0 θ)
    (γ_star : UnitSpeedPath Ω) (hγ_end : γ_star.curve γ_star.len = x) (hlen : 0 < γ_star.len)
    {θ_star : ℝ} (hθ_mem : θ_star ∈ Ico 0 (2 * Real.pi))
    (hθ_lim : Tendsto γ_star.angle (𝓝[<] γ_star.len) (𝓝 θ_star)) {q : Fin n → ℝ → ℝ}
    (hq_lim : ∀ i, Tendsto (q i) (𝓝[<] γ_star.len) (𝓝 (maxGroundSpeed θ_star (vcAtX i) sMax)⁻¹))
    (hq_le : ∀ᶠ s in 𝓝[<] γ_star.len,
      ∑ i : Fin n, p i * q i s ≤ (u x - u (γ_star.curve s)) / (γ_star.len - s))
    {T : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ} {grad_T : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hT_grad : ∀ i, HasGradientAt (T i) (grad_T i) x)
    (hT_eq_q : ∀ i, ∀ᶠ s in 𝓝[<] γ_star.len,
      q i s = (T i x - T i (γ_star.curve s)) / (γ_star.len - s)) :
    hjObjective p vcAtX sMax grad_u 0 θ_star = 0 ∧
      IsLeast (hjObjective p vcAtX sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 ∧
      hjHamiltonian p vcAtX sMax grad_u 0 = 0 ∧
      (∀ i : Fin n,
        ⟪grad_T i, maxGroundSpeed θ_star (vcAtX i) sMax • polarUnitVec θ_star⟫_ℝ = 1) := by
  have hu_path : Tendsto (fun s : ℝ ↦ (u x - u (γ_star.curve s)) / (γ_star.len - s))
      (𝓝[<] γ_star.len) (𝓝 ⟪grad_u, polarUnitVec θ_star⟫_ℝ) := by
    have hp_raw := tendsto_sub_div_of_hasGradientAt_path γ_star hlen hθ_lim (hγ_end.symm ▸ hu)
    rwa [hγ_end] at hp_raw
  have hge_lim := le_of_tendsto_of_tendsto
    (tendsto_sum_fin Finset.univ fun i _ ↦ (hq_lim i).const_mul (p i)) hu_path hq_le
  have hobj_nonpos : hjObjective p vcAtX sMax grad_u 0 θ_star ≤ 0 := by
    rw [hjObjective_eq_mul_inv_sum]
    exact mul_nonpos_of_nonneg_of_nonpos
      (maxGroundSpeed_pos_of_norm_lt θ_star (hvc_lt 0)).le (by linarith)
  have hobj_zero := le_antisymm hobj_nonpos (hsub θ_star)
  have hleast : IsLeast (hjObjective p vcAtX sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 :=
    (isLeast_hjObjective_Ico_zero_iff_forall _ _ _ _ _).mpr ⟨hsub, θ_star, hθ_mem, hobj_zero⟩
  refine ⟨hobj_zero, hleast, ((isLeast_hjObjective_Ico_iff p grad_u 0 hvc_lt).mpr hleast).1,
    fun i ↦ ?_⟩
  have hTi_path : Tendsto (fun s : ℝ ↦ (T i x - T i (γ_star.curve s)) / (γ_star.len - s))
      (𝓝[<] γ_star.len) (𝓝 ⟪grad_T i, polarUnitVec θ_star⟫_ℝ) := by
    have hp_raw := tendsto_sub_div_of_hasGradientAt_path γ_star hlen hθ_lim
      (hγ_end.symm ▸ hT_grad i)
    rwa [hγ_end] at hp_raw
  rw [inner_smul_right, tendsto_nhds_unique hTi_path ((hq_lim i).congr' (hT_eq_q i)),
    mul_inv_cancel₀ (maxGroundSpeed_pos_of_norm_lt θ_star (hvc_lt i)).ne']

section TimeIndependentHJ

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Time-independent Hamilton-Jacobi subsolution inequality at any reachable interior point `x`
where `minMeanReachabilityTimeIndep Ω p vc₀ sMax xS` has gradient `grad_u`. -/
theorem hjObjective_nonneg_of_hasGradientAt_indep
    {p : Fin n → ℝ} {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r : ℝ} (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ y ∈ Ω, ‖vc₀ i y‖ ≤ r) {xS x grad_u : EuclideanSpace ℝ (Fin 2)}
    (hΩ : Ω ∈ 𝓝 x) (hreach : ∃ γ₀ : UnitSpeedPath Ω, γ₀.curve 0 = xS ∧ γ₀.curve γ₀.len = x)
    (hu : HasGradientAt (minMeanReachabilityTimeIndep Ω p vc₀ sMax xS) grad_u x)
    (j : Fin n) (θ : ℝ) : 0 ≤ hjObjective p (fun i ↦ vc₀ i x) sMax grad_u j θ := by
  obtain ⟨δ₀, hδ₀, hseg⟩ := exists_backward_segment_subset hΩ θ
  have htot_lim := (tendsto_sub_div_of_hasGradientAt_ray hu θ).add
    (tendsto_sum_fin Finset.univ fun i _ ↦
      (tendsto_indepTravelTime_straight_div_of_seg (sMax := sMax) θ hδ₀ hseg
        (hvc_cont i) hr (hvc_bound i)).const_mul (p i))
  have h_ev_nonneg : ∀ᶠ δ in 𝓝[>] 0,
      0 ≤ (minMeanReachabilityTimeIndep Ω p vc₀ sMax xS (x - δ • polarUnitVec θ) -
        minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x) / δ +
      ∑ i : Fin n, p i * (if h : δ ∈ Ioc 0 δ₀ then
        indepTravelTime (vc₀ i) sMax
          (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
      else 0) := by
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
    obtain ⟨γ₀, hγ₀_start, hγ₀_end⟩ := hreach
    have hseg_rev : segment ℝ x (x - δ • polarUnitVec θ) ⊆ Ω := by
      rw [segment_symm]; exact hseg δ hδ
    let γ_back := UnitSpeedPath.straight x (x - δ • polarUnitVec θ) hseg_rev
    have hbell := minMeanReachabilityTimeIndep_concat_le hp hvc_cont hr hvc_bound
      ⟨γ₀.concat γ_back (hγ₀_end.trans (UnitSpeedPath.straight_start _ _ _).symm),
        (UnitSpeedPath.concat_start _ _ _).trans hγ₀_start,
        (UnitSpeedPath.concat_endpoint _ _ _).trans (UnitSpeedPath.straight_endpoint _ _ _)⟩
      (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ hδ))
      (UnitSpeedPath.straight_start _ _ _) (UnitSpeedPath.straight_endpoint _ _ _)
    have hsum_eq : ∑ i : Fin n, p i * (if h : δ ∈ Ioc 0 δ₀ then
        indepTravelTime (vc₀ i) sMax
          (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
      else 0) = indepMeanReachabilityTime p vc₀ sMax
        (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ hδ)) / δ := by
      rw [indepMeanReachabilityTime_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [hδ, ↓reduceDIte, mul_div_assoc]
    rw [hsum_eq, ← add_div]; exact div_nonneg (by linarith) hδ.1.le
  rw [hjObjective_eq_mul_inv_sum]
  exact mul_nonneg
    (maxGroundSpeed_pos_of_norm_lt θ ((hvc_bound j x (mem_of_mem_nhds hΩ)).trans_lt hr)).le
    (ge_of_tendsto htot_lim h_ev_nonneg)

/-- Time-independent Hamilton-Jacobi PDE system along an optimal `UnitSpeedPath` `γ_star` from
`xS` to `x` with terminal left heading limit `θ_star ∈ Ico 0 (2 * Real.pi)` and differentiable
member travel-time fields `T i`. -/
theorem hamiltonJacobi_system_indep [NeZero n]
    {p : Fin n → ℝ} {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r : ℝ} (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ y ∈ Ω, ‖vc₀ i y‖ ≤ r) {xS x grad_u : EuclideanSpace ℝ (Fin 2)}
    (hxS : xS ∈ Ω) (hΩ : Ω ∈ 𝓝 x)
    (hu : HasGradientAt (minMeanReachabilityTimeIndep Ω p vc₀ sMax xS) grad_u x)
    (γ_star : UnitSpeedPath Ω) (hγ_start : γ_star.curve 0 = xS)
    (hγ_end : γ_star.curve γ_star.len = x) (hlen : 0 < γ_star.len)
    (hγ_opt : indepMeanReachabilityTime p vc₀ sMax γ_star =
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x) {θ_star : ℝ}
    (hθ_mem : θ_star ∈ Ico 0 (2 * Real.pi))
    (hθ_lim : Tendsto γ_star.angle (𝓝[<] γ_star.len) (𝓝 θ_star))
    {T : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ} {grad_T : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hT_end : ∀ i, T i x = indepTravelTime (vc₀ i) sMax γ_star)
    (hT_prefix : ∀ i, ∀ᶠ s in 𝓝[<] γ_star.len, ∀ hs : s ∈ Icc 0 γ_star.len,
      T i (γ_star.curve s) = indepTravelTime (vc₀ i) sMax (γ_star.take s hs.1 hs.2))
    (hT_grad : ∀ i, HasGradientAt (T i) (grad_T i) x) :
    hjObjective p (fun i ↦ vc₀ i x) sMax grad_u 0 θ_star = 0 ∧
      IsLeast (hjObjective p (fun i ↦ vc₀ i x) sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 ∧
      hjHamiltonian p (fun i ↦ vc₀ i x) sMax grad_u 0 = 0 ∧
      (∀ i : Fin n, ⟪grad_T i, maxGroundSpeed θ_star (vc₀ i x) sMax • polarUnitVec θ_star⟫_ℝ = 1) ∧
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS xS = 0 ∧
      (∀ i : Fin n, indepTravelTime (vc₀ i) sMax (UnitSpeedPath.trivial xS hxS) = 0) := by
  let q : Fin n → ℝ → ℝ := fun i s ↦ if hs : s ∈ Icc 0 γ_star.len then
    (indepTravelTime (vc₀ i) sMax γ_star -
      indepTravelTime (vc₀ i) sMax (γ_star.take s hs.1 hs.2)) / (γ_star.len - s) else 0
  have hmain := hj_attainment_and_transport_of_tail
    (fun i ↦ (hvc_bound i x (mem_of_mem_nhds hΩ)).trans_lt hr) hu
    (hjObjective_nonneg_of_hasGradientAt_indep hp hvc_cont hr hvc_bound hΩ
      ⟨γ_star, hγ_start, hγ_end⟩ hu 0) γ_star hγ_end hlen hθ_mem hθ_lim (q := q)
    (fun i ↦ by
      have hl := tendsto_indepTravelTime_tail_div γ_star hlen (hvc_cont i) hr (hvc_bound i) hθ_lim
      rwa [hγ_end] at hl)
    (by
      filter_upwards [Ico_mem_nhdsLT hlen] with s hs_Ico
      have hs : s ∈ Icc 0 γ_star.len := Ico_subset_Icc_self hs_Ico
      have hbdd : BddBelow (indepMeanReachabilityTime p vc₀ sMax ''
          {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = γ_star.curve s}) :=
        ⟨0, fun _ ⟨γ, _, ht⟩ ↦ ht ▸ indepMeanReachabilityTime_nonneg hp
          (fun i z hz ↦ (hvc_bound i z hz).trans_lt hr) γ⟩
      have hu_le : minMeanReachabilityTimeIndep Ω p vc₀ sMax xS (γ_star.curve s) ≤
          indepMeanReachabilityTime p vc₀ sMax (γ_star.take s hs.1 hs.2) := by
        rw [minMeanReachabilityTimeIndep_def]; exact csInf_le hbdd ⟨γ_star.take s hs.1 hs.2,
          ⟨(UnitSpeedPath.take_start _ _ _ _).trans hγ_start,
            UnitSpeedPath.take_endpoint _ _ _ _⟩, rfl⟩
      have hsum_eq : ∑ i : Fin n, p i * q i s = (indepMeanReachabilityTime p vc₀ sMax γ_star -
          indepMeanReachabilityTime p vc₀ sMax (γ_star.take s hs.1 hs.2)) / (γ_star.len - s) := by
        simp only [q, hs, ↓reduceDIte, indepMeanReachabilityTime_def, ← Finset.sum_sub_distrib,
          Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      exact div_le_div_of_nonneg_right (by linarith [hγ_opt]) (sub_pos.mpr hs_Ico.2).le)
    hT_grad (fun i ↦ by
      filter_upwards [Ico_mem_nhdsLT hlen, hT_prefix i] with s hs_Ico hpref
      have hs : s ∈ Icc 0 γ_star.len := Ico_subset_Icc_self hs_Ico
      dsimp only [q]; split_ifs; rw [hT_end i, hpref hs])
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2,
    minMeanReachabilityTimeIndep_self_eq_zero hp
      (fun k z hz ↦ (hvc_bound k z hz).trans_lt hr) hxS,
    fun i ↦ indepTravelTime_trivial (vc₀ i) sMax xS hxS⟩

/-- Gradient (`∇`) formulation of `Papers.arxiv_2607_03407.hamiltonJacobi_system_indep`. -/
theorem hamiltonJacobi_system_indep_gradient [NeZero n]
    {p : Fin n → ℝ} {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r : ℝ} (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ y ∈ Ω, ‖vc₀ i y‖ ≤ r) {xS x : EuclideanSpace ℝ (Fin 2)}
    (hxS : xS ∈ Ω) (hΩ : Ω ∈ 𝓝 x)
    (hu : DifferentiableAt ℝ (minMeanReachabilityTimeIndep Ω p vc₀ sMax xS) x)
    (γ_star : UnitSpeedPath Ω) (hγ_start : γ_star.curve 0 = xS)
    (hγ_end : γ_star.curve γ_star.len = x) (hlen : 0 < γ_star.len)
    (hγ_opt : indepMeanReachabilityTime p vc₀ sMax γ_star =
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x) {θ_star : ℝ}
    (hθ_mem : θ_star ∈ Ico 0 (2 * Real.pi))
    (hθ_lim : Tendsto γ_star.angle (𝓝[<] γ_star.len) (𝓝 θ_star))
    {T : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT_end : ∀ i, T i x = indepTravelTime (vc₀ i) sMax γ_star)
    (hT_prefix : ∀ i, ∀ᶠ s in 𝓝[<] γ_star.len, ∀ hs : s ∈ Icc 0 γ_star.len,
      T i (γ_star.curve s) = indepTravelTime (vc₀ i) sMax (γ_star.take s hs.1 hs.2))
    (hT_diff : ∀ i, DifferentiableAt ℝ (T i) x) :
    let u := minMeanReachabilityTimeIndep Ω p vc₀ sMax xS
    hjObjective p (fun i ↦ vc₀ i x) sMax (∇ u x) 0 θ_star = 0 ∧
      IsLeast (hjObjective p (fun i ↦ vc₀ i x) sMax (∇ u x) 0 '' Ico 0 (2 * Real.pi)) 0 ∧
      hjHamiltonian p (fun i ↦ vc₀ i x) sMax (∇ u x) 0 = 0 ∧
      (∀ i : Fin n,
        ⟪∇ (T i) x, maxGroundSpeed θ_star (vc₀ i x) sMax • polarUnitVec θ_star⟫_ℝ = 1) := by
  have hsys := hamiltonJacobi_system_indep hp hvc_cont hr hvc_bound hxS hΩ hu.hasGradientAt
    γ_star hγ_start hγ_end hlen hγ_opt hθ_mem hθ_lim hT_end hT_prefix
    fun i ↦ (hT_diff i).hasGradientAt
  exact ⟨hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1⟩

end TimeIndependentHJ

section TimeDependentHJ

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Time-dependent Hamilton-Jacobi subsolution inequality when an optimal path family `γ_opt` near
`x` induces member travel-time fields `T i` continuous at `x`. -/
theorem hjObjective_nonneg_of_hasGradientAt_timeDep
    {p : Fin n → ℝ} {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax r K : ℝ} (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    {xS x grad_u : EuclideanSpace ℝ (Fin 2)} (hΩ : Ω ∈ 𝓝 x)
    (hu : HasGradientAt (minMeanReachabilityTime Ω p vc sMax xS) grad_u x)
    {γ_opt : EuclideanSpace ℝ (Fin 2) → UnitSpeedPath Ω}
    (hγ_opt : ∀ᶠ y in 𝓝 x, (γ_opt y).curve 0 = xS ∧ (γ_opt y).curve (γ_opt y).len = y ∧
      timeDepMeanReachabilityTime p vc sMax (γ_opt y) = minMeanReachabilityTime Ω p vc sMax xS y)
    {T : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT_eq : ∀ i, ∀ᶠ y in 𝓝 x, T i y = timeDepTravelTime (vc i) sMax (γ_opt y))
    (hT_cont : ∀ i, ContinuousAt (T i) x) (j : Fin n) (θ : ℝ) :
    0 ≤ hjObjective p (fun i ↦ vc i x (T i x)) sMax grad_u j θ := by
  obtain ⟨δ₀, hδ₀, hseg⟩ := exists_backward_segment_subset hΩ θ
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun δ ↦ x - δ • polarUnitVec θ
  have hz_tend : Tendsto z (𝓝[>] 0) (𝓝 x) := tendsto_ray_left x θ
  have htot_lim := (tendsto_sub_div_of_hasGradientAt_ray hu θ).add
    (tendsto_sum_fin Finset.univ fun i _ ↦
      (tendsto_timeDepTravelTime_straight_div_of_hseg θ (hreg.member i) hδ₀ hseg
        ((hT_cont i).tendsto.comp hz_tend)).const_mul (p i))
  have h_ev_T := eventually_all_finset Finset.univ fun i _ ↦ hz_tend.eventually (hT_eq i)
  have h_ev_nonneg : ∀ᶠ δ in 𝓝[>] 0,
      0 ≤ (minMeanReachabilityTime Ω p vc sMax xS (z δ) -
        minMeanReachabilityTime Ω p vc sMax xS x) / δ +
      ∑ i : Fin n, p i * (if h : δ ∈ Ioc 0 δ₀ then
        timeDepTravelTime (fun y τ ↦ vc i y (T i (z δ) + τ)) sMax
          (UnitSpeedPath.straight (z δ) x (hseg δ h)) / δ else 0) := by
    filter_upwards [Ioc_mem_nhdsGT hδ₀, hz_tend.eventually hγ_opt, h_ev_T] with δ hδ hopt hTz
    rcases hopt with ⟨h0_z, hend_z, hval_z⟩
    let γ₂ := UnitSpeedPath.straight (z δ) x (hseg δ hδ)
    have hbell := minMeanReachabilityTime_concat_le hp hreg (γ_opt (z δ)) γ₂
      (hend_z.trans (UnitSpeedPath.straight_start _ _ _).symm)
    rw [h0_z, UnitSpeedPath.straight_endpoint] at hbell
    have hrhs : ∑ i : Fin n, p i * (timeDepTravelTime (vc i) sMax (γ_opt (z δ)) +
        timeDepTravelTime
          (fun y t ↦ vc i y (timeDepTravelTime (vc i) sMax (γ_opt (z δ)) + t)) sMax γ₂) =
        minMeanReachabilityTime Ω p vc sMax xS (z δ) + ∑ i : Fin n, p i *
          timeDepTravelTime (fun y τ ↦ vc i y (T i (z δ) + τ)) sMax γ₂ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [show ∑ i : Fin n, p i * timeDepTravelTime (vc i) sMax (γ_opt (z δ)) =
          minMeanReachabilityTime Ω p vc sMax xS (z δ) by
        rw [← timeDepMeanReachabilityTime_def, hval_z]]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [← hTz i hi]
    rw [hrhs] at hbell
    have hsum_div : ∑ i : Fin n, p i * (if h : δ ∈ Ioc 0 δ₀ then
        timeDepTravelTime (fun y τ ↦ vc i y (T i (z δ) + τ)) sMax
          (UnitSpeedPath.straight (z δ) x (hseg δ h)) / δ else 0) = (∑ i : Fin n,
        p i * timeDepTravelTime (fun y τ ↦ vc i y (T i (z δ) + τ)) sMax γ₂) / δ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [hδ, ↓reduceDIte, γ₂, mul_div_assoc]
    rw [hsum_div, ← add_div]; exact div_nonneg (by linarith) hδ.1.le
  rw [hjObjective_eq_mul_inv_sum]
  exact mul_nonneg
    (maxGroundSpeed_pos_of_norm_lt θ
      (((hreg.member j).norm_le (mem_of_mem_nhds hΩ) (T j x)).trans_lt hreg.lt)).le
    (ge_of_tendsto htot_lim h_ev_nonneg)

/-- Time-dependent coupled Hamilton-Jacobi PDE system under `IsEnsembleRegularOn`, an optimal path
family `γ_opt` near `x` with left heading limit `θ_star ∈ Ico 0 (2 * Real.pi)` at `x`, and
differentiable member travel-time fields `T i` satisfying prefix consistency along `γ_opt x`. -/
theorem hamiltonJacobi_system_timeDep [NeZero n]
    {p : Fin n → ℝ} {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax r K : ℝ} (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    {xS x grad_u : EuclideanSpace ℝ (Fin 2)} (hxS : xS ∈ Ω) (hΩ : Ω ∈ 𝓝 x)
    (hu : HasGradientAt (minMeanReachabilityTime Ω p vc sMax xS) grad_u x)
    {γ_opt : EuclideanSpace ℝ (Fin 2) → UnitSpeedPath Ω}
    (hγ_opt : ∀ᶠ y in 𝓝 x, (γ_opt y).curve 0 = xS ∧ (γ_opt y).curve (γ_opt y).len = y ∧
      timeDepMeanReachabilityTime p vc sMax (γ_opt y) = minMeanReachabilityTime Ω p vc sMax xS y)
    (hlen : 0 < (γ_opt x).len) {θ_star : ℝ} (hθ_mem : θ_star ∈ Ico 0 (2 * Real.pi))
    (hθ_lim : Tendsto (γ_opt x).angle (𝓝[<] (γ_opt x).len) (𝓝 θ_star))
    {T : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ} {grad_T : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hT_eq : ∀ i, ∀ᶠ y in 𝓝 x, T i y = timeDepTravelTime (vc i) sMax (γ_opt y))
    (hT_prefix : ∀ i, ∀ᶠ s in 𝓝[<] (γ_opt x).len, ∀ hs : s ∈ Icc 0 (γ_opt x).len,
      T i ((γ_opt x).curve s) = timeDepTravelTime (vc i) sMax ((γ_opt x).take s hs.1 hs.2))
    (hT_grad : ∀ i, HasGradientAt (T i) (grad_T i) x) :
    hjObjective p (fun i ↦ vc i x (T i x)) sMax grad_u 0 θ_star = 0 ∧
      IsLeast (hjObjective p (fun i ↦ vc i x (T i x)) sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 ∧
      hjHamiltonian p (fun i ↦ vc i x (T i x)) sMax grad_u 0 = 0 ∧
      (∀ i : Fin n,
        ⟪grad_T i, maxGroundSpeed θ_star (vc i x (T i x)) sMax • polarUnitVec θ_star⟫_ℝ = 1) ∧
      minMeanReachabilityTime Ω p vc sMax xS xS = 0 ∧
      (∀ i : Fin n, timeDepTravelTime (vc i) sMax (UnitSpeedPath.trivial xS hxS) = 0) := by
  rcases hγ_opt.self_of_nhds with ⟨hγ_start, hγ_end, hγ_val⟩
  have hT_end : ∀ i, T i x = timeDepTravelTime (vc i) sMax (γ_opt x) :=
    fun i ↦ (hT_eq i).self_of_nhds
  let q : Fin n → ℝ → ℝ := fun i s ↦ if s ∈ Icc 0 (γ_opt x).len then
    (timeDepTravelTime (vc i) sMax (γ_opt x) -
      timeDepTravelFun (vc i) sMax (γ_opt x) s) / ((γ_opt x).len - s) else 0
  have hmain := hj_attainment_and_transport_of_tail (vcAtX := fun i ↦ vc i x (T i x))
    (fun i ↦ ((hreg.member i).norm_le (mem_of_mem_nhds hΩ) (T i x)).trans_lt hreg.lt) hu
    (hjObjective_nonneg_of_hasGradientAt_timeDep hp hreg hΩ hu hγ_opt hT_eq
      (fun i ↦ (hT_grad i).continuousAt) 0) (γ_opt x) hγ_end hlen hθ_mem hθ_lim (q := q)
    (fun i ↦ by
      have hl := tendsto_timeDepTravelTime_tail_div (γ_opt x) (hreg.member i) hlen hθ_lim
      rw [hγ_end] at hl; rw [hT_end i]; exact hl)
    (by
      filter_upwards [Ico_mem_nhdsLT hlen] with s hs_Ico
      have hs : s ∈ Icc 0 (γ_opt x).len := Ico_subset_Icc_self hs_Ico
      have hbdd : BddBelow (timeDepMeanReachabilityTime p vc sMax ''
          {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = (γ_opt x).curve s}) :=
        ⟨0, fun _ ⟨γ, _, ht⟩ ↦ ht ▸ timeDepMeanReachabilityTime_nonneg hp hreg γ⟩
      have hu_le : minMeanReachabilityTime Ω p vc sMax xS ((γ_opt x).curve s) ≤
          timeDepMeanReachabilityTime p vc sMax ((γ_opt x).take s hs.1 hs.2) := by
        rw [minMeanReachabilityTime_def]; exact csInf_le hbdd ⟨(γ_opt x).take s hs.1 hs.2,
          ⟨(UnitSpeedPath.take_start _ _ _ _).trans hγ_start,
            UnitSpeedPath.take_endpoint _ _ _ _⟩, rfl⟩
      have hsum_eq : ∑ i : Fin n, p i * q i s =
          (timeDepMeanReachabilityTime p vc sMax (γ_opt x) -
            timeDepMeanReachabilityTime p vc sMax ((γ_opt x).take s hs.1 hs.2)) /
            ((γ_opt x).len - s) := by
        simp only [q, hs, ↓reduceIte, timeDepMeanReachabilityTime_def, ← Finset.sum_sub_distrib,
          Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [timeDepTravelTime_take (γ_opt x) (hreg.member i) s hs.1 hs.2]; ring
      rw [hsum_eq]
      exact div_le_div_of_nonneg_right (by linarith [hγ_val]) (sub_pos.mpr hs_Ico.2).le)
    hT_grad (fun i ↦ by
      filter_upwards [Ico_mem_nhdsLT hlen, hT_prefix i] with s hs_Ico hpref
      have hs : s ∈ Icc 0 (γ_opt x).len := Ico_subset_Icc_self hs_Ico
      dsimp only [q]; split_ifs
      rw [hT_end i, hpref hs, timeDepTravelTime_take (γ_opt x) (hreg.member i) s hs.1 hs.2])
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2,
    minMeanReachabilityTime_self_eq_zero hp hreg hxS,
    fun i ↦ timeDepTravelTime_trivial (vc i) sMax xS hxS⟩

/-- Gradient (`∇`) formulation of `Papers.arxiv_2607_03407.hamiltonJacobi_system_timeDep`. -/
theorem hamiltonJacobi_system_timeDep_gradient [NeZero n]
    {p : Fin n → ℝ} {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax r K : ℝ} (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    {xS x : EuclideanSpace ℝ (Fin 2)} (hxS : xS ∈ Ω) (hΩ : Ω ∈ 𝓝 x)
    (hu : DifferentiableAt ℝ (minMeanReachabilityTime Ω p vc sMax xS) x)
    {γ_opt : EuclideanSpace ℝ (Fin 2) → UnitSpeedPath Ω}
    (hγ_opt : ∀ᶠ y in 𝓝 x, (γ_opt y).curve 0 = xS ∧ (γ_opt y).curve (γ_opt y).len = y ∧
      timeDepMeanReachabilityTime p vc sMax (γ_opt y) = minMeanReachabilityTime Ω p vc sMax xS y)
    (hlen : 0 < (γ_opt x).len) {θ_star : ℝ} (hθ_mem : θ_star ∈ Ico 0 (2 * Real.pi))
    (hθ_lim : Tendsto (γ_opt x).angle (𝓝[<] (γ_opt x).len) (𝓝 θ_star))
    {T : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT_eq : ∀ i, ∀ᶠ y in 𝓝 x, T i y = timeDepTravelTime (vc i) sMax (γ_opt y))
    (hT_prefix : ∀ i, ∀ᶠ s in 𝓝[<] (γ_opt x).len, ∀ hs : s ∈ Icc 0 (γ_opt x).len,
      T i ((γ_opt x).curve s) = timeDepTravelTime (vc i) sMax ((γ_opt x).take s hs.1 hs.2))
    (hT_diff : ∀ i, DifferentiableAt ℝ (T i) x) :
    let u := minMeanReachabilityTime Ω p vc sMax xS
    hjObjective p (fun i ↦ vc i x (T i x)) sMax (∇ u x) 0 θ_star = 0 ∧
      IsLeast (hjObjective p (fun i ↦ vc i x (T i x)) sMax (∇ u x) 0 '' Ico 0 (2 * Real.pi)) 0 ∧
      hjHamiltonian p (fun i ↦ vc i x (T i x)) sMax (∇ u x) 0 = 0 ∧
      (∀ i : Fin n,
        ⟪∇ (T i) x, maxGroundSpeed θ_star (vc i x (T i x)) sMax • polarUnitVec θ_star⟫_ℝ = 1) := by
  have hsys := hamiltonJacobi_system_timeDep hp hreg hxS hΩ hu.hasGradientAt hγ_opt hlen
    hθ_mem hθ_lim hT_eq hT_prefix fun i ↦ (hT_diff i).hasGradientAt
  exact ⟨hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1⟩

end TimeDependentHJ

end HamiltonJacobiDerivation

end Papers.arxiv_2607_03407
