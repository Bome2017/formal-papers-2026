module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpei Miyamoto, "A linear-algebraic
   formulation of dimensional analysis with constraints", arXiv:2603.21527 (v2),
   https://arxiv.org/abs/2603.21527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_21527.LogScaling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Simple Pendulum and Falling Motion under Linear Drag (`arXiv:2603.21527v2`)

Formalization of Section 1 (simple pendulum, Eq. 1) and Section 2.3 (falling motion under linear
drag, Eqs. 11–20) of Umpei Miyamoto, *A linear-algebraic formulation of dimensional analysis with
constraints* (`arXiv:2603.21527v2`), verified using only standard Lean axioms.

## Main declarations

- `pendulumA`, `pendulumA_rank`, `dimlessCount_pendulumA`, `pendulumE`,
  `pendulumE_isKernelBasisMatrix`, `piVec_pendulumE_zero`, `pendulum_buckingham_relation`,
  `pendulum_period_eq_const_mul_sqrt`, `pendulum_witness`: dimensional matrix, kernel basis,
  Buckingham `π`-reduction `T = c √(L / g)`, and witness `T = 2π √(L / g)` (`§1`, Eq. 1).
- `fallingA`, `fallingA_rank`, `dimlessCount_fallingA`, `fallingE`,
  `fallingE_isKernelBasisMatrix`, `piVec_fallingE_zero`, `piVec_fallingE_one`,
  `falling_buckingham_relation`: dimensional matrix, kernel basis, `π`-monomials
  `π₁ = v k / (m g)` and `π₂ = k t / m`, and relation `F(π₁, π₂) = 0` (`§2.3`, Eqs. 11–16).
- `fallingVelocity`, `fallingVelocity_zero`, `hasDerivAt_fallingVelocity`, `fallingVelocity_ode`,
  `eq_fallingVelocity_of_ode`, `fallingVelocity_pos`, `fallingF`, `fallingVelocity_pi_relation`,
  `fallingVelocity_scale_covariant`, `falling_witness`: unique ODE solution
  `v(t) = (m g / k)(1 - exp(-k t / m))`, dimensionless relation `π₁ = 1 - exp(-π₂)`, unit
  covariance, and non-degenerate witness (`§2.3`, Eqs. 17–20).
-/

public section

namespace Papers.arxiv_2603_21527

open Function Matrix Set
open scoped Matrix

/-! ### Section 1: Simple pendulum (`Eq. 1`) -/

section SimplePendulum

/-- Dimension matrix `pendulumA` for the simple pendulum variables `(T, L, g, m)` (`n = 4`)
relative to fundamental dimensions `(M, L, T)` (`m = 3`) (`§1`). -/
@[expose] def pendulumA : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 1], ![0, 1, 1, 0], ![1, 0, -2, 0]]

theorem pendulumA_def :
    pendulumA = Matrix.of ![![0, 0, 0, 1], ![0, 1, 1, 0], ![1, 0, -2, 0]] :=
  rfl

/-- The simple pendulum dimension matrix has full row rank `3`. -/
theorem pendulumA_rank : pendulumA.rank = 3 := by
  have hli : LinearIndependent ℝ pendulumA.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · simpa [pendulumA_def, Fin.sum_univ_three] using congrFun hc 3
    · simpa [pendulumA_def, Fin.sum_univ_three] using congrFun hc 1
    · simpa [pendulumA_def, Fin.sum_univ_three] using congrFun hc 0
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 3)

/-- The simple pendulum system has `d = 4 - 3 = 1` independent dimensionless quantity. -/
theorem dimlessCount_pendulumA : dimlessCount pendulumA = 1 := by
  rw [dimlessCount_eq, pendulumA_rank]

/-- Kernel basis matrix `pendulumE` for `pendulumA` with single column `(1, -1/2, 1/2, 0)`. -/
@[expose] noncomputable def pendulumE : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![1], ![-1 / 2], ![1 / 2], ![0]]

theorem pendulumE_def :
    pendulumE = Matrix.of ![![1], ![-1 / 2], ![1 / 2], ![0]] :=
  rfl

/-- `pendulumE` is a kernel basis matrix for `pendulumA`. -/
theorem pendulumE_isKernelBasisMatrix : IsKernelBasisMatrix pendulumA pendulumE := by
  refine ⟨dimlessCount_pendulumA.symm, ?_, ?_⟩
  · ext i k
    fin_cases i <;> fin_cases k
    · simp [pendulumA_def, pendulumE_def, Matrix.mul_apply, Fin.sum_univ_four]
    · simp [pendulumA_def, pendulumE_def, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
    · simp [pendulumA_def, pendulumE_def, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [← Matrix.rank_transpose]
    have hli : LinearIndependent ℝ pendulumEᵀ.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      fin_cases k
      simpa [pendulumE_def] using congrFun hc 0
    exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 1)

/-- The unique dimensionless `π`-monomial for the simple pendulum is `T √(g / L)` (`§1`). -/
theorem piVec_pendulumE_zero {x : Fin 4 → ℝ} (hx : IsPosVec x) :
    piVec pendulumE x 0 = x 0 * Real.sqrt (x 2 / x 1) := by
  rw [piVec_apply, monomial_def, Fin.prod_univ_four]
  have e0 : (pendulumEᵀ 0) 0 = (1 : ℝ) := by simp [pendulumE_def]
  have e1 : (pendulumEᵀ 0) 1 = -(1 / 2 : ℝ) := by simp [pendulumE_def]; norm_num
  have e2 : (pendulumEᵀ 0) 2 = (1 / 2 : ℝ) := by simp [pendulumE_def]
  have e3 : (pendulumEᵀ 0) 3 = (0 : ℝ) := by simp [pendulumE_def]
  rw [e0, e1, e2, e3, Real.rpow_one, Real.rpow_zero, Real.rpow_neg (hx 1).le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_one, Real.sqrt_div (hx 2).le (x 1)]
  ring

private theorem scaleFactors_pendulumA_zero (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors pendulumA lam 0 = Real.exp (lam 2) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, pendulumA i 0 * lam i = lam 2
  simp [pendulumA_def, Fin.sum_univ_three]

private theorem scaleFactors_pendulumA_one (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors pendulumA lam 1 = Real.exp (lam 1) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, pendulumA i 1 * lam i = lam 1
  simp [pendulumA_def, Fin.sum_univ_three]

private theorem scaleFactors_pendulumA_two (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors pendulumA lam 2 = Real.exp (lam 1 - 2 * lam 2) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, pendulumA i 2 * lam i = lam 1 - 2 * lam 2
  simp [pendulumA_def, Fin.sum_univ_three]
  ring

/-- Any unit-invariant physical relation `G(T, L, g, m) = 0` for the simple pendulum reduces to a
single-variable relation `F(T √(g / L)) = 0` (`§1`). -/
theorem pendulum_buckingham_relation {β : Type*} [Zero β] (G : (Fin 4 → ℝ) → β)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℝ), IsPosVec x →
      (G (scaleQuantities pendulumA lam x) = 0 ↔ G x = 0)) :
    ∃ F : ℝ → β,
      (∀ x : Fin 4 → ℝ, IsPosVec x → (G x = 0 ↔ F (x 0 * Real.sqrt (x 2 / x 1)) = 0)) ∧
      (∀ p : ℝ, 0 < p → F p = G (piLift pendulumE ![p])) := by
  obtain ⟨F₀, hF₀, hF₀_lift⟩ := buckingham_pi_relation pendulumE_isKernelBasisMatrix G hinv
  refine ⟨fun p ↦ F₀ ![p], fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · have hpi : piVec pendulumE x = ![x 0 * Real.sqrt (x 2 / x 1)] := by
      ext k
      fin_cases k
      exact piVec_pendulumE_zero hx
    simpa [hpi] using hF₀ x hx
  · have hp : IsPosVec ![p] := isPosVec_apply.2 fun k ↦ by fin_cases k; exact hp
    exact hF₀_lift ![p] hp

/-- **Simple pendulum period formula (Eq. 1)**: any positive function `Tfn` of `(L, g, m)`
covariant under fundamental unit rescalings takes the form `Tfn ![L, g, m] = c * √(L / g)` with
dimensionless constant `c = Tfn ![1, 1, 1] > 0` independent of the mass `m`. -/
theorem pendulum_period_eq_const_mul_sqrt (Tfn : (Fin 3 → ℝ) → ℝ)
    (hpos : ∀ y : Fin 3 → ℝ, IsPosVec y → 0 < Tfn y)
    (hcov : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (y : Fin 3 → ℝ), IsPosVec y →
      Tfn (fun j ↦ scaleFactors pendulumA lam (Fin.succ j) * y j) =
        scaleFactors pendulumA lam 0 * Tfn y) :
    ∃ c : ℝ, 0 < c ∧ c = Tfn ![1, 1, 1] ∧
      ∀ L g m : ℝ, 0 < L → 0 < g → 0 < m →
        Tfn ![L, g, m] = c * Real.sqrt (L / g) := by
  let G : (Fin 4 → ℝ) → ℝ := fun z ↦ z 0 / Tfn (fun j ↦ z (Fin.succ j))
  have hinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (z : Fin 4 → ℝ), IsPosVec z →
      G (scaleQuantities pendulumA lam z) = G z := by
    intro lam z hz
    have hy : IsPosVec (fun j : Fin 3 ↦ z (Fin.succ j)) :=
      isPosVec_apply.2 fun j ↦ hz (Fin.succ j)
    have hlam0 : scaleFactors pendulumA lam 0 ≠ 0 := by
      rw [scaleFactors_eq_exp]
      exact (Real.exp_pos _).ne'
    dsimp [G]
    simp only [scaleQuantities_apply]
    rw [hcov lam (fun j ↦ z (Fin.succ j)) hy, mul_div_mul_left _ _ hlam0]
  obtain ⟨F, hF, _⟩ := buckingham_pi_theorem pendulumE_isKernelBasisMatrix G hinv
  have hy1 : IsPosVec (![1, 1, 1] : Fin 3 → ℝ) :=
    isPosVec_apply.2 fun j ↦ by fin_cases j <;> exact one_pos
  have hc_pos : 0 < Tfn ![1, 1, 1] := hpos ![1, 1, 1] hy1
  refine ⟨Tfn ![1, 1, 1], hc_pos, rfl, fun L g m hL hg hm ↦ ?_⟩
  let z₁ : Fin 4 → ℝ := ![Real.sqrt (L / g), L, g, m]
  let z₀ : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hz₁ : IsPosVec z₁ := isPosVec_apply.2 fun j ↦ by
    fin_cases j
    · exact Real.sqrt_pos.2 (div_pos hL hg)
    · exact hL
    · exact hg
    · exact hm
  have hz₀ : IsPosVec z₀ := isPosVec_apply.2 fun j ↦ by fin_cases j <;> exact one_pos
  have hpi_eq : piVec pendulumE z₁ = piVec pendulumE z₀ := by
    ext k
    fin_cases k
    change piVec pendulumE z₁ 0 = piVec pendulumE z₀ 0
    rw [piVec_pendulumE_zero hz₁, piVec_pendulumE_zero hz₀]
    change Real.sqrt (L / g) * Real.sqrt (g / L) = 1 * Real.sqrt (1 / 1)
    rw [← Real.sqrt_mul (div_pos hL hg).le]
    have hmul : (L / g) * (g / L) = 1 := by field_simp
    rw [hmul, div_one, Real.sqrt_one, one_mul]
  have hG_eq : G z₁ = G z₀ := by
    rw [hF z₁ hz₁, hF z₀ hz₀, hpi_eq]
  have htail₁ : (fun j : Fin 3 ↦ z₁ (Fin.succ j)) = ![L, g, m] := by
    ext j
    fin_cases j <;> rfl
  have htail₀ : (fun j : Fin 3 ↦ z₀ (Fin.succ j)) = ![1, 1, 1] := by
    ext j
    fin_cases j <;> rfl
  have hT_pos : 0 < Tfn ![L, g, m] := hpos ![L, g, m] <|
    isPosVec_apply.2 fun j ↦ by fin_cases j <;> assumption
  dsimp [G] at hG_eq
  rw [htail₁, htail₀] at hG_eq
  change Real.sqrt (L / g) / Tfn ![L, g, m] = 1 / Tfn ![1, 1, 1] at hG_eq
  have hT_ne : Tfn ![L, g, m] ≠ 0 := hT_pos.ne'
  have hc_ne : Tfn ![1, 1, 1] ≠ 0 := hc_pos.ne'
  rw [div_eq_div_iff hT_ne hc_ne, one_mul] at hG_eq
  linarith

/-- Non-degenerate physical witness for the simple pendulum period `T = 2π √(L / g)` (`§1`,
Eq. 1). -/
theorem pendulum_witness :
    ∃ Tfn : (Fin 3 → ℝ) → ℝ,
      (∀ y : Fin 3 → ℝ, IsPosVec y → 0 < Tfn y) ∧
      (∀ (lam : EuclideanSpace ℝ (Fin 3)) (y : Fin 3 → ℝ), IsPosVec y →
        Tfn (fun j ↦ scaleFactors pendulumA lam (Fin.succ j) * y j) =
          scaleFactors pendulumA lam 0 * Tfn y) ∧
      Tfn ![1, 1, 1] = 2 * Real.pi ∧
      (∀ L g m : ℝ, 0 < L → 0 < g → 0 < m →
        Tfn ![L, g, m] = 2 * Real.pi * Real.sqrt (L / g)) ∧
      Tfn ![1, 1, 1] ≠ Tfn ![4, 1, 1] := by
  let Tfn : (Fin 3 → ℝ) → ℝ := fun y ↦ 2 * Real.pi * Real.sqrt (y 0 / y 1)
  refine ⟨Tfn, fun y hy ↦ ?_, fun lam y hy ↦ ?_, ?_, fun L g m _ _ _ ↦ rfl, ?_⟩
  · exact mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 (div_pos (hy 0) (hy 1)))
  · dsimp [Tfn]
    rw [scaleFactors_pendulumA_one, scaleFactors_pendulumA_two, scaleFactors_pendulumA_zero]
    have hdiv : (Real.exp (lam 1) * y 0) / (Real.exp (lam 1 - 2 * lam 2) * y 1) =
        Real.exp (lam 2) ^ 2 * (y 0 / y 1) := by
      have hexp : Real.exp (lam 1) / Real.exp (lam 1 - 2 * lam 2) = Real.exp (lam 2) ^ 2 := by
        rw [← Real.exp_sub, show lam 1 - (lam 1 - 2 * lam 2) = lam 2 + lam 2 by ring,
          Real.exp_add, sq]
      rw [mul_div_mul_comm, hexp]
    rw [hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    ring
  · simp [Tfn]
  · simp only [Tfn, Matrix.cons_val_zero, Matrix.cons_val_one, div_one, Real.sqrt_one, mul_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    intro h
    have hpi : Real.pi = 0 := by linarith
    exact Real.pi_pos.ne' hpi

end SimplePendulum

/-! ### Section 2.3: Falling motion under linear drag (`Eqs. 11–20`) -/

section FallingMotion

/-- Dimension matrix `fallingA` for falling motion under linear drag with variables
`(v, t, m, g, k)` (`n = 5`) and dimensions `(M, L, T)` (`m = 3`) (`§2.3`, Eq. 13). -/
@[expose] def fallingA : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 1, 0, 1], ![1, 0, 0, 1, 0], ![-1, 1, 0, -2, -1]]

theorem fallingA_def :
    fallingA = Matrix.of ![![0, 0, 1, 0, 1], ![1, 0, 0, 1, 0], ![-1, 1, 0, -2, -1]] :=
  rfl

/-- The falling-motion dimension matrix has full row rank `3` (`§2.3`). -/
theorem fallingA_rank : fallingA.rank = 3 := by
  have hli : LinearIndependent ℝ fallingA.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc2 : c 0 = 0 := by
      simpa [fallingA_def, Fin.sum_univ_three] using congrFun hc 2
    have hc1 : c 2 = 0 := by
      simpa [fallingA_def, Fin.sum_univ_three] using congrFun hc 1
    have hc0 : c 1 - c 2 = 0 := by
      simpa [fallingA_def, Fin.sum_univ_three, sub_eq_add_neg] using congrFun hc 0
    fin_cases i
    · exact hc2
    · change c 1 = 0; linarith
    · exact hc1
  exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 3)

/-- The falling-motion system has `d = 5 - 3 = 2` independent dimensionless quantities. -/
theorem dimlessCount_fallingA : dimlessCount fallingA = 2 := by
  rw [dimlessCount_eq, fallingA_rank]

/-- Kernel basis matrix `fallingE` with columns `e₁ = (1, 0, -1, -1, 1)` and
`e₂ = (0, 1, -1, 0, 1)` (`§2.3`, Eq. 14). -/
@[expose] def fallingE : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![-1, -1], ![-1, 0], ![1, 1]]

theorem fallingE_def :
    fallingE = Matrix.of ![![1, 0], ![0, 1], ![-1, -1], ![-1, 0], ![1, 1]] :=
  rfl

/-- `fallingE` is a kernel basis matrix for `fallingA`. -/
theorem fallingE_isKernelBasisMatrix : IsKernelBasisMatrix fallingA fallingE := by
  refine ⟨dimlessCount_fallingA.symm, ?_, ?_⟩
  · ext i k
    fin_cases i <;> fin_cases k
    · simp [fallingA_def, fallingE_def, Matrix.mul_apply, Fin.sum_univ_five]
    · simp [fallingA_def, fallingE_def, Matrix.mul_apply, Fin.sum_univ_five]
    · simp [fallingA_def, fallingE_def, Matrix.mul_apply, Fin.sum_univ_five]
    · simp [fallingA_def, fallingE_def, Matrix.mul_apply, Fin.sum_univ_five]
    · simp [fallingA_def, fallingE_def, Matrix.mul_apply, Fin.sum_univ_five]; norm_num
    · simp [fallingA_def, fallingE_def, Matrix.mul_apply, Fin.sum_univ_five]
  · rw [← Matrix.rank_transpose]
    have hli : LinearIndependent ℝ fallingEᵀ.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      fin_cases k
      · simpa [fallingE_def] using congrFun hc 0
      · simpa [fallingE_def] using congrFun hc 1
    exact (LinearIndependent.rank_matrix hli).trans (Fintype.card_fin 2)

/-- First dimensionless quantity `π₁ = v k / (m g)` (`§2.3`, Eq. 15). -/
theorem piVec_fallingE_zero {x : Fin 5 → ℝ} (hx : IsPosVec x) :
    piVec fallingE x 0 = x 0 * x 4 / (x 2 * x 3) := by
  rw [piVec_apply, monomial_def, Fin.prod_univ_five]
  have e0 : (fallingEᵀ 0) 0 = (1 : ℝ) := by simp [fallingE_def]
  have e1 : (fallingEᵀ 0) 1 = (0 : ℝ) := by simp [fallingE_def]
  have e2 : (fallingEᵀ 0) 2 = -(1 : ℝ) := by simp [fallingE_def]
  have e3 : (fallingEᵀ 0) 3 = -(1 : ℝ) := by simp [fallingE_def]
  have e4 : (fallingEᵀ 0) 4 = (1 : ℝ) := by simp [fallingE_def]
  rw [e0, e1, e2, e3, e4, Real.rpow_neg (hx 2).le, Real.rpow_neg (hx 3).le]
  simp only [Real.rpow_one, Real.rpow_zero]
  ring

/-- Second dimensionless quantity `π₂ = k t / m` (`§2.3`, Eq. 15). -/
theorem piVec_fallingE_one {x : Fin 5 → ℝ} (hx : IsPosVec x) :
    piVec fallingE x 1 = x 4 * x 1 / x 2 := by
  rw [piVec_apply, monomial_def, Fin.prod_univ_five]
  have e0 : (fallingEᵀ 1) 0 = (0 : ℝ) := by simp [fallingE_def]
  have e1 : (fallingEᵀ 1) 1 = (1 : ℝ) := by simp [fallingE_def]
  have e2 : (fallingEᵀ 1) 2 = -(1 : ℝ) := by simp [fallingE_def]
  have e3 : (fallingEᵀ 1) 3 = (0 : ℝ) := by simp [fallingE_def]
  have e4 : (fallingEᵀ 1) 4 = (1 : ℝ) := by simp [fallingE_def]
  rw [e0, e1, e2, e3, e4, Real.rpow_neg (hx 2).le]
  simp only [Real.rpow_one, Real.rpow_zero]
  ring

/-- **Buckingham reduction for falling motion (Eq. 16)**: any unit-invariant relation
`G(v, t, m, g, k) = 0` is equivalent to `F(v k / (m g), k t / m) = 0`. -/
theorem falling_buckingham_relation {β : Type*} [Zero β] (G : (Fin 5 → ℝ) → β)
    (hinv : ∀ (lam : EuclideanSpace ℝ (Fin 3)) (x : Fin 5 → ℝ), IsPosVec x →
      (G (scaleQuantities fallingA lam x) = 0 ↔ G x = 0)) :
    ∃ F : ℝ → ℝ → β,
      (∀ x : Fin 5 → ℝ, IsPosVec x →
        (G x = 0 ↔ F (x 0 * x 4 / (x 2 * x 3)) (x 4 * x 1 / x 2) = 0)) ∧
      (∀ p₁ p₂ : ℝ, 0 < p₁ → 0 < p₂ → F p₁ p₂ = G (piLift fallingE ![p₁, p₂])) := by
  obtain ⟨F₀, hF₀, hF₀_lift⟩ := buckingham_pi_relation fallingE_isKernelBasisMatrix G hinv
  refine ⟨fun p₁ p₂ ↦ F₀ ![p₁, p₂], fun x hx ↦ ?_, fun p₁ p₂ hp₁ hp₂ ↦ ?_⟩
  · have hpi : piVec fallingE x = ![x 0 * x 4 / (x 2 * x 3), x 4 * x 1 / x 2] := by
      ext k
      fin_cases k
      · exact piVec_fallingE_zero hx
      · exact piVec_fallingE_one hx
    simpa [hpi] using hF₀ x hx
  · have hp : IsPosVec ![p₁, p₂] := isPosVec_apply.2 fun k ↦ by
      fin_cases k
      · exact hp₁
      · exact hp₂
    exact hF₀_lift ![p₁, p₂] hp

/-- Exact solution `v(t) = (m g / k)(1 - exp(-k t / m))` to Newton's equation for falling motion
under linear drag released from rest (`§2.3`, Eq. 18). -/
@[expose] noncomputable def fallingVelocity (m g k t : ℝ) : ℝ :=
  (m * g / k) * (1 - Real.exp (-(k * t / m)))

theorem fallingVelocity_def :
    fallingVelocity = fun m g k t ↦ (m * g / k) * (1 - Real.exp (-(k * t / m))) :=
  rfl

@[simp]
theorem fallingVelocity_apply (m g k t : ℝ) :
    fallingVelocity m g k t = (m * g / k) * (1 - Real.exp (-(k * t / m))) :=
  rfl

/-- Initial condition `v(0) = 0` (`§2.3`, Eq. 17). -/
theorem fallingVelocity_zero (m g k : ℝ) : fallingVelocity m g k 0 = 0 := by
  simp

/-- Derivative of `fallingVelocity m g k` at `t`: `v'(t) = g exp(-k t / m)`. -/
theorem hasDerivAt_fallingVelocity {m g k : ℝ} (hm : m ≠ 0) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fallingVelocity m g k) (g * Real.exp (-(k * t / m))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(k * s / m)) (-(k / m)) t := by
    convert (hasDerivAt_id' t).const_mul (-(k / m)) using 1
    · ext s; ring
    · ring
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(k * s / m)))
      (0 - Real.exp (-(k * t / m)) * (-(k / m))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hlin.exp
  convert hsub.const_mul (m * g / k) using 1
  · ext s; simp [fallingVelocity_apply]
  · field_simp
    ring

/-- `fallingVelocity m g k` solves Newton's equation `m dv/dt = m g - k v` (`§2.3`, Eq. 17). -/
theorem fallingVelocity_ode {m g k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    m * deriv (fallingVelocity m g k) t = m * g - k * fallingVelocity m g k t := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [(hasDerivAt_fallingVelocity hm hk t).deriv, fallingVelocity_apply]
    field_simp
    ring

/-- **Uniqueness for Newton's drag ODE (Eqs. 17–18)**: any globally differentiable solution
`v : ℝ → ℝ` to `m dv/dt = m g - k v` with `v(0) = 0` (`m ≠ 0`, `k ≠ 0`) equals
`fallingVelocity m g k`. -/
theorem eq_fallingVelocity_of_ode {v : ℝ → ℝ} {m g k : ℝ} (hm : m ≠ 0) (hk : k ≠ 0)
    (hv : Differentiable ℝ v) (hode : ∀ t : ℝ, m * deriv v t = m * g - k * v t)
    (hv0 : v 0 = 0) (t : ℝ) :
    v t = fallingVelocity m g k t := by
  let d : ℝ → ℝ := fun s ↦ v s - fallingVelocity m g k s
  let w : ℝ → ℝ := fun s ↦ Real.exp (k * s / m) * d s
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    have hdv : HasDerivAt v (g - (k / m) * v s) s := by
      convert (hv s).hasDerivAt using 1
      apply mul_left_cancel₀ hm
      rw [hode s]
      field_simp
    have hdf : HasDerivAt (fallingVelocity m g k) (g - (k / m) * fallingVelocity m g k s) s := by
      convert hasDerivAt_fallingVelocity hm hk s using 1
      rw [fallingVelocity_apply]
      field_simp
      ring
    have hd : HasDerivAt d (-(k / m) * d s) s := by
      convert hdv.sub hdf using 1
      dsimp [d]
      ring
    have hlin : HasDerivAt (fun u : ℝ ↦ k * u / m) (k / m) s := by
      convert (hasDerivAt_id' s).const_mul (k / m) using 1
      · ext u; ring
      · ring
    convert hlin.exp.mul hd using 1
    ring
  have hw_diff : Differentiable ℝ w := fun s ↦ (hw_deriv s).differentiableAt
  have hw_zero : ∀ s : ℝ, deriv w s = 0 := fun s ↦ (hw_deriv s).deriv
  have hw_const : w t = w 0 := is_const_of_deriv_eq_zero hw_diff hw_zero t 0
  have hw0 : w 0 = 0 := by simp [w, d, hv0]
  rw [hw0] at hw_const
  have hexp_ne : Real.exp (k * t / m) ≠ 0 := (Real.exp_pos _).ne'
  have hd_zero : d t = 0 := (mul_eq_zero.mp hw_const).resolve_left hexp_ne
  exact sub_eq_zero.mp hd_zero

/-- Positivity of `fallingVelocity m g k t` for positive `m, g, k, t` (`§2.3`). -/
theorem fallingVelocity_pos {m g k t : ℝ} (hm : 0 < m) (hg : 0 < g) (hk : 0 < k) (ht : 0 < t) :
    0 < fallingVelocity m g k t := by
  rw [fallingVelocity_apply]
  have hneg : -(k * t / m) < 0 := neg_neg_of_pos (div_pos (mul_pos hk ht) hm)
  have hexp : Real.exp (-(k * t / m)) < 1 := by
    simpa using Real.exp_lt_exp.mpr hneg
  exact mul_pos (div_pos (mul_pos hm hg) hk) (sub_pos.mpr hexp)

/-- Concrete dimensionless relation function `F_fall(π₁, π₂) := π₁ - (1 - exp(-π₂))` (`§2.3`,
Eq. 20). -/
@[expose] noncomputable def fallingF (p₁ p₂ : ℝ) : ℝ :=
  p₁ - (1 - Real.exp (-p₂))

theorem fallingF_def : fallingF = fun p₁ p₂ ↦ p₁ - (1 - Real.exp (-p₂)) :=
  rfl

@[simp]
theorem fallingF_apply (p₁ p₂ : ℝ) : fallingF p₁ p₂ = p₁ - (1 - Real.exp (-p₂)) :=
  rfl

/-- Algebraic dimensionless form `v k / (m g) = 1 - exp(-k t / m)` for nonzero `m, g, k`. -/
theorem fallingVelocity_pi_eq {m g k : ℝ} (hm : m ≠ 0) (hg : g ≠ 0) (hk : k ≠ 0) (t : ℝ) :
    fallingVelocity m g k t * k / (m * g) = 1 - Real.exp (-(k * t / m)) := by
  rw [fallingVelocity_apply]
  field_simp

/-- **Concrete dimensionless relation for falling motion (Eqs. 19–20)**: for positive
`m, g, k, t`, the physical vector `x = (fallingVelocity m g k t, t, m, g, k)` is positive and
satisfies `π₁(x) = 1 - exp(-π₂(x))` and `fallingF (π₁(x)) (π₂(x)) = 0`. -/
theorem fallingVelocity_pi_relation {m g k t : ℝ} (hm : 0 < m) (hg : 0 < g) (hk : 0 < k)
    (ht : 0 < t) :
    let x : Fin 5 → ℝ := ![fallingVelocity m g k t, t, m, g, k]
    IsPosVec x ∧
      fallingVelocity m g k t * k / (m * g) = 1 - Real.exp (-(k * t / m)) ∧
      piVec fallingE x 0 = 1 - Real.exp (-piVec fallingE x 1) ∧
      fallingF (piVec fallingE x 0) (piVec fallingE x 1) = 0 := by
  intro x
  have hx : IsPosVec x := isPosVec_apply.2 fun j ↦ by
    fin_cases j
    · exact fallingVelocity_pos hm hg hk ht
    · exact ht
    · exact hm
    · exact hg
    · exact hk
  have hpi0 : piVec fallingE x 0 = fallingVelocity m g k t * k / (m * g) := by
    simpa [x] using piVec_fallingE_zero hx
  have hpi1 : piVec fallingE x 1 = k * t / m := by
    simpa [x] using piVec_fallingE_one hx
  have heq : fallingVelocity m g k t * k / (m * g) = 1 - Real.exp (-(k * t / m)) :=
    fallingVelocity_pi_eq hm.ne' hg.ne' hk.ne' t
  refine ⟨hx, heq, ?_, ?_⟩
  · rw [hpi0, hpi1, heq]
  · rw [fallingF_apply, hpi0, hpi1, heq, sub_self]

private theorem scaleFactors_fallingA_zero (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors fallingA lam 0 = Real.exp (lam 1 - lam 2) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, fallingA i 0 * lam i = lam 1 - lam 2
  simp [fallingA_def, Fin.sum_univ_three]
  ring

private theorem scaleFactors_fallingA_one (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors fallingA lam 1 = Real.exp (lam 2) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, fallingA i 1 * lam i = lam 2
  simp [fallingA_def, Fin.sum_univ_three]

private theorem scaleFactors_fallingA_two (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors fallingA lam 2 = Real.exp (lam 0) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, fallingA i 2 * lam i = lam 0
  simp [fallingA_def, Fin.sum_univ_three]

private theorem scaleFactors_fallingA_three (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors fallingA lam 3 = Real.exp (lam 1 - 2 * lam 2) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, fallingA i 3 * lam i = lam 1 - 2 * lam 2
  simp [fallingA_def, Fin.sum_univ_three]
  ring

private theorem scaleFactors_fallingA_four (lam : EuclideanSpace ℝ (Fin 3)) :
    scaleFactors fallingA lam 4 = Real.exp (lam 0 - lam 2) := by
  rw [scaleFactors_eq_exp]
  congr 1
  change ∑ i : Fin 3, fallingA i 4 * lam i = lam 0 - lam 2
  simp [fallingA_def, Fin.sum_univ_three]
  ring

/-- Unit-scaling covariance of `fallingVelocity` with respect to `fallingA` (`§2.3`). -/
theorem fallingVelocity_scale_covariant (lam : EuclideanSpace ℝ (Fin 3)) (m g k t : ℝ) :
    fallingVelocity (scaleFactors fallingA lam 2 * m)
      (scaleFactors fallingA lam 3 * g)
      (scaleFactors fallingA lam 4 * k)
      (scaleFactors fallingA lam 1 * t) =
      scaleFactors fallingA lam 0 * fallingVelocity m g k t := by
  rw [fallingVelocity_apply, fallingVelocity_apply, scaleFactors_fallingA_zero,
    scaleFactors_fallingA_one, scaleFactors_fallingA_two, scaleFactors_fallingA_three,
    scaleFactors_fallingA_four]
  have hpre : Real.exp (lam 0) * m * (Real.exp (lam 1 - 2 * lam 2) * g) /
      (Real.exp (lam 0 - lam 2) * k) =
      Real.exp (lam 1 - lam 2) * (m * g / k) := by
    have hexp : Real.exp (lam 0) * Real.exp (lam 1 - 2 * lam 2) / Real.exp (lam 0 - lam 2) =
        Real.exp (lam 1 - lam 2) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [← hexp]
    ring
  have harg : Real.exp (lam 0 - lam 2) * k * (Real.exp (lam 2) * t) / (Real.exp (lam 0) * m) =
      k * t / m := by
    have hexp : Real.exp (lam 0 - lam 2) * Real.exp (lam 2) / Real.exp (lam 0) = 1 := by
      rw [← Real.exp_add, ← Real.exp_sub,
        show lam 0 - lam 2 + lam 2 - lam 0 = 0 by ring, Real.exp_zero]
    calc
      Real.exp (lam 0 - lam 2) * k * (Real.exp (lam 2) * t) / (Real.exp (lam 0) * m)
          = (Real.exp (lam 0 - lam 2) * Real.exp (lam 2) / Real.exp (lam 0)) * (k * t / m) := by
            ring
      _ = k * t / m := by rw [hexp, one_mul]
  rw [hpre, harg, mul_assoc]

/-- Non-degenerate witness for falling motion under linear drag at `(m, g, k, t) = (2, 3, 5, 1)`
(`§2.3`, Eqs. 11–20). -/
theorem falling_witness :
    ∃ (m g k t : ℝ) (x : Fin 5 → ℝ),
      0 < m ∧ 0 < g ∧ 0 < k ∧ 0 < t ∧
      x = ![fallingVelocity m g k t, t, m, g, k] ∧
      IsPosVec x ∧
      fallingVelocity m g k 0 = 0 ∧
      m * deriv (fallingVelocity m g k) t = m * g - k * fallingVelocity m g k t ∧
      fallingF (piVec fallingE x 0) (piVec fallingE x 1) = 0 ∧
      piVec fallingE x 0 ≠ 0 ∧ piVec fallingE x 1 ≠ 0 ∧
      fallingVelocity m g k t ≠ fallingVelocity m g k (2 * t) := by
  let m : ℝ := 2
  let g : ℝ := 3
  let k : ℝ := 5
  let t : ℝ := 1
  let x : Fin 5 → ℝ := ![fallingVelocity m g k t, t, m, g, k]
  have hm : 0 < m := by norm_num [m]
  have hg : 0 < g := by norm_num [g]
  have hk : 0 < k := by norm_num [k]
  have ht : 0 < t := by norm_num [t]
  obtain ⟨hx, _, _, hF⟩ := fallingVelocity_pi_relation hm hg hk ht
  have hpi_pos : 0 < piVec fallingE x 0 := isPosVec_piVec fallingE hx 0
  have hpi1_ne : piVec fallingE x 1 ≠ 0 := by
    rw [piVec_fallingE_one hx]
    norm_num [x, m, k, t]
  have hdiff : fallingVelocity m g k t ≠ fallingVelocity m g k (2 * t) := by
    have hexp : Real.exp (-(k * (2 * t) / m)) < Real.exp (-(k * t / m)) := by
      apply Real.exp_lt_exp.mpr
      norm_num [m, k, t]
    have hlt : fallingVelocity m g k t < fallingVelocity m g k (2 * t) := by
      rw [fallingVelocity_apply, fallingVelocity_apply]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left hexp 1) (div_pos (mul_pos hm hg) hk)
    exact hlt.ne
  exact ⟨m, g, k, t, x, hm, hg, hk, ht, rfl, hx, fallingVelocity_zero m g k,
    fallingVelocity_ode hk.ne' t, hF, hpi_pos.ne', hpi1_ne, hdiff⟩

end FallingMotion

end Papers.arxiv_2603_21527
