module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schütz, Fabia Bayer, Remco I.
   Leine, "Koopman-based stability analysis of differential-algebraic equations with
   applications to frictional multibody systems", arXiv:2607.17339v1,
   https://arxiv.org/abs/2607.17339v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2607_17339.MultibodyDAE
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Real.Basic

/-!
# Section 5.2 Example (Part 1): Forced Two-Body Oscillator with Coulomb Friction

Formalization of the first half of Section 5.2 (`\label{sec:frictionoscillator}`) of Alexander
Schütz, Fabia Bayer, and Remco I. Leine, *Koopman-based stability analysis of
differential-algebraic equations with applications to frictional multibody systems*
(`arXiv:2607.17339`, `main.tex`, lines 701–865,
`fig:ex:oscillator:sys`).

## Source correspondence

* `\label{tab:Examples:ParametersOscillator}`: `FrictionalOscillator`, `oscillatorCaseA`,
  `oscillatorCaseB`, `oscillatorCaseA_pos`, `oscillatorCaseB_pos`,
  `oscillatorCaseA_friction_bound`, `oscillatorCaseB_friction_bound`, `oscillatorCaseA_period`.
* `\label{eq:Examples:2DOFoscillatorODE}`, `\label{eq:Examples:FrictionProx}`,
  `\label{eq:Examples:2DOFoscillatorDAE}`, smoothed ODE, and sticking discrepancy
  (`lines 705–855`): `oscillatorF1`, `oscillatorF2`, `oscillatorCaseB_F2_zero`,
  `oscillatorF1_periodic`, `oscillatorF2_periodic`, `oscillatorLinearMatrix`, `oscillatorODE_RHS`,
  `oscillatorFrictionProx`, `oscillatorPseudoMass`, `oscillatorPseudoMass_eq_pseudoMassMatrixFin`,
  `oscillatorPseudoMass_rank`, `oscillatorDAE_RHS`, `oscillatorSmoothedODE_RHS`,
  `oscillatorDAE_periodic`, `oscillatorSmoothedODE_periodic`,
  `oscillatorDAE_sol_iff_coulombInclusion`, `oscillatorSmoothed_sticking_discrepancy`.
-/

public section

namespace Papers.arxiv_2607_17339

open scoped Matrix

private lemma posDef_one_fin {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  rw [Matrix.one_mulVec, show star x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 from by simp [dotProduct, sq]]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩

/-! ## Forced Two-Body Oscillator with Friction (`main.tex:701–865`) -/

section TwoBodyOscillator

/-- Physical and harmonic excitation parameters of the forced two-body frictional oscillator. -/
@[ext]
structure FrictionalOscillator where
  /-- First body mass `m₁`. -/ m1 : ℝ
  /-- Second body mass `m₂`. -/ m2 : ℝ
  /-- First spring stiffness `k₁`. -/ k1 : ℝ
  /-- Coupling spring stiffness `k₂`. -/ k2 : ℝ
  /-- First viscous damper constant `d₁`. -/ d1 : ℝ
  /-- Coupling viscous damper constant `d₂`. -/ d2 : ℝ
  /-- Gravitational acceleration `g`. -/ g : ℝ
  /-- Coulomb friction coefficient `μ`. -/ μ : ℝ
  /-- First harmonic forcing amplitude `A₁`. -/ A1 : ℝ
  /-- Second harmonic forcing amplitude `A₂`. -/ A2 : ℝ
  /-- First harmonic forcing phase `θ₁`. -/ th1 : ℝ
  /-- Second harmonic forcing phase `θ₂`. -/ th2 : ℝ
  /-- Harmonic forcing angular frequency `ω`. -/ ω : ℝ

/-- Table 1 Case A parameter set (`ω = 2π`, prominent sticking phase). -/
noncomputable def oscillatorCaseA : FrictionalOscillator :=
  FrictionalOscillator.mk 1 1 1 1 0.02 0.02 10 0.9 20 10 0.4398 2.0106 (2 * Real.pi)
theorem oscillatorCaseA_def : oscillatorCaseA =
    FrictionalOscillator.mk 1 1 1 1 0.02 0.02 10 0.9 20 10 0.4398 2.0106 (2 * Real.pi) := by rfl

/-- Table 1 Case B parameter set (`A₂ = 0`, `g = 8`, `ω = 0.293`). -/
noncomputable def oscillatorCaseB : FrictionalOscillator :=
  FrictionalOscillator.mk 1 1 1 1 0.02 0.02 8 0.9 20 0 (Real.pi / 2) 0 0.293
theorem oscillatorCaseB_def : oscillatorCaseB =
    FrictionalOscillator.mk 1 1 1 1 0.02 0.02 8 0.9 20 0 (Real.pi / 2) 0 0.293 := by rfl

/-- Strict positivity of the physical parameters in `oscillatorCaseA`. -/
theorem oscillatorCaseA_pos :
    0 < oscillatorCaseA.m1 ∧ 0 < oscillatorCaseA.m2 ∧ 0 < oscillatorCaseA.k1 ∧
      0 < oscillatorCaseA.k2 ∧ 0 < oscillatorCaseA.d1 ∧ 0 < oscillatorCaseA.d2 ∧
      0 < oscillatorCaseA.g ∧ 0 < oscillatorCaseA.μ ∧ 0 < oscillatorCaseA.ω := by
  rw [oscillatorCaseA_def]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.two_pi_pos⟩

/-- Strict positivity of the physical parameters in `oscillatorCaseB`. -/
theorem oscillatorCaseB_pos :
    0 < oscillatorCaseB.m1 ∧ 0 < oscillatorCaseB.m2 ∧ 0 < oscillatorCaseB.k1 ∧
      0 < oscillatorCaseB.k2 ∧ 0 < oscillatorCaseB.d1 ∧ 0 < oscillatorCaseB.d2 ∧
      0 < oscillatorCaseB.g ∧ 0 < oscillatorCaseB.μ ∧ 0 < oscillatorCaseB.ω := by
  rw [oscillatorCaseB_def]; norm_num

/-- Case A maximum Coulomb friction magnitude `μ * (m₂ * g) = 9`. -/
theorem oscillatorCaseA_friction_bound :
    oscillatorCaseA.μ * (oscillatorCaseA.m2 * oscillatorCaseA.g) = 9 := by
  rw [oscillatorCaseA_def]; norm_num

/-- Case B maximum Coulomb friction magnitude `μ * (m₂ * g) = 7.2`. -/
theorem oscillatorCaseB_friction_bound :
    oscillatorCaseB.μ * (oscillatorCaseB.m2 * oscillatorCaseB.g) = 7.2 := by
  rw [oscillatorCaseB_def]; norm_num

/-- Case A excitation period `T = 2π / ω = 1`. -/
theorem oscillatorCaseA_period : 2 * Real.pi / oscillatorCaseA.ω = 1 := by
  rw [oscillatorCaseA_def]; exact div_self Real.two_pi_pos.ne'

/-- Harmonic excitation `F₁(t) = A₁ * sin(ω * t + θ₁)` on mass 1. -/
noncomputable def oscillatorF1 (p : FrictionalOscillator) (t : ℝ) : ℝ :=
  p.A1 * Real.sin (p.ω * t + p.th1)
theorem oscillatorF1_def (p : FrictionalOscillator) (t : ℝ) :
    oscillatorF1 p t = p.A1 * Real.sin (p.ω * t + p.th1) := by rfl
@[simp] theorem oscillatorF1_apply (p : FrictionalOscillator) (t : ℝ) :
    oscillatorF1 p t = p.A1 * Real.sin (p.ω * t + p.th1) := by rfl

/-- Harmonic excitation `F₂(t) = A₂ * sin(ω * t + θ₂)` on mass 2. -/
noncomputable def oscillatorF2 (p : FrictionalOscillator) (t : ℝ) : ℝ :=
  p.A2 * Real.sin (p.ω * t + p.th2)
theorem oscillatorF2_def (p : FrictionalOscillator) (t : ℝ) :
    oscillatorF2 p t = p.A2 * Real.sin (p.ω * t + p.th2) := by rfl
@[simp] theorem oscillatorF2_apply (p : FrictionalOscillator) (t : ℝ) :
    oscillatorF2 p t = p.A2 * Real.sin (p.ω * t + p.th2) := by rfl

/-- In Case B (`A₂ = 0`), the excitation on the second mass vanishes identically. -/
theorem oscillatorCaseB_F2_zero (t : ℝ) : oscillatorF2 oscillatorCaseB t = 0 := by
  simp [oscillatorF2_apply, oscillatorCaseB_def]

/-- Periodicity of `oscillatorF1 p` with period `2π / p.ω` when `p.ω ≠ 0`. -/
theorem oscillatorF1_periodic (p : FrictionalOscillator) (hω : p.ω ≠ 0) :
    Function.Periodic (oscillatorF1 p) (2 * Real.pi / p.ω) := fun t ↦ by
  simp only [oscillatorF1_apply]
  rw [show p.ω * (t + 2 * Real.pi / p.ω) + p.th1 = p.ω * t + p.th1 + 2 * Real.pi by
    rw [mul_add, mul_div_cancel₀ _ hω]; ring, Real.sin_add_two_pi]

/-- Periodicity of `oscillatorF2 p` with period `2π / p.ω` when `p.ω ≠ 0`. -/
theorem oscillatorF2_periodic (p : FrictionalOscillator) (hω : p.ω ≠ 0) :
    Function.Periodic (oscillatorF2 p) (2 * Real.pi / p.ω) := fun t ↦ by
  simp only [oscillatorF2_apply]
  rw [show p.ω * (t + 2 * Real.pi / p.ω) + p.th2 = p.ω * t + p.th2 + 2 * Real.pi by
    rw [mul_add, mul_div_cancel₀ _ hω]; ring, Real.sin_add_two_pi]

/-- Linear `4 × 4` state matrix of the two-body oscillator in coordinates `(q₁, q₂, q̇₁, q̇₂)`. -/
noncomputable def oscillatorLinearMatrix (p : FrictionalOscillator) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1],
    ![-(p.k1 + p.k2) / p.m1, p.k2 / p.m1, -(p.d1 + p.d2) / p.m1, p.d2 / p.m1],
    ![p.k2 / p.m2, -p.k2 / p.m2, p.d2 / p.m2, -p.d2 / p.m2]]
theorem oscillatorLinearMatrix_def (p : FrictionalOscillator) :
    oscillatorLinearMatrix p = Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1],
      ![-(p.k1 + p.k2) / p.m1, p.k2 / p.m1, -(p.d1 + p.d2) / p.m1, p.d2 / p.m1],
      ![p.k2 / p.m2, -p.k2 / p.m2, p.d2 / p.m2, -p.d2 / p.m2]] := by rfl
@[simp] theorem oscillatorLinearMatrix_apply (p : FrictionalOscillator) (i j : Fin 4) :
    oscillatorLinearMatrix p i j = (![![0, 0, 1, 0], ![0, 0, 0, 1],
      ![-(p.k1 + p.k2) / p.m1, p.k2 / p.m1, -(p.d1 + p.d2) / p.m1, p.d2 / p.m1],
      ![p.k2 / p.m2, -p.k2 / p.m2, p.d2 / p.m2, -p.d2 / p.m2]]) i j := by rfl

/-- First-order `4`-state ODE right-hand side `f̃(t, x̃)` parametrized by friction force `λ_T`. -/
noncomputable def oscillatorODE_RHS (p : FrictionalOscillator) (t lamT : ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  oscillatorLinearMatrix p *ᵥ x +
    ![0, 0, oscillatorF1 p t / p.m1, (oscillatorF2 p t + lamT) / p.m2]
theorem oscillatorODE_RHS_def (p : FrictionalOscillator) (t lamT : ℝ) (x : Fin 4 → ℝ) :
    oscillatorODE_RHS p t lamT x = oscillatorLinearMatrix p *ᵥ x +
      ![0, 0, oscillatorF1 p t / p.m1, (oscillatorF2 p t + lamT) / p.m2] := by rfl
@[simp]
theorem oscillatorODE_RHS_apply (p : FrictionalOscillator) (t lamT : ℝ) (x : Fin 4 → ℝ)
    (i : Fin 4) :
    oscillatorODE_RHS p t lamT x i = (oscillatorLinearMatrix p *ᵥ x) i +
      (![0, 0, oscillatorF1 p t / p.m1, (oscillatorF2 p t + lamT) / p.m2]) i := by rfl

/-- Proximal-point Coulomb friction residual `g(v₂, λ_T)` with `ρ = 1` and `λ_N = m₂ g`. -/
def oscillatorFrictionProx (p : FrictionalOscillator) (v2 lamT : ℝ) : ℝ :=
  coulombProximalResidual p.μ 1 (p.m2 * p.g) v2 lamT
theorem oscillatorFrictionProx_def (p : FrictionalOscillator) (v2 lamT : ℝ) :
    oscillatorFrictionProx p v2 lamT =
      coulombProximalResidual p.μ 1 (p.m2 * p.g) v2 lamT := by rfl
@[simp] theorem oscillatorFrictionProx_apply (p : FrictionalOscillator) (v2 lamT : ℝ) :
    oscillatorFrictionProx p v2 lamT =
      coulombProximalResidual p.μ 1 (p.m2 * p.g) v2 lamT := by rfl

/-- Singular `5 × 5` pseudo-mass matrix `diag(1, 1, 1, 1, 0)` of the frictional oscillator DAE. -/
def oscillatorPseudoMass : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 1, 1, 0]
theorem oscillatorPseudoMass_def :
    oscillatorPseudoMass = Matrix.diagonal ![1, 1, 1, 1, 0] := by rfl
@[simp] theorem oscillatorPseudoMass_apply (i j : Fin 5) :
    oscillatorPseudoMass i j = if i = j then (![(1 : ℝ), 1, 1, 1, 0]) i else 0 := by
  rw [oscillatorPseudoMass_def, Matrix.diagonal_apply]

/-- Identification of `oscillatorPseudoMass` with `pseudoMassMatrixFin 1 1`. -/
theorem oscillatorPseudoMass_eq_pseudoMassMatrixFin :
    oscillatorPseudoMass = pseudoMassMatrixFin (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  have hs : ∀ i : Fin 5, (stateSumEquiv 2 1).symm i = (![Sum.inl 0, Sum.inl 1,
      Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inr (Sum.inr 0)] :
      Fin 5 → Fin 2 ⊕ Fin 2 ⊕ Fin 1) i := fun i ↦ by
    rw [Equiv.symm_apply_eq]; fin_cases i <;> dsimp <;>
      first | (rw [stateSumEquiv_inl]; rfl) | (rw [stateSumEquiv_inr_inl]; rfl) |
        (rw [stateSumEquiv_inr_inr]; rfl)
  ext i j; rw [oscillatorPseudoMass_apply, pseudoMassMatrixFin_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, pseudoMassMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [hs]

/-- The oscillator pseudo-mass matrix has rank `4 = 5 - 1`. -/
theorem oscillatorPseudoMass_rank : oscillatorPseudoMass.rank = 4 := by
  rw [oscillatorPseudoMass_eq_pseudoMassMatrixFin]
  exact rank_pseudoMassMatrixFin_of_posDef posDef_one_fin 1

/-- Full `5`-state nonsmooth proximal DAE right-hand side on `x = (q₁, q₂, q̇₁, q̇₂, λ_T)`. -/
noncomputable def oscillatorDAE_RHS (p : FrictionalOscillator) (t : ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  let rhs := oscillatorODE_RHS p t (x 4) ![x 0, x 1, x 2, x 3]
  ![rhs 0, rhs 1, rhs 2, rhs 3, oscillatorFrictionProx p (x 3) (x 4)]
theorem oscillatorDAE_RHS_def (p : FrictionalOscillator) (t : ℝ) (x : Fin 5 → ℝ) :
    oscillatorDAE_RHS p t x = let rhs := oscillatorODE_RHS p t (x 4) ![x 0, x 1, x 2, x 3]
      ![rhs 0, rhs 1, rhs 2, rhs 3, oscillatorFrictionProx p (x 3) (x 4)] := by rfl
@[simp]
theorem oscillatorDAE_RHS_apply (p : FrictionalOscillator) (t : ℝ) (x : Fin 5 → ℝ) (i : Fin 5) :
    oscillatorDAE_RHS p t x i = (let rhs := oscillatorODE_RHS p t (x 4) ![x 0, x 1, x 2, x 3]
      ![rhs 0, rhs 1, rhs 2, rhs 3, oscillatorFrictionProx p (x 3) (x 4)]) i := by rfl

/-- Smoothed `4`-state ODE right-hand side obtained by substituting
`λ_T = -μ (m₂ g) tanh(α q̇₂)` into `oscillatorODE_RHS`. -/
noncomputable def oscillatorSmoothedODE_RHS (p : FrictionalOscillator) (α t : ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  oscillatorODE_RHS p t (-p.μ * (p.m2 * p.g) * Real.tanh (α * x 3)) x
theorem oscillatorSmoothedODE_RHS_def (p : FrictionalOscillator) (α t : ℝ) (x : Fin 4 → ℝ) :
    oscillatorSmoothedODE_RHS p α t x =
      oscillatorODE_RHS p t (-p.μ * (p.m2 * p.g) * Real.tanh (α * x 3)) x := by rfl
@[simp] theorem oscillatorSmoothedODE_RHS_apply (p : FrictionalOscillator) (α t : ℝ)
    (x : Fin 4 → ℝ) (i : Fin 4) :
    oscillatorSmoothedODE_RHS p α t x i =
      oscillatorODE_RHS p t (-p.μ * (p.m2 * p.g) * Real.tanh (α * x 3)) x i := by rfl

/-- When `p.ω ≠ 0`, `oscillatorDAE_RHS p · x` is `(2π / p.ω)`-periodic in time `t`. -/
theorem oscillatorDAE_periodic (p : FrictionalOscillator) (hω : p.ω ≠ 0) (x : Fin 5 → ℝ) :
    Function.Periodic (fun t ↦ oscillatorDAE_RHS p t x) (2 * Real.pi / p.ω) := fun t ↦ by
  ext i; fin_cases i <;> simp only [oscillatorDAE_RHS_apply, oscillatorODE_RHS_apply,
    Matrix.cons_val, oscillatorF1_periodic p hω t, oscillatorF2_periodic p hω t]

/-- When `p.ω ≠ 0`, `oscillatorSmoothedODE_RHS p α · x` is `(2π / p.ω)`-periodic in time `t`. -/
theorem oscillatorSmoothedODE_periodic (p : FrictionalOscillator) (hω : p.ω ≠ 0) (α : ℝ)
    (x : Fin 4 → ℝ) :
    Function.Periodic (fun t ↦ oscillatorSmoothedODE_RHS p α t x) (2 * Real.pi / p.ω) :=
  fun t ↦ by
    ext i; fin_cases i <;> simp only [oscillatorSmoothedODE_RHS_apply, oscillatorODE_RHS_apply,
      oscillatorF1_periodic p hω t, oscillatorF2_periodic p hω t]

/-- Exact equivalence between solutions of the proximal oscillator DAE `A *ᵥ ẋ = f(t, x)` and
the mechanical ODE coupled with the set-valued Coulomb inclusion `-λ_T ∈ μ m₂ g Sgn(q̇₂)` and a
differentiable friction multiplier `λ_T`. -/
theorem oscillatorDAE_sol_iff_coulombInclusion (p : FrictionalOscillator) (hμ : 0 < p.μ)
    (hlamN : 0 ≤ p.m2 * p.g) (x : ℝ → Fin 5 → ℝ) :
    IsFirstOrderDAESol oscillatorPseudoMass (oscillatorDAE_RHS p) x ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ ![x s 0, x s 1, x s 2, x s 3])
          (oscillatorODE_RHS p t (x t 4) ![x t 0, x t 1, x t 2, x t 3]) t ∧
        coulombInclusionLaw p.μ (p.m2 * p.g) (x t 3) (x t 4)) ∧
      Differentiable ℝ (fun s ↦ x s 4) := by
  rw [isFirstOrderDAESol_iff]; constructor
  · intro hx
    refine ⟨fun t ↦ ?_, fun t ↦ ((hasDerivAt_pi.mp (hx t).choose_spec.1) 4).differentiableAt⟩
    obtain ⟨dx, hdx, heq⟩ := hx t; have hdx_pi := hasDerivAt_pi.mp hdx
    have hrhs (i : Fin 4) : dx (Fin.castSucc i) =
        oscillatorODE_RHS p t (x t 4) ![x t 0, x t 1, x t 2, x t 3] i := by
      have hi := congrFun heq (Fin.castSucc i)
      fin_cases i <;> dsimp <;> simpa [oscillatorPseudoMass_apply, oscillatorDAE_RHS_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_five] using hi
    refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp <;>
        first
        | exact (hdx_pi 0).congr_deriv (hrhs 0)
        | exact (hdx_pi 1).congr_deriv (hrhs 1)
        | exact (hdx_pi 2).congr_deriv (hrhs 2)
        | exact (hdx_pi 3).congr_deriv (hrhs 3)
    · rw [coulombInclusionLaw_iff_coulombProximalResidual_eq_zero hμ one_pos hlamN,
        ← oscillatorFrictionProx_def]
      have h4 : (0 : ℝ) = oscillatorFrictionProx p (x t 3) (x t 4) := by
        simpa [oscillatorPseudoMass_apply, oscillatorDAE_RHS_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five] using congrFun heq 4
      exact h4.symm
  · rintro ⟨hsys, hd4⟩ t; obtain ⟨hode, hinc⟩ := hsys t; have hode_pi := hasDerivAt_pi.mp hode
    have hprox : oscillatorFrictionProx p (x t 3) (x t 4) = 0 := by
      rw [oscillatorFrictionProx_def,
        ← coulombInclusionLaw_iff_coulombProximalResidual_eq_zero hμ one_pos hlamN]; exact hinc
    let rhs := oscillatorODE_RHS p t (x t 4) ![x t 0, x t 1, x t 2, x t 3]
    refine ⟨![rhs 0, rhs 1, rhs 2, rhs 3, deriv (fun s ↦ x s 4) t],
      hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp <;>
        first
        | exact hode_pi 0
        | exact hode_pi 1
        | exact hode_pi 2
        | exact hode_pi 3
        | exact (hd4 t).hasDerivAt
    · rw [oscillatorFrictionProx_apply] at hprox
      ext i; fin_cases i <;> simp [rhs, oscillatorPseudoMass_apply,
        oscillatorDAE_RHS_apply, Matrix.mulVec, dotProduct, hprox]

/-- Qualitative separation at sticking (`q̇₂ = 0`) for Case A: the nonsmooth DAE constraint
admits the entire force interval `[-9, 9]`, whereas the smoothed `tanh` ODE forces `λ_T = 0` for
every regularization parameter `α` and disagrees with every nonzero sticking force. -/
theorem oscillatorSmoothed_sticking_discrepancy (t q1 q2 v1 : ℝ) :
    (∀ lamT ∈ Set.Icc (-9 : ℝ) 9, oscillatorFrictionProx oscillatorCaseA 0 lamT = 0 ∧
      coulombInclusionLaw oscillatorCaseA.μ (oscillatorCaseA.m2 * oscillatorCaseA.g) 0 lamT) ∧
    (∀ α lamT : ℝ, coulombSmoothedResidual oscillatorCaseA.μ
      (oscillatorCaseA.m2 * oscillatorCaseA.g) α 0 lamT = 0 ↔ lamT = 0) ∧
    (∀ lamT ∈ Set.Icc (-9 : ℝ) 9, lamT ≠ 0 → ∀ α : ℝ,
      coulombSmoothedResidual oscillatorCaseA.μ
          (oscillatorCaseA.m2 * oscillatorCaseA.g) α 0 lamT ≠ 0 ∧
        oscillatorODE_RHS oscillatorCaseA t lamT ![q1, q2, v1, 0] 3 ≠
          oscillatorSmoothedODE_RHS oscillatorCaseA α t ![q1, q2, v1, 0] 3) := by
  have hμ : 0 < oscillatorCaseA.μ := oscillatorCaseA_pos.2.2.2.2.2.2.2.1
  have hg : 0 ≤ oscillatorCaseA.m2 * oscillatorCaseA.g :=
    (mul_pos oscillatorCaseA_pos.2.1 oscillatorCaseA_pos.2.2.2.2.2.2.1).le
  refine ⟨fun lamT hmem ↦ ?_, fun α lamT ↦ coulombSmoothedResidual_zero_eq_zero_iff _ _ α lamT,
    fun lamT _ hne α ↦ ⟨fun h0 ↦ hne (eq_zero_of_coulombSmoothedResidual_zero h0), ?_⟩⟩
  · have hinc : coulombInclusionLaw oscillatorCaseA.μ
        (oscillatorCaseA.m2 * oscillatorCaseA.g) 0 lamT := by
      rw [coulombInclusionLaw_zero hμ.le hg, oscillatorCaseA_friction_bound]; exact hmem
    exact ⟨by rw [oscillatorFrictionProx_def,
      ← coulombInclusionLaw_iff_coulombProximalResidual_eq_zero hμ one_pos hg]; exact hinc, hinc⟩
  · simp only [oscillatorSmoothedODE_RHS_apply, oscillatorODE_RHS_apply, Matrix.cons_val_three,
      ne_eq]
    rw [oscillatorCaseA_def]; simpa [div_one, add_zero] using hne

end TwoBodyOscillator

end Papers.arxiv_2607_17339
