module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Anindya Ghose-Choudhury,
   "Accessing Levinson-Smith and Liénard equations in a nonlinear framework of quantum
   mechanics", arXiv:2602.04747 (v4), https://arxiv.org/abs/2602.04747v4. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04747/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-State Nonlinear Quantum Mechanics and Coupled ODE Systems

This module formalizes the two-state nonlinear quantum mechanics (NLQM) setup (eqs. (1)–(6)),
the generalized matrix formulation with interaction matrices `S`, `S_tilde`, and `T` (eqs. (7)–(8),
`\label{nlqm6}`–`\label{nlqm7}`), norm conservation and phase invariance theorems, the shared
coupled (eqs. (9)–(10), `\label{nlqm8}`–`\label{nlqm9}`), Levinson-Smith (eq. (18)), and Liénard
(eq. (19)) ODE predicates, and concrete
non-degenerate Hilbert space witnesses. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04747

open Complex Matrix
open scoped InnerProductSpace

section StateVectors

/-- Two-component state vector `(ψ, φ)` indexed by `Fin 2`. -/
def twoStateVec {ℋ : Type*} (ψ φ : ℋ) : Fin 2 → ℋ :=
  fun i ↦ if i = 0 then ψ else φ

/-- Definitional formula for `twoStateVec`. -/
theorem twoStateVec_def {ℋ : Type*} (ψ φ : ℋ) :
    twoStateVec ψ φ = fun i ↦ if i = 0 then ψ else φ := by rfl

@[simp]
theorem twoStateVec_apply {ℋ : Type*} (ψ φ : ℋ) (i : Fin 2) :
    twoStateVec ψ φ i = if i = 0 then ψ else φ := by rfl

/-- Value of `twoStateVec ψ φ` at index `0`. -/
theorem twoStateVec_zero {ℋ : Type*} (ψ φ : ℋ) : twoStateVec ψ φ 0 = ψ := by rfl

/-- Value of `twoStateVec ψ φ` at index `1`. -/
theorem twoStateVec_one {ℋ : Type*} (ψ φ : ℋ) : twoStateVec ψ φ 1 = φ := by rfl

/-- Action of a `2 × 2` complex matrix on a two-component complex vector space pair. -/
def stateMatrixAction {ℋ : Type*} [AddCommMonoid ℋ] [Module ℂ ℋ]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℋ) : Fin 2 → ℋ :=
  fun i ↦ ∑ j : Fin 2, M i j • v j

/-- Definitional formula for `stateMatrixAction`. -/
theorem stateMatrixAction_def {ℋ : Type*} [AddCommMonoid ℋ] [Module ℂ ℋ]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℋ) :
    stateMatrixAction M v = fun i ↦ ∑ j : Fin 2, M i j • v j := by rfl

@[simp]
theorem stateMatrixAction_apply {ℋ : Type*} [AddCommMonoid ℋ] [Module ℂ ℋ]
    (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℋ) (i : Fin 2) :
    stateMatrixAction M v i = ∑ j : Fin 2, M i j • v j := by rfl

end StateVectors

section FundamentalQuantities

variable {ℋ : Type*} [NormedAddCommGroup ℋ]

/-- Total squared norm `N(t) = ‖ψ t‖^2 + ‖φ t‖^2` of a two-state pair. -/
def nlqmN (ψ φ : ℝ → ℋ) (t : ℝ) : ℝ :=
  ‖ψ t‖ ^ 2 + ‖φ t‖ ^ 2

/-- Definitional formula for `nlqmN`. -/
theorem nlqmN_def (ψ φ : ℝ → ℋ) :
    nlqmN ψ φ = fun t ↦ ‖ψ t‖ ^ 2 + ‖φ t‖ ^ 2 := by rfl

@[simp]
theorem nlqmN_apply (ψ φ : ℝ → ℋ) (t : ℝ) :
    nlqmN ψ φ t = ‖ψ t‖ ^ 2 + ‖φ t‖ ^ 2 := by rfl

/-- Squared-norm difference `y(t) = ‖ψ t‖^2 - ‖φ t‖^2` of a two-state pair. -/
def nlqmY (ψ φ : ℝ → ℋ) (t : ℝ) : ℝ :=
  ‖ψ t‖ ^ 2 - ‖φ t‖ ^ 2

/-- Definitional formula for `nlqmY`. -/
theorem nlqmY_def (ψ φ : ℝ → ℋ) :
    nlqmY ψ φ = fun t ↦ ‖ψ t‖ ^ 2 - ‖φ t‖ ^ 2 := by rfl

@[simp]
theorem nlqmY_apply (ψ φ : ℝ → ℋ) (t : ℝ) :
    nlqmY ψ φ t = ‖ψ t‖ ^ 2 - ‖φ t‖ ^ 2 := by rfl

/-- Identity `N(t)^2 - y(t)^2 = 4 * ‖ψ t‖^2 * ‖φ t‖^2`. -/
theorem nlqmN_sq_sub_nlqmY_sq (ψ φ : ℝ → ℋ) (t : ℝ) :
    nlqmN ψ φ t ^ 2 - nlqmY ψ φ t ^ 2 = 4 * ‖ψ t‖ ^ 2 * ‖φ t‖ ^ 2 := by
  simp only [nlqmN_apply, nlqmY_apply]
  ring

end FundamentalQuantities

section TwoStateNLQM

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Overlap `γ(t) = ⟪φ t, ψ t⟫_ℂ` of a two-state pair. -/
def nlqmGamma (ψ φ : ℝ → ℋ) (t : ℝ) : ℂ :=
  ⟪φ t, ψ t⟫_ℂ

/-- Definitional formula for `nlqmGamma`. -/
theorem nlqmGamma_def (ψ φ : ℝ → ℋ) :
    nlqmGamma ψ φ = fun t ↦ ⟪φ t, ψ t⟫_ℂ := by rfl

@[simp]
theorem nlqmGamma_apply (ψ φ : ℝ → ℋ) (t : ℝ) :
    nlqmGamma ψ φ t = ⟪φ t, ψ t⟫_ℂ := by rfl

/-- Squared overlap modulus `x(t) = ‖⟪φ t, ψ t⟫_ℂ‖^2` of a two-state pair. -/
def nlqmX (ψ φ : ℝ → ℋ) (t : ℝ) : ℝ :=
  ‖⟪φ t, ψ t⟫_ℂ‖ ^ 2

/-- Definitional formula for `nlqmX`. -/
theorem nlqmX_def (ψ φ : ℝ → ℋ) :
    nlqmX ψ φ = fun t ↦ ‖⟪φ t, ψ t⟫_ℂ‖ ^ 2 := by rfl

@[simp]
theorem nlqmX_apply (ψ φ : ℝ → ℋ) (t : ℝ) :
    nlqmX ψ φ t = ‖⟪φ t, ψ t⟫_ℂ‖ ^ 2 := by rfl

/-- Nonnegativity of `nlqmX`. -/
theorem nlqmX_nonneg (ψ φ : ℝ → ℋ) (t : ℝ) : 0 ≤ nlqmX ψ φ t := by
  rw [nlqmX_apply]
  exact sq_nonneg _

/-- Two-state NLQM equations for `(ψ, φ)` with linear Hamiltonian `H` and coupling `g`. -/
def IsTwoStateNLQMSol (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (g : ℂ) (ψ φ : ℝ → ℋ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt ψ (-I • (H t (ψ t) + (g * ⟪φ t, ψ t⟫_ℂ) • φ t)) t ∧
      HasDerivAt φ (-I • (H t (φ t) + (starRingEnd ℂ g * ⟪ψ t, φ t⟫_ℂ) • ψ t)) t

/-- Definitional formula for `IsTwoStateNLQMSol`. -/
theorem isTwoStateNLQMSol_def (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (g : ℂ) (ψ φ : ℝ → ℋ) :
    IsTwoStateNLQMSol H g ψ φ =
      (∀ t : ℝ,
        HasDerivAt ψ (-I • (H t (ψ t) + (g * ⟪φ t, ψ t⟫_ℂ) • φ t)) t ∧
          HasDerivAt φ (-I • (H t (φ t) + (starRingEnd ℂ g * ⟪ψ t, φ t⟫_ℂ) • ψ t)) t) := by
  rfl

@[simp]
theorem isTwoStateNLQMSol_iff (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (g : ℂ) (ψ φ : ℝ → ℋ) :
    IsTwoStateNLQMSol H g ψ φ ↔
      ∀ t : ℝ,
        HasDerivAt ψ (-I • (H t (ψ t) + (g * ⟪φ t, ψ t⟫_ℂ) • φ t)) t ∧
          HasDerivAt φ (-I • (H t (φ t) + (starRingEnd ℂ g * ⟪ψ t, φ t⟫_ℂ) • ψ t)) t := by
  rfl

/-- Extract the derivative relation for `ψ` from `IsTwoStateNLQMSol`. -/
theorem IsTwoStateNLQMSol.hasDerivAt_psi {H : ℝ → (ℋ →ₗ[ℂ] ℋ)} {g : ℂ} {ψ φ : ℝ → ℋ}
    (h : IsTwoStateNLQMSol H g ψ φ) (t : ℝ) :
    HasDerivAt ψ (-I • (H t (ψ t) + (g * ⟪φ t, ψ t⟫_ℂ) • φ t)) t := by
  exact (h t).1

/-- Extract the derivative relation for `φ` from `IsTwoStateNLQMSol`. -/
theorem IsTwoStateNLQMSol.hasDerivAt_phi {H : ℝ → (ℋ →ₗ[ℂ] ℋ)} {g : ℂ} {ψ φ : ℝ → ℋ}
    (h : IsTwoStateNLQMSol H g ψ φ) (t : ℝ) :
    HasDerivAt φ (-I • (H t (φ t) + (starRingEnd ℂ g * ⟪ψ t, φ t⟫_ℂ) • ψ t)) t := by
  exact (h t).2

/-- Equivalence between `IsTwoStateNLQMSol` and the `i ∂_t` derivative formulation. -/
theorem isTwoStateNLQMSol_iff_i_smul (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (g : ℂ) (ψ φ : ℝ → ℋ) :
    IsTwoStateNLQMSol H g ψ φ ↔
      ∀ t : ℝ, DifferentiableAt ℝ ψ t ∧ DifferentiableAt ℝ φ t ∧
        I • deriv ψ t = H t (ψ t) + (g * ⟪φ t, ψ t⟫_ℂ) • φ t ∧
        I • deriv φ t = H t (φ t) + (starRingEnd ℂ g * ⟪ψ t, φ t⟫_ℂ) • ψ t := by
  rw [isTwoStateNLQMSol_iff]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have hψ := (h t).1
    have hφ := (h t).2
    refine ⟨hψ.differentiableAt, hφ.differentiableAt, ?_, ?_⟩
    · rw [hψ.deriv, smul_smul]
      simp
    · rw [hφ.deriv, smul_smul]
      simp
  · rcases h t with ⟨hdψ, hdφ, heψ, heφ⟩
    constructor
    · have hderiv : deriv ψ t = -I • (H t (ψ t) + (g * ⟪φ t, ψ t⟫_ℂ) • φ t) := by
        rw [← heψ, smul_smul]
        simp
      simpa only [hderiv] using hdψ.hasDerivAt
    · have hderiv : deriv φ t = -I • (H t (φ t) + (starRingEnd ℂ g * ⟪ψ t, φ t⟫_ℂ) • ψ t) := by
        rw [← heφ, smul_smul]
        simp
      simpa only [hderiv] using hdφ.hasDerivAt

/-- Interaction matrix `S` in the two-state matrix formulation. -/
def interactionMatrixS (g : ℂ) (φ ψ : ℋ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else g * ⟪φ, ψ⟫_ℂ)
    else (if j = 0 then starRingEnd ℂ g * ⟪ψ, φ⟫_ℂ else 0)

/-- Definitional formula for `interactionMatrixS`. -/
theorem interactionMatrixS_def (g : ℂ) (φ ψ : ℋ) :
    interactionMatrixS g φ ψ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else g * ⟪φ, ψ⟫_ℂ)
        else (if j = 0 then starRingEnd ℂ g * ⟪ψ, φ⟫_ℂ else 0) := by rfl

@[simp]
theorem interactionMatrixS_apply (g : ℂ) (φ ψ : ℋ) (i j : Fin 2) :
    interactionMatrixS g φ ψ i j =
      if i = 0 then (if j = 0 then 0 else g * ⟪φ, ψ⟫_ℂ)
      else (if j = 0 then starRingEnd ℂ g * ⟪ψ, φ⟫_ℂ else 0) := by rfl

/-- The interaction matrix `interactionMatrixS g φ ψ` is Hermitian. -/
theorem interactionMatrixS_isHermitian (g : ℂ) (φ ψ : ℋ) :
    (interactionMatrixS g φ ψ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inner_conj_symm]

/-- Equivalence between componentwise `IsTwoStateNLQMSol` and its `2 × 2` matrix equation. -/
theorem isTwoStateNLQMSol_iff_matrix (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (g : ℂ) (ψ φ : ℝ → ℋ) :
    IsTwoStateNLQMSol H g ψ φ ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ twoStateVec (ψ s) (φ s))
          (-I • (fun i ↦ H t (twoStateVec (ψ t) (φ t) i) +
            stateMatrixAction (interactionMatrixS g (φ t) (ψ t))
              (twoStateVec (ψ t) (φ t)) i)) t := by
  rw [isTwoStateNLQMSol_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  simp [Fin.sum_univ_two, twoStateVec_apply, stateMatrixAction_apply, interactionMatrixS_apply]

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℋ} {f' : ℋ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have hinner : HasDerivAt (fun s ↦ ⟪f s, f s⟫_ℂ) (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ) t :=
    hf.inner ℂ hf
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hfn : (⇑Complex.reCLM ∘ fun s ↦ ⟪f s, f s⟫_ℂ) = fun s ↦ ‖f s‖ ^ 2 := by
    ext s
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f s)).symm
  have hval : Complex.reCLM (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ) = 2 * (⟪f t, f'⟫_ℂ).re := by
    change (⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ).re = 2 * (⟪f t, f'⟫_ℂ).re
    rw [Complex.add_re, ← inner_conj_symm f' (f t), Complex.conj_re, two_mul]
  rw [hfn, hval] at hre
  exact hre

private lemma hasDerivAt_norm_sq_complex_scalar {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) t := by
  have hre : (⟪f t, f'⟫_ℂ).re = (starRingEnd ℂ (f t) * f').re := by
    rw [RCLike.inner_apply']
  rw [← hre]
  exact hasDerivAt_norm_sq_complex hf

end TwoStateNLQM

section SharedODEs

/-- Pointwise coupled NLQM differential equations (eqs. (9)–(10), `\label{nlqm8}`–`\label{nlqm9}`)
at time `t`. -/
def IsCoupledNLQMSolAt (μ b N : ℝ) (y x : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt y (μ * (N ^ 2 - y t ^ 2) + 4 * b * x t) t ∧
    HasDerivAt x (-2 * (b + μ) * y t * x t) t

/-- Definitional formula for `IsCoupledNLQMSolAt`. -/
theorem isCoupledNLQMSolAt_def (μ b N : ℝ) (y x : ℝ → ℝ) (t : ℝ) :
    IsCoupledNLQMSolAt μ b N y x t =
      (HasDerivAt y (μ * (N ^ 2 - y t ^ 2) + 4 * b * x t) t ∧
        HasDerivAt x (-2 * (b + μ) * y t * x t) t) := by rfl

@[simp]
theorem isCoupledNLQMSolAt_iff (μ b N : ℝ) (y x : ℝ → ℝ) (t : ℝ) :
    IsCoupledNLQMSolAt μ b N y x t ↔
      HasDerivAt y (μ * (N ^ 2 - y t ^ 2) + 4 * b * x t) t ∧
        HasDerivAt x (-2 * (b + μ) * y t * x t) t := by rfl

/-- Extract the derivative relation for `y` from `IsCoupledNLQMSolAt`. -/
theorem IsCoupledNLQMSolAt.hasDerivAt_y {μ b N : ℝ} {y x : ℝ → ℝ} {t : ℝ}
    (h : IsCoupledNLQMSolAt μ b N y x t) :
    HasDerivAt y (μ * (N ^ 2 - y t ^ 2) + 4 * b * x t) t := by exact h.1

/-- Extract the derivative relation for `x` from `IsCoupledNLQMSolAt`. -/
theorem IsCoupledNLQMSolAt.hasDerivAt_x {μ b N : ℝ} {y x : ℝ → ℝ} {t : ℝ}
    (h : IsCoupledNLQMSolAt μ b N y x t) :
    HasDerivAt x (-2 * (b + μ) * y t * x t) t := by exact h.2

/-- Global coupled NLQM differential equations (eqs. (9)–(10), `\label{nlqm8}`–`\label{nlqm9}`) on
`ℝ`. -/
def IsCoupledNLQMSol (μ b N : ℝ) (y x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, IsCoupledNLQMSolAt μ b N y x t

/-- Definitional formula for `IsCoupledNLQMSol`. -/
theorem isCoupledNLQMSol_def (μ b N : ℝ) (y x : ℝ → ℝ) :
    IsCoupledNLQMSol μ b N y x = ∀ t : ℝ, IsCoupledNLQMSolAt μ b N y x t := by rfl

@[simp]
theorem isCoupledNLQMSol_iff (μ b N : ℝ) (y x : ℝ → ℝ) :
    IsCoupledNLQMSol μ b N y x ↔ ∀ t : ℝ, IsCoupledNLQMSolAt μ b N y x t := by rfl

/-- Pointwise specialization of `IsCoupledNLQMSol`. -/
theorem IsCoupledNLQMSol.at {μ b N : ℝ} {y x : ℝ → ℝ}
    (h : IsCoupledNLQMSol μ b N y x) (t : ℝ) : IsCoupledNLQMSolAt μ b N y x t := by exact h t

/-- Extract the derivative relation for `y` from `IsCoupledNLQMSol`. -/
theorem IsCoupledNLQMSol.hasDerivAt_y {μ b N : ℝ} {y x : ℝ → ℝ}
    (h : IsCoupledNLQMSol μ b N y x) (t : ℝ) :
    HasDerivAt y (μ * (N ^ 2 - y t ^ 2) + 4 * b * x t) t := by exact (h t).1

/-- Extract the derivative relation for `x` from `IsCoupledNLQMSol`. -/
theorem IsCoupledNLQMSol.hasDerivAt_x {μ b N : ℝ} {y x : ℝ → ℝ}
    (h : IsCoupledNLQMSol μ b N y x) (t : ℝ) :
    HasDerivAt x (-2 * (b + μ) * y t * x t) t := by exact (h t).2

/-- Pointwise second-order Liénard ODE (eq. (19)) for `(y, y')` at `t`. -/
def IsLienardODE11At (μ b N : ℝ) (y y' : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt y (y' t) t ∧
    HasDerivAt y'
      (-(2 * (2 * μ + b) * y t * y' t + 2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2))) t

/-- Definitional formula for `IsLienardODE11At`. -/
theorem isLienardODE11At_def (μ b N : ℝ) (y y' : ℝ → ℝ) (t : ℝ) :
    IsLienardODE11At μ b N y y' t =
      (HasDerivAt y (y' t) t ∧
        HasDerivAt y'
          (-(2 * (2 * μ + b) * y t * y' t + 2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2))) t) := by
  rfl

@[simp]
theorem isLienardODE11At_iff (μ b N : ℝ) (y y' : ℝ → ℝ) (t : ℝ) :
    IsLienardODE11At μ b N y y' t ↔
      HasDerivAt y (y' t) t ∧
        HasDerivAt y'
          (-(2 * (2 * μ + b) * y t * y' t + 2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2))) t := by
  rfl

/-- Extract the first-derivative relation `HasDerivAt y (y' t) t` from `IsLienardODE11At`. -/
theorem IsLienardODE11At.hasDerivAt {μ b N : ℝ} {y y' : ℝ → ℝ} {t : ℝ}
    (h : IsLienardODE11At μ b N y y' t) : HasDerivAt y (y' t) t := by exact h.1

/-- Extract the second-derivative relation from `IsLienardODE11At`. -/
theorem IsLienardODE11At.hasDerivAt_deriv {μ b N : ℝ} {y y' : ℝ → ℝ} {t : ℝ}
    (h : IsLienardODE11At μ b N y y' t) :
    HasDerivAt y'
      (-(2 * (2 * μ + b) * y t * y' t + 2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2))) t := by
  exact h.2

/-- Equation `y' t = deriv y t` implied by `IsLienardODE11At`. -/
theorem IsLienardODE11At.deriv_eq {μ b N : ℝ} {y y' : ℝ → ℝ} {t : ℝ}
    (h : IsLienardODE11At μ b N y y' t) : y' t = deriv y t := by
  exact h.1.deriv.symm

/-- Scalar residual identity for `IsLienardODE11At`. -/
theorem IsLienardODE11At.eq_zero {μ b N : ℝ} {y y' : ℝ → ℝ} {t : ℝ}
    (h : IsLienardODE11At μ b N y y' t) :
    deriv y' t + 2 * (2 * μ + b) * y t * y' t +
      2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2) = 0 := by
  rw [h.hasDerivAt_deriv.deriv]
  ring

/-- Global second-order Liénard ODE (eq. (19)) on `ℝ`. -/
def IsLienardODE11 (μ b N : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, IsLienardODE11At μ b N y (deriv y) t

/-- Definitional formula for `IsLienardODE11`. -/
theorem isLienardODE11_def (μ b N : ℝ) (y : ℝ → ℝ) :
    IsLienardODE11 μ b N y = ∀ t : ℝ, IsLienardODE11At μ b N y (deriv y) t := by rfl

@[simp]
theorem isLienardODE11_iff (μ b N : ℝ) (y : ℝ → ℝ) :
    IsLienardODE11 μ b N y ↔ ∀ t : ℝ, IsLienardODE11At μ b N y (deriv y) t := by rfl

/-- Pointwise specialization of `IsLienardODE11`. -/
theorem IsLienardODE11.at {μ b N : ℝ} {y : ℝ → ℝ}
    (h : IsLienardODE11 μ b N y) (t : ℝ) : IsLienardODE11At μ b N y (deriv y) t := by exact h t

/-- Extract `HasDerivAt y (deriv y t) t` from `IsLienardODE11`. -/
theorem IsLienardODE11.hasDerivAt {μ b N : ℝ} {y : ℝ → ℝ}
    (h : IsLienardODE11 μ b N y) (t : ℝ) : HasDerivAt y (deriv y t) t := by exact (h t).1

/-- Extract the second-derivative relation from `IsLienardODE11`. -/
theorem IsLienardODE11.hasDerivAt_deriv {μ b N : ℝ} {y : ℝ → ℝ}
    (h : IsLienardODE11 μ b N y) (t : ℝ) :
    HasDerivAt (deriv y)
      (-(2 * (2 * μ + b) * y t * deriv y t + 2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2))) t := by
  exact (h t).2

/-- Scalar residual identity for `IsLienardODE11`. -/
theorem IsLienardODE11.eq_zero {μ b N : ℝ} {y : ℝ → ℝ}
    (h : IsLienardODE11 μ b N y) (t : ℝ) :
    deriv (deriv y) t + 2 * (2 * μ + b) * y t * deriv y t +
      2 * μ * (μ + b) * y t * (y t ^ 2 - N ^ 2) = 0 :=
  (h.at t).eq_zero

/-- Deduce `IsLienardODE11` from a global pointwise `IsLienardODE11At` witness `y'`. -/
theorem isLienardODE11_of_forall_at {μ b N : ℝ} {y y' : ℝ → ℝ}
    (h : ∀ t : ℝ, IsLienardODE11At μ b N y y' t) : IsLienardODE11 μ b N y := by
  have hy' : y' = deriv y := funext fun s ↦ (h s).deriv_eq
  intro t
  simpa [hy'] using h t

/-- Pointwise second-order Levinson-Smith ODE (eq. (18)) at `t`, guarding
`b + μ ≠ 0` and `x t ≠ 0`. -/
def IsLevinsonSmithODE12At (μ b N : ℝ) (x x' : ℝ → ℝ) (t : ℝ) : Prop :=
  b + μ ≠ 0 ∧ x t ≠ 0 ∧ HasDerivAt x (x' t) t ∧
    HasDerivAt x'
      ((2 * b + 3 * μ) / (2 * (b + μ)) * (x' t ^ 2 / x t) -
        (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2)) t

/-- Definitional formula for `IsLevinsonSmithODE12At`. -/
theorem isLevinsonSmithODE12At_def (μ b N : ℝ) (x x' : ℝ → ℝ) (t : ℝ) :
    IsLevinsonSmithODE12At μ b N x x' t =
      (b + μ ≠ 0 ∧ x t ≠ 0 ∧ HasDerivAt x (x' t) t ∧
        HasDerivAt x'
          ((2 * b + 3 * μ) / (2 * (b + μ)) * (x' t ^ 2 / x t) -
            (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2)) t) := by rfl

@[simp]
theorem isLevinsonSmithODE12At_iff (μ b N : ℝ) (x x' : ℝ → ℝ) (t : ℝ) :
    IsLevinsonSmithODE12At μ b N x x' t ↔
      b + μ ≠ 0 ∧ x t ≠ 0 ∧ HasDerivAt x (x' t) t ∧
        HasDerivAt x'
          ((2 * b + 3 * μ) / (2 * (b + μ)) * (x' t ^ 2 / x t) -
            (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2)) t := by rfl

/-- Extract `b + μ ≠ 0` from `IsLevinsonSmithODE12At`. -/
theorem IsLevinsonSmithODE12At.add_ne_zero {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) : b + μ ≠ 0 := by exact h.1

/-- Extract `x t ≠ 0` from `IsLevinsonSmithODE12At`. -/
theorem IsLevinsonSmithODE12At.x_ne_zero {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) : x t ≠ 0 := by exact h.2.1

/-- Extract `HasDerivAt x (x' t) t` from `IsLevinsonSmithODE12At`. -/
theorem IsLevinsonSmithODE12At.hasDerivAt {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) : HasDerivAt x (x' t) t := by exact h.2.2.1

/-- Extract the second-derivative relation from `IsLevinsonSmithODE12At`. -/
theorem IsLevinsonSmithODE12At.hasDerivAt_deriv {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) :
    HasDerivAt x'
      ((2 * b + 3 * μ) / (2 * (b + μ)) * (x' t ^ 2 / x t) -
        (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2)) t := by exact h.2.2.2

/-- Equation `x' t = deriv x t` implied by `IsLevinsonSmithODE12At`. -/
theorem IsLevinsonSmithODE12At.deriv_eq {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) : x' t = deriv x t := by
  exact h.2.2.1.deriv.symm

/-- Scalar residual identity for `IsLevinsonSmithODE12At`. -/
theorem IsLevinsonSmithODE12At.eq_zero {μ b N : ℝ} {x x' : ℝ → ℝ} {t : ℝ}
    (h : IsLevinsonSmithODE12At μ b N x x' t) :
    deriv x' t - (2 * b + 3 * μ) / (2 * (b + μ)) * (x' t ^ 2 / x t) +
      (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2) = 0 := by
  rw [h.hasDerivAt_deriv.deriv]
  ring

/-- Global second-order Levinson-Smith ODE (eq. (18)) on `ℝ`. -/
def IsLevinsonSmithODE12 (μ b N : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, IsLevinsonSmithODE12At μ b N x (deriv x) t

/-- Definitional formula for `IsLevinsonSmithODE12`. -/
theorem isLevinsonSmithODE12_def (μ b N : ℝ) (x : ℝ → ℝ) :
    IsLevinsonSmithODE12 μ b N x = ∀ t : ℝ, IsLevinsonSmithODE12At μ b N x (deriv x) t := by rfl

@[simp]
theorem isLevinsonSmithODE12_iff (μ b N : ℝ) (x : ℝ → ℝ) :
    IsLevinsonSmithODE12 μ b N x ↔ ∀ t : ℝ, IsLevinsonSmithODE12At μ b N x (deriv x) t := by rfl

/-- Pointwise specialization of `IsLevinsonSmithODE12`. -/
theorem IsLevinsonSmithODE12.at {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) (t : ℝ) :
    IsLevinsonSmithODE12At μ b N x (deriv x) t := by exact h t

/-- Extract `b + μ ≠ 0` from `IsLevinsonSmithODE12` (evaluating at `t = 0`). -/
theorem IsLevinsonSmithODE12.add_ne_zero {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) : b + μ ≠ 0 := by exact (h 0).1

/-- Extract `x t ≠ 0` from `IsLevinsonSmithODE12`. -/
theorem IsLevinsonSmithODE12.x_ne_zero {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) (t : ℝ) : x t ≠ 0 := by exact (h t).2.1

/-- Extract `HasDerivAt x (deriv x t) t` from `IsLevinsonSmithODE12`. -/
theorem IsLevinsonSmithODE12.hasDerivAt {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) (t : ℝ) :
    HasDerivAt x (deriv x t) t := by exact (h t).2.2.1

/-- Extract the second-derivative relation from `IsLevinsonSmithODE12`. -/
theorem IsLevinsonSmithODE12.hasDerivAt_deriv {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) (t : ℝ) :
    HasDerivAt (deriv x)
      ((2 * b + 3 * μ) / (2 * (b + μ)) * (deriv x t ^ 2 / x t) -
        (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2)) t := by exact (h t).2.2.2

/-- Scalar residual identity for `IsLevinsonSmithODE12`. -/
theorem IsLevinsonSmithODE12.eq_zero {μ b N : ℝ} {x : ℝ → ℝ}
    (h : IsLevinsonSmithODE12 μ b N x) (t : ℝ) :
    deriv (deriv x) t - (2 * b + 3 * μ) / (2 * (b + μ)) * (deriv x t ^ 2 / x t) +
      (μ + b) * (2 * μ * N ^ 2 * x t + 8 * b * x t ^ 2) = 0 :=
  (h.at t).eq_zero

/-- Deduce `IsLevinsonSmithODE12` from a global pointwise
`IsLevinsonSmithODE12At` witness `x'`. -/
theorem isLevinsonSmithODE12_of_forall_at {μ b N : ℝ} {x x' : ℝ → ℝ}
    (h : ∀ t : ℝ, IsLevinsonSmithODE12At μ b N x x' t) : IsLevinsonSmithODE12 μ b N x := by
  have hx' : x' = deriv x := funext fun s ↦ (h s).deriv_eq
  intro t
  simpa [hx'] using h t

end SharedODEs

section GeneralizedNLQM

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Anti-Hermitian interaction matrix `T` from eq. (7) (`\label{nlqm6}`, `main.tex:122`). -/
def interactionMatrixT (μ lam : ℝ) (φ ψ : ℋ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then I * (μ : ℂ) * ⟪φ, φ⟫_ℂ else (lam : ℂ) * ⟪φ, ψ⟫_ℂ)
    else (if j = 0 then -(lam : ℂ) * ⟪ψ, φ⟫_ℂ else -I * (μ : ℂ) * ⟪ψ, ψ⟫_ℂ)

/-- Definitional formula for `interactionMatrixT`. -/
theorem interactionMatrixT_def (μ lam : ℝ) (φ ψ : ℋ) :
    interactionMatrixT μ lam φ ψ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then I * (μ : ℂ) * ⟪φ, φ⟫_ℂ else (lam : ℂ) * ⟪φ, ψ⟫_ℂ)
        else (if j = 0 then -(lam : ℂ) * ⟪ψ, φ⟫_ℂ else -I * (μ : ℂ) * ⟪ψ, ψ⟫_ℂ) := by rfl

@[simp]
theorem interactionMatrixT_apply (μ lam : ℝ) (φ ψ : ℋ) (i j : Fin 2) :
    interactionMatrixT μ lam φ ψ i j =
      if i = 0 then (if j = 0 then I * (μ : ℂ) * ⟪φ, φ⟫_ℂ else (lam : ℂ) * ⟪φ, ψ⟫_ℂ)
      else (if j = 0 then -(lam : ℂ) * ⟪ψ, φ⟫_ℂ else -I * (μ : ℂ) * ⟪ψ, ψ⟫_ℂ) := by rfl

/-- `interactionMatrixT` is anti-Hermitian: `Tᴴ = -T`. -/
theorem interactionMatrixT_antiHermitian (μ lam : ℝ) (φ ψ : ℋ) :
    (interactionMatrixT μ lam φ ψ)ᴴ = -(interactionMatrixT μ lam φ ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inner_conj_symm]

/-- Hermitian interaction matrix `S_tilde` from eq. (8) (`\label{nlqm7}`, `main.tex:128`). -/
def interactionMatrixSTilde (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ) (φ ψ : ℋ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then (α₁ : ℂ) * ⟪ψ, ψ⟫_ℂ + (α₂ : ℂ) * ⟪φ, φ⟫_ℂ else g * ⟪φ, ψ⟫_ℂ)
    else
      (if j = 0 then starRingEnd ℂ g * ⟪ψ, φ⟫_ℂ
       else (β₁ : ℂ) * ⟪ψ, ψ⟫_ℂ + (β₂ : ℂ) * ⟪φ, φ⟫_ℂ)

/-- Definitional formula for `interactionMatrixSTilde`. -/
theorem interactionMatrixSTilde_def (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ) (φ ψ : ℋ) :
    interactionMatrixSTilde α₁ α₂ β₁ β₂ g φ ψ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then (α₁ : ℂ) * ⟪ψ, ψ⟫_ℂ + (α₂ : ℂ) * ⟪φ, φ⟫_ℂ else g * ⟪φ, ψ⟫_ℂ)
        else
          (if j = 0 then starRingEnd ℂ g * ⟪ψ, φ⟫_ℂ
           else (β₁ : ℂ) * ⟪ψ, ψ⟫_ℂ + (β₂ : ℂ) * ⟪φ, φ⟫_ℂ) := by rfl

@[simp]
theorem interactionMatrixSTilde_apply (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ) (φ ψ : ℋ) (i j : Fin 2) :
    interactionMatrixSTilde α₁ α₂ β₁ β₂ g φ ψ i j =
      if i = 0 then
        (if j = 0 then (α₁ : ℂ) * ⟪ψ, ψ⟫_ℂ + (α₂ : ℂ) * ⟪φ, φ⟫_ℂ else g * ⟪φ, ψ⟫_ℂ)
      else
        (if j = 0 then starRingEnd ℂ g * ⟪ψ, φ⟫_ℂ
         else (β₁ : ℂ) * ⟪ψ, ψ⟫_ℂ + (β₂ : ℂ) * ⟪φ, φ⟫_ℂ) := by rfl

/-- `interactionMatrixSTilde` is Hermitian. -/
theorem interactionMatrixSTilde_isHermitian (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ) (φ ψ : ℋ) :
    (interactionMatrixSTilde α₁ α₂ β₁ β₂ g φ ψ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inner_conj_symm]

/-- Generalized two-state NLQM equation `i ∂_t Ψ = (H + S_tilde + T) Ψ`. -/
def IsGeneralizedNLQMSol (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ)
    (μ lam : ℝ) (ψ φ : ℝ → ℋ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ twoStateVec (ψ s) (φ s))
      (-I • (fun i ↦ H t (twoStateVec (ψ t) (φ t) i) +
        stateMatrixAction
          (interactionMatrixSTilde α₁ α₂ β₁ β₂ g (φ t) (ψ t) +
            interactionMatrixT μ lam (φ t) (ψ t))
          (twoStateVec (ψ t) (φ t)) i)) t

/-- Definitional formula for `IsGeneralizedNLQMSol`. -/
theorem isGeneralizedNLQMSol_def (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ)
    (μ lam : ℝ) (ψ φ : ℝ → ℋ) :
    IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ =
      (∀ t : ℝ,
        HasDerivAt (fun s ↦ twoStateVec (ψ s) (φ s))
          (-I • (fun i ↦ H t (twoStateVec (ψ t) (φ t) i) +
            stateMatrixAction
              (interactionMatrixSTilde α₁ α₂ β₁ β₂ g (φ t) (ψ t) +
                interactionMatrixT μ lam (φ t) (ψ t))
              (twoStateVec (ψ t) (φ t)) i)) t) := by rfl

@[simp]
theorem isGeneralizedNLQMSol_iff (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ)
    (μ lam : ℝ) (ψ φ : ℝ → ℋ) :
    IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ twoStateVec (ψ s) (φ s))
          (-I • (fun i ↦ H t (twoStateVec (ψ t) (φ t) i) +
            stateMatrixAction
              (interactionMatrixSTilde α₁ α₂ β₁ β₂ g (φ t) (ψ t) +
                interactionMatrixT μ lam (φ t) (ψ t))
              (twoStateVec (ψ t) (φ t)) i)) t := by rfl

/-- Componentwise formulation of `IsGeneralizedNLQMSol`. -/
theorem isGeneralizedNLQMSol_iff_components (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (α₁ α₂ β₁ β₂ : ℝ)
    (g : ℂ) (μ lam : ℝ) (ψ φ : ℝ → ℋ) :
    IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ ↔
      ∀ t : ℝ,
        HasDerivAt ψ
          (-I • (H t (ψ t) +
            ((α₁ : ℂ) * ⟪ψ t, ψ t⟫_ℂ +
              ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪φ t, φ t⟫_ℂ) • ψ t +
            ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ) • φ t)) t ∧
        HasDerivAt φ
          (-I • (H t (φ t) +
            ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ) • ψ t +
            (((β₁ : ℂ) - I * (μ : ℂ)) * ⟪ψ t, ψ t⟫_ℂ +
              (β₂ : ℂ) * ⟪φ t, φ t⟫_ℂ) • φ t)) t := by
  rw [isGeneralizedNLQMSol_iff]
  refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Pi.smul_apply, twoStateVec_apply, stateMatrixAction_apply, Fin.sum_univ_two,
    Matrix.add_apply, interactionMatrixSTilde_apply, interactionMatrixT_apply, h10, ↓reduceIte]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨?_, ?_⟩
  · convert h0 using 2; module
  · convert h1 using 2; module
  · convert h0 using 2; module
  · convert h1 using 2; module

/-- Extract the derivative relation for `ψ` from `IsGeneralizedNLQMSol`. -/
theorem IsGeneralizedNLQMSol.hasDerivAt_psi {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    {α₁ α₂ β₁ β₂ : ℝ} {g : ℂ} {μ lam : ℝ} {ψ φ : ℝ → ℋ}
    (h : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) (t : ℝ) :
    HasDerivAt ψ
      (-I • (H t (ψ t) +
        ((α₁ : ℂ) * ⟪ψ t, ψ t⟫_ℂ + ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪φ t, φ t⟫_ℂ) • ψ t +
        ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ) • φ t)) t :=
  ((isGeneralizedNLQMSol_iff_components H α₁ α₂ β₁ β₂ g μ lam ψ φ).mp h t).1

/-- Extract the derivative relation for `φ` from `IsGeneralizedNLQMSol`. -/
theorem IsGeneralizedNLQMSol.hasDerivAt_phi {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    {α₁ α₂ β₁ β₂ : ℝ} {g : ℂ} {μ lam : ℝ} {ψ φ : ℝ → ℋ}
    (h : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) (t : ℝ) :
    HasDerivAt φ
      (-I • (H t (φ t) +
        ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ) • ψ t +
        (((β₁ : ℂ) - I * (μ : ℂ)) * ⟪ψ t, ψ t⟫_ℂ + (β₂ : ℂ) * ⟪φ t, φ t⟫_ℂ) • φ t)) t :=
  ((isGeneralizedNLQMSol_iff_components H α₁ α₂ β₁ β₂ g μ lam ψ φ).mp h t).2

/-- `IsTwoStateNLQMSol` is the `(α₁, α₂, β₁, β₂, μ, λ) = 0` specialization of
`IsGeneralizedNLQMSol`. -/
theorem isTwoStateNLQMSol_iff_generalized (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (g : ℂ) (ψ φ : ℝ → ℋ) :
    IsTwoStateNLQMSol H g ψ φ ↔ IsGeneralizedNLQMSol H 0 0 0 0 g 0 0 ψ φ := by
  rw [isTwoStateNLQMSol_iff, isGeneralizedNLQMSol_iff_components]
  simp

private lemma complex_neg_I_smul_inner_re {x y : ℋ} :
    (⟪x, -I • y⟫_ℂ).re = (⟪x, y⟫_ℂ).im := by
  simp [inner_smul_right, Complex.mul_re]

private lemma generalizedNLQM_norm_sq_derivs {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    (hH : ∀ t, (H t).IsSymmetric) {α₁ α₂ β₁ β₂ : ℝ} {g : ℂ} {μ lam : ℝ} {ψ φ : ℝ → ℋ}
    (hsol : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖ψ s‖ ^ 2)
        (2 * μ * ‖φ t‖ ^ 2 * ‖ψ t‖ ^ 2 + 2 * g.im * nlqmX ψ φ t) t ∧
      HasDerivAt (fun s ↦ ‖φ s‖ ^ 2)
        (-2 * μ * ‖ψ t‖ ^ 2 * ‖φ t‖ ^ 2 - 2 * g.im * nlqmX ψ φ t) t := by
  have hψ := hasDerivAt_norm_sq_complex (hsol.hasDerivAt_psi t)
  have hφ := hasDerivAt_norm_sq_complex (hsol.hasDerivAt_phi t)
  have hsymm := hH t
  have hxx : ⟪ψ t, ψ t⟫_ℂ = ((‖ψ t‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  have hyy : ⟪φ t, φ t⟫_ℂ = ((‖φ t‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  have hxy : ⟪φ t, ψ t⟫_ℂ * ⟪ψ t, φ t⟫_ℂ = (nlqmX ψ φ t : ℂ) := by
    rw [← inner_conj_symm (ψ t) (φ t), nlqmX_apply, mul_comm, Complex.conj_mul',
      ← Complex.ofReal_pow]
  have hHim_ψ : (⟪ψ t, H t (ψ t)⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, inner_conj_symm, hsymm]
  have hHim_φ : (⟪φ t, H t (φ t)⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, inner_conj_symm, hsymm]
  have hψ_val :
      2 * (⟪ψ t, -I • (H t (ψ t) +
        ((α₁ : ℂ) * ⟪ψ t, ψ t⟫_ℂ + ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪φ t, φ t⟫_ℂ) • ψ t +
        ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ) • φ t)⟫_ℂ).re =
      2 * μ * ‖φ t‖ ^ 2 * ‖ψ t‖ ^ 2 + 2 * g.im * nlqmX ψ φ t := by
    rw [complex_neg_I_smul_inner_re, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, hxx, hyy, mul_assoc (g + (lam : ℂ)), hxy]
    simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hHim_ψ]
    ring
  have hφ_val :
      2 * (⟪φ t, -I • (H t (φ t) +
        ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ) • ψ t +
        (((β₁ : ℂ) - I * (μ : ℂ)) * ⟪ψ t, ψ t⟫_ℂ + (β₂ : ℂ) * ⟪φ t, φ t⟫_ℂ) • φ t)⟫_ℂ).re =
      -2 * μ * ‖ψ t‖ ^ 2 * ‖φ t‖ ^ 2 - 2 * g.im * nlqmX ψ φ t := by
    rw [complex_neg_I_smul_inner_re, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, hxx, hyy,
      mul_assoc (starRingEnd ℂ g - (lam : ℂ)), mul_comm ⟪ψ t, φ t⟫_ℂ, hxy]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hHim_φ]
    ring
  rw [hψ_val] at hψ
  rw [hφ_val] at hφ
  exact ⟨hψ, hφ⟩

/-- Total norm squared `nlqmN ψ φ` is conserved under `IsGeneralizedNLQMSol` for all 8 real
parameters whenever `H t` is symmetric. -/
theorem generalizedNLQM_norm_conserved {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    (hH : ∀ t, (H t).IsSymmetric) {α₁ α₂ β₁ β₂ : ℝ} {g : ℂ} {μ lam : ℝ} {ψ φ : ℝ → ℋ}
    (hsol : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) (t : ℝ) :
    HasDerivAt (nlqmN ψ φ) 0 t := by
  rcases generalizedNLQM_norm_sq_derivs hH hsol t with ⟨hψ, hφ⟩
  have hsum := hψ.fun_add hφ
  have hzero :
      (2 * μ * ‖φ t‖ ^ 2 * ‖ψ t‖ ^ 2 + 2 * g.im * nlqmX ψ φ t) +
        (-2 * μ * ‖ψ t‖ ^ 2 * ‖φ t‖ ^ 2 - 2 * g.im * nlqmX ψ φ t) = 0 := by ring
  rw [hzero] at hsum
  rw [nlqmN_def]
  exact hsum

/-- Constancy of `nlqmN ψ φ` under `IsGeneralizedNLQMSol`. -/
theorem generalizedNLQM_norm_eq_const {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    (hH : ∀ t, (H t).IsSymmetric) {α₁ α₂ β₁ β₂ : ℝ} {g : ℂ} {μ lam : ℝ} {ψ φ : ℝ → ℋ}
    (hsol : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) (t : ℝ) :
    nlqmN ψ φ t = nlqmN ψ φ 0 := by
  have hd : Differentiable ℝ (nlqmN ψ φ) :=
    fun s ↦ (generalizedNLQM_norm_conserved hH hsol s).differentiableAt
  have h0 : ∀ s, deriv (nlqmN ψ φ) s = 0 :=
    fun s ↦ (generalizedNLQM_norm_conserved hH hsol s).deriv
  exact is_const_of_deriv_eq_zero hd h0 t 0

/-- Derivative of the overlap `nlqmGamma` under `IsGeneralizedNLQMSol`. -/
private lemma generalizedNLQM_gamma_hasDerivAt {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    (hH : ∀ t, (H t).IsSymmetric) {α₁ α₂ β₁ β₂ : ℝ} {g : ℂ} {μ lam : ℝ} {ψ φ : ℝ → ℋ}
    (hsol : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) (t : ℝ) :
    HasDerivAt (nlqmGamma ψ φ)
      ((I * (((β₁ : ℂ) - (α₁ : ℂ)) * (‖ψ t‖ ^ 2 : ℂ) +
        ((β₂ : ℂ) - (α₂ : ℂ)) * (‖φ t‖ ^ 2 : ℂ) -
        (lam : ℂ) * (nlqmN ψ φ t : ℂ)) +
        (I * g - (μ : ℂ)) * (nlqmY ψ φ t : ℂ)) * nlqmGamma ψ φ t) t := by
  have hinner := (hsol.hasDerivAt_phi t).inner ℂ (hsol.hasDerivAt_psi t)
  have hsymm : ⟪H t (φ t), ψ t⟫_ℂ = ⟪φ t, H t (ψ t)⟫_ℂ := hH t (φ t) (ψ t)
  have hxx : ⟪ψ t, ψ t⟫_ℂ = ((‖ψ t‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have hyy : ⟪φ t, φ t⟫_ℂ = ((‖φ t‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have hrhs :
      ⟪φ t, -I • (H t (ψ t) +
        ((α₁ : ℂ) * ⟪ψ t, ψ t⟫_ℂ + ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪φ t, φ t⟫_ℂ) • ψ t +
        ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ) • φ t)⟫_ℂ +
      ⟪-I • (H t (φ t) +
        ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ) • ψ t +
        (((β₁ : ℂ) - I * (μ : ℂ)) * ⟪ψ t, ψ t⟫_ℂ + (β₂ : ℂ) * ⟪φ t, φ t⟫_ℂ) • φ t), ψ t⟫_ℂ =
      (I * (((β₁ : ℂ) - (α₁ : ℂ)) * (‖ψ t‖ ^ 2 : ℂ) +
        ((β₂ : ℂ) - (α₂ : ℂ)) * (‖φ t‖ ^ 2 : ℂ) -
        (lam : ℂ) * (nlqmN ψ φ t : ℂ)) +
        (I * g - (μ : ℂ)) * (nlqmY ψ φ t : ℂ)) * nlqmGamma ψ φ t := by
    simp only [inner_smul_right, inner_smul_left, inner_add_right, inner_add_left,
      map_neg, map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_conj, inner_conj_symm, hsymm, hxx, hyy,
      nlqmGamma_apply, nlqmN_apply, nlqmY_apply]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  rw [hrhs] at hinner
  rw [nlqmGamma_def]
  exact hinner

/-- Reduction of the generalized NLQM system to the coupled `(y, x)` ODE system
for all 8 real parameters (the parameters `α₁, α₂, β₁, β₂, λ` drop out of `(y, x)`). -/
theorem generalizedNLQM_coupled_eqs {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    (hH : ∀ t, (H t).IsSymmetric) {α₁ α₂ β₁ β₂ : ℝ} {g : ℂ} {μ lam : ℝ} {ψ φ : ℝ → ℋ}
    (hsol : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) :
    IsCoupledNLQMSol μ g.im (nlqmN ψ φ 0) (nlqmY ψ φ) (nlqmX ψ φ) := by
  rw [isCoupledNLQMSol_iff]
  intro t
  rw [isCoupledNLQMSolAt_iff]
  rcases generalizedNLQM_norm_sq_derivs hH hsol t with ⟨hψ, hφ⟩
  constructor
  · have hsub := hψ.fun_sub hφ
    have hN : nlqmN ψ φ t = nlqmN ψ φ 0 := generalizedNLQM_norm_eq_const hH hsol t
    have hval :
        (2 * μ * ‖φ t‖ ^ 2 * ‖ψ t‖ ^ 2 + 2 * g.im * nlqmX ψ φ t) -
          (-2 * μ * ‖ψ t‖ ^ 2 * ‖φ t‖ ^ 2 - 2 * g.im * nlqmX ψ φ t) =
        μ * (nlqmN ψ φ 0 ^ 2 - nlqmY ψ φ t ^ 2) + 4 * g.im * nlqmX ψ φ t := by
      rw [← hN, nlqmN_sq_sub_nlqmY_sq]
      ring
    rw [hval] at hsub
    rw [nlqmY_def]
    exact hsub
  · have hγ := generalizedNLQM_gamma_hasDerivAt hH hsol t
    have hx := hasDerivAt_norm_sq_complex_scalar hγ
    have hmul : starRingEnd ℂ (nlqmGamma ψ φ t) * nlqmGamma ψ φ t = (nlqmX ψ φ t : ℂ) := by
      rw [nlqmGamma_apply, nlqmX_apply, Complex.conj_mul', Complex.ofReal_pow]
    set r : ℝ := (β₁ - α₁) * ‖ψ t‖ ^ 2 + (β₂ - α₂) * ‖φ t‖ ^ 2 - lam * nlqmN ψ φ t
    have hr_cast :
        ((β₁ : ℂ) - (α₁ : ℂ)) * (‖ψ t‖ ^ 2 : ℂ) +
          ((β₂ : ℂ) - (α₂ : ℂ)) * (‖φ t‖ ^ 2 : ℂ) -
          (lam : ℂ) * (nlqmN ψ φ t : ℂ) = (r : ℂ) := by
      simp only [r]; push_cast; ring
    have hassoc :
        starRingEnd ℂ (nlqmGamma ψ φ t) *
          ((I * (((β₁ : ℂ) - (α₁ : ℂ)) * (‖ψ t‖ ^ 2 : ℂ) +
            ((β₂ : ℂ) - (α₂ : ℂ)) * (‖φ t‖ ^ 2 : ℂ) -
            (lam : ℂ) * (nlqmN ψ φ t : ℂ)) +
            (I * g - (μ : ℂ)) * (nlqmY ψ φ t : ℂ)) * nlqmGamma ψ φ t) =
        (nlqmX ψ φ t : ℂ) * (I * (r : ℂ) + (I * g - (μ : ℂ)) * (nlqmY ψ φ t : ℂ)) := by
      rw [hr_cast, ← hmul]; ring
    have hre :
        2 * (starRingEnd ℂ (nlqmGamma ψ φ t) *
          ((I * (((β₁ : ℂ) - (α₁ : ℂ)) * (‖ψ t‖ ^ 2 : ℂ) +
            ((β₂ : ℂ) - (α₂ : ℂ)) * (‖φ t‖ ^ 2 : ℂ) -
            (lam : ℂ) * (nlqmN ψ φ t : ℂ)) +
            (I * g - (μ : ℂ)) * (nlqmY ψ φ t : ℂ)) * nlqmGamma ψ φ t)).re =
        -2 * (g.im + μ) * nlqmY ψ φ t * nlqmX ψ φ t := by
      rw [hassoc]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre] at hx
    have hfn : (fun s ↦ ‖nlqmGamma ψ φ s‖ ^ 2) = nlqmX ψ φ := by
      ext s; simp [nlqmGamma_apply, nlqmX_apply]
    rwa [hfn] at hx

/-- Specialization of `generalizedNLQM_coupled_eqs` when `α₁ = α₂ = β₁ = β₂ = λ = 0`. -/
theorem generalizedNLQM_reduction_to_coupled {H : ℝ → (ℋ →ₗ[ℂ] ℋ)}
    (hH : ∀ t, (H t).IsSymmetric) {g : ℂ} {μ : ℝ} {ψ φ : ℝ → ℋ}
    (hsol : IsGeneralizedNLQMSol H 0 0 0 0 g μ 0 ψ φ) :
    IsCoupledNLQMSol μ g.im (nlqmN ψ φ 0) (nlqmY ψ φ) (nlqmX ψ φ) :=
  generalizedNLQM_coupled_eqs hH hsol

/-- Dynamical equations and norm conservation for `IsTwoStateNLQMSol`. -/
theorem twoStateNLQM_dynamical_eqs {H : ℝ → (ℋ →ₗ[ℂ] ℋ)} (hH : ∀ t, (H t).IsSymmetric)
    {g : ℂ} {ψ φ : ℝ → ℋ} (hsol : IsTwoStateNLQMSol H g ψ φ) (t : ℝ) :
    HasDerivAt (nlqmN ψ φ) 0 t ∧
      HasDerivAt (nlqmY ψ φ) (4 * g.im * nlqmX ψ φ t) t ∧
      HasDerivAt (nlqmGamma ψ φ) (I * g * nlqmGamma ψ φ t * (nlqmY ψ φ t : ℂ)) t ∧
      HasDerivAt (nlqmX ψ φ) (-2 * g.im * nlqmY ψ φ t * nlqmX ψ φ t) t := by
  have hgsol := (isTwoStateNLQMSol_iff_generalized H g ψ φ).mp hsol
  have hnorm := generalizedNLQM_norm_conserved hH hgsol t
  have hcpl := (generalizedNLQM_coupled_eqs hH hgsol).at t
  have hγ := generalizedNLQM_gamma_hasDerivAt hH hgsol t
  refine ⟨hnorm, ?_, ?_, ?_⟩
  · simpa using hcpl.hasDerivAt_y
  · convert hγ using 1
    simp; ring
  · simpa using hcpl.hasDerivAt_x

/-- Norm conservation `nlqmN ψ φ t = nlqmN ψ φ 0` for `IsTwoStateNLQMSol`. -/
theorem nlqmN_eq_const {H : ℝ → (ℋ →ₗ[ℂ] ℋ)} (hH : ∀ t, (H t).IsSymmetric)
    {g : ℂ} {ψ φ : ℝ → ℋ} (hsol : IsTwoStateNLQMSol H g ψ φ) (t : ℝ) :
    nlqmN ψ φ t = nlqmN ψ φ 0 :=
  generalizedNLQM_norm_eq_const hH ((isTwoStateNLQMSol_iff_generalized H g ψ φ).mp hsol) t

private lemma conj_mul_exp_I_mul_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (I * (θ : ℂ))) * Complex.exp (I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_add]
  simp

private lemma norm_exp_I_mul_ofReal_eq_one (θ : ℝ) :
    ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
  simp

private lemma isGeneralizedNLQMSol_phase_forward
    (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ) (μ lam θ₁ θ₂ : ℝ)
    {ψ φ : ℝ → ℋ} (hsol : IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) :
    IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam
      (fun t ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ t)
      (fun t ↦ Complex.exp (I * (θ₂ : ℂ)) • φ t) := by
  rw [isGeneralizedNLQMSol_iff_components]
  intro t
  set u₁ : ℂ := Complex.exp (I * (θ₁ : ℂ))
  set u₂ : ℂ := Complex.exp (I * (θ₂ : ℂ))
  have hu₁ : starRingEnd ℂ u₁ * u₁ = 1 := conj_mul_exp_I_mul_ofReal θ₁
  have hu₂ : starRingEnd ℂ u₂ * u₂ = 1 := conj_mul_exp_I_mul_ofReal θ₂
  have hinψ : ⟪u₁ • ψ t, u₁ • ψ t⟫_ℂ = ⟪ψ t, ψ t⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hu₁, one_mul]
  have hinφ : ⟪u₂ • φ t, u₂ • φ t⟫_ℂ = ⟪φ t, φ t⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hu₂, one_mul]
  constructor
  · have hψ := (hsol.hasDerivAt_psi t).const_smul u₁
    have heq :
        u₁ • (-I • (H t (ψ t) +
          ((α₁ : ℂ) * ⟪ψ t, ψ t⟫_ℂ +
            ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪φ t, φ t⟫_ℂ) • ψ t +
          ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ) • φ t)) =
        -I • (H t (u₁ • ψ t) +
          ((α₁ : ℂ) * ⟪u₁ • ψ t, u₁ • ψ t⟫_ℂ +
            ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪u₂ • φ t, u₂ • φ t⟫_ℂ) • (u₁ • ψ t) +
          ((g + (lam : ℂ)) * ⟪u₂ • φ t, u₁ • ψ t⟫_ℂ) • (u₂ • φ t)) := by
      rw [hinψ, hinφ, inner_smul_left, inner_smul_right, map_smul]
      simp only [smul_add, smul_smul]
      have h1 : u₁ * -I = -I * u₁ := by ring
      have h2 :
          u₁ * (-I * ((α₁ : ℂ) * ⟪ψ t, ψ t⟫_ℂ +
            ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪φ t, φ t⟫_ℂ)) =
          -I * (((α₁ : ℂ) * ⟪ψ t, ψ t⟫_ℂ +
            ((α₂ : ℂ) + I * (μ : ℂ)) * ⟪φ t, φ t⟫_ℂ) * u₁) := by ring
      have h3 :
          u₁ * (-I * ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ)) =
          -I * ((g + (lam : ℂ)) * (starRingEnd ℂ u₂ * (u₁ * ⟪φ t, ψ t⟫_ℂ)) * u₂) := by
        calc
          u₁ * (-I * ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ))
            = -I * (u₁ * ((g + (lam : ℂ)) * ⟪φ t, ψ t⟫_ℂ)) * (starRingEnd ℂ u₂ * u₂) := by
              rw [hu₂, mul_one]; ring
          _ = -I * ((g + (lam : ℂ)) * (starRingEnd ℂ u₂ * (u₁ * ⟪φ t, ψ t⟫_ℂ)) * u₂) := by
              ring
      rw [h1, h2, h3]
    rw [heq] at hψ
    exact hψ
  · have hφ := (hsol.hasDerivAt_phi t).const_smul u₂
    have heq :
        u₂ • (-I • (H t (φ t) +
          ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ) • ψ t +
          (((β₁ : ℂ) - I * (μ : ℂ)) * ⟪ψ t, ψ t⟫_ℂ + (β₂ : ℂ) * ⟪φ t, φ t⟫_ℂ) • φ t)) =
        -I • (H t (u₂ • φ t) +
          ((starRingEnd ℂ g - (lam : ℂ)) * ⟪u₁ • ψ t, u₂ • φ t⟫_ℂ) • (u₁ • ψ t) +
          (((β₁ : ℂ) - I * (μ : ℂ)) * ⟪u₁ • ψ t, u₁ • ψ t⟫_ℂ +
            (β₂ : ℂ) * ⟪u₂ • φ t, u₂ • φ t⟫_ℂ) • (u₂ • φ t)) := by
      rw [hinψ, hinφ, inner_smul_left, inner_smul_right, map_smul]
      simp only [smul_add, smul_smul]
      have h1 : u₂ * -I = -I * u₂ := by ring
      have h2 :
          u₂ * (-I * ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ)) =
          -I * ((starRingEnd ℂ g - (lam : ℂ)) *
            (starRingEnd ℂ u₁ * (u₂ * ⟪ψ t, φ t⟫_ℂ)) * u₁) := by
        calc
          u₂ * (-I * ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ))
            = -I * (u₂ * ((starRingEnd ℂ g - (lam : ℂ)) * ⟪ψ t, φ t⟫_ℂ)) *
                (starRingEnd ℂ u₁ * u₁) := by rw [hu₁, mul_one]; ring
          _ = -I * ((starRingEnd ℂ g - (lam : ℂ)) *
                (starRingEnd ℂ u₁ * (u₂ * ⟪ψ t, φ t⟫_ℂ)) * u₁) := by ring
      have h3 :
          u₂ * (-I * (((β₁ : ℂ) - I * (μ : ℂ)) * ⟪ψ t, ψ t⟫_ℂ +
            (β₂ : ℂ) * ⟪φ t, φ t⟫_ℂ)) =
          -I * ((((β₁ : ℂ) - I * (μ : ℂ)) * ⟪ψ t, ψ t⟫_ℂ +
            (β₂ : ℂ) * ⟪φ t, φ t⟫_ℂ) * u₂) := by ring
      rw [h1, h2, h3]
    rw [heq] at hφ
    exact hφ

/-- Phase invariance of `nlqmN`, `nlqmY`, `nlqmX`, matrix diagonals, and `IsGeneralizedNLQMSol`
under `ψ ↦ cexp (I * θ₁) • ψ`, `φ ↦ cexp (I * θ₂) • φ`. -/
theorem generalizedNLQM_phase_invariant
    (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (α₁ α₂ β₁ β₂ : ℝ) (g : ℂ) (μ lam θ₁ θ₂ : ℝ)
    (ψ φ : ℝ → ℋ) :
    (∀ t : ℝ,
      nlqmN (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
        (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) t = nlqmN ψ φ t) ∧
    (∀ t : ℝ,
      nlqmY (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
        (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) t = nlqmY ψ φ t) ∧
    (∀ t : ℝ,
      nlqmX (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
        (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) t = nlqmX ψ φ t) ∧
    (∀ (t : ℝ) (i : Fin 2),
      interactionMatrixSTilde α₁ α₂ β₁ β₂ g
        (Complex.exp (I * (θ₂ : ℂ)) • φ t) (Complex.exp (I * (θ₁ : ℂ)) • ψ t) i i =
        interactionMatrixSTilde α₁ α₂ β₁ β₂ g (φ t) (ψ t) i i ∧
      interactionMatrixT μ lam
        (Complex.exp (I * (θ₂ : ℂ)) • φ t) (Complex.exp (I * (θ₁ : ℂ)) • ψ t) i i =
        interactionMatrixT μ lam (φ t) (ψ t) i i) ∧
    (IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam
      (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
      (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) ↔
      IsGeneralizedNLQMSol H α₁ α₂ β₁ β₂ g μ lam ψ φ) := by
  have hnorm₁ : ‖Complex.exp (I * (θ₁ : ℂ))‖ = 1 := norm_exp_I_mul_ofReal_eq_one θ₁
  have hnorm₂ : ‖Complex.exp (I * (θ₂ : ℂ))‖ = 1 := norm_exp_I_mul_ofReal_eq_one θ₂
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t i ↦ ?_, ?_⟩
  · simp [nlqmN_apply, norm_smul, hnorm₁, hnorm₂]
  · simp [nlqmY_apply, norm_smul, hnorm₁, hnorm₂]
  · simp [nlqmX_apply, inner_smul_left, inner_smul_right, hnorm₁, hnorm₂]
  · fin_cases i <;>
      simp [interactionMatrixSTilde_apply, interactionMatrixT_apply, norm_smul, hnorm₁, hnorm₂]
  · refine ⟨fun h ↦ ?_, isGeneralizedNLQMSol_phase_forward H α₁ α₂ β₁ β₂ g μ lam θ₁ θ₂⟩
    have hback := isGeneralizedNLQMSol_phase_forward H α₁ α₂ β₁ β₂ g μ lam (-θ₁) (-θ₂) h
    have hψb :
        (fun s ↦ Complex.exp (I * ((-θ₁ : ℝ) : ℂ)) •
          (Complex.exp (I * (θ₁ : ℂ)) • ψ s)) = ψ := by
      ext s; rw [smul_smul, ← Complex.exp_add]; simp
    have hφb :
        (fun s ↦ Complex.exp (I * ((-θ₂ : ℝ) : ℂ)) •
          (Complex.exp (I * (θ₂ : ℂ)) • φ s)) = φ := by
      ext s; rw [smul_smul, ← Complex.exp_add]; simp
    rwa [hψb, hφb] at hback

/-- Phase invariance of `nlqmN`, `nlqmY`, `nlqmX`, and `IsTwoStateNLQMSol` under independent
phase shifts `ψ ↦ cexp (I * θ₁) • ψ`, `φ ↦ cexp (I * θ₂) • φ`. -/
theorem twoStateNLQM_phase_invariant
    (H : ℝ → (ℋ →ₗ[ℂ] ℋ)) (g : ℂ) (θ₁ θ₂ : ℝ) (ψ φ : ℝ → ℋ) :
    (∀ t : ℝ,
      nlqmN (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
        (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) t = nlqmN ψ φ t) ∧
    (∀ t : ℝ,
      nlqmY (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
        (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) t = nlqmY ψ φ t) ∧
    (∀ t : ℝ,
      nlqmX (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
        (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) t = nlqmX ψ φ t) ∧
    (IsTwoStateNLQMSol H g
      (fun s ↦ Complex.exp (I * (θ₁ : ℂ)) • ψ s)
      (fun s ↦ Complex.exp (I * (θ₂ : ℂ)) • φ s) ↔ IsTwoStateNLQMSol H g ψ φ) := by
  have hgen := generalizedNLQM_phase_invariant H 0 0 0 0 g 0 0 θ₁ θ₂ ψ φ
  refine ⟨hgen.1, hgen.2.1, hgen.2.2.1, ?_⟩
  simpa only [← isTwoStateNLQMSol_iff_generalized] using hgen.2.2.2.2

end GeneralizedNLQM

section Witness

/-- First state component of the concrete non-degenerate two-state NLQM witness on `ℂ`. -/
def twoStateWitnessPsi (t : ℝ) : ℂ :=
  ((Real.sqrt (1 + Real.exp (-2 * t)))⁻¹ : ℂ)

/-- Definitional formula for `twoStateWitnessPsi`. -/
theorem twoStateWitnessPsi_def :
    twoStateWitnessPsi = fun t : ℝ ↦ ((Real.sqrt (1 + Real.exp (-2 * t)))⁻¹ : ℂ) := by rfl

@[simp]
theorem twoStateWitnessPsi_apply (t : ℝ) :
    twoStateWitnessPsi t = ((Real.sqrt (1 + Real.exp (-2 * t)))⁻¹ : ℂ) := by rfl

/-- Second state component of the concrete non-degenerate two-state NLQM witness on `ℂ`. -/
def twoStateWitnessPhi (t : ℝ) : ℂ :=
  ((Real.sqrt (1 + Real.exp (2 * t)))⁻¹ : ℂ)

/-- Definitional formula for `twoStateWitnessPhi`. -/
theorem twoStateWitnessPhi_def :
    twoStateWitnessPhi = fun t : ℝ ↦ ((Real.sqrt (1 + Real.exp (2 * t)))⁻¹ : ℂ) := by rfl

@[simp]
theorem twoStateWitnessPhi_apply (t : ℝ) :
    twoStateWitnessPhi t = ((Real.sqrt (1 + Real.exp (2 * t)))⁻¹ : ℂ) := by rfl

private lemma hasDerivAt_inv_sqrt_one_add_exp (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 + Real.exp (a * s)))⁻¹)
      (-(a * Real.exp (a * t) / (2 * Real.sqrt (1 + Real.exp (a * t)))) /
        Real.sqrt (1 + Real.exp (a * t)) ^ 2) t := by
  have hpos : 0 < 1 + Real.exp (a * t) := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (a * s)) (a * Real.exp (a * t)) t := by
    simpa [mul_comm] using ((Real.hasDerivAt_exp (a * t)).comp t hlin).const_add 1
  exact (hd.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'

private lemma twoStateWitness_exp_identities (t : ℝ) :
    (1 + Real.exp (-2 * t))⁻¹ = Real.exp (2 * t) * (1 + Real.exp (2 * t))⁻¹ ∧
    (1 + Real.exp (2 * t))⁻¹ = Real.exp (-2 * t) * (1 + Real.exp (-2 * t))⁻¹ := by
  have h1 : 1 + Real.exp (-2 * t) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (2 * t) ≠ 0 := by positivity
  have hexp : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  constructor
  · field_simp
    rw [add_mul, hexp]
    ring
  · field_simp
    rw [add_mul, mul_comm (Real.exp (2 * t)) (Real.exp (-(2 * t))), hexp]
    ring

private lemma twoStateWitness_hasDerivAt_psi (t : ℝ) :
    HasDerivAt twoStateWitnessPsi
      (twoStateWitnessPhi t * twoStateWitnessPhi t * twoStateWitnessPsi t) t := by
  have hu_pos : 0 < 1 + Real.exp (-2 * t) := by positivity
  have hv_pos : 0 < 1 + Real.exp (2 * t) := by positivity
  have hc : HasDerivAt twoStateWitnessPsi
      ((-(-2 * Real.exp (-2 * t) / (2 * Real.sqrt (1 + Real.exp (-2 * t)))) /
        Real.sqrt (1 + Real.exp (-2 * t)) ^ 2 : ℝ) : ℂ) t := by
    rw [twoStateWitnessPsi_def]
    simpa only [Complex.ofReal_inv] using (hasDerivAt_inv_sqrt_one_add_exp (-2) t).ofReal_comp
  have hr :
      ((-(-2 * Real.exp (-2 * t) / (2 * Real.sqrt (1 + Real.exp (-2 * t)))) /
          Real.sqrt (1 + Real.exp (-2 * t)) ^ 2 : ℝ) : ℂ) =
        twoStateWitnessPhi t * twoStateWitnessPhi t * twoStateWitnessPsi t := by
    simp only [twoStateWitnessPsi_apply, twoStateWitnessPhi_apply, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul]
    congr 1
    have hsq_u : Real.sqrt (1 + Real.exp (-2 * t)) ^ 2 = 1 + Real.exp (-2 * t) :=
      Real.sq_sqrt hu_pos.le
    have hsq_v : (Real.sqrt (1 + Real.exp (2 * t)))⁻¹ *
        (Real.sqrt (1 + Real.exp (2 * t)))⁻¹ = (1 + Real.exp (2 * t))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hv_pos.le]
    rw [hsq_u, hsq_v, (twoStateWitness_exp_identities t).2]
    have hsu : Real.sqrt (1 + Real.exp (-2 * t)) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hu0 : 1 + Real.exp (-2 * t) ≠ 0 := hu_pos.ne'
    field_simp
  rwa [hr] at hc

private lemma twoStateWitness_hasDerivAt_phi (t : ℝ) :
    HasDerivAt twoStateWitnessPhi
      (-(twoStateWitnessPsi t * twoStateWitnessPsi t) * twoStateWitnessPhi t) t := by
  have hu_pos : 0 < 1 + Real.exp (-2 * t) := by positivity
  have hv_pos : 0 < 1 + Real.exp (2 * t) := by positivity
  have hc : HasDerivAt twoStateWitnessPhi
      ((-(2 * Real.exp (2 * t) / (2 * Real.sqrt (1 + Real.exp (2 * t)))) /
        Real.sqrt (1 + Real.exp (2 * t)) ^ 2 : ℝ) : ℂ) t := by
    rw [twoStateWitnessPhi_def]
    simpa only [Complex.ofReal_inv] using (hasDerivAt_inv_sqrt_one_add_exp 2 t).ofReal_comp
  have hr :
      ((-(2 * Real.exp (2 * t) / (2 * Real.sqrt (1 + Real.exp (2 * t)))) /
          Real.sqrt (1 + Real.exp (2 * t)) ^ 2 : ℝ) : ℂ) =
        -(twoStateWitnessPsi t * twoStateWitnessPsi t) * twoStateWitnessPhi t := by
    simp only [twoStateWitnessPsi_apply, twoStateWitnessPhi_apply, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 1
    have hsq_v : Real.sqrt (1 + Real.exp (2 * t)) ^ 2 = 1 + Real.exp (2 * t) :=
      Real.sq_sqrt hv_pos.le
    have hsq_u : (Real.sqrt (1 + Real.exp (-2 * t)))⁻¹ *
        (Real.sqrt (1 + Real.exp (-2 * t)))⁻¹ = (1 + Real.exp (-2 * t))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hu_pos.le]
    rw [hsq_v, hsq_u, (twoStateWitness_exp_identities t).1]
    have hsv : Real.sqrt (1 + Real.exp (2 * t)) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    have hv0 : 1 + Real.exp (2 * t) ≠ 0 := hv_pos.ne'
    field_simp
  rwa [hr] at hc

private lemma twoStateWitness_nlqmN (t : ℝ) :
    nlqmN twoStateWitnessPsi twoStateWitnessPhi t = 1 := by
  have hu_pos : 0 < 1 + Real.exp (-2 * t) := by positivity
  have hv_pos : 0 < 1 + Real.exp (2 * t) := by positivity
  have hψ_sq : ‖twoStateWitnessPsi t‖ ^ 2 = (1 + Real.exp (-2 * t))⁻¹ := by
    rw [twoStateWitnessPsi_apply, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt hu_pos.le]
  have hφ_sq : ‖twoStateWitnessPhi t‖ ^ 2 = (1 + Real.exp (2 * t))⁻¹ := by
    rw [twoStateWitnessPhi_apply, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt hv_pos.le]
  rw [nlqmN_apply, hψ_sq, hφ_sq, (twoStateWitness_exp_identities t).2]
  have hu0 : 1 + Real.exp (-2 * t) ≠ 0 := hu_pos.ne'
  field_simp

private lemma twoStateWitness_nlqmX_pos (t : ℝ) :
    0 < nlqmX twoStateWitnessPsi twoStateWitnessPhi t := by
  have hu_pos : 0 < 1 + Real.exp (-2 * t) := by positivity
  have hv_pos : 0 < 1 + Real.exp (2 * t) := by positivity
  simp only [nlqmX_apply, twoStateWitnessPsi_apply, twoStateWitnessPhi_apply,
    RCLike.inner_apply', ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hpos : 0 < ‖(((Real.sqrt (1 + Real.exp (2 * t)))⁻¹ *
      (Real.sqrt (1 + Real.exp (-2 * t)))⁻¹ : ℝ) : ℂ)‖ := by
    rw [norm_pos_iff, Complex.ofReal_ne_zero]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hv_pos).ne')
      (inv_ne_zero (Real.sqrt_pos.mpr hu_pos).ne')
  simpa [Complex.ofReal_mul] using sq_pos_of_pos hpos

/-- Non-degenerate Hilbert space witness on `ℋ = ℂ` with `H = 0`, `g = I`, `N = 1`, and
`x(t) > 0` for all `t : ℝ`. -/
theorem twoStateNLQM_witness :
    IsTwoStateNLQMSol (0 : ℝ → (ℂ →ₗ[ℂ] ℂ)) I twoStateWitnessPsi twoStateWitnessPhi ∧
      (∀ t : ℝ, nlqmN twoStateWitnessPsi twoStateWitnessPhi t = 1) ∧
      (∀ t : ℝ, 0 < nlqmX twoStateWitnessPsi twoStateWitnessPhi t) := by
  refine ⟨?_, twoStateWitness_nlqmN, twoStateWitness_nlqmX_pos⟩
  rw [isTwoStateNLQMSol_iff]
  intro t
  constructor
  · convert twoStateWitness_hasDerivAt_psi t using 1
    simp only [Pi.zero_apply, LinearMap.zero_apply, zero_add, smul_eq_mul,
      twoStateWitnessPsi_apply, twoStateWitnessPhi_apply, RCLike.inner_apply',
      ← Complex.ofReal_inv, Complex.conj_ofReal]
    ring_nf
    simp only [I_sq]
    ring
  · convert twoStateWitness_hasDerivAt_phi t using 1
    simp only [Pi.zero_apply, LinearMap.zero_apply, zero_add, smul_eq_mul,
      twoStateWitnessPsi_apply, twoStateWitnessPhi_apply, RCLike.inner_apply',
      ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    simp only [I_sq]
    ring

/-- Non-degenerate Hilbert space witness on `ℋ = ℂ` for `IsGeneralizedNLQMSol` with
`H = 0`, `α₁ = 0`, `α₂ = -1`, `β₁ = 1`, `β₂ = 0`, `g = I / 2`, `μ = 1 / 2`, `λ = 1`,
`N = 1`, and `x(t) > 0` for all `t : ℝ`. -/
theorem generalizedNLQM_witness :
    IsGeneralizedNLQMSol (0 : ℝ → (ℂ →ₗ[ℂ] ℂ)) 0 (-1) 1 0 (I / 2) (1 / 2) 1
      twoStateWitnessPsi twoStateWitnessPhi ∧
      (∀ t : ℝ, nlqmN twoStateWitnessPsi twoStateWitnessPhi t = 1) ∧
      (∀ t : ℝ, 0 < nlqmX twoStateWitnessPsi twoStateWitnessPhi t) := by
  refine ⟨?_, twoStateWitness_nlqmN, twoStateWitness_nlqmX_pos⟩
  rw [isGeneralizedNLQMSol_iff_components]
  intro t
  constructor
  · convert twoStateWitness_hasDerivAt_psi t using 1
    simp only [Pi.zero_apply, LinearMap.zero_apply, zero_add, smul_eq_mul,
      twoStateWitnessPsi_apply, twoStateWitnessPhi_apply, RCLike.inner_apply',
      ← Complex.ofReal_inv, Complex.conj_ofReal]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  · convert twoStateWitness_hasDerivAt_phi t using 1
    simp only [Pi.zero_apply, LinearMap.zero_apply, zero_add, smul_eq_mul,
      twoStateWitnessPsi_apply, twoStateWitnessPhi_apply, RCLike.inner_apply',
      ← Complex.ofReal_inv, Complex.conj_ofReal, map_div₀, map_ofNat, Complex.conj_I]
    push_cast
    ring_nf
    simp only [I_sq]
    ring

end Witness

end Papers.arxiv_2602_04747
