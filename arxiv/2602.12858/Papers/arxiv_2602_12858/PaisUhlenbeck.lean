module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Felski, Andreas Fring, "Conformal
   bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator",
   arXiv:2602.12858 (v1), https://arxiv.org/abs/2602.12858. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2602_12858.Basic

/-!
# Section 2: Conformal Bi-Hamiltonian Structure and Lie Symmetries of the Interacting PU Model

Formalizes Section 2 (`The Pais-Uhlenbeck model with Landau-Ginzburg interaction term`,
Subsections 2.1 and 2.2) of Felski and Fring (`arXiv:2602.12858v1`):

1. **Generalized Euler-Lagrange equation (Eqs. 2-3)**: partial derivatives of
   `lagrangianPUI`, time derivatives along `ContDiff ℝ 4` trajectories, and equivalence of the
   second-order Euler-Lagrange equation with `puFourthOrderResidual = 0`.
2. **Ostrogradsky Legendre transformation (Eqs. 4-7)**: identification of the
   canonical momenta and equality of `hamiltonianPUIOstrogradsky` with `hamiltonianPUI`.
3. **Energy conservation along solutions (Eq. 8)**: vanishing total time derivative of
   `hamiltonianPUI` along solutions of `puFourthOrderResidual = 0`.
4. **Conformal bi-Hamiltonian representation (Section 2.1, Eqs. 9-19)**: Fréchet gradients of
   `hamiltonianPUI` and `hamiltonianPU2`, Hamiltonian flow `v = J₁ · ∇ℋ_PUI`,
   conformal and time-reparametrized second Hamiltonian representations `f(q⃗) J₂ · ∇ℋ₂ = v⃗`
   and `J₂ · ∇ℋ₂ = f(q⃗)⁻¹ v⃗`, skew-symmetry (`IsAlternating`), coordinate
   Jacobi identities, Lie derivative vanishing `ℒ_{X_ℋ} J = 0`, Pfaffian
   and determinant evaluations `Pf(J₁) = -1`, `det(J₁) = 1`, `Pf(J₂) = -1 / (β f)`,
   `det(J₂) = 1 / (β f)²`, non-constancy of `det J₂` along `v⃗`, and conservation of
   `hamiltonianPU2`.
5. **Lie point symmetries (Section 2.2, Eqs. 20-21)**: Fréchet derivatives of `puSymmetryX1` and
   `puSymmetryX2`, Lie bracket commutation `[X₁, X₂] = 0`, and invariance of both Hamiltonians.

## Source correspondence

- `ConformalbiH.tex`: Section 2, lines 125-369.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_12858

/-! ### 1. Generalized Euler-Lagrange equation (Eqs. 2-3) -/

/-- Partial derivative `∂ℒ_PUI / ∂q` of the interacting Pais-Uhlenbeck Lagrangian. -/
@[expose] def lagrangianPUIPartialQ (p : PUParams) (q dq _ddq : ℝ) : ℝ :=
  p.β * q + (p.g / 3) * (5 * dq ^ 2 - 2 * p.E - 3 * p.α * q ^ 2 + (10 / 3) * p.g * q ^ 3)

theorem lagrangianPUIPartialQ_def (p : PUParams) (q dq ddq : ℝ) :
    lagrangianPUIPartialQ p q dq ddq =
      p.β * q + (p.g / 3) * (5 * dq ^ 2 - 2 * p.E - 3 * p.α * q ^ 2 +
        (10 / 3) * p.g * q ^ 3) := rfl

/-- Partial derivative `∂ℒ_PUI / ∂q̇` of the interacting Pais-Uhlenbeck Lagrangian. -/
@[expose] def lagrangianPUIPartialDq (p : PUParams) (q dq _ddq : ℝ) : ℝ :=
  -p.α * dq + (10 / 3) * p.g * q * dq

theorem lagrangianPUIPartialDq_def (p : PUParams) (q dq ddq : ℝ) :
    lagrangianPUIPartialDq p q dq ddq = -p.α * dq + (10 / 3) * p.g * q * dq := rfl

/-- Partial derivative `∂ℒ_PUI / ∂q̈` of the interacting Pais-Uhlenbeck Lagrangian. -/
@[expose] def lagrangianPUIPartialDdq (_p : PUParams) (_q _dq ddq : ℝ) : ℝ :=
  ddq

theorem lagrangianPUIPartialDdq_def (p : PUParams) (q dq ddq : ℝ) :
    lagrangianPUIPartialDdq p q dq ddq = ddq := rfl

/-- `HasDerivAt` for `q ↦ lagrangianPUI p q dq ddq`. -/
theorem hasDerivAt_lagrangianPUI_q (p : PUParams) (q dq ddq : ℝ) :
    HasDerivAt (fun x ↦ lagrangianPUI p x dq ddq) (lagrangianPUIPartialQ p q dq ddq) q := by
  simp_rw [lagrangianPUI_def]
  have h1 : HasDerivAt (fun x ↦ ddq ^ 2 / 2 - p.α * dq ^ 2 / 2 + p.β * x ^ 2 / 2)
      (0 - 0 + p.β * (2 * q ^ 1) / 2) q :=
    (((hasDerivAt_const q (ddq ^ 2 / 2)).sub (hasDerivAt_const q (p.α * dq ^ 2 / 2))).add
      (((hasDerivAt_pow 2 q).const_mul p.β).div_const 2))
  have h2 : HasDerivAt (fun x ↦ (p.g / 3) * (5 * x * dq ^ 2 - 2 * p.E * x -
      p.α * x ^ 3 + (5 / 6) * p.g * x ^ 4))
      ((p.g / 3) * (5 * 1 * dq ^ 2 - 2 * p.E * 1 - p.α * (3 * q ^ 2) +
        (5 / 6) * p.g * (4 * q ^ 3))) q := by
    refine (((((hasDerivAt_id q).const_mul 5).mul_const (dq ^ 2)).sub
      ((hasDerivAt_id q).const_mul (2 * p.E))).sub
      ((hasDerivAt_pow 3 q).const_mul p.α)).add
      ((hasDerivAt_pow 4 q).const_mul ((5 / 6) * p.g)) |>.const_mul (p.g / 3)
  refine (h1.add h2).congr_deriv ?_
  rw [lagrangianPUIPartialQ_def]
  ring

/-- `HasDerivAt` for `dq ↦ lagrangianPUI p q dq ddq`. -/
theorem hasDerivAt_lagrangianPUI_dq (p : PUParams) (q dq ddq : ℝ) :
    HasDerivAt (fun x ↦ lagrangianPUI p q x ddq) (lagrangianPUIPartialDq p q dq ddq) dq := by
  simp_rw [lagrangianPUI_def]
  have h1 : HasDerivAt (fun x ↦ ddq ^ 2 / 2 - p.α * x ^ 2 / 2 + p.β * q ^ 2 / 2)
      (0 - p.α * (2 * dq ^ 1) / 2 + 0) dq :=
    (((hasDerivAt_const dq (ddq ^ 2 / 2)).sub
      (((hasDerivAt_pow 2 dq).const_mul p.α).div_const 2)).add
      (hasDerivAt_const dq (p.β * q ^ 2 / 2)))
  have h2 : HasDerivAt (fun x ↦ (p.g / 3) * (5 * q * x ^ 2 - 2 * p.E * q -
      p.α * q ^ 3 + (5 / 6) * p.g * q ^ 4))
      ((p.g / 3) * (5 * q * (2 * dq ^ 1) - 0 - 0 + 0)) dq := by
    refine (((((hasDerivAt_pow 2 dq).const_mul (5 * q)).sub
      (hasDerivAt_const dq (2 * p.E * q))).sub
      (hasDerivAt_const dq (p.α * q ^ 3))).add
      (hasDerivAt_const dq ((5 / 6) * p.g * q ^ 4))).const_mul (p.g / 3)
  refine (h1.add h2).congr_deriv ?_
  rw [lagrangianPUIPartialDq_def]
  ring

/-- `HasDerivAt` for `ddq ↦ lagrangianPUI p q dq ddq`. -/
theorem hasDerivAt_lagrangianPUI_ddq (p : PUParams) (q dq ddq : ℝ) :
    HasDerivAt (fun x ↦ lagrangianPUI p q dq x) (lagrangianPUIPartialDdq p q dq ddq) ddq := by
  simp_rw [lagrangianPUI_def]
  have h : HasDerivAt (fun x ↦ x ^ 2 / 2 - p.α * dq ^ 2 / 2 + p.β * q ^ 2 / 2 +
      (p.g / 3) * (5 * q * dq ^ 2 - 2 * p.E * q - p.α * q ^ 3 + (5 / 6) * p.g * q ^ 4))
      ((2 * ddq ^ 1) / 2 - 0 + 0 + 0) ddq :=
    (((((hasDerivAt_pow 2 ddq).div_const 2).sub
      (hasDerivAt_const ddq (p.α * dq ^ 2 / 2))).add
      (hasDerivAt_const ddq (p.β * q ^ 2 / 2))).add
      (hasDerivAt_const ddq ((p.g / 3) * (5 * q * dq ^ 2 - 2 * p.E * q - p.α * q ^ 3 +
        (5 / 6) * p.g * q ^ 4))))
  refine h.congr_deriv ?_
  rw [lagrangianPUIPartialDdq_def]
  ring

private lemma hasDerivAt_iteratedDeriv_of_contDiff4 {q : ℝ → ℝ} (hq : ContDiff ℝ 4 q)
    {k : ℕ} (hk : k < 4) (t : ℝ) :
    HasDerivAt (iteratedDeriv k q) (iteratedDeriv (k + 1) q t) t := by
  have hd : HasDerivAt (iteratedDeriv k q) (deriv (iteratedDeriv k q) t) t :=
    (hq.differentiable_iteratedDeriv k (by exact_mod_cast hk)).differentiableAt.hasDerivAt
  rw [← iteratedDeriv_succ] at hd
  exact hd

/-- Time derivative of `∂ℒ_PUI / ∂q̇` along a `C⁴` trajectory `q`. -/
theorem hasDerivAt_lagrangianPUIPartialDq_along (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q) (t : ℝ) :
    HasDerivAt (fun s ↦ lagrangianPUIPartialDq p (q s) (iteratedDeriv 1 q s) (iteratedDeriv 2 q s))
      (-p.α * iteratedDeriv 2 q t +
        (10 / 3) * p.g * (iteratedDeriv 1 q t ^ 2 + q t * iteratedDeriv 2 q t)) t := by
  simp_rw [lagrangianPUIPartialDq_def]
  have hq0 : HasDerivAt q (iteratedDeriv 1 q t) t := by
    simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 0) (by decide) t
  have hq1 : HasDerivAt (iteratedDeriv 1 q) (iteratedDeriv 2 q t) t :=
    hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 1) (by decide) t
  have h : HasDerivAt (fun s ↦ -p.α * iteratedDeriv 1 q s +
      (10 / 3) * p.g * q s * iteratedDeriv 1 q s)
      (-p.α * iteratedDeriv 2 q t +
        ((10 / 3) * p.g * iteratedDeriv 1 q t * iteratedDeriv 1 q t +
          (10 / 3) * p.g * q t * iteratedDeriv 2 q t)) t :=
    (hq1.const_mul (-p.α)).add ((hq0.const_mul ((10 / 3) * p.g)).mul hq1)
  refine h.congr_deriv ?_
  ring

/-- First time derivative of `∂ℒ_PUI / ∂q̈` along a `C⁴` trajectory `q`. -/
theorem hasDerivAt_lagrangianPUIPartialDdq_along (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q) (t : ℝ) :
    HasDerivAt (fun s ↦ lagrangianPUIPartialDdq p (q s) (iteratedDeriv 1 q s) (iteratedDeriv 2 q s))
      (iteratedDeriv 3 q t) t := by
  have heq : (fun s ↦ lagrangianPUIPartialDdq p (q s) (iteratedDeriv 1 q s) (iteratedDeriv 2 q s)) =
      iteratedDeriv 2 q := funext fun s ↦ lagrangianPUIPartialDdq_def p _ _ _
  rw [heq]
  exact hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 2) (by decide) t

/-- Second time derivative of `∂ℒ_PUI / ∂q̈` along a `C⁴` trajectory `q`. -/
theorem hasDerivAt_deriv_lagrangianPUIPartialDdq_along (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q) (t : ℝ) :
    HasDerivAt
      (deriv (fun s ↦ lagrangianPUIPartialDdq p (q s) (iteratedDeriv 1 q s) (iteratedDeriv 2 q s)))
      (iteratedDeriv 4 q t) t := by
  have heq : deriv (fun s ↦ lagrangianPUIPartialDdq p (q s) (iteratedDeriv 1 q s)
      (iteratedDeriv 2 q s)) = iteratedDeriv 3 q :=
    funext fun s ↦ (hasDerivAt_lagrangianPUIPartialDdq_along p hq s).deriv
  rw [heq]
  exact hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 3) (by decide) t

/-- Generalized Euler-Lagrange equation (Eqs. 2-3): along any `C⁴` trajectory
`q`, the Euler-Lagrange variational derivative equals `puFourthOrderResidual`. -/
theorem eulerLagrange_eq_puFourthOrderResidual (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q) (t : ℝ) :
    lagrangianPUIPartialQ p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t) -
      deriv (fun s ↦ lagrangianPUIPartialDq p (q s) (iteratedDeriv 1 q s)
        (iteratedDeriv 2 q s)) t +
      deriv (deriv (fun s ↦ lagrangianPUIPartialDdq p (q s) (iteratedDeriv 1 q s)
        (iteratedDeriv 2 q s))) t =
    puFourthOrderResidual p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t)
      (iteratedDeriv 4 q t) := by
  rw [(hasDerivAt_lagrangianPUIPartialDq_along p hq t).deriv,
    (hasDerivAt_deriv_lagrangianPUIPartialDdq_along p hq t).deriv,
    lagrangianPUIPartialQ_def, puFourthOrderResidual_def]
  ring

/-! ### 2. Ostrogradsky Legendre transformation (Eqs. 4-7) -/

/-- Canonical Ostrogradsky momenta `(π₁, π₂)` computed from the variational
derivatives of `lagrangianPUI` along a `C⁴` trajectory `q`. -/
theorem ostrogradskyMomenta_eq_variational (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q) (t : ℝ) :
    (lagrangianPUIPartialDq p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t) -
      deriv (fun s ↦ lagrangianPUIPartialDdq p (q s) (iteratedDeriv 1 q s)
        (iteratedDeriv 2 q s)) t,
     lagrangianPUIPartialDdq p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t)) =
    ostrogradskyMomenta p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t)
      (iteratedDeriv 3 q t) := by
  rw [(hasDerivAt_lagrangianPUIPartialDdq_along p hq t).deriv,
    lagrangianPUIPartialDq_def, lagrangianPUIPartialDdq_def, ostrogradskyMomenta_def]
  ext <;> dsimp only
  · ring

/-- Ostrogradsky Legendre transformation `π₁ q₂ + π₂ ddq - ℒ_PUI(q₁, q₂, ddq)` evaluated at the
inverted relation `ddq = π₂` (Eqs. 5-6). -/
theorem legendreTransform_eq_hamiltonianPUIOstrogradsky (p : PUParams) (q₁ q₂ π₁ π₂ : ℝ) :
    π₁ * q₂ + π₂ * π₂ - lagrangianPUI p q₁ q₂ π₂ =
      hamiltonianPUIOstrogradsky p q₁ q₂ π₁ π₂ := by
  rw [lagrangianPUI_def, hamiltonianPUIOstrogradsky_def]
  ring

/-- Equality of `hamiltonianPUIOstrogradsky` in canonical coordinates `(q, q̇, π₁, π₂)` with
`hamiltonianPUI` in higher-derivative coordinates `(q, q̇, q̈, q⃛)` (Eq. 7). -/
theorem hamiltonianPUIOstrogradsky_eq_hamiltonianPUI (p : PUParams) (q dq ddq dddq : ℝ) :
    hamiltonianPUIOstrogradsky p q dq
      (ostrogradskyMomenta p q dq ddq dddq).1 (ostrogradskyMomenta p q dq ddq dddq).2 =
    hamiltonianPUI p ![q, dq, ddq, dddq] := by
  rw [ostrogradskyMomenta_def, hamiltonianPUIOstrogradsky_def, hamiltonianPUI_def]
  have h0 : (![q, dq, ddq, dddq] : Fin 4 → ℝ) 0 = q := rfl
  have h1 : (![q, dq, ddq, dddq] : Fin 4 → ℝ) 1 = dq := rfl
  have h2 : (![q, dq, ddq, dddq] : Fin 4 → ℝ) 2 = ddq := rfl
  have h3 : (![q, dq, ddq, dddq] : Fin 4 → ℝ) 3 = dddq := rfl
  rw [h0, h1, h2, h3]
  ring

/-! ### 3. Energy conservation along solutions (Eq. 8) -/

/-- Total time derivative of `hamiltonianPUI` along any `C⁴` trajectory `q` (Eq. 8):
`dℋ_PUI/dt = -q̇ · puFourthOrderResidual`. -/
theorem hasDerivAt_hamiltonianPUI_puJet (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q) (t : ℝ) :
    HasDerivAt (fun s ↦ hamiltonianPUI p (puJet q s))
      (-iteratedDeriv 1 q t *
        puFourthOrderResidual p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t)
          (iteratedDeriv 4 q t)) t := by
  have hq0 : HasDerivAt q (iteratedDeriv 1 q t) t := by
    simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 0) (by decide) t
  have hq1 : HasDerivAt (iteratedDeriv 1 q) (iteratedDeriv 2 q t) t :=
    hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 1) (by decide) t
  have hq2 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q t) t :=
    hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 2) (by decide) t
  have hq3 : HasDerivAt (iteratedDeriv 3 q) (iteratedDeriv 4 q t) t :=
    hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 3) (by decide) t
  have heq : (fun s ↦ hamiltonianPUI p (puJet q s)) = fun s ↦
      iteratedDeriv 2 q s ^ 2 / 2 - (p.α / 2) * iteratedDeriv 1 q s ^ 2 -
        (p.β / 2) * q s ^ 2 - iteratedDeriv 1 q s * iteratedDeriv 3 q s +
        (p.g / 3) * (2 * p.E * q s + p.α * q s ^ 3 - (5 / 6) * p.g * q s ^ 4 +
          5 * q s * iteratedDeriv 1 q s ^ 2) := by
    ext s
    rw [hamiltonianPUI_def]
    simp only [puJet_zero, puJet_one, puJet_two, puJet_three]
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ iteratedDeriv 2 q s ^ 2 / 2 -
      (p.α / 2) * iteratedDeriv 1 q s ^ 2 - (p.β / 2) * q s ^ 2 -
      iteratedDeriv 1 q s * iteratedDeriv 3 q s)
      ((2 * iteratedDeriv 2 q t ^ 1 * iteratedDeriv 3 q t) / 2 -
        (p.α / 2) * (2 * iteratedDeriv 1 q t ^ 1 * iteratedDeriv 2 q t) -
        (p.β / 2) * (2 * q t ^ 1 * iteratedDeriv 1 q t) -
        (iteratedDeriv 2 q t * iteratedDeriv 3 q t +
          iteratedDeriv 1 q t * iteratedDeriv 4 q t)) t :=
    (((((hq2.pow 2).div_const 2).sub
      ((hq1.pow 2).const_mul (p.α / 2))).sub
      ((hq0.pow 2).const_mul (p.β / 2))).sub
      (hq1.mul hq3))
  have h2 : HasDerivAt (fun s ↦ (p.g / 3) * (2 * p.E * q s + p.α * q s ^ 3 -
      (5 / 6) * p.g * q s ^ 4 + 5 * q s * iteratedDeriv 1 q s ^ 2))
      ((p.g / 3) * (2 * p.E * iteratedDeriv 1 q t +
        p.α * (3 * q t ^ 2 * iteratedDeriv 1 q t) -
        (5 / 6) * p.g * (4 * q t ^ 3 * iteratedDeriv 1 q t) +
        (5 * iteratedDeriv 1 q t * iteratedDeriv 1 q t ^ 2 +
          5 * q t * (2 * iteratedDeriv 1 q t ^ 1 * iteratedDeriv 2 q t)))) t :=
    ((((hq0.const_mul (2 * p.E)).add ((hq0.pow 3).const_mul p.α)).sub
      ((hq0.pow 4).const_mul ((5 / 6) * p.g))).add
      ((hq0.const_mul 5).mul (hq1.pow 2))).const_mul (p.g / 3)
  refine (h1.add h2).congr_deriv ?_
  rw [puFourthOrderResidual_def]
  ring

/-- Vanishing time derivative of `hamiltonianPUI` along any solution of the fourth-order
Pais-Uhlenbeck ODE (Eq. 8). -/
theorem hasDerivAt_hamiltonianPUI_puJet_of_sol (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q)
    (hode : ∀ t, puFourthOrderResidual p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t)
      (iteratedDeriv 4 q t) = 0)
    (t : ℝ) :
    HasDerivAt (fun s ↦ hamiltonianPUI p (puJet q s)) 0 t := by
  have h := hasDerivAt_hamiltonianPUI_puJet p hq t
  rw [hode t, mul_zero] at h
  exact h

/-- Global conservation of `hamiltonianPUI` along any solution of the fourth-order
Pais-Uhlenbeck ODE (Eq. 8). -/
theorem hamiltonianPUI_puJet_const (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q)
    (hode : ∀ t, puFourthOrderResidual p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t)
      (iteratedDeriv 4 q t) = 0)
    (t t₀ : ℝ) :
    hamiltonianPUI p (puJet q t) = hamiltonianPUI p (puJet q t₀) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_hamiltonianPUI_puJet_of_sol p hq hode s).differentiableAt)
    (fun s ↦ (hasDerivAt_hamiltonianPUI_puJet_of_sol p hq hode s).deriv) t t₀

/-- Equivalence between the fourth-order ODE `puFourthOrderResidual = 0` and the first-order
phase-space flow `d(puJet q)/dt = puVectorField p (puJet q)`. -/
theorem hasDerivAt_puJet_of_sol (p : PUParams) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 4 q)
    (hode : ∀ t, puFourthOrderResidual p (q t) (iteratedDeriv 1 q t) (iteratedDeriv 2 q t)
      (iteratedDeriv 4 q t) = 0)
    (t : ℝ) :
    HasDerivAt (puJet q) (puVectorField p (puJet q t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  all_goals dsimp only
  · simpa [iteratedDeriv_zero] using
      hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 0) (by decide) t
  · exact hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 1) (by decide) t
  · exact hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 2) (by decide) t
  · have h4 : iteratedDeriv 4 q t = puVectorField p (puJet q t) 3 := by
      have h0 := hode t
      rw [puFourthOrderResidual_def] at h0
      simp only [puVectorField_three, puJet_zero, puJet_one, puJet_two]
      linarith
    change HasDerivAt (iteratedDeriv 3 q) (puVectorField p (puJet q t) 3) t
    rw [← h4]
    exact hasDerivAt_iteratedDeriv_of_contDiff4 hq (k := 3) (by decide) t

/-! ### 4. Conformal bi-Hamiltonian structure (Section 2.1, Eqs. 9-19) -/

/-- Coordinate gradient `∇ℋ_PUI(x)` on `Fin 4 → ℝ`. -/
@[expose] def gradHamiltonianPUI (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p.β * x 0 + (p.g / 3) * (2 * p.E + 3 * p.α * x 0 ^ 2 - (10 / 3) * p.g * x 0 ^ 3 +
      5 * x 1 ^ 2),
    -p.α * x 1 - x 3 + (10 / 3) * p.g * x 0 * x 1,
    x 2,
    -x 1]

/-- Coordinate gradient `∇ℋ₂(x)` on `Fin 4 → ℝ`. -/
@[expose] def gradHamiltonianPU2 (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p.β * x 2 + p.g * (2 * p.β * x 0 ^ 2 + 2 * p.α * x 0 * x 2 + (2 / 3) * x 2 ^ 2 +
      2 * x 1 * x 3) -
      p.g ^ 2 * ((4 / 3) * p.E * x 0 + 2 * p.α * x 0 ^ 3 + (10 / 3) * x 0 * x 1 ^ 2 +
        (10 / 3) * x 0 ^ 2 * x 2) + p.g ^ 3 * (20 / 9) * x 0 ^ 4,
    p.β * x 1 + p.g * (-(2 / 3) * x 1 * x 2 + 2 * x 0 * x 3) -
      p.g ^ 2 * (10 / 3) * x 0 ^ 2 * x 1,
    -p.α * x 2 - p.β * x 0 + p.g * ((2 / 3) * p.E + p.α * x 0 ^ 2 - (1 / 3) * x 1 ^ 2 +
      (4 / 3) * x 0 * x 2) - p.g ^ 2 * (10 / 9) * x 0 ^ 3,
    -x 3 + 2 * p.g * x 0 * x 1]

private lemma hasFDerivAt_coord (i : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt

/-- Fréchet derivative of `hamiltonianPUI p` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_hamiltonianPUI (p : PUParams) (x : Fin 4 → ℝ) :
    HasFDerivAt (hamiltonianPUI p)
      (∑ i : Fin 4, gradHamiltonianPUI p x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) x := by
  have hx0 := hasFDerivAt_coord 0 x
  have hx1 := hasFDerivAt_coord 1 x
  have hx2 := hasFDerivAt_coord 2 x
  have hx3 := hasFDerivAt_coord 3 x
  have h1 := (((((hx2.pow 2).const_mul (1 / 2)).sub
    ((hx1.pow 2).const_mul (p.α / 2))).sub
    ((hx0.pow 2).const_mul (p.β / 2))).sub
    (hx1.mul hx3))
  have h2 := ((((hx0.const_mul (2 * p.E)).add ((hx0.pow 3).const_mul p.α)).sub
    ((hx0.pow 4).const_mul ((5 / 6) * p.g))).add
    ((hx0.const_mul 5).mul (hx1.pow 2))).const_mul (p.g / 3)
  refine ((h1.add h2).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hamiltonianPUI_def]
    ring
  · ext v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Fin.sum_univ_four, gradHamiltonianPUI, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-- Partial derivatives `∂ℋ_PUI / ∂xᵢ` extracted via `fderiv ℝ`. -/
theorem fderiv_hamiltonianPUI_single (p : PUParams) (x : Fin 4 → ℝ) (i : Fin 4) :
    fderiv ℝ (hamiltonianPUI p) x (Pi.single i 1) = gradHamiltonianPUI p x i := by
  rw [(hasFDerivAt_hamiltonianPUI p x).fderiv]
  fin_cases i <;> simp [Fin.sum_univ_four]

/-- Fréchet derivative of `hamiltonianPU2 p` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_hamiltonianPU2 (p : PUParams) (x : Fin 4 → ℝ) :
    HasFDerivAt (hamiltonianPU2 p)
      (∑ i : Fin 4, gradHamiltonianPU2 p x i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) x := by
  have hx0 := hasFDerivAt_coord 0 x
  have hx1 := hasFDerivAt_coord 1 x
  have hx2 := hasFDerivAt_coord 2 x
  have hx3 := hasFDerivAt_coord 3 x
  have h0 := (((((hx1.pow 2).const_mul p.β).const_mul (1 / 2)).sub
    (((hx2.pow 2).const_mul p.α).const_mul (1 / 2))).sub
    ((hx3.pow 2).const_mul (1 / 2))).sub ((hx0.const_mul p.β).mul hx2)
  have h1 := (((((((hx0.pow 3).const_mul 2).mul_const p.β).const_mul (1 / 3)).add
    ((hx2.const_mul (2 * p.E)).const_mul (1 / 3))).add
    (((hx0.pow 2).const_mul p.α).mul hx2)).sub
    (((hx1.pow 2).mul hx2).const_mul (1 / 3))).add
    ((((hx0.const_mul 2).mul (hx2.pow 2)).const_mul (1 / 3)).add
      (((hx0.const_mul 2).mul hx1).mul hx3)) |>.const_mul p.g
  have h2 := (((((hx0.pow 2).const_mul (2 * p.E)).const_mul (1 / 3)).add
    (((hx0.pow 4).mul_const p.α).const_mul (1 / 2))).add
    (((hx0.pow 2).const_mul (5 / 3)).mul (hx1.pow 2))).add
    ((((hx0.pow 3).const_mul 10).mul hx2).const_mul (1 / 9)) |>.const_mul (p.g ^ 2)
  have h3 := (hx0.pow 5).const_mul (p.g ^ 3 * (4 / 9))
  refine ((((h0.add h1).sub h2).add h3).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hamiltonianPU2_def]
    ring
  · ext v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Fin.sum_univ_four, gradHamiltonianPU2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hmul : ((fun y : Fin 4 → ℝ ↦ 2 * y 0) * fun y : Fin 4 → ℝ ↦ y 1) x = 2 * x 0 * x 1 := rfl
    rw [hmul]
    ring

/-- Partial derivatives `∂ℋ₂ / ∂xᵢ` extracted via `fderiv ℝ`. -/
theorem fderiv_hamiltonianPU2_single (p : PUParams) (x : Fin 4 → ℝ) (i : Fin 4) :
    fderiv ℝ (hamiltonianPU2 p) x (Pi.single i 1) = gradHamiltonianPU2 p x i := by
  rw [(hasFDerivAt_hamiltonianPU2 p x).fderiv]
  fin_cases i <;> simp [Fin.sum_univ_four]

/-- First Hamiltonian representation `J₁ · ∇ℋ_PUI = v⃗` (Eq. 11). -/
theorem puPoissonJ1_mulVec_grad_hamiltonianPUI (p : PUParams) (x : Fin 4 → ℝ) :
    (puPoissonJ1 p x).mulVec (fun i ↦ fderiv ℝ (hamiltonianPUI p) x (Pi.single i 1)) =
      puVectorField p x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, fderiv_hamiltonianPUI_single,
    puPoissonJ1_def, gradHamiltonianPUI]
  fin_cases i <;> simp <;> ring

/-- Conformal second Hamiltonian representation `f(q⃗) J₂ · ∇ℋ₂ = v⃗` (Eq. 15). -/
theorem puConformal_puPoissonJ2_mulVec_grad_hamiltonianPU2 (p : PUParams) (x : Fin 4 → ℝ)
    (hβ : p.β ≠ 0) (hden : 3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2 ≠ 0) :
    puConformalFactor p x •
      ((puPoissonJ2 p x).mulVec (fun i ↦ fderiv ℝ (hamiltonianPU2 p) x (Pi.single i 1))) =
    puVectorField p x := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    fderiv_hamiltonianPU2_single, puConformalFactor_def, puPoissonJ2_def, gradHamiltonianPU2]
  fin_cases i <;> simp <;> field_simp [hβ, hden] <;> ring

/-- Reparametrized Hamiltonian flow `J₂ · ∇ℋ₂ = f(q⃗)⁻¹ v⃗` with respect to `dτ = f(q⃗) dt`
(Eq. 17, line 253). -/
theorem puPoissonJ2_mulVec_grad_hamiltonianPU2_eq_inv_smul (p : PUParams) (x : Fin 4 → ℝ)
    (hβ : p.β ≠ 0) (hden : 3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2 ≠ 0) :
    (puPoissonJ2 p x).mulVec (fun i ↦ fderiv ℝ (hamiltonianPU2 p) x (Pi.single i 1)) =
      (puConformalFactor p x)⁻¹ • puVectorField p x := by
  have hf : puConformalFactor p x ≠ 0 := by
    rw [puConformalFactor_def]
    exact div_ne_zero (mul_ne_zero (by norm_num) hβ) hden
  rw [← puConformal_puPoissonJ2_mulVec_grad_hamiltonianPU2 p x hβ hden,
    inv_smul_smul₀ hf]

/-- Skew-symmetry (`Matrix.IsAlternating`) of the first Poisson tensor `J₁`. -/
theorem puPoissonJ1_isAlternating (p : PUParams) (x : Fin 4 → ℝ) :
    (puPoissonJ1 p x).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [puPoissonJ1_def] <;> ring
  · fin_cases i <;> simp [puPoissonJ1_def]

/-- Skew-symmetry (`Matrix.IsAlternating`) of the second Poisson tensor `J₂`. -/
theorem puPoissonJ2_isAlternating (p : PUParams) (x : Fin 4 → ℝ) :
    (puPoissonJ2 p x).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [puPoissonJ2_def] <;> ring
  · fin_cases i <;> simp [puPoissonJ2_def]

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

private lemma fderiv_puPoissonJ1_entry (p : PUParams) (x : Fin 4 → ℝ) (a b l : Fin 4) :
    fderiv ℝ (fun y ↦ puPoissonJ1 p y a b) x (Pi.single l 1) =
      if (a = 2 ∧ b = 3 ∧ l = 0) then -(10 / 3) * p.g
      else if (a = 3 ∧ b = 2 ∧ l = 0) then (10 / 3) * p.g
      else 0 := by
  have hx0 := hasFDerivAt_coord 0 x
  fin_cases a <;> fin_cases b
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · have h := (hasFDerivAt_const p.α x).sub (hx0.const_mul ((10 / 3) * p.g))
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ1_def]))).fderiv]
    fin_cases l <;> simp
  · simp [puPoissonJ1_def]
  · simp [puPoissonJ1_def]
  · have h := (hasFDerivAt_const (-p.α) x).add (hx0.const_mul ((10 / 3) * p.g))
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ1_def]))).fderiv]
    fin_cases l <;> simp
  · simp [puPoissonJ1_def]

private lemma fderiv_puPoissonJ2_entry (p : PUParams) (x : Fin 4 → ℝ) (a b l : Fin 4) :
    fderiv ℝ (fun y ↦ puPoissonJ2 p y a b) x (Pi.single l 1) =
      if (a = 0 ∧ b = 3 ∧ l = 0) then 2 * p.g / p.β
      else if (a = 3 ∧ b = 0 ∧ l = 0) then -(2 * p.g / p.β)
      else if (a = 1 ∧ b = 2 ∧ l = 0) then -(2 * p.g / p.β)
      else if (a = 2 ∧ b = 1 ∧ l = 0) then 2 * p.g / p.β
      else if (a = 1 ∧ b = 3 ∧ l = 1) then -(2 * p.g / p.β)
      else if (a = 3 ∧ b = 1 ∧ l = 1) then 2 * p.g / p.β
      else if (a = 2 ∧ b = 3 ∧ l = 0) then 20 * p.g ^ 2 * x 0 / (3 * p.β)
      else if (a = 2 ∧ b = 3 ∧ l = 2) then 2 * p.g / (3 * p.β)
      else if (a = 3 ∧ b = 2 ∧ l = 0) then -(20 * p.g ^ 2 * x 0 / (3 * p.β))
      else if (a = 3 ∧ b = 2 ∧ l = 2) then -(2 * p.g / (3 * p.β))
      else 0 := by
  have hx0 := hasFDerivAt_coord 0 x
  have hx1 := hasFDerivAt_coord 1 x
  have hx2 := hasFDerivAt_coord 2 x
  fin_cases a <;> fin_cases b
  · simp [puPoissonJ2_def]
  · simp [puPoissonJ2_def]
  · simp [puPoissonJ2_def]
  · have h := (hx0.const_mul (2 * p.g)).const_mul (1 / p.β)
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ2_def]; ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv]; ring
  · simp [puPoissonJ2_def]
  · simp [puPoissonJ2_def]
  · have h := ((hx0.const_mul (2 * p.g)).const_mul (1 / p.β)).neg
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ2_def]; ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv]; ring
  · have h := ((hx1.const_mul (2 * p.g)).const_mul (1 / p.β)).neg
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ2_def]; ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv]; ring
  · simp [puPoissonJ2_def]
  · have h := (hx0.const_mul (2 * p.g)).const_mul (1 / p.β)
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ2_def]; ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv]; ring
  · simp [puPoissonJ2_def]
  · have h := (hasFDerivAt_const (-1 : ℝ) x).add
      (((((hx0.pow 2).const_mul (5 * p.g)).add hx2).const_mul (1 / 3)).const_mul (2 * p.g / p.β))
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      change puPoissonJ2 p y 2 3 = _
      rw [puPoissonJ2_def]
      simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Pi.add_apply]
      ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv] <;> ring
  · have h := ((hx0.const_mul (2 * p.g)).const_mul (1 / p.β)).neg
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ2_def]; ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv]; ring
  · have h := (hx1.const_mul (2 * p.g)).const_mul (1 / p.β)
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      simp [puPoissonJ2_def]; ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv]; ring
  · have h := (hasFDerivAt_const (1 : ℝ) x).add
      ((((((hx0.pow 2).const_mul (-5 * p.g)).sub hx2).const_mul (1 / 3))).const_mul (2 * p.g / p.β))
    rw [(h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ by
      change puPoissonJ2 p y 3 2 = _
      rw [puPoissonJ2_def]
      simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Pi.add_apply, Pi.sub_apply]
      ring))).fderiv]
    fin_cases l <;> simp [div_eq_mul_inv] <;> ring
  · simp [puPoissonJ2_def]

/-- Coordinate Jacobi identity (Eq. 19) for the first Poisson tensor `J₁`. -/
theorem puPoissonJ1_jacobi (p : PUParams) (x : Fin 4 → ℝ) (i j k : Fin 4) :
    ∑ l : Fin 4,
      (puPoissonJ1 p x i l * fderiv ℝ (fun y ↦ puPoissonJ1 p y j k) x (Pi.single l 1) +
       puPoissonJ1 p x j l * fderiv ℝ (fun y ↦ puPoissonJ1 p y k i) x (Pi.single l 1) +
       puPoissonJ1 p x k l * fderiv ℝ (fun y ↦ puPoissonJ1 p y i j) x (Pi.single l 1)) = 0 := by
  simp only [Fin.sum_univ_four, fderiv_puPoissonJ1_entry]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [puPoissonJ1_def]

/-- Coordinate Jacobi identity (Eq. 19) for the second Poisson tensor `J₂`. -/
theorem puPoissonJ2_jacobi (p : PUParams) (x : Fin 4 → ℝ) (i j k : Fin 4) :
    ∑ l : Fin 4,
      (puPoissonJ2 p x i l * fderiv ℝ (fun y ↦ puPoissonJ2 p y j k) x (Pi.single l 1) +
       puPoissonJ2 p x j l * fderiv ℝ (fun y ↦ puPoissonJ2 p y k i) x (Pi.single l 1) +
       puPoissonJ2 p x k l * fderiv ℝ (fun y ↦ puPoissonJ2 p y i j) x (Pi.single l 1)) = 0 := by
  simp only [Fin.sum_univ_four, fderiv_puPoissonJ2_entry]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [puPoissonJ2_def] <;> ring

/-- Pfaffian identity `Pf(J₁) = -1` (Section 2.1, line 320, so `Pf(J₁)² = 1`). -/
theorem puPoissonJ1_pfaffian (p : PUParams) (x : Fin 4 → ℝ) :
    Matrix.IsAlternating.pfaffian (m := 2) (R := ℝ) (puPoissonJ1_isAlternating p x) = -1 := by
  rw [Matrix.IsAlternating.pfaffian_two (R := ℝ) (puPoissonJ1_isAlternating p x)]
  simp only [puPoissonJ1_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Determinant identity `det(J₁) = 1` (Section 2.1, line 320). -/
theorem puPoissonJ1_det (p : PUParams) (x : Fin 4 → ℝ) :
    (puPoissonJ1 p x).det = 1 := by
  have hsq := Matrix.IsAlternating.pfaffian_sq_eq_det (m := 2) (R := ℝ)
    (puPoissonJ1_isAlternating p x)
  rw [puPoissonJ1_pfaffian] at hsq
  change (puPoissonJ1 p x : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ).det = 1
  rw [← hsq]
  ring

/-- Pfaffian identity `Pf(J₂) = -1 / (β f)` (Section 2.1, line 321). -/
theorem puPoissonJ2_pfaffian (p : PUParams) (x : Fin 4 → ℝ)
    (hβ : p.β ≠ 0) (hden : 3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2 ≠ 0) :
    Matrix.IsAlternating.pfaffian (m := 2) (R := ℝ) (puPoissonJ2_isAlternating p x) =
      -(1 / (p.β * puConformalFactor p x)) := by
  have _ := hden
  rw [Matrix.IsAlternating.pfaffian_two (R := ℝ) (puPoissonJ2_isAlternating p x)]
  simp only [puPoissonJ2_def, puConformalFactor_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hβ]
  ring

/-- Determinant identity `det(J₂) = 1 / (β f)²` (Section 2.1, line 321). -/
theorem puPoissonJ2_det (p : PUParams) (x : Fin 4 → ℝ)
    (hβ : p.β ≠ 0) (hden : 3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2 ≠ 0) :
    (puPoissonJ2 p x).det = 1 / (p.β * puConformalFactor p x) ^ 2 := by
  have hsq := Matrix.IsAlternating.pfaffian_sq_eq_det (m := 2) (R := ℝ)
    (puPoissonJ2_isAlternating p x)
  rw [puPoissonJ2_pfaffian p x hβ hden] at hsq
  change (puPoissonJ2 p x : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ).det =
    1 / (p.β * puConformalFactor p x) ^ 2
  rw [← hsq]
  ring

/-- Vanishing of the coordinate Lie derivative `(ℒ_{X_ℋ} J₁)^{ij}` along the Hamiltonian
vector field `X_ℋ = J₁ · ∇ℋ_PUI` as a consequence of the Jacobi identity (Section 2.1,
lines 311–319). -/
theorem lieDeriv_puPoissonJ1_eq_zero (p : PUParams) (x : Fin 4 → ℝ) (i j : Fin 4) :
    ∑ k : Fin 4, gradHamiltonianPUI p x k * ∑ l : Fin 4,
      (puPoissonJ1 p x i l * fderiv ℝ (fun y ↦ puPoissonJ1 p y j k) x (Pi.single l 1) +
       puPoissonJ1 p x j l * fderiv ℝ (fun y ↦ puPoissonJ1 p y k i) x (Pi.single l 1) +
       puPoissonJ1 p x k l * fderiv ℝ (fun y ↦ puPoissonJ1 p y i j) x (Pi.single l 1)) = 0 := by
  simp [puPoissonJ1_jacobi p x i j]

/-- Vanishing of the coordinate Lie derivative `(ℒ_{X_ℋ} J₂)^{ij}` along the Hamiltonian
vector field `X_ℋ = J₂ · ∇ℋ₂` as a consequence of the Jacobi identity (Section 2.1,
lines 311–319). -/
theorem lieDeriv_puPoissonJ2_eq_zero (p : PUParams) (x : Fin 4 → ℝ) (i j : Fin 4) :
    ∑ k : Fin 4, gradHamiltonianPU2 p x k * ∑ l : Fin 4,
      (puPoissonJ2 p x i l * fderiv ℝ (fun y ↦ puPoissonJ2 p y j k) x (Pi.single l 1) +
       puPoissonJ2 p x j l * fderiv ℝ (fun y ↦ puPoissonJ2 p y k i) x (Pi.single l 1) +
       puPoissonJ2 p x k l * fderiv ℝ (fun y ↦ puPoissonJ2 p y i j) x (Pi.single l 1)) = 0 := by
  simp [puPoissonJ2_jacobi p x i j]

/-- Non-constancy of `det J₂` along the interacting Pais-Uhlenbeck flow (Section 2.1, line 321):
at `p = ⟨1, 1, 1, 0⟩` and `x = ![1, 1, 0, 0]`, `det J₂(x) ≠ det J₂(x + v⃗(x))` because
`3 β + 2 g² q² - 2 g q̈` varies along `v⃗`. -/
theorem det_puPoissonJ2_not_const_along_flow :
    let p : PUParams := ⟨1, 1, 1, 0⟩
    let x : Fin 4 → ℝ := ![1, 1, 0, 0]
    (puPoissonJ2 p (x + puVectorField p x)).det ≠ (puPoissonJ2 p x).det := by
  dsimp only
  have hβ : (⟨1, 1, 1, 0⟩ : PUParams).β ≠ 0 := by norm_num
  have hden1 : 3 * (1 : ℝ) + 2 * 1 ^ 2 * (![1, 1, 0, 0] : Fin 4 → ℝ) 0 ^ 2 -
      2 * 1 * (![1, 1, 0, 0] : Fin 4 → ℝ) 2 ≠ 0 := by norm_num
  have hden2 : 3 * (1 : ℝ) + 2 * 1 ^ 2 *
      ((![1, 1, 0, 0] : Fin 4 → ℝ) + puVectorField ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0]) 0 ^ 2 -
      2 * 1 * ((![1, 1, 0, 0] : Fin 4 → ℝ) + puVectorField ⟨1, 1, 1, 0⟩ ![1, 1, 0, 0]) 2 ≠ 0 := by
    simp [puVectorField_zero, puVectorField_two]
    norm_num
  rw [puPoissonJ2_det _ _ hβ hden1, puPoissonJ2_det _ _ hβ hden2]
  simp only [puConformalFactor_def, Pi.add_apply, puVectorField_zero, puVectorField_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

/-- Conservation of the second Hamiltonian `ℋ₂` along `puVectorField`. -/
theorem fderiv_hamiltonianPU2_puVectorField (p : PUParams) (x : Fin 4 → ℝ) :
    fderiv ℝ (hamiltonianPU2 p) x (puVectorField p x) = 0 := by
  rw [(hasFDerivAt_hamiltonianPU2 p x).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Fin.sum_univ_four, gradHamiltonianPU2, puVectorField_zero, puVectorField_one,
    puVectorField_two, puVectorField_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ### 5. Lie point symmetries (Section 2.2, Eqs. 20-21) -/

/-- Helper constructor for four-component real vectors `![a, b, c, d]` in `Fin 4 → ℝ`. -/
@[expose] def mkVec4 (a b c d : ℝ) : Fin 4 → ℝ := ![a, b, c, d]

/-- Coordinate Jacobian `∂(puVectorField)ᵢ / ∂xⱼ` on `Fin 4 → ℝ`. -/
@[expose] def jacobianPUVectorField (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![mkVec4 0 1 0 0,
    mkVec4 0 0 1 0,
    mkVec4 0 0 0 1,
    mkVec4 ((10 / 3) * p.g * x 2 - p.β + 2 * p.g * p.α * x 0 - (10 / 3) * p.g ^ 2 * x 0 ^ 2)
      ((10 / 3) * p.g * x 1) (-p.α + (10 / 3) * p.g * x 0) 0]

/-- Coordinate Jacobian `∂(puSymmetryX2)ᵢ / ∂xⱼ` on `Fin 4 → ℝ`. -/
@[expose] def jacobianPUSymmetryX2 (p : PUParams) (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![mkVec4 (-2 * p.g * x 1) (-2 * p.g * x 0 + p.α) 0 1,
    mkVec4 ((p.g / 9) * (-30 * p.g * x 0 ^ 2 + 18 * x 0 * p.α + 12 * x 2) - p.β)
      ((p.g / 9) * (-6 * x 1)) ((p.g / 9) * (12 * x 0)) 0,
    mkVec4 ((1 / 3) * (4 * p.g * x 3 - 20 * p.g ^ 2 * x 0 * x 1 + 6 * p.g * x 1 * p.α))
      ((1 / 3) * (-10 * p.g ^ 2 * x 0 ^ 2 - 3 * p.β + 2 * p.g * (3 * x 0 * p.α + x 2)))
      ((1 / 3) * (2 * p.g * x 1)) ((1 / 3) * (4 * p.g * x 0)),
    mkVec4 ((1 / 27) * (-9 * p.β * (8 * p.g * x 0) + 2 * p.g * (12 * p.E * p.g -
        80 * p.g ^ 2 * x 0 ^ 3 + 9 * x 2 * p.α +
        3 * p.g * (18 * p.α * x 0 ^ 2 + 10 * x 0 * x 2 - 20 * x 1 ^ 2))))
      ((1 / 27) * (2 * p.g * (27 * (x 3 + 2 * p.α * x 1) + 3 * p.g * x 0 * (-40 * x 1))))
      ((1 / 27) * (-9 * p.β * 3 + 2 * p.g * (9 * (x 0 * p.α + 2 * x 2) +
        3 * p.g * x 0 * (5 * x 0))))
      ((1 / 27) * (2 * p.g * (27 * x 1)))]

/-- Fréchet derivative of `puVectorField p` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_puVectorField (p : PUParams) (x : Fin 4 → ℝ) :
    HasFDerivAt (puVectorField p)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin 4, jacobianPUVectorField p x i j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) x := by
  rw [hasFDerivAt_pi (φ := fun i y ↦ puVectorField p y i)]
  have hx0 := hasFDerivAt_coord 0 x
  have hx1 := hasFDerivAt_coord 1 x
  have hx2 := hasFDerivAt_coord 2 x
  refine forall_fin4 ?_ ?_ ?_ ?_
  · refine (hx1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv
      ?_
    · simp [puVectorField_zero]
    · ext v; simp [jacobianPUVectorField, mkVec4, Fin.sum_univ_four]
  · refine (hx2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv
      ?_
    · simp [puVectorField_one]
    · ext v; simp [jacobianPUVectorField, mkVec4, Fin.sum_univ_four]
  · refine ((hasFDerivAt_coord 3 x).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · simp [puVectorField_two]
    · ext v; simp [jacobianPUVectorField, mkVec4, Fin.sum_univ_four]
  · have h := ((((((hx2.const_mul p.α).sub ((hx0.const_mul ((10 / 3) * p.g)).mul hx2)).sub
      (((hx1.pow 2).const_mul (5 * p.g)).const_mul (1 / 3))).sub
      (hasFDerivAt_const ((2 * p.E * p.g) / 3) x)).add
      (hx0.const_mul p.β)).sub
      ((hx0.pow 2).const_mul (p.g * p.α))).add
      ((hx0.pow 3).const_mul ((10 / 9) * p.g ^ 2)) |>.neg
    refine (h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · simp only [puVectorField_three, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    · ext v
      simp [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Fin.sum_univ_four, jacobianPUVectorField, mkVec4, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

/-- Fréchet derivative of the first symmetry generator `puSymmetryX1 p` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_puSymmetryX1 (p : PUParams) (x : Fin 4 → ℝ) :
    HasFDerivAt (puSymmetryX1 p)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin 4, jacobianPUVectorField p x i j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) x := by
  have heq : puSymmetryX1 p = puVectorField p := funext fun y ↦ puSymmetryX1_def p y
  rw [heq]
  exact hasFDerivAt_puVectorField p x

/-- Fréchet derivative of the second symmetry generator `puSymmetryX2 p` on `Fin 4 → ℝ`. -/
theorem hasFDerivAt_puSymmetryX2 (p : PUParams) (x : Fin 4 → ℝ) :
    HasFDerivAt (puSymmetryX2 p)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin 4, jacobianPUSymmetryX2 p x i j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j) x := by
  rw [hasFDerivAt_pi (φ := fun i y ↦ puSymmetryX2 p y i)]
  have hx0 := hasFDerivAt_coord 0 x
  have hx1 := hasFDerivAt_coord 1 x
  have hx2 := hasFDerivAt_coord 2 x
  have hx3 := hasFDerivAt_coord 3 x
  refine forall_fin4 ?_ ?_ ?_ ?_
  · have h := (hx3.sub ((hx0.const_mul (2 * p.g)).mul hx1)).add (hx1.const_mul p.α)
    refine (h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · simp only [puSymmetryX2_zero, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    · ext v
      simp [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Fin.sum_univ_four, jacobianPUSymmetryX2, mkVec4, smul_eq_mul]
      ring
  · have h := ((((((hasFDerivAt_const (6 * p.E) x).sub
      ((hx0.pow 3).const_mul (10 * p.g))).add
      ((hx0.pow 2).const_mul 9 |>.mul_const p.α)).sub
      ((hx1.pow 2).const_mul 3)).add
      ((hx0.const_mul 12).mul hx2)).const_mul (p.g / 9)).sub (hx0.mul_const p.β)
    refine (h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · simp only [puSymmetryX2_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    · ext v
      simp [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Fin.sum_univ_four, jacobianPUSymmetryX2, mkVec4, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
  · have h := (((((hx0.const_mul (4 * p.g)).mul hx3).sub
      (((hx0.pow 2).const_mul (10 * p.g ^ 2)).mul hx1)).sub
      (hx1.const_mul (3 * p.β))).add
      ((hx1.const_mul (2 * p.g)).mul ((hx0.const_mul 3 |>.mul_const p.α).add hx2))).const_mul
      (1 / 3)
    refine (h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · simp only [puSymmetryX2_two, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    · ext v
      simp [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.add_apply, Fin.sum_univ_four, jacobianPUSymmetryX2, mkVec4,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
  · have h := (((((hx0.pow 2).const_mul (4 * p.g)).add (hx2.const_mul 3)).const_mul
      (-9 * p.β)).add
      ((((((hx0.const_mul (12 * p.E * p.g)).sub
        ((hx0.pow 4).const_mul (20 * p.g ^ 2))).add
        ((hx1.const_mul 27).mul (hx3.add (hx1.const_mul p.α)))).add
        ((hx2.const_mul 9).mul ((hx0.mul_const p.α).add hx2))).add
        ((hx0.const_mul (3 * p.g)).mul
          ((hx0.mul ((hx0.const_mul 6 |>.mul_const p.α).add (hx2.const_mul 5))).sub
            ((hx1.pow 2).const_mul 20)))).const_mul (2 * p.g))).const_mul (1 / 27)
    refine (h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun y ↦ ?_))).congr_fderiv ?_
    · simp only [puSymmetryX2_three, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    · ext v
      simp [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Fin.sum_univ_four,
        jacobianPUSymmetryX2, mkVec4, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring

/-- Commutation `[X₁, X₂] = 0` of the two Lie symmetry generators (Eq. 21). -/
theorem lieBracket_puSymmetryX1_puSymmetryX2 (p : PUParams) (x : Fin 4 → ℝ) :
    VectorField.lieBracket ℝ (puSymmetryX1 p) (puSymmetryX2 p) x = 0 := by
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [(hasFDerivAt_puSymmetryX2 p x).fderiv, (hasFDerivAt_puSymmetryX1 p x).fderiv]
  ext i
  simp only [Pi.sub_apply, Pi.zero_apply, ContinuousLinearMap.pi_apply,
    Fin.sum_univ_four, puSymmetryX1_def, jacobianPUVectorField, jacobianPUSymmetryX2, mkVec4]
  fin_cases i <;> simp <;> ring

/-- Invariance `X₁(ℋ_PUI) = 0` of the first Hamiltonian under `X₁` (Eq. 21). -/
theorem fderiv_hamiltonianPUI_puSymmetryX1 (p : PUParams) (x : Fin 4 → ℝ) :
    fderiv ℝ (hamiltonianPUI p) x (puSymmetryX1 p x) = 0 := by
  rw [(hasFDerivAt_hamiltonianPUI p x).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Fin.sum_univ_four, gradHamiltonianPUI, puSymmetryX1_def, puVectorField_zero,
    puVectorField_one, puVectorField_two, puVectorField_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Invariance `X₁(ℋ₂) = 0` of the second Hamiltonian under `X₁` (Eq. 21). -/
theorem fderiv_hamiltonianPU2_puSymmetryX1 (p : PUParams) (x : Fin 4 → ℝ) :
    fderiv ℝ (hamiltonianPU2 p) x (puSymmetryX1 p x) = 0 := by
  rw [puSymmetryX1_def]
  exact fderiv_hamiltonianPU2_puVectorField p x

/-- Invariance `X₂(ℋ_PUI) = 0` of the first Hamiltonian under `X₂` (Eq. 21). -/
theorem fderiv_hamiltonianPUI_puSymmetryX2 (p : PUParams) (x : Fin 4 → ℝ) :
    fderiv ℝ (hamiltonianPUI p) x (puSymmetryX2 p x) = 0 := by
  rw [(hasFDerivAt_hamiltonianPUI p x).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Fin.sum_univ_four, gradHamiltonianPUI, puSymmetryX2_zero, puSymmetryX2_one,
    puSymmetryX2_two, puSymmetryX2_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Invariance `X₂(ℋ₂) = 0` of the second Hamiltonian under `X₂` (Eq. 21). -/
theorem fderiv_hamiltonianPU2_puSymmetryX2 (p : PUParams) (x : Fin 4 → ℝ) :
    fderiv ℝ (hamiltonianPU2 p) x (puSymmetryX2 p x) = 0 := by
  rw [(hasFDerivAt_hamiltonianPU2 p x).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Fin.sum_univ_four, gradHamiltonianPU2, puSymmetryX2_zero, puSymmetryX2_one,
    puSymmetryX2_two, puSymmetryX2_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

end Papers.arxiv_2602_12858
end
end
