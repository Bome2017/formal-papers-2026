module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Arcia-Lopez, Marek Gluza, Yudai
   Suzuki, Cyrus Mostajeran, "Quantum-compatible Riemannian conjugate gradient for ground-state
   preparation", arXiv:2610.21782 (v1), https://arxiv.org/abs/2610.21782. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2610_21782.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Primitive-Query Complexity of DB-QITE and QCGD (`arXiv:2610.21782v1`)

Formalizes Appendix C of
`main.tex` (`arXiv:2610.21782v1`) under standard Lean axioms.

## Main results

* `CircuitExpr`, `CircuitExpr.eval`, `CircuitExpr.countU0`, `CircuitExpr.countHam`,
  `CircuitExpr.countRot`: unitary circuit AST built from $U_0$, $\hat{H}(t) = e^{itH}$,
  $\hat{R}(t) = e^{it\rho_0}$, composition, and inversion, with exact evaluation bridges
  `eval_dbqiteCircuit`, `eval_higherOrderDbqiteCircuit`, `eval_qcgdCircuit`, and
  `eval_higherOrderQcgdCircuit`.
* `affine_recurrence_solution`, `cumulative_sum_elimination`: general solutions and reductions for
  Eqs. (619)--(626) and (660)--(666).
* All 12 recurrences, closed forms ($k \ge 1$), and `Asymptotics.IsTheta` / `Asymptotics.IsBigO`
  growth rates ($3^k$, $5^k$, $(2 + \sqrt{5})^k$, $(3 + \sqrt{10})^k$), plus
  `growth_bases_strict_mono` ($3 < 2 + \sqrt{5} < 5 < 3 + \sqrt{10}$).
-/

public section

namespace Papers.arxiv_2610_21782

open Asymptotics Filter

section CircuitAST

/-- Syntax tree for quantum circuits built from $U_0$, $\hat{H}(t) = e^{itH}$,
$\hat{R}(t) = e^{it\rho_0}$, composition, and inversion. -/
inductive CircuitExpr : Type
  /-- Empty (identity) circuit. -/
  | one : CircuitExpr
  /-- Initialisation unitary $U_0$. -/
  | init : CircuitExpr
  /-- Hamiltonian evolution primitive $\hat{H}(t) = e^{itH}$. -/
  | ham (t : ℝ) : CircuitExpr
  /-- Phase-rotation primitive $\hat{R}(t) = e^{it\rho_0}$. -/
  | rot (t : ℝ) : CircuitExpr
  /-- Sequential composition $a \cdot b$. -/
  | mul (a b : CircuitExpr) : CircuitExpr
  /-- Circuit adjoint/inverse $a^\dagger$. -/
  | inv (a : CircuitExpr) : CircuitExpr

/-- Conjugated phase rotation $c \, \hat{R}(t) \, c^\dagger$. -/
def CircuitExpr.refl (c : CircuitExpr) (t : ℝ) : CircuitExpr :=
  .mul (.mul c (.rot t)) (.inv c)

/-- Unfolding definition of `CircuitExpr.refl`. -/
theorem CircuitExpr.refl_def (c : CircuitExpr) (t : ℝ) :
    c.refl t = .mul (.mul c (.rot t)) (.inv c) := by rfl

section Eval
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate a `CircuitExpr` in `Matrix.unitaryGroup ι ℂ` with primitives `(U₀, H, ρ₀)`. -/
noncomputable def CircuitExpr.eval (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (hρ : ρ₀.IsHermitian) (U₀ : Matrix.unitaryGroup ι ℂ) :
    CircuitExpr → Matrix.unitaryGroup ι ℂ
  | .one => 1
  | .init => U₀
  | .ham t => expHermitian t H hH
  | .rot t => expHermitian t ρ₀ hρ
  | .mul a b => a.eval H ρ₀ hH hρ U₀ * b.eval H ρ₀ hH hρ U₀
  | .inv a => (a.eval H ρ₀ hH hρ U₀)⁻¹

section EvalSimp
variable (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
  (U₀ : Matrix.unitaryGroup ι ℂ)

@[simp] theorem CircuitExpr.eval_one : CircuitExpr.one.eval H ρ₀ hH hρ U₀ = 1 := by rfl
@[simp] theorem CircuitExpr.eval_init : CircuitExpr.init.eval H ρ₀ hH hρ U₀ = U₀ := by rfl
@[simp] theorem CircuitExpr.eval_ham (t : ℝ) :
    (CircuitExpr.ham t).eval H ρ₀ hH hρ U₀ = expHermitian t H hH := by rfl
@[simp] theorem CircuitExpr.eval_rot (t : ℝ) :
    (CircuitExpr.rot t).eval H ρ₀ hH hρ U₀ = expHermitian t ρ₀ hρ := by rfl
@[simp] theorem CircuitExpr.eval_mul (a b : CircuitExpr) :
    (CircuitExpr.mul a b).eval H ρ₀ hH hρ U₀ =
      a.eval H ρ₀ hH hρ U₀ * b.eval H ρ₀ hH hρ U₀ := by rfl
@[simp] theorem CircuitExpr.eval_inv (a : CircuitExpr) :
    (CircuitExpr.inv a).eval H ρ₀ hH hρ U₀ = (a.eval H ρ₀ hH hρ U₀)⁻¹ := by rfl
@[simp] theorem CircuitExpr.eval_refl (c : CircuitExpr) (t : ℝ) :
    (c.refl t).eval H ρ₀ hH hρ U₀ =
      c.eval H ρ₀ hH hρ U₀ * expHermitian t ρ₀ hρ * (c.eval H ρ₀ hH hρ U₀)⁻¹ := by rfl

end EvalSimp
end Eval

/-- Number of $U_0$ primitive queries in a `CircuitExpr`. -/
def CircuitExpr.countU0 : CircuitExpr → ℕ
  | .one => 0 | .init => 1 | .ham _ => 0 | .rot _ => 0
  | .mul a b => a.countU0 + b.countU0 | .inv a => a.countU0

/-- Number of Hamiltonian evolution primitives $\hat{H} = e^{itH}$ in a `CircuitExpr`. -/
def CircuitExpr.countHam : CircuitExpr → ℕ
  | .one => 0 | .init => 0 | .ham _ => 1 | .rot _ => 0
  | .mul a b => a.countHam + b.countHam | .inv a => a.countHam

/-- Number of phase-rotation primitives $\hat{R} = e^{it\rho_0}$ in a `CircuitExpr`. -/
def CircuitExpr.countRot : CircuitExpr → ℕ
  | .one => 0 | .init => 0 | .ham _ => 0 | .rot _ => 1
  | .mul a b => a.countRot + b.countRot | .inv a => a.countRot

@[simp] theorem CircuitExpr.countU0_one : CircuitExpr.one.countU0 = 0 := by rfl
@[simp] theorem CircuitExpr.countU0_init : CircuitExpr.init.countU0 = 1 := by rfl
@[simp] theorem CircuitExpr.countU0_ham (t : ℝ) : (CircuitExpr.ham t).countU0 = 0 := by rfl
@[simp] theorem CircuitExpr.countU0_rot (t : ℝ) : (CircuitExpr.rot t).countU0 = 0 := by rfl
@[simp] theorem CircuitExpr.countU0_mul (a b : CircuitExpr) :
    (CircuitExpr.mul a b).countU0 = a.countU0 + b.countU0 := by rfl
@[simp] theorem CircuitExpr.countU0_inv (a : CircuitExpr) :
    (CircuitExpr.inv a).countU0 = a.countU0 := by rfl
@[simp] theorem CircuitExpr.countU0_refl (c : CircuitExpr) (t : ℝ) :
    (c.refl t).countU0 = 2 * c.countU0 := by
  simp only [refl_def, countU0_mul, countU0_rot, countU0_inv, add_zero]; ring

@[simp] theorem CircuitExpr.countHam_one : CircuitExpr.one.countHam = 0 := by rfl
@[simp] theorem CircuitExpr.countHam_init : CircuitExpr.init.countHam = 0 := by rfl
@[simp] theorem CircuitExpr.countHam_ham (t : ℝ) : (CircuitExpr.ham t).countHam = 1 := by rfl
@[simp] theorem CircuitExpr.countHam_rot (t : ℝ) : (CircuitExpr.rot t).countHam = 0 := by rfl
@[simp] theorem CircuitExpr.countHam_mul (a b : CircuitExpr) :
    (CircuitExpr.mul a b).countHam = a.countHam + b.countHam := by rfl
@[simp] theorem CircuitExpr.countHam_inv (a : CircuitExpr) :
    (CircuitExpr.inv a).countHam = a.countHam := by rfl
@[simp] theorem CircuitExpr.countHam_refl (c : CircuitExpr) (t : ℝ) :
    (c.refl t).countHam = 2 * c.countHam := by
  simp only [refl_def, countHam_mul, countHam_rot, countHam_inv, add_zero]; ring

@[simp] theorem CircuitExpr.countRot_one : CircuitExpr.one.countRot = 0 := by rfl
@[simp] theorem CircuitExpr.countRot_init : CircuitExpr.init.countRot = 0 := by rfl
@[simp] theorem CircuitExpr.countRot_ham (t : ℝ) : (CircuitExpr.ham t).countRot = 0 := by rfl
@[simp] theorem CircuitExpr.countRot_rot (t : ℝ) : (CircuitExpr.rot t).countRot = 1 := by rfl
@[simp] theorem CircuitExpr.countRot_mul (a b : CircuitExpr) :
    (CircuitExpr.mul a b).countRot = a.countRot + b.countRot := by rfl
@[simp] theorem CircuitExpr.countRot_inv (a : CircuitExpr) :
    (CircuitExpr.inv a).countRot = a.countRot := by rfl
@[simp] theorem CircuitExpr.countRot_refl (c : CircuitExpr) (t : ℝ) :
    (c.refl t).countRot = 2 * c.countRot + 1 := by
  simp only [refl_def, countRot_mul, countRot_rot, countRot_inv]; ring

/-- Syntax tree for the descending memory-reflection product `reflectionProdDesc`. -/
def reflectionProdDescCircuit : (k : ℕ) → (Fin k → CircuitExpr) → (Fin k → ℝ) → CircuitExpr
  | 0, _, _ => .one
  | k + 1, U, θ =>
      .mul ((U (Fin.last k)).refl (θ (Fin.last k)))
        (reflectionProdDescCircuit k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc))

/-- Syntax tree for the ascending inverse memory-reflection product `reflectionProdAsc`. -/
def reflectionProdAscCircuit : (k : ℕ) → (Fin k → CircuitExpr) → (Fin k → ℝ) → CircuitExpr
  | 0, _, _ => .one
  | k + 1, U, θ =>
      .mul ((U 0).refl (-(θ 0)))
        (reflectionProdAscCircuit k (fun j ↦ U j.succ) (fun j ↦ θ j.succ))

@[simp] theorem reflectionProdDescCircuit_zero (U : Fin 0 → CircuitExpr) (θ : Fin 0 → ℝ) :
    reflectionProdDescCircuit 0 U θ = .one := by rfl

theorem reflectionProdDescCircuit_succ (k : ℕ) (U : Fin (k + 1) → CircuitExpr)
    (θ : Fin (k + 1) → ℝ) :
    reflectionProdDescCircuit (k + 1) U θ =
      .mul ((U (Fin.last k)).refl (θ (Fin.last k)))
        (reflectionProdDescCircuit k (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc)) := by rfl

@[simp] theorem reflectionProdAscCircuit_zero (U : Fin 0 → CircuitExpr) (θ : Fin 0 → ℝ) :
    reflectionProdAscCircuit 0 U θ = .one := by rfl

theorem reflectionProdAscCircuit_succ (k : ℕ) (U : Fin (k + 1) → CircuitExpr)
    (θ : Fin (k + 1) → ℝ) :
    reflectionProdAscCircuit (k + 1) U θ =
      .mul ((U 0).refl (-(θ 0)))
        (reflectionProdAscCircuit k (fun j ↦ U j.succ) (fun j ↦ θ j.succ)) := by rfl

/-- Evaluation of `reflectionProdDescCircuit` equals `reflectionProdDesc`. -/
theorem eval_reflectionProdDescCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdDescCircuit k U θ).eval H ρ₀ hH hρ U₀ =
        reflectionProdDesc ρ₀ hρ k (fun j ↦ (U j).eval H ρ₀ hH hρ U₀) θ
  | 0, _, _ => by simp [reflectionProdDesc_zero]
  | k + 1, U, θ => by
      simp only [reflectionProdDescCircuit_succ, CircuitExpr.eval_mul, CircuitExpr.eval_refl,
        reflectionProdDesc_succ]
      rw [eval_reflectionProdDescCircuit H ρ₀ hH hρ U₀ k
        (fun j ↦ U j.castSucc) (fun j ↦ θ j.castSucc)]

/-- Evaluation of `reflectionProdAscCircuit` equals `reflectionProdAsc`. -/
theorem eval_reflectionProdAscCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdAscCircuit k U θ).eval H ρ₀ hH hρ U₀ =
        reflectionProdAsc ρ₀ hρ k (fun j ↦ (U j).eval H ρ₀ hH hρ U₀) θ
  | 0, _, _ => by simp [reflectionProdAsc_zero]
  | k + 1, U, θ => by
      simp only [reflectionProdAscCircuit_succ, CircuitExpr.eval_mul, CircuitExpr.eval_refl,
        reflectionProdAsc_succ]
      rw [eval_reflectionProdAscCircuit H ρ₀ hH hρ U₀ k (fun j ↦ U j.succ) (fun j ↦ θ j.succ)]

@[simp] theorem countU0_reflectionProdDescCircuit :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdDescCircuit k U θ).countU0 = 2 * ∑ j : Fin k, (U j).countU0
  | 0, _, _ => by simp
  | k + 1, U, θ => by
      rw [reflectionProdDescCircuit_succ, CircuitExpr.countU0_mul, CircuitExpr.countU0_refl,
        countU0_reflectionProdDescCircuit k, Fin.sum_univ_castSucc]; ring

@[simp] theorem countHam_reflectionProdDescCircuit :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdDescCircuit k U θ).countHam = 2 * ∑ j : Fin k, (U j).countHam
  | 0, _, _ => by simp
  | k + 1, U, θ => by
      rw [reflectionProdDescCircuit_succ, CircuitExpr.countHam_mul, CircuitExpr.countHam_refl,
        countHam_reflectionProdDescCircuit k, Fin.sum_univ_castSucc]; ring

@[simp] theorem countRot_reflectionProdDescCircuit :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdDescCircuit k U θ).countRot = k + 2 * ∑ j : Fin k, (U j).countRot
  | 0, _, _ => by simp
  | k + 1, U, θ => by
      rw [reflectionProdDescCircuit_succ, CircuitExpr.countRot_mul, CircuitExpr.countRot_refl,
        countRot_reflectionProdDescCircuit k, Fin.sum_univ_castSucc]; ring

@[simp] theorem countU0_reflectionProdAscCircuit :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdAscCircuit k U θ).countU0 = 2 * ∑ j : Fin k, (U j).countU0
  | 0, _, _ => by simp
  | k + 1, U, θ => by
      rw [reflectionProdAscCircuit_succ, CircuitExpr.countU0_mul, CircuitExpr.countU0_refl,
        countU0_reflectionProdAscCircuit k, Fin.sum_univ_succ]; ring

@[simp] theorem countHam_reflectionProdAscCircuit :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdAscCircuit k U θ).countHam = 2 * ∑ j : Fin k, (U j).countHam
  | 0, _, _ => by simp
  | k + 1, U, θ => by
      rw [reflectionProdAscCircuit_succ, CircuitExpr.countHam_mul, CircuitExpr.countHam_refl,
        countHam_reflectionProdAscCircuit k, Fin.sum_univ_succ]; ring

@[simp] theorem countRot_reflectionProdAscCircuit :
    ∀ (k : ℕ) (U : Fin k → CircuitExpr) (θ : Fin k → ℝ),
      (reflectionProdAscCircuit k U θ).countRot = k + 2 * ∑ j : Fin k, (U j).countRot
  | 0, _, _ => by simp
  | k + 1, U, θ => by
      rw [reflectionProdAscCircuit_succ, CircuitExpr.countRot_mul, CircuitExpr.countRot_refl,
        countRot_reflectionProdAscCircuit k, Fin.sum_univ_succ]; ring

/-- Leading-order DB-QITE update step operator as a `CircuitExpr`. -/
noncomputable def dbqiteStepCircuit (μ : ℝ) (c : CircuitExpr) : CircuitExpr :=
  .mul (.mul (.ham (Real.sqrt μ)) (c.refl (Real.sqrt μ))) (.ham (-Real.sqrt μ))

/-- Leading-order DB-QITE circuit sequence $U_k^{\mathrm{DB\text{-}QITE}}$. -/
noncomputable def dbqiteCircuit (μ : ℕ → ℝ) : ℕ → CircuitExpr
  | 0 => .init
  | k + 1 => .mul (dbqiteStepCircuit (μ k) (dbqiteCircuit μ k)) (dbqiteCircuit μ k)

@[simp] theorem dbqiteCircuit_zero (μ : ℕ → ℝ) : dbqiteCircuit μ 0 = .init := by rfl

theorem dbqiteCircuit_succ (μ : ℕ → ℝ) (k : ℕ) :
    dbqiteCircuit μ (k + 1) =
      .mul (dbqiteStepCircuit (μ k) (dbqiteCircuit μ k)) (dbqiteCircuit μ k) := by rfl

/-- Exact correspondence between `dbqiteCircuit` and `dbqiteIter`. -/
theorem eval_dbqiteCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) :
    ∀ k : ℕ, (dbqiteCircuit μ k).eval H ρ₀ hH hρ U₀ = dbqiteIter H ρ₀ hH hρ U₀ μ k
  | 0 => by simp [dbqiteIter_zero]
  | k + 1 => by
      simp only [dbqiteCircuit_succ, dbqiteStepCircuit, CircuitExpr.eval_mul,
        CircuitExpr.eval_ham, CircuitExpr.eval_refl, dbqiteIter_succ, dbqiteStep_def,
        dbqiteStepUnitary_def]
      rw [eval_dbqiteCircuit H ρ₀ hH hρ U₀ μ k]

/-- Higher-order DB-QITE step operator (Eqs. (580)--(585)) as a `CircuitExpr`. -/
noncomputable def higherOrderDbqiteStepCircuit (μ : ℝ) (c : CircuitExpr) : CircuitExpr :=
  let φ := goldenRatio; let s := Real.sqrt μ
  .mul (.mul (.mul (.mul (.ham (φ * s)) (c.refl (φ * s))) (.ham (-s)))
    (c.refl (-(1 + φ) * s))) (.ham ((1 - φ) * s))

/-- Higher-order DB-QITE circuit sequence. -/
noncomputable def higherOrderDbqiteCircuit (μ : ℕ → ℝ) : ℕ → CircuitExpr
  | 0 => .init
  | k + 1 =>
      .mul (higherOrderDbqiteStepCircuit (μ k) (higherOrderDbqiteCircuit μ k))
        (higherOrderDbqiteCircuit μ k)

@[simp] theorem higherOrderDbqiteCircuit_zero (μ : ℕ → ℝ) :
    higherOrderDbqiteCircuit μ 0 = .init := by rfl

theorem higherOrderDbqiteCircuit_succ (μ : ℕ → ℝ) (k : ℕ) :
    higherOrderDbqiteCircuit μ (k + 1) =
      .mul (higherOrderDbqiteStepCircuit (μ k) (higherOrderDbqiteCircuit μ k))
        (higherOrderDbqiteCircuit μ k) := by rfl

/-- Exact correspondence between `higherOrderDbqiteCircuit` and `higherOrderDbqiteIter`. -/
theorem eval_higherOrderDbqiteCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ : ℕ → ℝ) :
    ∀ k : ℕ,
      (higherOrderDbqiteCircuit μ k).eval H ρ₀ hH hρ U₀ =
        higherOrderDbqiteIter H ρ₀ hH hρ U₀ μ k
  | 0 => by simp [higherOrderDbqiteIter_zero]
  | k + 1 => by
      simp only [higherOrderDbqiteCircuit_succ, higherOrderDbqiteStepCircuit,
        CircuitExpr.eval_mul, CircuitExpr.eval_ham, CircuitExpr.eval_refl,
        higherOrderDbqiteIter_succ, higherOrderDbqiteStepUnitary_def]
      rw [eval_higherOrderDbqiteCircuit H ρ₀ hH hρ U₀ μ k]

/-- Leading-order QCGD update step operator (Eq. (295)) as a `CircuitExpr`. -/
noncomputable def qcgdStepCircuit (k : ℕ) (U : Fin (k + 1) → CircuitExpr)
    (μ_k : ℝ) (θ : Fin k → ℝ) : CircuitExpr :=
  let uk := U (Fin.last k); let prevU : Fin k → CircuitExpr := fun j ↦ U j.castSucc
  .mul (.mul (.mul (.mul (.ham (Real.sqrt μ_k)) (uk.refl (Real.sqrt μ_k)))
    (reflectionProdDescCircuit k prevU θ)) (.ham (-Real.sqrt μ_k)))
    (reflectionProdAscCircuit k prevU θ)

/-- Leading-order QCGD circuit sequence $U_k^{\mathrm{QCGD}}$. -/
noncomputable def qcgdCircuit (μ γ : ℕ → ℝ) : ℕ → CircuitExpr
  | 0 => .init
  | k + 1 =>
      let prev : Fin (k + 1) → CircuitExpr := fun j ↦ qcgdCircuit μ γ j.1
      .mul (qcgdStepCircuit k prev (μ k) (fun j ↦ qcgdTheta (μ k) γ k j.1))
        (qcgdCircuit μ γ k)
termination_by k => k
decreasing_by all_goals omega

@[simp] theorem qcgdCircuit_zero (μ γ : ℕ → ℝ) : qcgdCircuit μ γ 0 = .init := by rw [qcgdCircuit]

theorem qcgdCircuit_succ (μ γ : ℕ → ℝ) (k : ℕ) :
    qcgdCircuit μ γ (k + 1) =
      .mul (qcgdStepCircuit k (fun j ↦ qcgdCircuit μ γ j.1) (μ k)
          (fun j ↦ qcgdTheta (μ k) γ k j.1)) (qcgdCircuit μ γ k) := by rw [qcgdCircuit]

/-- Exact correspondence between `qcgdCircuit` and `qcgdIter`. -/
theorem eval_qcgdCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) :
    ∀ k : ℕ, (qcgdCircuit μ γ k).eval H ρ₀ hH hρ U₀ = qcgdIter H ρ₀ hH hρ U₀ μ γ k
  | 0 => by simp [qcgdIter_zero]
  | k + 1 => by
      have ih : ∀ j ≤ k, (qcgdCircuit μ γ j).eval H ρ₀ hH hρ U₀ =
          qcgdIter H ρ₀ hH hρ U₀ μ γ j :=
        fun j _ ↦ eval_qcgdCircuit H ρ₀ hH hρ U₀ μ γ j
      have hprev : (fun j : Fin k ↦ (qcgdCircuit μ γ j.castSucc.1).eval H ρ₀ hH hρ U₀) =
          fun j : Fin k ↦ qcgdIter H ρ₀ hH hρ U₀ μ γ j.castSucc.1 := by
        funext j; exact ih j.1 (Nat.le_of_lt j.2)
      simp only [qcgdCircuit_succ, qcgdStepCircuit, CircuitExpr.eval_mul, CircuitExpr.eval_ham,
        CircuitExpr.eval_refl, eval_reflectionProdDescCircuit, eval_reflectionProdAscCircuit,
        qcgdIter_succ, qcgdStepWithParams_def, qcgdStepUnitary_def, Fin.val_last, ih k le_rfl]
      rw [hprev]

/-- Higher-order QCGD update step operator (Eqs. (602)--(608)) as a `CircuitExpr`. -/
noncomputable def higherOrderQcgdStepCircuit (k : ℕ) (U : Fin (k + 1) → CircuitExpr)
    (μ_k : ℝ) (θ : Fin k → ℝ) : CircuitExpr :=
  let φ := goldenRatio; let s := Real.sqrt μ_k
  let uk := U (Fin.last k); let prevU : Fin k → CircuitExpr := fun j ↦ U j.castSucc
  .mul (.mul (.mul (.mul (.mul (.mul (.mul (.ham (φ * s)) (uk.refl (φ * s)))
    (reflectionProdDescCircuit k prevU (fun j ↦ φ * θ j))) (.ham (-s)))
    (reflectionProdAscCircuit k prevU (fun j ↦ (1 + φ) * θ j))) (uk.refl (-(1 + φ) * s)))
    (.ham ((1 - φ) * s))) (reflectionProdAscCircuit k prevU (fun j ↦ -(θ j)))

/-- Higher-order QCGD circuit sequence. -/
noncomputable def higherOrderQcgdCircuit (μ γ : ℕ → ℝ) : ℕ → CircuitExpr
  | 0 => .init
  | k + 1 =>
      let prev : Fin (k + 1) → CircuitExpr := fun j ↦ higherOrderQcgdCircuit μ γ j.1
      .mul (higherOrderQcgdStepCircuit k prev (μ k) (fun j ↦ qcgdTheta (μ k) γ k j.1))
        (higherOrderQcgdCircuit μ γ k)
termination_by k => k
decreasing_by all_goals omega

@[simp] theorem higherOrderQcgdCircuit_zero (μ γ : ℕ → ℝ) :
    higherOrderQcgdCircuit μ γ 0 = .init := by rw [higherOrderQcgdCircuit]

theorem higherOrderQcgdCircuit_succ (μ γ : ℕ → ℝ) (k : ℕ) :
    higherOrderQcgdCircuit μ γ (k + 1) =
      .mul (higherOrderQcgdStepCircuit k (fun j ↦ higherOrderQcgdCircuit μ γ j.1) (μ k)
          (fun j ↦ qcgdTheta (μ k) γ k j.1))
        (higherOrderQcgdCircuit μ γ k) := by rw [higherOrderQcgdCircuit]

/-- Exact correspondence between `higherOrderQcgdCircuit` and `higherOrderQcgdIter`. -/
theorem eval_higherOrderQcgdCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ₀ : Matrix ι ι ℂ) (hH : H.IsHermitian) (hρ : ρ₀.IsHermitian)
    (U₀ : Matrix.unitaryGroup ι ℂ) (μ γ : ℕ → ℝ) :
    ∀ k : ℕ,
      (higherOrderQcgdCircuit μ γ k).eval H ρ₀ hH hρ U₀ =
        higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ k
  | 0 => by simp [higherOrderQcgdIter_zero]
  | k + 1 => by
      have ih : ∀ j ≤ k, (higherOrderQcgdCircuit μ γ j).eval H ρ₀ hH hρ U₀ =
          higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ j :=
        fun j _ ↦ eval_higherOrderQcgdCircuit H ρ₀ hH hρ U₀ μ γ j
      have hprev :
          (fun j : Fin k ↦ (higherOrderQcgdCircuit μ γ j.castSucc.1).eval H ρ₀ hH hρ U₀) =
          fun j : Fin k ↦ higherOrderQcgdIter H ρ₀ hH hρ U₀ μ γ j.castSucc.1 := by
        funext j; exact ih j.1 (Nat.le_of_lt j.2)
      simp only [higherOrderQcgdCircuit_succ, higherOrderQcgdStepCircuit, CircuitExpr.eval_mul,
        CircuitExpr.eval_ham, CircuitExpr.eval_refl, eval_reflectionProdDescCircuit,
        eval_reflectionProdAscCircuit, higherOrderQcgdIter_succ,
        higherOrderQcgdStepWithParams_def, higherOrderQcgdStepUnitary_def, Fin.val_last,
        ih k le_rfl]
      rw [hprev]

end CircuitAST

section GeneralRecurrences

/-- Closed-form solution to the affine recurrence $N(k+1) = \alpha + \beta N(k)$ with
$N(1) = \gamma$ and $\beta \ne 1$ for $k \ge 1$ (Eqs. (619)--(626)). -/
theorem affine_recurrence_solution {N : ℕ → ℝ} {α β γ : ℝ} (hβ : β ≠ 1)
    (h1 : N 1 = γ) (hrec : ∀ k ≥ 1, N (k + 1) = α + β * N k) :
    ∀ k ≥ 1, N k = -(α / (β - 1)) + (γ + α / (β - 1)) * β ^ (k - 1)
  | 0, hk => by omega
  | 1, _ => by simp [h1]
  | k + 2, _ => by
      have ih := affine_recurrence_solution hβ h1 hrec (k + 1) (by omega)
      rw [hrec (k + 1) (by omega), ih]
      have hsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
      have hk1 : k + 1 - 1 = k := rfl
      have hk2 : k + 2 - 1 = k + 1 := rfl
      rw [hk1, hk2, pow_succ']; field_simp; ring

/-- Natural-number specialization of `affine_recurrence_solution`. -/
theorem affine_recurrence_solution_nat {N : ℕ → ℕ} {α β γ : ℕ} (hβ : β ≠ 1)
    (h1 : N 1 = γ) (hrec : ∀ k ≥ 1, N (k + 1) = α + β * N k) {k : ℕ} (hk : 1 ≤ k) :
    (N k : ℝ) = -((α : ℝ) / ((β : ℝ) - 1)) +
      ((γ : ℝ) + (α : ℝ) / ((β : ℝ) - 1)) * (β : ℝ) ^ (k - 1) := by
  have hβ' : (β : ℝ) ≠ 1 := by exact_mod_cast hβ
  have h1' : ((N 1 : ℕ) : ℝ) = (γ : ℝ) := by exact_mod_cast h1
  have hrec' : ∀ m ≥ 1, ((N (m + 1) : ℕ) : ℝ) = (α : ℝ) + (β : ℝ) * (N m : ℝ) :=
    fun m hm ↦ by exact_mod_cast hrec m hm
  exact affine_recurrence_solution (N := fun n ↦ (N n : ℝ)) hβ' h1' hrec' k hk

/-- Elimination of the cumulative sum in Eq. (661) over $\mathbb{R}$, yielding Eq. (666) for
all $k \ge 2$. -/
theorem cumulative_sum_elimination {N : ℕ → ℝ} {a b c d : ℝ}
    (hrec : ∀ k ≥ 1,
      N (k + 1) = a * (k : ℝ) + b + c * (∑ j ∈ Finset.Ico 1 k, N j) + d * N k)
    {k : ℕ} (hk : 2 ≤ k) :
    N (k + 1) = a + (d + 1) * N k + (c - d) * N (k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  have hnext := hrec k hk1
  have hprev := hrec (k - 1) hkm1
  have hsucc : (k - 1) + 1 = k := by omega
  rw [hsucc] at hprev
  have hsum : ∑ j ∈ Finset.Ico 1 k, N j =
      (∑ j ∈ Finset.Ico 1 (k - 1), N j) + N (k - 1) := by
    conv_lhs => rw [← hsucc]
    exact Finset.sum_Ico_succ_top hkm1 N
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [hsum] at hnext; rw [hcast] at hprev; linarith

/-- Natural-number specialization of `cumulative_sum_elimination` when `d ≤ c`. -/
theorem cumulative_sum_elimination_nat {N : ℕ → ℕ} {a b c d : ℕ} (hdc : d ≤ c)
    (hrec : ∀ k ≥ 1,
      N (k + 1) = a * k + b + c * (∑ j ∈ Finset.Ico 1 k, N j) + d * N k)
    {k : ℕ} (hk : 2 ≤ k) :
    N (k + 1) = a + (d + 1) * N k + (c - d) * N (k - 1) := by
  have hrec' : ∀ m ≥ 1, ((N (m + 1) : ℕ) : ℝ) =
      (a : ℝ) * (m : ℝ) + (b : ℝ) + (c : ℝ) * (∑ j ∈ Finset.Ico 1 m, (N j : ℝ)) +
        (d : ℝ) * (N m : ℝ) := fun m hm ↦ by exact_mod_cast hrec m hm
  have hR := cumulative_sum_elimination (N := fun n ↦ (N n : ℝ)) hrec' hk
  have hsub : ((c - d : ℕ) : ℝ) = (c : ℝ) - (d : ℝ) := by rw [Nat.cast_sub hdc]
  rw [← hsub] at hR; exact_mod_cast hR

end GeneralRecurrences

section DbqiteComplexity

private theorem dbqite_pow_closed {N : ℕ → ℕ} {β : ℕ} (hβ : β ≠ 1) (h1 : N 1 = β)
    (hrec : ∀ k ≥ 1, N (k + 1) = β * N k) {k : ℕ} (hk : 1 ≤ k) :
    (N k : ℝ) = (β : ℝ) ^ k := by
  have h := affine_recurrence_solution_nat hβ h1 (fun m hm ↦ by rw [zero_add, hrec m hm]) hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [h]; simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_div, neg_zero, zero_add, pow_succ']
  ring

private theorem dbqite_affine_closed {N : ℕ → ℕ} {α β : ℕ} (hβ : β ≠ 1) (h1 : N 1 = α)
    (hrec : ∀ k ≥ 1, N (k + 1) = α + β * N k) {k : ℕ} (hk : 1 ≤ k) :
    (N k : ℝ) = ((α : ℝ) / ((β : ℝ) - 1)) * ((β : ℝ) ^ k - 1) := by
  have h := affine_recurrence_solution_nat hβ h1 hrec hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : ((β : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hβ)
  rw [h]; simp only [Nat.add_sub_cancel, pow_succ']; field_simp; ring

theorem dbqiteCircuit_countU0_zero (μ : ℕ → ℝ) : (dbqiteCircuit μ 0).countU0 = 1 := by simp
theorem dbqiteCircuit_countHam_zero (μ : ℕ → ℝ) : (dbqiteCircuit μ 0).countHam = 0 := by simp
theorem dbqiteCircuit_countRot_zero (μ : ℕ → ℝ) : (dbqiteCircuit μ 0).countRot = 0 := by simp

theorem dbqiteCircuit_countU0_succ (μ : ℕ → ℝ) (k : ℕ) :
    (dbqiteCircuit μ (k + 1)).countU0 = 3 * (dbqiteCircuit μ k).countU0 := by
  rw [dbqiteCircuit_succ]; simp only [dbqiteStepCircuit, CircuitExpr.countU0_mul,
    CircuitExpr.countU0_ham, CircuitExpr.countU0_refl, zero_add, add_zero]; ring

theorem dbqiteCircuit_countHam_succ (μ : ℕ → ℝ) (k : ℕ) :
    (dbqiteCircuit μ (k + 1)).countHam = 2 + 3 * (dbqiteCircuit μ k).countHam := by
  rw [dbqiteCircuit_succ]; simp only [dbqiteStepCircuit, CircuitExpr.countHam_mul,
    CircuitExpr.countHam_ham, CircuitExpr.countHam_refl]; ring

theorem dbqiteCircuit_countRot_succ (μ : ℕ → ℝ) (k : ℕ) :
    (dbqiteCircuit μ (k + 1)).countRot = 1 + 3 * (dbqiteCircuit μ k).countRot := by
  rw [dbqiteCircuit_succ]; simp only [dbqiteStepCircuit, CircuitExpr.countRot_mul,
    CircuitExpr.countRot_ham, CircuitExpr.countRot_refl, zero_add, add_zero]; ring

theorem dbqiteCircuit_countU0_one (μ : ℕ → ℝ) : (dbqiteCircuit μ 1).countU0 = 3 := by
  rw [dbqiteCircuit_countU0_succ, dbqiteCircuit_countU0_zero]

theorem dbqiteCircuit_countHam_one (μ : ℕ → ℝ) : (dbqiteCircuit μ 1).countHam = 2 := by
  rw [dbqiteCircuit_countHam_succ, dbqiteCircuit_countHam_zero]

theorem dbqiteCircuit_countRot_one (μ : ℕ → ℝ) : (dbqiteCircuit μ 1).countRot = 1 := by
  rw [dbqiteCircuit_countRot_succ, dbqiteCircuit_countRot_zero]

/-- Exact closed form $N_{U_0}(k) = 3^k$ for leading-order DB-QITE (Eq. (637)). -/
theorem dbqiteCircuit_countU0_closed (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((dbqiteCircuit μ k).countU0 : ℝ) = (3 : ℝ) ^ k :=
  dbqite_pow_closed (N := fun n ↦ (dbqiteCircuit μ n).countU0) (by decide)
    (dbqiteCircuit_countU0_one μ) (fun m _ ↦ dbqiteCircuit_countU0_succ μ m) hk

/-- Exact closed form $N_{\hat{H}}(k) = 3^k - 1$ for leading-order DB-QITE (Eq. (638)). -/
theorem dbqiteCircuit_countHam_closed (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((dbqiteCircuit μ k).countHam : ℝ) = (3 : ℝ) ^ k - 1 := by
  rw [dbqite_affine_closed (N := fun n ↦ (dbqiteCircuit μ n).countHam) (by decide)
    (dbqiteCircuit_countHam_one μ) (fun m _ ↦ dbqiteCircuit_countHam_succ μ m) hk]; norm_num

/-- Exact closed form $N_{\hat{R}}(k) = (3^k - 1)/2$ for leading-order DB-QITE (Eq. (639)). -/
theorem dbqiteCircuit_countRot_closed (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((dbqiteCircuit μ k).countRot : ℝ) = ((3 : ℝ) ^ k - 1) / 2 := by
  rw [dbqite_affine_closed (N := fun n ↦ (dbqiteCircuit μ n).countRot) (by decide)
    (dbqiteCircuit_countRot_one μ) (fun m _ ↦ dbqiteCircuit_countRot_succ μ m) hk]; norm_num; ring

theorem higherOrderDbqiteCircuit_countU0_zero (μ : ℕ → ℝ) :
    (higherOrderDbqiteCircuit μ 0).countU0 = 1 := by simp
theorem higherOrderDbqiteCircuit_countHam_zero (μ : ℕ → ℝ) :
    (higherOrderDbqiteCircuit μ 0).countHam = 0 := by simp
theorem higherOrderDbqiteCircuit_countRot_zero (μ : ℕ → ℝ) :
    (higherOrderDbqiteCircuit μ 0).countRot = 0 := by simp

theorem higherOrderDbqiteCircuit_countU0_succ (μ : ℕ → ℝ) (k : ℕ) :
    (higherOrderDbqiteCircuit μ (k + 1)).countU0 =
      5 * (higherOrderDbqiteCircuit μ k).countU0 := by
  rw [higherOrderDbqiteCircuit_succ]; simp only [higherOrderDbqiteStepCircuit,
    CircuitExpr.countU0_mul, CircuitExpr.countU0_ham, CircuitExpr.countU0_refl,
    zero_add, add_zero]; ring

theorem higherOrderDbqiteCircuit_countHam_succ (μ : ℕ → ℝ) (k : ℕ) :
    (higherOrderDbqiteCircuit μ (k + 1)).countHam =
      3 + 5 * (higherOrderDbqiteCircuit μ k).countHam := by
  rw [higherOrderDbqiteCircuit_succ]; simp only [higherOrderDbqiteStepCircuit,
    CircuitExpr.countHam_mul, CircuitExpr.countHam_ham, CircuitExpr.countHam_refl]; ring

theorem higherOrderDbqiteCircuit_countRot_succ (μ : ℕ → ℝ) (k : ℕ) :
    (higherOrderDbqiteCircuit μ (k + 1)).countRot =
      2 + 5 * (higherOrderDbqiteCircuit μ k).countRot := by
  rw [higherOrderDbqiteCircuit_succ]; simp only [higherOrderDbqiteStepCircuit,
    CircuitExpr.countRot_mul, CircuitExpr.countRot_ham, CircuitExpr.countRot_refl,
    zero_add, add_zero]; ring

theorem higherOrderDbqiteCircuit_countU0_one (μ : ℕ → ℝ) :
    (higherOrderDbqiteCircuit μ 1).countU0 = 5 := by
  rw [higherOrderDbqiteCircuit_countU0_succ, higherOrderDbqiteCircuit_countU0_zero]

theorem higherOrderDbqiteCircuit_countHam_one (μ : ℕ → ℝ) :
    (higherOrderDbqiteCircuit μ 1).countHam = 3 := by
  rw [higherOrderDbqiteCircuit_countHam_succ, higherOrderDbqiteCircuit_countHam_zero]

theorem higherOrderDbqiteCircuit_countRot_one (μ : ℕ → ℝ) :
    (higherOrderDbqiteCircuit μ 1).countRot = 2 := by
  rw [higherOrderDbqiteCircuit_countRot_succ, higherOrderDbqiteCircuit_countRot_zero]

/-- Exact closed form $N_{U_0}(k) = 5^k$ for higher-order DB-QITE (Eq. (650)). -/
theorem higherOrderDbqiteCircuit_countU0_closed (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((higherOrderDbqiteCircuit μ k).countU0 : ℝ) = (5 : ℝ) ^ k :=
  dbqite_pow_closed (N := fun n ↦ (higherOrderDbqiteCircuit μ n).countU0) (by decide)
    (higherOrderDbqiteCircuit_countU0_one μ)
    (fun m _ ↦ higherOrderDbqiteCircuit_countU0_succ μ m) hk

/-- Exact closed form $N_{\hat{H}}(k) = \frac{3}{4}(5^k - 1)$ for higher-order DB-QITE
(Eq. (651)). -/
theorem higherOrderDbqiteCircuit_countHam_closed (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((higherOrderDbqiteCircuit μ k).countHam : ℝ) = 3 / 4 * ((5 : ℝ) ^ k - 1) := by
  rw [dbqite_affine_closed (N := fun n ↦ (higherOrderDbqiteCircuit μ n).countHam) (by decide)
    (higherOrderDbqiteCircuit_countHam_one μ)
    (fun m _ ↦ higherOrderDbqiteCircuit_countHam_succ μ m) hk]; norm_num

/-- Exact closed form $N_{\hat{R}}(k) = (5^k - 1)/2$ for higher-order DB-QITE (Eq. (652)). -/
theorem higherOrderDbqiteCircuit_countRot_closed (μ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((higherOrderDbqiteCircuit μ k).countRot : ℝ) = ((5 : ℝ) ^ k - 1) / 2 := by
  rw [dbqite_affine_closed (N := fun n ↦ (higherOrderDbqiteCircuit μ n).countRot) (by decide)
    (higherOrderDbqiteCircuit_countRot_one μ)
    (fun m _ ↦ higherOrderDbqiteCircuit_countRot_succ μ m) hk]; norm_num; ring

end DbqiteComplexity

section QcgdComplexity

private theorem sum_range_eq_bot_add_ico (f : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, f j = f 0 + ∑ j ∈ Finset.Ico 1 k, f j := by
  rw [Finset.range_eq_Ico, ← Finset.sum_eq_sum_Ico_succ_bot hk f]

private theorem cumulative_sum_elimination_nat_from_one {N : ℕ → ℕ} {a b c d : ℕ} (hdc : d ≤ c)
    (hrec : ∀ k ≥ 1, N (k + 1) = a * k + b + c * (∑ j ∈ Finset.Ico 1 k, N j) + d * N k)
    (hk1 : N 2 = a + (d + 1) * N 1 + (c - d) * N 0) {k : ℕ} (hk : 1 ≤ k) :
    N (k + 1) = a + (d + 1) * N k + (c - d) * N (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact hk1
  · exact cumulative_sum_elimination_nat hdc hrec hk2

private theorem two_step_recurrence_unique (f g : ℕ → ℝ) (a b c : ℝ)
    (hf1 : f 1 = g 1) (hf2 : f 2 = g 2)
    (hf : ∀ k ≥ 2, f (k + 1) = a + b * f k + c * f (k - 1))
    (hg : ∀ k ≥ 2, g (k + 1) = a + b * g k + c * g (k - 1)) :
    ∀ k ≥ 1, f k = g k
  | 0, hk => by omega
  | 1, _ => hf1
  | 2, _ => hf2
  | k + 3, _ => by
      have h1 := two_step_recurrence_unique f g a b c hf1 hf2 hf hg (k + 2) (by omega)
      have h0 := two_step_recurrence_unique f g a b c hf1 hf2 hf hg (k + 1) (by omega)
      have hsub : k + 2 - 1 = k + 1 := rfl
      rw [hf (k + 2) (by omega), hg (k + 2) (by omega), hsub, h1, h0]

private theorem two_step_ansatz_rec (a b c₀ cₘ cₚ rₘ rₚ : ℝ)
    (hc0 : c₀ = a + b * c₀ + c₀) (hrm : rₘ ^ 2 = b * rₘ + 1) (hrp : rₚ ^ 2 = b * rₚ + 1) :
    ∀ k ≥ 2, (c₀ + cₘ * rₘ ^ (k + 1) + cₚ * rₚ ^ ((k + 1) - 1)) =
      a + b * (c₀ + cₘ * rₘ ^ k + cₚ * rₚ ^ (k - 1)) +
        1 * (c₀ + cₘ * rₘ ^ (k - 1) + cₚ * rₚ ^ ((k - 1) - 1)) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h0 : m + 2 + 1 - 1 = m + 2 := rfl
  have h1 : m + 2 - 1 = m + 1 := rfl
  have h2 : m + 1 - 1 = m := rfl
  rw [h0, h1, h2]
  have hrp2 : rₚ ^ (m + 2) = rₚ ^ 2 * rₚ ^ m := by ring
  have hrp1 : rₚ ^ (m + 1) = rₚ * rₚ ^ m := by ring
  have hrm3 : rₘ ^ (m + 2 + 1) = rₘ ^ 2 * rₘ ^ (m + 1) := by ring
  have hrm2 : rₘ ^ (m + 2) = rₘ * rₘ ^ (m + 1) := by ring
  rw [hrp2, hrp1, hrm3, hrm2, hrm, hrp]; linarith

private theorem two_step_nat_closed {N : ℕ → ℕ} {a b : ℕ} (c₀ cₘ cₚ rₘ rₚ : ℝ)
    (hc₀ : c₀ = (a : ℝ) + (b : ℝ) * c₀ + c₀)
    (hrm : rₘ ^ 2 = (b : ℝ) * rₘ + 1) (hrp : rₚ ^ 2 = (b : ℝ) * rₚ + 1)
    (h1 : (N 1 : ℝ) = c₀ + cₘ * rₘ + cₚ) (h2 : (N 2 : ℝ) = c₀ + cₘ * rₘ ^ 2 + cₚ * rₚ)
    (hrec : ∀ m ≥ 2, N (m + 1) = a + b * N m + N (m - 1)) :
    ∀ k ≥ 1, (N k : ℝ) = c₀ + cₘ * rₘ ^ k + cₚ * rₚ ^ (k - 1) := by
  refine two_step_recurrence_unique (fun n ↦ (N n : ℝ))
    (fun n ↦ c₀ + cₘ * rₘ ^ n + cₚ * rₚ ^ (n - 1)) (a : ℝ) (b : ℝ) 1 (by simpa using h1)
    (by simpa using h2) (fun m hm ↦ ?_)
    (two_step_ansatz_rec (a : ℝ) (b : ℝ) c₀ cₘ cₚ rₘ rₚ hc₀ hrm hrp)
  have h : ((N (m + 1) : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) * (N m : ℝ) + (N (m - 1) : ℝ) := by
    exact_mod_cast hrec m hm
  linarith

private theorem two_step_homog_closed {N : ℕ → ℕ} {b : ℕ} (d₁ d₂ r₁ r₂ s : ℝ)
    (hr₁ : r₁ ^ 2 = (b : ℝ) * r₁ + 1) (hr₂ : r₂ ^ 2 = (b : ℝ) * r₂ + 1)
    (h1 : (N 1 : ℝ) = (d₁ * r₁ + d₂ * r₂) / s)
    (h2 : (N 2 : ℝ) = (d₁ * r₁ ^ 2 + d₂ * r₂ ^ 2) / s)
    (hrec : ∀ m ≥ 2, N (m + 1) = b * N m + N (m - 1)) :
    ∀ k ≥ 1, (N k : ℝ) = (d₁ * r₁ ^ k + d₂ * r₂ ^ k) / s := by
  intro k hk
  have h := two_step_nat_closed (N := N) (a := 0) (b := b) 0 (d₁ / s) (d₂ * r₂ / s) r₁ r₂
    (by ring) hr₁ hr₂ (by rw [h1]; ring) (by rw [h2]; ring)
    (fun m hm ↦ by rw [zero_add, hrec m hm]) k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [h]; simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring

theorem qcgdCircuit_countU0_zero (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 0).countU0 = 1 := by simp
theorem qcgdCircuit_countHam_zero (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 0).countHam = 0 := by simp
theorem qcgdCircuit_countRot_zero (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 0).countRot = 0 := by simp

private theorem qcgdCircuit_countU0_succ_range (μ γ : ℕ → ℝ) (k : ℕ) :
    (qcgdCircuit μ γ (k + 1)).countU0 =
      4 * (∑ j ∈ Finset.range k, (qcgdCircuit μ γ j).countU0) +
        3 * (qcgdCircuit μ γ k).countU0 := by
  rw [qcgdCircuit_succ]; simp only [qcgdStepCircuit, CircuitExpr.countU0_mul,
    CircuitExpr.countU0_ham, CircuitExpr.countU0_refl, countU0_reflectionProdDescCircuit,
    countU0_reflectionProdAscCircuit, Fin.val_last, Fin.val_castSucc, zero_add, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (qcgdCircuit μ γ j).countU0)]; ring

private theorem qcgdCircuit_countHam_succ_range (μ γ : ℕ → ℝ) (k : ℕ) :
    (qcgdCircuit μ γ (k + 1)).countHam =
      2 + 4 * (∑ j ∈ Finset.range k, (qcgdCircuit μ γ j).countHam) +
        3 * (qcgdCircuit μ γ k).countHam := by
  rw [qcgdCircuit_succ]; simp only [qcgdStepCircuit, CircuitExpr.countHam_mul,
    CircuitExpr.countHam_ham, CircuitExpr.countHam_refl, countHam_reflectionProdDescCircuit,
    countHam_reflectionProdAscCircuit, Fin.val_last, Fin.val_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (qcgdCircuit μ γ j).countHam)]; ring

private theorem qcgdCircuit_countRot_succ_range (μ γ : ℕ → ℝ) (k : ℕ) :
    (qcgdCircuit μ γ (k + 1)).countRot =
      2 * k + 1 + 4 * (∑ j ∈ Finset.range k, (qcgdCircuit μ γ j).countRot) +
        3 * (qcgdCircuit μ γ k).countRot := by
  rw [qcgdCircuit_succ]; simp only [qcgdStepCircuit, CircuitExpr.countRot_mul,
    CircuitExpr.countRot_ham, CircuitExpr.countRot_refl, countRot_reflectionProdDescCircuit,
    countRot_reflectionProdAscCircuit, Fin.val_last, Fin.val_castSucc, zero_add, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (qcgdCircuit μ γ j).countRot)]; ring

theorem qcgdCircuit_countU0_one (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 1).countU0 = 3 := by
  simp [qcgdCircuit_countU0_succ_range]
theorem qcgdCircuit_countHam_one (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 1).countHam = 2 := by
  simp [qcgdCircuit_countHam_succ_range]
theorem qcgdCircuit_countRot_one (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 1).countRot = 1 := by
  simp [qcgdCircuit_countRot_succ_range]

theorem qcgdCircuit_countU0_cumul (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (qcgdCircuit μ γ (k + 1)).countU0 =
      4 + 4 * (∑ j ∈ Finset.Ico 1 k, (qcgdCircuit μ γ j).countU0) +
        3 * (qcgdCircuit μ γ k).countU0 := by
  rw [qcgdCircuit_countU0_succ_range,
    sum_range_eq_bot_add_ico (fun j ↦ (qcgdCircuit μ γ j).countU0) hk,
    qcgdCircuit_countU0_zero]; ring

theorem qcgdCircuit_countHam_cumul (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (qcgdCircuit μ γ (k + 1)).countHam =
      2 + 4 * (∑ j ∈ Finset.Ico 1 k, (qcgdCircuit μ γ j).countHam) +
        3 * (qcgdCircuit μ γ k).countHam := by
  rw [qcgdCircuit_countHam_succ_range,
    sum_range_eq_bot_add_ico (fun j ↦ (qcgdCircuit μ γ j).countHam) hk,
    qcgdCircuit_countHam_zero]; ring

theorem qcgdCircuit_countRot_cumul (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (qcgdCircuit μ γ (k + 1)).countRot =
      2 * k + 1 + 4 * (∑ j ∈ Finset.Ico 1 k, (qcgdCircuit μ γ j).countRot) +
        3 * (qcgdCircuit μ γ k).countRot := by
  rw [qcgdCircuit_countRot_succ_range,
    sum_range_eq_bot_add_ico (fun j ↦ (qcgdCircuit μ γ j).countRot) hk,
    qcgdCircuit_countRot_zero]; ring

theorem qcgdCircuit_countU0_two (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 2).countU0 = 13 := by
  rw [qcgdCircuit_countU0_cumul μ γ (by omega), Finset.Ico_self, Finset.sum_empty,
    qcgdCircuit_countU0_one]; norm_num

theorem qcgdCircuit_countHam_two (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 2).countHam = 8 := by
  rw [qcgdCircuit_countHam_cumul μ γ (by omega), Finset.Ico_self, Finset.sum_empty,
    qcgdCircuit_countHam_one]; norm_num

theorem qcgdCircuit_countRot_two (μ γ : ℕ → ℝ) : (qcgdCircuit μ γ 2).countRot = 6 := by
  rw [qcgdCircuit_countRot_cumul μ γ (by omega), Finset.Ico_self, Finset.sum_empty,
    qcgdCircuit_countRot_one]; norm_num

/-- Two-step recurrence $N_{U_0}(k+1) = 4N_{U_0}(k) + N_{U_0}(k-1)$ for leading-order QCGD
(Eq. (671)). -/
theorem qcgdCircuit_countU0_rec (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (qcgdCircuit μ γ (k + 1)).countU0 =
      4 * (qcgdCircuit μ γ k).countU0 + (qcgdCircuit μ γ (k - 1)).countU0 := by
  simpa using cumulative_sum_elimination_nat_from_one
    (N := fun j ↦ (qcgdCircuit μ γ j).countU0) (a := 0) (b := 4) (c := 4) (d := 3) (by decide)
    (fun m hm ↦ by simpa using qcgdCircuit_countU0_cumul μ γ hm)
    (by simp [qcgdCircuit_countU0_two, qcgdCircuit_countU0_one]) hk

/-- Two-step recurrence $N_{\hat{H}}(k+1) = 4N_{\hat{H}}(k) + N_{\hat{H}}(k-1)$ for leading-order
QCGD (Eq. (673)). -/
theorem qcgdCircuit_countHam_rec (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (qcgdCircuit μ γ (k + 1)).countHam =
      4 * (qcgdCircuit μ γ k).countHam + (qcgdCircuit μ γ (k - 1)).countHam := by
  simpa using cumulative_sum_elimination_nat_from_one
    (N := fun j ↦ (qcgdCircuit μ γ j).countHam) (a := 0) (b := 2) (c := 4) (d := 3) (by decide)
    (fun m hm ↦ by simpa using qcgdCircuit_countHam_cumul μ γ hm)
    (by simp [qcgdCircuit_countHam_two, qcgdCircuit_countHam_one]) hk

/-- Two-step recurrence $N_{\hat{R}}(k+1) = 2 + 4N_{\hat{R}}(k) + N_{\hat{R}}(k-1)$ for
leading-order QCGD (Eq. (675)). -/
theorem qcgdCircuit_countRot_rec (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (qcgdCircuit μ γ (k + 1)).countRot =
      2 + 4 * (qcgdCircuit μ γ k).countRot + (qcgdCircuit μ γ (k - 1)).countRot := by
  simpa using cumulative_sum_elimination_nat_from_one
    (N := fun j ↦ (qcgdCircuit μ γ j).countRot) (a := 2) (b := 1) (c := 4) (d := 3) (by decide)
    (fun m hm ↦ qcgdCircuit_countRot_cumul μ γ hm)
    (by simp [qcgdCircuit_countRot_two, qcgdCircuit_countRot_one]) hk

private theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private theorem sqrt5_ne_zero : Real.sqrt 5 ≠ 0 := by positivity
private theorem qcgd_rp_sq : (2 + Real.sqrt 5) ^ 2 = 4 * (2 + Real.sqrt 5) + 1 := by
  nlinarith [sqrt5_sq]
private theorem qcgd_rm_sq : (2 - Real.sqrt 5) ^ 2 = 4 * (2 - Real.sqrt 5) + 1 := by
  nlinarith [sqrt5_sq]

/-- Exact closed form for $N_{U_0}(k)$ in leading-order QCGD (Eq. (681)). -/
theorem qcgdCircuit_countU0_closed (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((qcgdCircuit μ γ k).countU0 : ℝ) =
      ((Real.sqrt 5 + 1) * (2 + Real.sqrt 5) ^ k +
        (Real.sqrt 5 - 1) * (2 - Real.sqrt 5) ^ k) / (2 * Real.sqrt 5) :=
  two_step_homog_closed (N := fun n ↦ (qcgdCircuit μ γ n).countU0) (b := 4)
    (Real.sqrt 5 + 1) (Real.sqrt 5 - 1) (2 + Real.sqrt 5) (2 - Real.sqrt 5) (2 * Real.sqrt 5)
    qcgd_rp_sq qcgd_rm_sq
    (by rw [qcgdCircuit_countU0_one]; have h5 := sqrt5_sq; have hne := sqrt5_ne_zero
        field_simp; norm_num; nlinarith)
    (by rw [qcgdCircuit_countU0_two]; have h5 := sqrt5_sq; have hne := sqrt5_ne_zero
        field_simp; norm_num; nlinarith)
    (fun m hm ↦ qcgdCircuit_countU0_rec μ γ (by omega)) k hk

/-- Exact closed form for $N_{\hat{H}}(k)$ in leading-order QCGD (Eq. (683)). -/
theorem qcgdCircuit_countHam_closed (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((qcgdCircuit μ γ k).countHam : ℝ) =
      ((2 + Real.sqrt 5) ^ k - (2 - Real.sqrt 5) ^ k) / Real.sqrt 5 := by
  have h := two_step_homog_closed (N := fun n ↦ (qcgdCircuit μ γ n).countHam) (b := 4)
    1 (-1) (2 + Real.sqrt 5) (2 - Real.sqrt 5) (Real.sqrt 5) qcgd_rp_sq qcgd_rm_sq
    (by rw [qcgdCircuit_countHam_one]; have hne := sqrt5_ne_zero; field_simp; ring)
    (by rw [qcgdCircuit_countHam_two]; have h5 := sqrt5_sq; have hne := sqrt5_ne_zero
        field_simp; norm_num; nlinarith)
    (fun m hm ↦ qcgdCircuit_countHam_rec μ γ (by omega)) k hk
  rw [h]; ring

/-- Exact closed form for $N_{\hat{R}}(k)$ in leading-order QCGD (Eqs. (684)--(687)). -/
theorem qcgdCircuit_countRot_closed (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((qcgdCircuit μ γ k).countRot : ℝ) =
      -(1 / 2 : ℝ) + ((5 - Real.sqrt 5) / 20) * (2 - Real.sqrt 5) ^ k +
        ((15 + 7 * Real.sqrt 5) / 20) * (2 + Real.sqrt 5) ^ (k - 1) :=
  two_step_nat_closed (N := fun n ↦ (qcgdCircuit μ γ n).countRot) (a := 2) (b := 4)
    (-(1 / 2)) ((5 - Real.sqrt 5) / 20) ((15 + 7 * Real.sqrt 5) / 20)
    (2 - Real.sqrt 5) (2 + Real.sqrt 5) (by norm_num) qcgd_rm_sq qcgd_rp_sq
    (by rw [qcgdCircuit_countRot_one]; have h5 := sqrt5_sq; norm_num; nlinarith)
    (by rw [qcgdCircuit_countRot_two]; have h5 := sqrt5_sq; norm_num; nlinarith)
    (fun m hm ↦ qcgdCircuit_countRot_rec μ γ (by omega)) k hk

theorem higherOrderQcgdCircuit_countU0_zero (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 0).countU0 = 1 := by simp
theorem higherOrderQcgdCircuit_countHam_zero (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 0).countHam = 0 := by simp
theorem higherOrderQcgdCircuit_countRot_zero (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 0).countRot = 0 := by simp

private theorem higherOrderQcgdCircuit_countU0_succ_range (μ γ : ℕ → ℝ) (k : ℕ) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countU0 =
      6 * (∑ j ∈ Finset.range k, (higherOrderQcgdCircuit μ γ j).countU0) +
        5 * (higherOrderQcgdCircuit μ γ k).countU0 := by
  rw [higherOrderQcgdCircuit_succ]; simp only [higherOrderQcgdStepCircuit,
    CircuitExpr.countU0_mul, CircuitExpr.countU0_ham, CircuitExpr.countU0_refl,
    countU0_reflectionProdDescCircuit, countU0_reflectionProdAscCircuit, Fin.val_last,
    Fin.val_castSucc, zero_add, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (higherOrderQcgdCircuit μ γ j).countU0)]; ring

private theorem higherOrderQcgdCircuit_countHam_succ_range (μ γ : ℕ → ℝ) (k : ℕ) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countHam =
      3 + 6 * (∑ j ∈ Finset.range k, (higherOrderQcgdCircuit μ γ j).countHam) +
        5 * (higherOrderQcgdCircuit μ γ k).countHam := by
  rw [higherOrderQcgdCircuit_succ]; simp only [higherOrderQcgdStepCircuit,
    CircuitExpr.countHam_mul, CircuitExpr.countHam_ham, CircuitExpr.countHam_refl,
    countHam_reflectionProdDescCircuit, countHam_reflectionProdAscCircuit, Fin.val_last,
    Fin.val_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (higherOrderQcgdCircuit μ γ j).countHam)]; ring

private theorem higherOrderQcgdCircuit_countRot_succ_range (μ γ : ℕ → ℝ) (k : ℕ) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countRot =
      3 * k + 2 + 6 * (∑ j ∈ Finset.range k, (higherOrderQcgdCircuit μ γ j).countRot) +
        5 * (higherOrderQcgdCircuit μ γ k).countRot := by
  rw [higherOrderQcgdCircuit_succ]; simp only [higherOrderQcgdStepCircuit,
    CircuitExpr.countRot_mul, CircuitExpr.countRot_ham, CircuitExpr.countRot_refl,
    countRot_reflectionProdDescCircuit, countRot_reflectionProdAscCircuit, Fin.val_last,
    Fin.val_castSucc, zero_add, add_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (higherOrderQcgdCircuit μ γ j).countRot)]; ring

theorem higherOrderQcgdCircuit_countU0_one (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 1).countU0 = 5 := by
  simp [higherOrderQcgdCircuit_countU0_succ_range]
theorem higherOrderQcgdCircuit_countHam_one (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 1).countHam = 3 := by
  simp [higherOrderQcgdCircuit_countHam_succ_range]
theorem higherOrderQcgdCircuit_countRot_one (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 1).countRot = 2 := by
  simp [higherOrderQcgdCircuit_countRot_succ_range]

theorem higherOrderQcgdCircuit_countU0_cumul (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countU0 =
      6 + 6 * (∑ j ∈ Finset.Ico 1 k, (higherOrderQcgdCircuit μ γ j).countU0) +
        5 * (higherOrderQcgdCircuit μ γ k).countU0 := by
  rw [higherOrderQcgdCircuit_countU0_succ_range,
    sum_range_eq_bot_add_ico (fun j ↦ (higherOrderQcgdCircuit μ γ j).countU0) hk,
    higherOrderQcgdCircuit_countU0_zero]; ring

theorem higherOrderQcgdCircuit_countHam_cumul (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countHam =
      3 + 6 * (∑ j ∈ Finset.Ico 1 k, (higherOrderQcgdCircuit μ γ j).countHam) +
        5 * (higherOrderQcgdCircuit μ γ k).countHam := by
  rw [higherOrderQcgdCircuit_countHam_succ_range,
    sum_range_eq_bot_add_ico (fun j ↦ (higherOrderQcgdCircuit μ γ j).countHam) hk,
    higherOrderQcgdCircuit_countHam_zero]; ring

theorem higherOrderQcgdCircuit_countRot_cumul (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countRot =
      3 * k + 2 + 6 * (∑ j ∈ Finset.Ico 1 k, (higherOrderQcgdCircuit μ γ j).countRot) +
        5 * (higherOrderQcgdCircuit μ γ k).countRot := by
  rw [higherOrderQcgdCircuit_countRot_succ_range,
    sum_range_eq_bot_add_ico (fun j ↦ (higherOrderQcgdCircuit μ γ j).countRot) hk,
    higherOrderQcgdCircuit_countRot_zero]; ring

theorem higherOrderQcgdCircuit_countU0_two (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 2).countU0 = 31 := by
  rw [higherOrderQcgdCircuit_countU0_cumul μ γ (by omega), Finset.Ico_self, Finset.sum_empty,
    higherOrderQcgdCircuit_countU0_one]; norm_num

theorem higherOrderQcgdCircuit_countHam_two (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 2).countHam = 18 := by
  rw [higherOrderQcgdCircuit_countHam_cumul μ γ (by omega), Finset.Ico_self, Finset.sum_empty,
    higherOrderQcgdCircuit_countHam_one]; norm_num

theorem higherOrderQcgdCircuit_countRot_two (μ γ : ℕ → ℝ) :
    (higherOrderQcgdCircuit μ γ 2).countRot = 15 := by
  rw [higherOrderQcgdCircuit_countRot_cumul μ γ (by omega), Finset.Ico_self, Finset.sum_empty,
    higherOrderQcgdCircuit_countRot_one]; norm_num

/-- Two-step recurrence $N_{U_0}(k+1) = 6N_{U_0}(k) + N_{U_0}(k-1)$ for higher-order QCGD
(Eq. (692)). -/
theorem higherOrderQcgdCircuit_countU0_rec (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countU0 =
      6 * (higherOrderQcgdCircuit μ γ k).countU0 +
        (higherOrderQcgdCircuit μ γ (k - 1)).countU0 := by
  simpa using cumulative_sum_elimination_nat_from_one
    (N := fun j ↦ (higherOrderQcgdCircuit μ γ j).countU0) (a := 0) (b := 6) (c := 6) (d := 5)
    (by decide) (fun m hm ↦ by simpa using higherOrderQcgdCircuit_countU0_cumul μ γ hm)
    (by simp [higherOrderQcgdCircuit_countU0_two, higherOrderQcgdCircuit_countU0_one]) hk

/-- Two-step recurrence $N_{\hat{H}}(k+1) = 6N_{\hat{H}}(k) + N_{\hat{H}}(k-1)$ for higher-order
QCGD (Eq. (694)). -/
theorem higherOrderQcgdCircuit_countHam_rec (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countHam =
      6 * (higherOrderQcgdCircuit μ γ k).countHam +
        (higherOrderQcgdCircuit μ γ (k - 1)).countHam := by
  simpa using cumulative_sum_elimination_nat_from_one
    (N := fun j ↦ (higherOrderQcgdCircuit μ γ j).countHam) (a := 0) (b := 3) (c := 6) (d := 5)
    (by decide) (fun m hm ↦ by simpa using higherOrderQcgdCircuit_countHam_cumul μ γ hm)
    (by simp [higherOrderQcgdCircuit_countHam_two, higherOrderQcgdCircuit_countHam_one]) hk

/-- Two-step recurrence $N_{\hat{R}}(k+1) = 3 + 6N_{\hat{R}}(k) + N_{\hat{R}}(k-1)$ for
higher-order QCGD (Eq. (696)). -/
theorem higherOrderQcgdCircuit_countRot_rec (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (higherOrderQcgdCircuit μ γ (k + 1)).countRot =
      3 + 6 * (higherOrderQcgdCircuit μ γ k).countRot +
        (higherOrderQcgdCircuit μ γ (k - 1)).countRot := by
  simpa using cumulative_sum_elimination_nat_from_one
    (N := fun j ↦ (higherOrderQcgdCircuit μ γ j).countRot) (a := 3) (b := 2) (c := 6) (d := 5)
    (by decide) (fun m hm ↦ higherOrderQcgdCircuit_countRot_cumul μ γ hm)
    (by simp [higherOrderQcgdCircuit_countRot_two, higherOrderQcgdCircuit_countRot_one]) hk

private theorem sqrt10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
private theorem sqrt10_ne_zero : Real.sqrt 10 ≠ 0 := by positivity
private theorem qcgd_sp_sq : (3 + Real.sqrt 10) ^ 2 = 6 * (3 + Real.sqrt 10) + 1 := by
  nlinarith [sqrt10_sq]
private theorem qcgd_sm_sq : (3 - Real.sqrt 10) ^ 2 = 6 * (3 - Real.sqrt 10) + 1 := by
  nlinarith [sqrt10_sq]

/-- Exact closed form for $N_{U_0}(k)$ in higher-order QCGD (Eq. (702)). -/
theorem higherOrderQcgdCircuit_countU0_closed (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((higherOrderQcgdCircuit μ γ k).countU0 : ℝ) =
      ((5 - Real.sqrt 10) * (3 - Real.sqrt 10) ^ k +
        (5 + Real.sqrt 10) * (3 + Real.sqrt 10) ^ k) / 10 :=
  two_step_homog_closed (N := fun n ↦ (higherOrderQcgdCircuit μ γ n).countU0) (b := 6)
    (5 - Real.sqrt 10) (5 + Real.sqrt 10) (3 - Real.sqrt 10) (3 + Real.sqrt 10) 10
    qcgd_sm_sq qcgd_sp_sq
    (by rw [higherOrderQcgdCircuit_countU0_one]; have h10 := sqrt10_sq; nlinarith)
    (by rw [higherOrderQcgdCircuit_countU0_two]; have h10 := sqrt10_sq; nlinarith)
    (fun m hm ↦ higherOrderQcgdCircuit_countU0_rec μ γ (by omega)) k hk

/-- Exact closed form for $N_{\hat{H}}(k)$ in higher-order QCGD (Eq. (704)). -/
theorem higherOrderQcgdCircuit_countHam_closed (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((higherOrderQcgdCircuit μ γ k).countHam : ℝ) =
      (-3 * (3 - Real.sqrt 10) ^ k + 3 * (3 + Real.sqrt 10) ^ k) / (2 * Real.sqrt 10) :=
  two_step_homog_closed (N := fun n ↦ (higherOrderQcgdCircuit μ γ n).countHam) (b := 6)
    (-3) 3 (3 - Real.sqrt 10) (3 + Real.sqrt 10) (2 * Real.sqrt 10) qcgd_sm_sq qcgd_sp_sq
    (by rw [higherOrderQcgdCircuit_countHam_one]; have hne := sqrt10_ne_zero; field_simp; ring)
    (by rw [higherOrderQcgdCircuit_countHam_two]; have h10 := sqrt10_sq
        have hne := sqrt10_ne_zero; field_simp; norm_num; nlinarith)
    (fun m hm ↦ higherOrderQcgdCircuit_countHam_rec μ γ (by omega)) k hk

/-- Exact closed form for $N_{\hat{R}}(k)$ in higher-order QCGD (Eqs. (705)--(708)). -/
theorem higherOrderQcgdCircuit_countRot_closed (μ γ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((higherOrderQcgdCircuit μ γ k).countRot : ℝ) =
      -(1 / 2 : ℝ) + ((5 - Real.sqrt 10) / 20) * (3 - Real.sqrt 10) ^ k +
        ((25 + 8 * Real.sqrt 10) / 20) * (3 + Real.sqrt 10) ^ (k - 1) :=
  two_step_nat_closed (N := fun n ↦ (higherOrderQcgdCircuit μ γ n).countRot) (a := 3) (b := 6)
    (-(1 / 2)) ((5 - Real.sqrt 10) / 20) ((25 + 8 * Real.sqrt 10) / 20)
    (3 - Real.sqrt 10) (3 + Real.sqrt 10) (by norm_num) qcgd_sm_sq qcgd_sp_sq
    (by rw [higherOrderQcgdCircuit_countRot_one]; have h10 := sqrt10_sq; norm_num; nlinarith)
    (by rw [higherOrderQcgdCircuit_countRot_two]; have h10 := sqrt10_sq; norm_num; nlinarith)
    (fun m hm ↦ higherOrderQcgdCircuit_countRot_rec μ γ (by omega)) k hk

end QcgdComplexity

section AsymptoticsAndComparison

/-- Strict ordering $3 < 2 + \sqrt{5} < 5 < 3 + \sqrt{10}$ of the exponential query-complexity
growth bases (Eqs. (654), (710)--(711)). -/
theorem growth_bases_strict_mono :
    (3 : ℝ) < 2 + Real.sqrt 5 ∧ 2 + Real.sqrt 5 < 5 ∧ (5 : ℝ) < 3 + Real.sqrt 10 := by
  have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have h5_sq := sqrt5_sq; have h10_sq := sqrt10_sq
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem abs_two_sub_sqrt5_lt_one : |2 - Real.sqrt 5| < 1 := by
  have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5; have h5_sq := sqrt5_sq
  rw [abs_lt]; constructor <;> nlinarith

private theorem abs_three_sub_sqrt10_lt_one : |3 - Real.sqrt 10| < 1 := by
  have h10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10; have h10_sq := sqrt10_sq
  rw [abs_lt]; constructor <;> nlinarith

private theorem isTheta_pow_of_formula {f : ℕ → ℝ} (a b c r₁ r₂ : ℝ)
    (hr₁ : 1 < r₁) (hr₂ : |r₂| < 1) (ha : a ≠ 0)
    (hf : ∀ k ≥ 1, f k = a * r₁ ^ k + b * r₂ ^ k + c) :
    IsTheta atTop f (fun k ↦ r₁ ^ k) := by
  have hinv_lt : |r₁⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_lt_one_of_one_lt₀ hr₁
  have ht1 : Tendsto (fun k : ℕ ↦ (r₁⁻¹) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hinv_lt
  have ht2 : Tendsto (fun k : ℕ ↦ r₂ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr₂
  have ht_lim : Tendsto (fun k : ℕ ↦ a + b * (r₂ ^ k * (r₁⁻¹) ^ k) + c * (r₁⁻¹) ^ k)
      atTop (nhds a) := by
    have h0 := ((ht2.mul ht1).const_mul b).add (ht1.const_mul c)
    simpa only [add_assoc, mul_zero, zero_mul, add_zero] using h0.const_add a
  have hev : ∀ᶠ k in atTop, f k / r₁ ^ k = a + b * (r₂ ^ k * (r₁⁻¹) ^ k) + c * (r₁⁻¹) ^ k := by
    rw [eventually_atTop]; refine ⟨1, fun k hk ↦ ?_⟩
    have hr1_ne : r₁ ^ k ≠ 0 := pow_ne_zero k (by linarith)
    rw [hf k hk]; simp only [inv_pow]; field_simp
  exact (isTheta_of_div_tendsto_nhds_ne_zero (ht_lim.congr' (hev.mono fun _ h ↦ h.symm)) ha).symm

theorem dbqiteCircuit_countU0_isTheta (μ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((dbqiteCircuit μ k).countU0 : ℝ)) (fun k ↦ (3 : ℝ) ^ k) :=
  isTheta_pow_of_formula 1 0 0 3 0 (by norm_num) (by norm_num) one_ne_zero
    fun k hk ↦ by rw [dbqiteCircuit_countU0_closed μ hk]; ring

theorem dbqiteCircuit_countU0_isBigO (μ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((dbqiteCircuit μ k).countU0 : ℝ)) (fun k ↦ (3 : ℝ) ^ k) :=
  (dbqiteCircuit_countU0_isTheta μ).isBigO

theorem dbqiteCircuit_countHam_isTheta (μ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((dbqiteCircuit μ k).countHam : ℝ)) (fun k ↦ (3 : ℝ) ^ k) :=
  isTheta_pow_of_formula 1 0 (-1) 3 0 (by norm_num) (by norm_num) one_ne_zero
    fun k hk ↦ by rw [dbqiteCircuit_countHam_closed μ hk]; ring

theorem dbqiteCircuit_countHam_isBigO (μ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((dbqiteCircuit μ k).countHam : ℝ)) (fun k ↦ (3 : ℝ) ^ k) :=
  (dbqiteCircuit_countHam_isTheta μ).isBigO

theorem dbqiteCircuit_countRot_isTheta (μ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((dbqiteCircuit μ k).countRot : ℝ)) (fun k ↦ (3 : ℝ) ^ k) :=
  isTheta_pow_of_formula (1 / 2) 0 (-(1 / 2)) 3 0 (by norm_num) (by norm_num) (by norm_num)
    fun k hk ↦ by rw [dbqiteCircuit_countRot_closed μ hk]; ring

theorem dbqiteCircuit_countRot_isBigO (μ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((dbqiteCircuit μ k).countRot : ℝ)) (fun k ↦ (3 : ℝ) ^ k) :=
  (dbqiteCircuit_countRot_isTheta μ).isBigO

theorem higherOrderDbqiteCircuit_countU0_isTheta (μ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((higherOrderDbqiteCircuit μ k).countU0 : ℝ))
      (fun k ↦ (5 : ℝ) ^ k) :=
  isTheta_pow_of_formula 1 0 0 5 0 (by norm_num) (by norm_num) one_ne_zero
    fun k hk ↦ by rw [higherOrderDbqiteCircuit_countU0_closed μ hk]; ring

theorem higherOrderDbqiteCircuit_countU0_isBigO (μ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((higherOrderDbqiteCircuit μ k).countU0 : ℝ)) (fun k ↦ (5 : ℝ) ^ k) :=
  (higherOrderDbqiteCircuit_countU0_isTheta μ).isBigO

theorem higherOrderDbqiteCircuit_countHam_isTheta (μ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((higherOrderDbqiteCircuit μ k).countHam : ℝ))
      (fun k ↦ (5 : ℝ) ^ k) :=
  isTheta_pow_of_formula (3 / 4) 0 (-(3 / 4)) 5 0 (by norm_num) (by norm_num) (by norm_num)
    fun k hk ↦ by rw [higherOrderDbqiteCircuit_countHam_closed μ hk]; ring

theorem higherOrderDbqiteCircuit_countHam_isBigO (μ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((higherOrderDbqiteCircuit μ k).countHam : ℝ))
      (fun k ↦ (5 : ℝ) ^ k) :=
  (higherOrderDbqiteCircuit_countHam_isTheta μ).isBigO

theorem higherOrderDbqiteCircuit_countRot_isTheta (μ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((higherOrderDbqiteCircuit μ k).countRot : ℝ))
      (fun k ↦ (5 : ℝ) ^ k) :=
  isTheta_pow_of_formula (1 / 2) 0 (-(1 / 2)) 5 0 (by norm_num) (by norm_num) (by norm_num)
    fun k hk ↦ by rw [higherOrderDbqiteCircuit_countRot_closed μ hk]; ring

theorem higherOrderDbqiteCircuit_countRot_isBigO (μ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((higherOrderDbqiteCircuit μ k).countRot : ℝ))
      (fun k ↦ (5 : ℝ) ^ k) :=
  (higherOrderDbqiteCircuit_countRot_isTheta μ).isBigO

theorem qcgdCircuit_countU0_isTheta (μ γ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((qcgdCircuit μ γ k).countU0 : ℝ))
      (fun k ↦ (2 + Real.sqrt 5) ^ k) :=
  isTheta_pow_of_formula ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5))
    ((Real.sqrt 5 - 1) / (2 * Real.sqrt 5)) 0 (2 + Real.sqrt 5) (2 - Real.sqrt 5)
    (by linarith [growth_bases_strict_mono.1]) abs_two_sub_sqrt5_lt_one (by positivity)
    fun k hk ↦ by rw [qcgdCircuit_countU0_closed μ γ hk]; ring

theorem qcgdCircuit_countU0_isBigO (μ γ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((qcgdCircuit μ γ k).countU0 : ℝ))
      (fun k ↦ (2 + Real.sqrt 5) ^ k) :=
  (qcgdCircuit_countU0_isTheta μ γ).isBigO

theorem qcgdCircuit_countHam_isTheta (μ γ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((qcgdCircuit μ γ k).countHam : ℝ))
      (fun k ↦ (2 + Real.sqrt 5) ^ k) :=
  isTheta_pow_of_formula (1 / Real.sqrt 5) (-(1 / Real.sqrt 5)) 0 (2 + Real.sqrt 5)
    (2 - Real.sqrt 5) (by linarith [growth_bases_strict_mono.1]) abs_two_sub_sqrt5_lt_one
    (by positivity) fun k hk ↦ by rw [qcgdCircuit_countHam_closed μ γ hk]; ring

theorem qcgdCircuit_countHam_isBigO (μ γ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((qcgdCircuit μ γ k).countHam : ℝ))
      (fun k ↦ (2 + Real.sqrt 5) ^ k) :=
  (qcgdCircuit_countHam_isTheta μ γ).isBigO

theorem qcgdCircuit_countRot_isTheta (μ γ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((qcgdCircuit μ γ k).countRot : ℝ))
      (fun k ↦ (2 + Real.sqrt 5) ^ k) := by
  refine isTheta_pow_of_formula ((15 + 7 * Real.sqrt 5) / (20 * (2 + Real.sqrt 5)))
    ((5 - Real.sqrt 5) / 20) (-(1 / 2)) (2 + Real.sqrt 5) (2 - Real.sqrt 5)
    (by linarith [growth_bases_strict_mono.1]) abs_two_sub_sqrt5_lt_one (by positivity)
    fun k hk ↦ ?_
  rw [qcgdCircuit_countRot_closed μ γ hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hrp_ne : 2 + Real.sqrt 5 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]; rw [pow_succ']; field_simp; ring

theorem qcgdCircuit_countRot_isBigO (μ γ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((qcgdCircuit μ γ k).countRot : ℝ))
      (fun k ↦ (2 + Real.sqrt 5) ^ k) :=
  (qcgdCircuit_countRot_isTheta μ γ).isBigO

theorem higherOrderQcgdCircuit_countU0_isTheta (μ γ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((higherOrderQcgdCircuit μ γ k).countU0 : ℝ))
      (fun k ↦ (3 + Real.sqrt 10) ^ k) :=
  isTheta_pow_of_formula ((5 + Real.sqrt 10) / 10) ((5 - Real.sqrt 10) / 10) 0 (3 + Real.sqrt 10)
    (3 - Real.sqrt 10) (by have := growth_bases_strict_mono.2.2; linarith)
    abs_three_sub_sqrt10_lt_one (by positivity)
    fun k hk ↦ by rw [higherOrderQcgdCircuit_countU0_closed μ γ hk]; ring

theorem higherOrderQcgdCircuit_countU0_isBigO (μ γ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((higherOrderQcgdCircuit μ γ k).countU0 : ℝ))
      (fun k ↦ (3 + Real.sqrt 10) ^ k) :=
  (higherOrderQcgdCircuit_countU0_isTheta μ γ).isBigO

theorem higherOrderQcgdCircuit_countHam_isTheta (μ γ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((higherOrderQcgdCircuit μ γ k).countHam : ℝ))
      (fun k ↦ (3 + Real.sqrt 10) ^ k) :=
  isTheta_pow_of_formula (3 / (2 * Real.sqrt 10)) (-(3 / (2 * Real.sqrt 10))) 0 (3 + Real.sqrt 10)
    (3 - Real.sqrt 10) (by have := growth_bases_strict_mono.2.2; linarith)
    abs_three_sub_sqrt10_lt_one (by positivity)
    fun k hk ↦ by rw [higherOrderQcgdCircuit_countHam_closed μ γ hk]; ring

theorem higherOrderQcgdCircuit_countHam_isBigO (μ γ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((higherOrderQcgdCircuit μ γ k).countHam : ℝ))
      (fun k ↦ (3 + Real.sqrt 10) ^ k) :=
  (higherOrderQcgdCircuit_countHam_isTheta μ γ).isBigO

theorem higherOrderQcgdCircuit_countRot_isTheta (μ γ : ℕ → ℝ) :
    IsTheta atTop (fun k ↦ ((higherOrderQcgdCircuit μ γ k).countRot : ℝ))
      (fun k ↦ (3 + Real.sqrt 10) ^ k) := by
  refine isTheta_pow_of_formula ((25 + 8 * Real.sqrt 10) / (20 * (3 + Real.sqrt 10)))
    ((5 - Real.sqrt 10) / 20) (-(1 / 2)) (3 + Real.sqrt 10) (3 - Real.sqrt 10)
    (by have := growth_bases_strict_mono.2.2; linarith) abs_three_sub_sqrt10_lt_one
    (by positivity) fun k hk ↦ ?_
  rw [higherOrderQcgdCircuit_countRot_closed μ γ hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsp_ne : 3 + Real.sqrt 10 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]; rw [pow_succ']; field_simp; ring

theorem higherOrderQcgdCircuit_countRot_isBigO (μ γ : ℕ → ℝ) :
    IsBigO atTop (fun k ↦ ((higherOrderQcgdCircuit μ γ k).countRot : ℝ))
      (fun k ↦ (3 + Real.sqrt 10) ^ k) :=
  (higherOrderQcgdCircuit_countRot_isTheta μ γ).isBigO

end AsymptoticsAndComparison

end Papers.arxiv_2610_21782
