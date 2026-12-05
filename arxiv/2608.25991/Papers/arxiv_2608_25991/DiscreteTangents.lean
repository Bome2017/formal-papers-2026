module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2608_25991.Defs
public import Papers.arxiv_2608_25991.TensorialJ2
public import Papers.arxiv_2608_25991.VariationalFoundation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active-Set Residuals, Algorithmic Discrete Jacobian, and Continuum Tangents

Formalization of Appendices A.3--A.5 (`\label{app:ss_discrete}`, lines 2308--2479) of Huilong Ren
(`arXiv:2608.25991v1`) under standard Lean axioms: backward-Euler active-set and semi-smooth
complementarity residuals (binary active flags, min-function, and Fischer--Burmeister), stacked
state/multiplier block residual and exact Newton Jacobian, implicit-function algorithmic tangent and
active-set outer update termination (`alg:ss_active_set`), and continuum elastoplastic consistency
and tangent symmetry/non-symmetry (`eq:hab`--`eq:Cep`).

## Main declarations

- `backwardEulerActiveStateResidual`, `backwardEulerActiveStateResidual_eq_zero_iff`,
  `activeSet_check_implies_kkt`, `isDirectionalKKT_activeMechanismSet_split`, `compFlagResidual`,
  `isDirectionalKKT_iff_exists_compFlagResidual`, `isDirectionalKKT_iff_fischerBurmeister`,
  `isDirectionalKKT_iff_forall_fischerBurmeister`, `isDirectionalKKT_iff_natResidualVec`,
  `isDirectionalKKT_iff_forall_min`: active-set backward-Euler residuals and semi-smooth
  complementarity characterizations (`eq:BE_z`, `eq:r_z`, `eq:r_F`).
- `discreteStateResidual`, `discreteBlockResidual`, `discreteBlockJacobian`,
  `hasFDerivAt_discreteBlockResidual`, `discrete_implicit_solution_and_tangent`, `trialActiveSet`,
  `activeSetStep`, `activeSetStep_fixed_implies_isDirectionalKKT`: block residual linearization,
  implicit-function algorithmic tangent (`eq:ss_compact_residual`--`eq:ss_discrete_tangent`), and
  outer active-set termination (`alg:ss_active_set`).
- `leftContractMatrix`, `frobenius_inner_leftContractMatrix`,
  `leftContractMatrix_eq_applyMatrix_of_hasMajorSymm`, `elastoplasticActiveMatrix`,
  `elastoplasticTangent`, `elastoplastic_consistency_iff_eq_inv_mulVec`,
  `applyMatrix_elastoplasticTangent_eq`, `hasMajorSymm_elastoplasticTangent`,
  `not_hasMajorSymm_elastoplasticTangent_nonassoc_fin_two`: continuum elastoplastic consistency,
  tangent operator identity, associated symmetry, and non-associated `Fin 2` asymmetry
  counterexample (`eq:hab`, `eq:Aab`, `eq:Cep`).

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`, Appendices A.3--A.5):
  `\label{eq:BE_z}`,
  `\label{eq:Cep}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open Filter Matrix Elasticity
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Active-Set Residuals and Semi-Smooth Complementarity (Appendix A.3) -/

section ActiveSetResiduals

/-- Backward-Euler internal-state residual
$\bm r_{z_I} = \bm z_{I,n+1} - \bm z_{I,n} - \sum_{a \in \mathcal{A}} \Delta\lambda_a
\mathcal{M}_{Ia,n+1}$ (`eq:r_z`). -/
def backwardEulerActiveStateResidual {ιI ιA : Type*} {Z : ιI → Type*}
    [∀ I, AddCommGroup (Z I)] [∀ I, Module ℝ (Z I)]
    (zNext zN : ∀ I, Z I) (A : Finset ιA) (Δlam : ιA → ℝ) (MNext : ∀ I, ιA → Z I)
    (I : ιI) : Z I :=
  zNext I - zN I - ∑ a ∈ A, Δlam a • MNext I a

theorem backwardEulerActiveStateResidual_def {ιI ιA : Type*} {Z : ιI → Type*}
    [∀ I, AddCommGroup (Z I)] [∀ I, Module ℝ (Z I)] :
    (backwardEulerActiveStateResidual (ιI := ιI) (ιA := ιA) (Z := Z)) =
      fun zNext zN A Δlam MNext I ↦ zNext I - zN I - ∑ a ∈ A, Δlam a • MNext I a := by rfl

@[simp, grind =]
theorem backwardEulerActiveStateResidual_apply {ιI ιA : Type*} {Z : ιI → Type*}
    [∀ I, AddCommGroup (Z I)] [∀ I, Module ℝ (Z I)]
    (zNext zN : ∀ I, Z I) (A : Finset ιA) (Δlam : ιA → ℝ) (MNext : ∀ I, ιA → Z I)
    (I : ιI) :
    backwardEulerActiveStateResidual zNext zN A Δlam MNext I =
      zNext I - zN I - ∑ a ∈ A, Δlam a • MNext I a := by rfl

/-- Vanishing of `backwardEulerActiveStateResidual` is equivalent to the backward-Euler update
(`eq:BE_z` ↔ `eq:r_z`). -/
theorem backwardEulerActiveStateResidual_eq_zero_iff {ιI ιA : Type*} {Z : ιI → Type*}
    [∀ I, AddCommGroup (Z I)] [∀ I, Module ℝ (Z I)]
    (zNext zN : ∀ I, Z I) (A : Finset ιA) (Δlam : ιA → ℝ) (MNext : ∀ I, ιA → Z I) (I : ιI) :
    backwardEulerActiveStateResidual zNext zN A Δlam MNext I = 0 ↔
      zNext I = zN I + ∑ a ∈ A, Δlam a • MNext I a := by
  rw [backwardEulerActiveStateResidual_apply, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-- Active/inactive active-set residual check implies `IsDirectionalKKT`, and conversely any
`IsDirectionalKKT` state satisfies the split checks on `activeMechanismSet F` (`eq:r_F`). -/
theorem activeSet_check_implies_kkt {ιA : Type*} {F Δlam : ιA → ℝ} {A : Finset ιA}
    (hact : ∀ a ∈ A, F a = 0 ∧ 0 ≤ Δlam a)
    (hinact : ∀ a ∉ A, F a ≤ 0 ∧ Δlam a = 0) :
    IsDirectionalKKT F Δlam := by
  rw [isDirectionalKKT_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · by_cases ha : a ∈ A
    · exact (hact a ha).1.le
    · exact (hinact a ha).1
  · by_cases ha : a ∈ A
    · exact (hact a ha).2
    · exact (hinact a ha).2.ge
  · by_cases ha : a ∈ A
    · rw [(hact a ha).1, zero_mul]
    · rw [(hinact a ha).2, mul_zero]

/-- Converse active-set split on `activeMechanismSet F` for any `IsDirectionalKKT` state. -/
theorem isDirectionalKKT_activeMechanismSet_split {ιA : Type*} [Fintype ιA] {F Δlam : ιA → ℝ}
    (hKKT : IsDirectionalKKT F Δlam) :
    (∀ a ∈ activeMechanismSet F, F a = 0 ∧ 0 ≤ Δlam a) ∧
      (∀ a ∉ activeMechanismSet F, F a < 0 ∧ Δlam a = 0) := by
  rw [isDirectionalKKT_iff] at hKKT
  refine ⟨fun a ha ↦ ⟨(mem_activeMechanismSet_iff).mp ha, hKKT.2.1 a⟩, fun a ha ↦ ?_⟩
  have hne : F a ≠ 0 := fun h ↦ ha ((mem_activeMechanismSet_iff).mpr h)
  exact ⟨lt_of_le_of_ne (hKKT.1 a) hne, (mul_eq_zero.mp (hKKT.2.2 a)).resolve_left hne⟩

/-- Compact active-flag complementarity residual
$r_{\mathrm{comp},a} = A_a F_a + (1 - A_a) \Delta\lambda_a$ with $A_a \in \{0, 1\}$. -/
def compFlagResidual (A F Δlam : ℝ) : ℝ :=
  A * F + (1 - A) * Δlam

theorem compFlagResidual_def :
    compFlagResidual = fun A F Δlam ↦ A * F + (1 - A) * Δlam := by rfl

@[simp, grind =]
theorem compFlagResidual_apply (A F Δlam : ℝ) :
    compFlagResidual A F Δlam = A * F + (1 - A) * Δlam := by rfl

/-- Exact equivalence between `IsDirectionalKKT` and existence of binary active flags
$A_a \in \{0, 1\}$ solving $r_{\mathrm{comp},a} = 0$ together with $F_a \le 0$ and
$\Delta\lambda_a \ge 0$. -/
theorem isDirectionalKKT_iff_exists_compFlagResidual {ιA : Type*} (F Δlam : ιA → ℝ) :
    IsDirectionalKKT F Δlam ↔
      ∃ A : ιA → ℝ, (∀ a, A a = 0 ∨ A a = 1) ∧
        (∀ a, compFlagResidual (A a) (F a) (Δlam a) = 0) ∧
        (∀ a, F a ≤ 0) ∧ (∀ a, 0 ≤ Δlam a) := by
  classical
  rw [isDirectionalKKT_iff]
  constructor
  · rintro ⟨hF, hlam, hcomp⟩
    refine ⟨fun a ↦ if F a = 0 then 1 else 0, fun a ↦ by by_cases h : F a = 0 <;> simp [h],
      fun a ↦ ?_, hF, hlam⟩
    by_cases h : F a = 0
    · simp [compFlagResidual_apply, h]
    · have hΔ : Δlam a = 0 := (mul_eq_zero.mp (hcomp a)).resolve_left h
      simp [compFlagResidual_apply, h, hΔ]
  · rintro ⟨A, hbin, hres, hF, hlam⟩
    refine ⟨hF, hlam, fun a ↦ ?_⟩
    have hr := hres a
    rw [compFlagResidual_apply] at hr
    rcases hbin a with h0 | h1
    · rw [h0, zero_mul, zero_add, sub_zero, one_mul] at hr
      rw [hr, mul_zero]
    · rw [h1, one_mul, sub_self, zero_mul, add_zero] at hr
      rw [hr, zero_mul]

/-- Semi-smooth Fischer--Burmeister complementarity equivalence for `IsDirectionalKKT` using
`Complementarity.fischerBurmeisterVec` and `Complementarity.fischerBurmeister`. -/
theorem isDirectionalKKT_iff_fischerBurmeister {ιA : Type*} (F Δlam : ιA → ℝ) :
    IsDirectionalKKT F Δlam ↔ Complementarity.fischerBurmeisterVec Δlam (-F) = 0 := by
  rw [isDirectionalKKT_iff_isNCPSolution,
    Complementarity.isNCPSolution_iff_fischerBurmeisterVec_eq_zero]

/-- Pointwise Fischer--Burmeister residual equivalence for `IsDirectionalKKT`. -/
theorem isDirectionalKKT_iff_forall_fischerBurmeister {ιA : Type*} (F Δlam : ιA → ℝ) :
    IsDirectionalKKT F Δlam ↔ ∀ a, Complementarity.fischerBurmeister (Δlam a) (-F a) = 0 := by
  rw [isDirectionalKKT_iff_fischerBurmeister, funext_iff]
  simp [Complementarity.fischerBurmeisterVec_apply]

/-- Semi-smooth min-function complementarity equivalence for `IsDirectionalKKT` using
`Complementarity.natResidualVec`. -/
theorem isDirectionalKKT_iff_natResidualVec {ιA : Type*} (F Δlam : ιA → ℝ) :
    IsDirectionalKKT F Δlam ↔ Complementarity.natResidualVec (fun _ ↦ -F) Δlam = 0 := by
  rw [isDirectionalKKT_iff_isNCPSolution, Complementarity.natResidualVec_eq_zero_iff_isNCPSolution]

/-- Pointwise min-function complementarity equivalence: `IsDirectionalKKT F Δlam` holds iff
$\min(\Delta\lambda_a, -F_a) = 0$ for every mechanism $a$. -/
theorem isDirectionalKKT_iff_forall_min {ιA : Type*} (F Δlam : ιA → ℝ) :
    IsDirectionalKKT F Δlam ↔ ∀ a, min (Δlam a) (-F a) = 0 := by
  rw [isDirectionalKKT_iff_natResidualVec, funext_iff]
  simp [Complementarity.natResidualVec_apply]

end ActiveSetResiduals

/-! ### 2. Block Residual, Discrete Jacobian, Implicit Tangent, and Active-Set Algorithm -/

section BlockJacobianAndAlgorithm

private noncomputable def blockInlCLM (ιW αA : Type*) [Fintype ιW] [Fintype αA] :
    (ιW ⊕ αA → ℝ) →L[ℝ] (ιW → ℝ) :=
  ({ toFun := fun y i ↦ y (Sum.inl i)
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : (ιW ⊕ αA → ℝ) →ₗ[ℝ] (ιW → ℝ)).toContinuousLinearMap

/-- Stacked internal-state backward-Euler residual
$\bm r_w = \bm w_{n+1} - \bm w_n - \sum_{b \in \mathcal{A}} \Delta\lambda_b
\bm d_b(\bm w_{n+1}, \varepsilon_{n+1})$ (`eq:ss_state_residual`). -/
def discreteStateResidual {ιW ιA E : Type*} (wN : ιW → ℝ)
    (d : ιA → (ιW → ℝ) → E → (ιW → ℝ)) (A : Finset ιA)
    (wNext : ιW → ℝ) (Δlam : {x // x ∈ A} → ℝ) (εNext : E) (i : ιW) : ℝ :=
  wNext i - wN i - ∑ b : {x // x ∈ A}, Δlam b * d b.1 wNext εNext i

theorem discreteStateResidual_def {ιW ιA E : Type*} (wN : ιW → ℝ)
    (d : ιA → (ιW → ℝ) → E → (ιW → ℝ)) (A : Finset ιA) :
    discreteStateResidual wN d A = fun wNext Δlam εNext i ↦
      wNext i - wN i - ∑ b : {x // x ∈ A}, Δlam b * d b.1 wNext εNext i := by rfl

@[simp, grind =]
theorem discreteStateResidual_apply {ιW ιA E : Type*} (wN : ιW → ℝ)
    (d : ιA → (ιW → ℝ) → E → (ιW → ℝ)) (A : Finset ιA)
    (wNext : ιW → ℝ) (Δlam : {x // x ∈ A} → ℝ) (εNext : E) (i : ιW) :
    discreteStateResidual wN d A wNext Δlam εNext i =
      wNext i - wN i - ∑ b : {x // x ∈ A}, Δlam b * d b.1 wNext εNext i := by rfl

/-- Compact active-set block residual
$\bm r(\bm y, \varepsilon_{n+1}) = [\bm r_w,\ \bm F_{\mathcal{A}}]^{\mathsf{T}}$ on the
stacked unknown $\bm y = (\bm w_{n+1}, \Delta\bm\lambda_{\mathcal{A}})$
(`eq:ss_compact_residual`). -/
def discreteBlockResidual {ιW ιA E : Type*} (wN : ιW → ℝ)
    (d : ιA → (ιW → ℝ) → E → (ιW → ℝ)) (A : Finset ιA)
    (F : ιA → (ιW → ℝ) → ({x // x ∈ A} → ℝ) → E → ℝ)
    (εNext : E) (y : ιW ⊕ {x // x ∈ A} → ℝ) : ιW ⊕ {x // x ∈ A} → ℝ :=
  Sum.elim
    (discreteStateResidual wN d A (y ∘ Sum.inl) (y ∘ Sum.inr) εNext)
    (fun a ↦ F a.1 (y ∘ Sum.inl) (y ∘ Sum.inr) εNext)

theorem discreteBlockResidual_def {ιW ιA E : Type*} (wN : ιW → ℝ)
    (d : ιA → (ιW → ℝ) → E → (ιW → ℝ)) (A : Finset ιA)
    (F : ιA → (ιW → ℝ) → ({x // x ∈ A} → ℝ) → E → ℝ) :
    discreteBlockResidual wN d A F = fun εNext y ↦
      Sum.elim
        (discreteStateResidual wN d A (y ∘ Sum.inl) (y ∘ Sum.inr) εNext)
        (fun a ↦ F a.1 (y ∘ Sum.inl) (y ∘ Sum.inr) εNext) := by rfl

@[simp, grind =]
theorem discreteBlockResidual_apply {ιW ιA E : Type*} (wN : ιW → ℝ)
    (d : ιA → (ιW → ℝ) → E → (ιW → ℝ)) (A : Finset ιA)
    (F : ιA → (ιW → ℝ) → ({x // x ∈ A} → ℝ) → E → ℝ)
    (εNext : E) (y : ιW ⊕ {x // x ∈ A} → ℝ) :
    discreteBlockResidual wN d A F εNext y =
      Sum.elim
        (discreteStateResidual wN d A (y ∘ Sum.inl) (y ∘ Sum.inr) εNext)
        (fun a ↦ F a.1 (y ∘ Sum.inl) (y ∘ Sum.inr) εNext) := by rfl

/-- Exact active-set block Jacobian matrix (`eq:ss_block_jacobian`):
$\bm J = \begin{bmatrix} \bm I - \sum_{b \in \mathcal{A}} \Delta\lambda_b \bm d_{b,w} &
-\bm D_{\mathcal{A}} \\ \bm F_{\mathcal{A}, w} &
\bm F_{\mathcal{A}, \Delta\lambda} \end{bmatrix}$. -/
def discreteBlockJacobian {ιW ιA : Type*} [DecidableEq ιW] {A : Finset ιA}
    (Δlam : {x // x ∈ A} → ℝ) (dw : {x // x ∈ A} → Matrix ιW ιW ℝ)
    (dVal : {x // x ∈ A} → ιW → ℝ) (Fw : {x // x ∈ A} → ιW → ℝ)
    (FΔlam : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) :
    Matrix (ιW ⊕ {x // x ∈ A}) (ιW ⊕ {x // x ∈ A}) ℝ :=
  Matrix.fromBlocks
    ((1 : Matrix ιW ιW ℝ) - ∑ b : {x // x ∈ A}, Δlam b • dw b)
    (-(Matrix.of fun i (b : {x // x ∈ A}) ↦ dVal b i))
    (Matrix.of fun (a : {x // x ∈ A}) j ↦ Fw a j)
    FΔlam

theorem discreteBlockJacobian_def {ιW ιA : Type*} [DecidableEq ιW] {A : Finset ιA} :
    (discreteBlockJacobian (ιW := ιW) (A := A)) = fun Δlam dw dVal Fw FΔlam ↦
      Matrix.fromBlocks
        ((1 : Matrix ιW ιW ℝ) - ∑ b : {x // x ∈ A}, Δlam b • dw b)
        (-(Matrix.of fun i (b : {x // x ∈ A}) ↦ dVal b i))
        (Matrix.of fun (a : {x // x ∈ A}) j ↦ Fw a j)
        FΔlam := by rfl

@[simp, grind =]
theorem discreteBlockJacobian_apply {ιW ιA : Type*} [DecidableEq ιW] {A : Finset ιA}
    (Δlam : {x // x ∈ A} → ℝ) (dw : {x // x ∈ A} → Matrix ιW ιW ℝ)
    (dVal : {x // x ∈ A} → ιW → ℝ) (Fw : {x // x ∈ A} → ιW → ℝ)
    (FΔlam : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) :
    discreteBlockJacobian Δlam dw dVal Fw FΔlam =
      Matrix.fromBlocks
        ((1 : Matrix ιW ιW ℝ) - ∑ b : {x // x ∈ A}, Δlam b • dw b)
        (-(Matrix.of fun i (b : {x // x ∈ A}) ↦ dVal b i))
        (Matrix.of fun (a : {x // x ∈ A}) j ↦ Fw a j)
        FΔlam := by rfl

/-- Exact Fréchet derivative of `discreteBlockResidual wN d A F εNext` wrt `y` equals the block
Jacobian matrix `discreteBlockJacobian` (`eq:ss_block_jacobian`). When `F` has no explicit
multiplier dependence at fixed state, `FΔlam = 0` yields the lower-right zero block. -/
theorem hasFDerivAt_discreteBlockResidual {ιW ιA E : Type*}
    [Fintype ιW] [DecidableEq ιW] [DecidableEq ιA]
    (wN : ιW → ℝ) (d : ιA → (ιW → ℝ) → E → (ιW → ℝ)) (A : Finset ιA)
    (F : ιA → (ιW → ℝ) → ({x // x ∈ A} → ℝ) → E → ℝ)
    (εNext : E) (w₀ : ιW → ℝ) (Δlam₀ : {x // x ∈ A} → ℝ)
    (dw : {x // x ∈ A} → Matrix ιW ιW ℝ)
    (Fw : {x // x ∈ A} → ιW → ℝ)
    (FΔlam : Matrix {x // x ∈ A} {x // x ∈ A} ℝ)
    (hd : ∀ b : {x // x ∈ A},
      HasFDerivAt (fun w ↦ d b.1 w εNext) (dw b).toLin'.toContinuousLinearMap w₀)
    (hF : ∀ a : {x // x ∈ A},
      HasFDerivAt (fun y : ιW ⊕ {x // x ∈ A} → ℝ ↦ F a.1 (y ∘ Sum.inl) (y ∘ Sum.inr) εNext)
        (((⟨⟨fun dy ↦ ∑ j, Fw a j * dy (Sum.inl j), fun _ _ ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩,
          fun r dy ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by dsimp; ring⟩ :
              (ιW ⊕ {x // x ∈ A} → ℝ) →ₗ[ℝ] ℝ) +
          (⟨⟨fun dy ↦ ∑ b, FΔlam a b * dy (Sum.inr b), fun _ _ ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩,
          fun r dy ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by dsimp; ring⟩ :
              (ιW ⊕ {x // x ∈ A} → ℝ) →ₗ[ℝ] ℝ)).toContinuousLinearMap)
        (Sum.elim w₀ Δlam₀)) :
    HasFDerivAt (discreteBlockResidual wN d A F εNext)
      (discreteBlockJacobian Δlam₀ dw (fun b ↦ d b.1 w₀ εNext) Fw
        FΔlam).toLin'.toContinuousLinearMap
      (Sum.elim w₀ Δlam₀) := by
  let y₀ : ιW ⊕ {x // x ∈ A} → ℝ := Sum.elim w₀ Δlam₀
  let J := discreteBlockJacobian Δlam₀ dw (fun b ↦ d b.1 w₀ εNext) Fw FΔlam
  have hinl : y₀ ∘ Sum.inl = w₀ := by ext i; rfl
  have hcoord : ∀ k : ιW ⊕ {x // x ∈ A},
      HasFDerivAt (fun y ↦ discreteBlockResidual wN d A F εNext y k)
        ((ContinuousLinearMap.proj (R := ℝ) k).comp J.toLin'.toContinuousLinearMap) y₀ := by
    intro k
    cases k with
    | inl i =>
        have hcomp_inl : HasFDerivAt (fun y : ιW ⊕ {x // x ∈ A} → ℝ ↦ y (Sum.inl i))
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl i)) y₀ :=
          ContinuousLinearMap.hasFDerivAt
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inl i))
        have hsub1 := hcomp_inl.sub_const (wN i)
        have hterm : ∀ b : {x // x ∈ A},
            HasFDerivAt
              (fun y : ιW ⊕ {x // x ∈ A} → ℝ ↦ y (Sum.inr b) * d b.1 (y ∘ Sum.inl) εNext i)
              ((d b.1 w₀ εNext i) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr b) +
                (Δlam₀ b) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
                  ((dw b).toLin'.toContinuousLinearMap.comp
                    (blockInlCLM ιW {x // x ∈ A}))))
              y₀ := fun b ↦ by
          have hb_inr : HasFDerivAt (fun y : ιW ⊕ {x // x ∈ A} → ℝ ↦ y (Sum.inr b))
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr b)) y₀ :=
            ContinuousLinearMap.hasFDerivAt
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Sum.inr b))
          have hb_d : HasFDerivAt (fun y : ιW ⊕ {x // x ∈ A} → ℝ ↦ d b.1 (y ∘ Sum.inl) εNext i)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
                ((dw b).toLin'.toContinuousLinearMap.comp (blockInlCLM ιW {x // x ∈ A}))) y₀ := by
            have h1 : HasFDerivAt (fun w ↦ d b.1 w εNext i)
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
                  (dw b).toLin'.toContinuousLinearMap)
                (blockInlCLM ιW {x // x ∈ A} y₀) := by
              rw [show blockInlCLM ιW {x // x ∈ A} y₀ = w₀ from hinl]
              exact (ContinuousLinearMap.hasFDerivAt
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i)).comp w₀ (hd b)
            exact h1.comp y₀ (blockInlCLM ιW {x // x ∈ A}).hasFDerivAt
          have hmul := hb_inr.mul hb_d
          rw [show y₀ (Sum.inr b) = Δlam₀ b from rfl, show y₀ ∘ Sum.inl = w₀ from hinl] at hmul
          convert hmul using 1
          ext dy; simp [smul_eq_mul, add_comm]
        have hfull := hsub1.sub
          (HasFDerivAt.fun_sum (u := (Finset.univ : Finset {x // x ∈ A})) fun b _ ↦ hterm b)
        refine hfull.congr_fderiv ?_
        ext dy
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          sub_apply, FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
        have hJdy : J.toLin'.toContinuousLinearMap dy (Sum.inl i) = (J *ᵥ dy) (Sum.inl i) := rfl
        have hdwdy : ∀ b : {x // x ∈ A},
            ((dw b).toLin'.toContinuousLinearMap (blockInlCLM ιW {x // x ∈ A} dy)) i =
              ((dw b) *ᵥ (dy ∘ Sum.inl)) i := fun _ ↦ rfl
        rw [hJdy]
        simp_rw [hdwdy]
        have hmulvec := congrFun (Matrix.fromBlocks_mulVec
          ((1 : Matrix ιW ιW ℝ) - ∑ b : {x // x ∈ A}, Δlam₀ b • dw b)
          (-(Matrix.of fun i (b : {x // x ∈ A}) ↦ d b.1 w₀ εNext i))
          (Matrix.of fun (a : {x // x ∈ A}) j ↦ Fw a j)
          FΔlam dy) (Sum.inl i)
        rw [Sum.elim_inl] at hmulvec
        dsimp only [J]
        rw [discreteBlockJacobian_apply, hmulvec]
        simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
          Pi.sub_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Function.comp_apply]
        have hswap : (∑ b : {x // x ∈ A}, Δlam₀ b * ∑ j, dw b i j * dy (Sum.inl j)) =
            ∑ j, (∑ b : {x // x ∈ A}, Δlam₀ b * dw b i j) * dy (Sum.inl j) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Finset.sum_add_distrib, hswap]
        ring
    | inr a =>
        refine (hF a).congr_fderiv ?_
        ext dy
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
        have hJdy : J.toLin'.toContinuousLinearMap dy (Sum.inr a) = (J *ᵥ dy) (Sum.inr a) := rfl
        rw [hJdy]
        have hmulvec := congrFun (Matrix.fromBlocks_mulVec
          ((1 : Matrix ιW ιW ℝ) - ∑ b : {x // x ∈ A}, Δlam₀ b • dw b)
          (-(Matrix.of fun i (b : {x // x ∈ A}) ↦ d b.1 w₀ εNext i))
          (Matrix.of fun (a : {x // x ∈ A}) j ↦ Fw a j)
          FΔlam dy) (Sum.inr a)
        rw [Sum.elim_inr] at hmulvec
        dsimp only [J]
        rw [discreteBlockJacobian_apply, hmulvec]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Function.comp_apply]
  have hpi := hasFDerivAt_pi.mpr hcoord
  change HasFDerivAt (discreteBlockResidual wN d A F εNext) J.toLin'.toContinuousLinearMap y₀
  refine hpi.congr_fderiv ?_
  ext dy k
  rfl

/-- Algorithmic implicit-function differentiation (`eq:ss_discrete_tangent`): when the active-set
block residual `r(ε, y)` is `C¹` near `(ε₀, y₀)` with `r(ε₀, y₀) = 0` and nonsingular block
Jacobian `J`, there is a local implicit state-and-multiplier map `ySol` satisfying
`r(ε, ySol ε) = 0` near `ε₀`, `dy/dε = -J⁻¹ r_{,ε}`, and consistent algorithmic tangent
`C_alg = ∂σ/∂ε + ∂σ/∂y ∘ (-J⁻¹ r_{,ε})`. -/
theorem discrete_implicit_solution_and_tangent
    {Eε Eσ ιW ιA : Type*} [NormedAddCommGroup Eε] [NormedSpace ℝ Eε] [CompleteSpace Eε]
    [NormedAddCommGroup Eσ] [NormedSpace ℝ Eσ]
    [Fintype ιW] [DecidableEq ιW] [DecidableEq ιA] {A : Finset ιA}
    {r : Eε × (ιW ⊕ {x // x ∈ A} → ℝ) → (ιW ⊕ {x // x ∈ A} → ℝ)}
    {σMap : Eε × (ιW ⊕ {x // x ∈ A} → ℝ) → Eσ}
    {ε₀ : Eε} {y₀ : ιW ⊕ {x // x ∈ A} → ℝ}
    {J : Matrix (ιW ⊕ {x // x ∈ A}) (ιW ⊕ {x // x ∈ A}) ℝ}
    {Dσ : (Eε × (ιW ⊕ {x // x ∈ A} → ℝ)) →L[ℝ] Eσ}
    (hr : ContDiffAt ℝ 1 r (ε₀, y₀)) (hr0 : r (ε₀, y₀) = 0)
    (hJ_eq : fderiv ℝ r (ε₀, y₀) ∘L
        ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ) =
      J.toLin'.toContinuousLinearMap)
    (hJ_det : IsUnit J.det)
    (hσ : HasFDerivAt σMap Dσ (ε₀, y₀)) :
    let JinvCLM := J⁻¹.toLin'.toContinuousLinearMap
    let rε := fderiv ℝ r (ε₀, y₀) ∘L ContinuousLinearMap.inl ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)
    let dySol := -(JinvCLM ∘L rε)
    ∃ ySol : Eε → (ιW ⊕ {x // x ∈ A} → ℝ),
      ySol ε₀ = y₀ ∧
      (∀ᶠ ε in nhds ε₀, r (ε, ySol ε) = 0) ∧
      HasStrictFDerivAt ySol dySol ε₀ ∧
      HasFDerivAt (fun ε ↦ σMap (ε, ySol ε))
        ((Dσ ∘L ContinuousLinearMap.inl ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) +
          (Dσ ∘L ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) ∘L dySol) ε₀ := by
  intro JinvCLM rε dySol
  let Jlin := fderiv ℝ r (ε₀, y₀) ∘L ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)
  have h12 : J.toLin'.toContinuousLinearMap ∘L JinvCLM = ContinuousLinearMap.id ℝ _ := by
    ext v k
    change (J *ᵥ (J⁻¹ *ᵥ v)) k = v k
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ_det, Matrix.one_mulVec]
  have h21 : JinvCLM ∘L J.toLin'.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
    ext v k
    change (J⁻¹ *ᵥ (J *ᵥ v)) k = v k
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ_det, Matrix.one_mulVec]
  have hinv : Jlin.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := JinvCLM) ?_ ?_
    · change (fderiv ℝ r (ε₀, y₀) ∘L
        ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) ∘L JinvCLM = _
      rw [hJ_eq]; exact h12
    · change JinvCLM ∘L (fderiv ℝ r (ε₀, y₀) ∘L
        ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) = _
      rw [hJ_eq]; exact h21
  have hJinv_eq : Jlin.inverse = JinvCLM := by
    refine ContinuousLinearMap.inverse_eq (g := JinvCLM) ?_ ?_
    · change (fderiv ℝ r (ε₀, y₀) ∘L
        ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) ∘L JinvCLM = _
      rw [hJ_eq]; exact h12
    · change JinvCLM ∘L (fderiv ℝ r (ε₀, y₀) ∘L
        ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) = _
      rw [hJ_eq]; exact h21
  let ySol := hr.implicitFunction one_ne_zero hinv
  have hy0 : ySol ε₀ = y₀ := hr.implicitFunction_apply_self one_ne_zero hinv
  have hev : ∀ᶠ ε in nhds ε₀, r (ε, ySol ε) = 0 := by
    simpa [hr0] using hr.eventually_apply_implicitFunction one_ne_zero hinv
  have hstrict : HasStrictFDerivAt ySol dySol ε₀ := by
    have hs := hr.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
    rwa [show -(Jlin.inverse ∘L rε) = dySol from by rw [hJinv_eq]] at hs
  have hpair : HasFDerivAt (fun ε ↦ (ε, ySol ε))
      ((ContinuousLinearMap.id ℝ Eε).prod dySol) ε₀ :=
    (hasFDerivAt_id ε₀).prodMk hstrict.hasFDerivAt
  have hcomp : HasFDerivAt (fun ε ↦ σMap (ε, ySol ε))
      (Dσ ∘L ((ContinuousLinearMap.id ℝ Eε).prod dySol)) ε₀ := by
    have hσ' : HasFDerivAt σMap Dσ (ε₀, ySol ε₀) := by rwa [hy0]
    exact hσ'.comp ε₀ hpair
  have halg : Dσ ∘L ((ContinuousLinearMap.id ℝ Eε).prod dySol) =
      (Dσ ∘L ContinuousLinearMap.inl ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) +
        (Dσ ∘L ContinuousLinearMap.inr ℝ Eε (ιW ⊕ {x // x ∈ A} → ℝ)) ∘L dySol := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ← map_add]
    congr 1
    change (v, dySol v) = (v, 0) + (0, dySol v)
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  exact ⟨ySol, hy0, hev, hstrict, halg ▸ hcomp⟩

/-- Trial active set $\mathcal{A}_0 = \{a \mid F_a^{\mathrm{tr}} > 0\}$ (line 2 of
`alg:ss_active_set`). -/
noncomputable def trialActiveSet {ιA : Type*} [Fintype ιA] (FTr : ιA → ℝ) : Finset ιA :=
  @Finset.filter ιA (fun a ↦ 0 < FTr a) (Classical.decPred _) Finset.univ

theorem trialActiveSet_def {ιA : Type*} [Fintype ιA] (FTr : ιA → ℝ) :
    trialActiveSet FTr = @Finset.filter ιA (fun a ↦ 0 < FTr a) (Classical.decPred _) Finset.univ :=
  by rfl

@[simp, grind =]
theorem mem_trialActiveSet_iff {ιA : Type*} [Fintype ιA] {FTr : ιA → ℝ} {a : ιA} :
    a ∈ trialActiveSet FTr ↔ 0 < FTr a := by
  classical simp [trialActiveSet_def]

/-- One outer active-set update step (`alg:ss_active_set` lines 8--9): drop active mechanisms with
$\Delta\lambda_a < 0$ and add inactive mechanisms with $F_a > 0$. -/
noncomputable def activeSetStep {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (A : Finset ιA) (F Δlam : ιA → ℝ) : Finset ιA :=
  (@Finset.filter ιA (fun a ↦ 0 ≤ Δlam a) (Classical.decPred _) A) ∪
    (@Finset.filter ιA (fun a ↦ a ∉ A ∧ 0 < F a) (Classical.decPred _) Finset.univ)

theorem activeSetStep_def {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (A : Finset ιA) (F Δlam : ιA → ℝ) :
    activeSetStep A F Δlam =
      (@Finset.filter ιA (fun a ↦ 0 ≤ Δlam a) (Classical.decPred _) A) ∪
        (@Finset.filter ιA (fun a ↦ a ∉ A ∧ 0 < F a) (Classical.decPred _) Finset.univ) := by
  rfl

@[simp, grind =]
theorem mem_activeSetStep_iff {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {A : Finset ιA} {F Δlam : ιA → ℝ} {a : ιA} :
    a ∈ activeSetStep A F Δlam ↔ (a ∈ A ∧ 0 ≤ Δlam a) ∨ (a ∉ A ∧ 0 < F a) := by
  simp only [activeSetStep_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Outer termination correctness for `alg:ss_active_set`: if the inner Newton solve satisfies
$F_a = 0$ on $\mathcal{A}$ and $\Delta\lambda_a = 0$ off $\mathcal{A}$, and the active-set update
step fixes $\mathcal{A}$, then `IsDirectionalKKT F Δlam` holds. -/
theorem activeSetStep_fixed_implies_isDirectionalKKT {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {A : Finset ιA} {F Δlam : ιA → ℝ}
    (hact : ∀ a ∈ A, F a = 0) (hinact : ∀ a ∉ A, Δlam a = 0)
    (hfix : activeSetStep A F Δlam = A) :
    IsDirectionalKKT F Δlam := by
  refine activeSet_check_implies_kkt (A := A) (fun a ha ↦ ⟨hact a ha, ?_⟩)
    (fun a ha ↦ ⟨?_, hinact a ha⟩)
  · have hmem : a ∈ activeSetStep A F Δlam := hfix.symm ▸ ha
    rcases mem_activeSetStep_iff.mp hmem with ⟨_, hnn⟩ | ⟨hna, _⟩
    · exact hnn
    · exact absurd ha hna
  · by_contra hpos
    have hmem : a ∈ activeSetStep A F Δlam :=
      mem_activeSetStep_iff.mpr (Or.inr ⟨ha, not_le.mp hpos⟩)
    rw [hfix] at hmem
    exact ha hmem

end BlockJacobianAndAlgorithm

/-! ### 3. Continuum Elastoplastic Tangent (Appendix A.5) -/

section ContinuumTangent

/-- Left contraction $(\bm n : \mathbb{C})_{kl} = \sum_{i,j} n_{ij} C_{ijkl}$ representing
$\bm n : \mathbb{C}$ without requiring major symmetry of $\mathbb{C}$. -/
def leftContractMatrix {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (n : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ ∑ i : ι, ∑ j : ι, n i j * C i j k l

theorem leftContractMatrix_def {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (n : Matrix ι ι ℝ) :
    leftContractMatrix C n = Matrix.of fun k l ↦ ∑ i : ι, ∑ j : ι, n i j * C i j k l := by rfl

@[simp, grind =]
theorem leftContractMatrix_apply {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (n : Matrix ι ι ℝ) (k l : ι) :
    leftContractMatrix C n k l = ∑ i : ι, ∑ j : ι, n i j * C i j k l := by rfl

/-- Exact duality identity $\langle \bm n : \mathbb{C}, X \rangle_{\mathrm{F}} =
\langle \bm n, \mathbb{C} : X \rangle_{\mathrm{F}}$. -/
theorem frobenius_inner_leftContractMatrix {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (n X : Matrix ι ι ℝ) :
    ⟪leftContractMatrix C n, X⟫_ℝ = ⟪n, applyMatrix C X⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp only [leftContractMatrix_apply, applyMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

/-- Under major symmetry of $\mathbb{C}$, $\bm n : \mathbb{C} = \mathbb{C} : \bm n$. -/
theorem leftContractMatrix_eq_applyMatrix_of_hasMajorSymm {ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (n : Matrix ι ι ℝ) :
    leftContractMatrix C n = applyMatrix C n := by
  ext k l
  rw [leftContractMatrix_apply, applyMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(Elasticity.hasMajorSymm_iff.mp hC) i j k l, mul_comm]

/-- Active-set elastoplastic consistency matrix
$A_{ab} = \bm n_a : \mathbb{C} : \bm m_b + h_{ab}$ (`eq:Aab`). -/
noncomputable def elastoplasticActiveMatrix {ιA ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA) :
    Matrix {x // x ∈ A} {x // x ∈ A} ℝ :=
  Matrix.of fun a b ↦ ⟪n a.1, applyMatrix C (m b.1)⟫_ℝ + h a.1 b.1

theorem elastoplasticActiveMatrix_def {ιA ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA) :
    elastoplasticActiveMatrix C n m h A =
      Matrix.of fun a b ↦ ⟪n a.1, applyMatrix C (m b.1)⟫_ℝ + h a.1 b.1 := by rfl

@[simp, grind =]
theorem elastoplasticActiveMatrix_apply {ιA ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA)
    (a b : {x // x ∈ A}) :
    elastoplasticActiveMatrix C n m h A a b = ⟪n a.1, applyMatrix C (m b.1)⟫_ℝ + h a.1 b.1 := by rfl

/-- Continuum elastoplastic tangent modulus
$\mathbb{C}^{\mathrm{ep}} = \mathbb{C} - \sum_{a,b \in \mathcal{A}}
(\mathbb{C} : \bm m_a)\,[\bm A^{-1}]_{ab}\,(\bm n_b : \mathbb{C})$ (`eq:Cep`). -/
noncomputable def elastoplasticTangent {ιA ι : Type*} [Fintype ι] [DecidableEq ιA]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA) :
    FourthOrderTensor ι :=
  fun i j k l ↦
    C i j k l - ∑ a : {x // x ∈ A}, ∑ b : {x // x ∈ A},
      ((elastoplasticActiveMatrix C n m h A)⁻¹ a b) *
        outerProd (applyMatrix C (m a.1)) (leftContractMatrix C (n b.1)) i j k l

theorem elastoplasticTangent_def {ιA ι : Type*} [Fintype ι] [DecidableEq ιA]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA) :
    elastoplasticTangent C n m h A = fun i j k l ↦
      C i j k l - ∑ a : {x // x ∈ A}, ∑ b : {x // x ∈ A},
        ((elastoplasticActiveMatrix C n m h A)⁻¹ a b) *
          outerProd (applyMatrix C (m a.1)) (leftContractMatrix C (n b.1)) i j k l := by rfl

@[simp, grind =]
theorem elastoplasticTangent_apply {ιA ι : Type*} [Fintype ι] [DecidableEq ιA]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA)
    (i j k l : ι) :
    elastoplasticTangent C n m h A i j k l =
      C i j k l - ∑ a : {x // x ∈ A}, ∑ b : {x // x ∈ A},
        ((elastoplasticActiveMatrix C n m h A)⁻¹ a b) *
          outerProd (applyMatrix C (m a.1)) (leftContractMatrix C (n b.1)) i j k l := by rfl

/-- Active-set consistency equation `δF_a = 0` (`eq:hab`, `eq:Aab`) solves uniquely for
`δλ_a = ∑ b ∈ A, [A⁻¹]_{ab} (n_b : C : δε)` when `A` is invertible. -/
theorem elastoplastic_consistency_iff_eq_inv_mulVec {ιA ι : Type*} [Fintype ι] [DecidableEq ιA]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA)
    (δε : Matrix ι ι ℝ) (hA : IsUnit (elastoplasticActiveMatrix C n m h A).det)
    (δlam : {x // x ∈ A} → ℝ) :
    (∀ a : {x // x ∈ A},
      ⟪n a.1, applyMatrix C (δε - ∑ b : {x // x ∈ A}, δlam b • m b.1)⟫_ℝ -
        ∑ b : {x // x ∈ A}, h a.1 b.1 * δlam b = 0) ↔
      δlam = (elastoplasticActiveMatrix C n m h A)⁻¹ *ᵥ
        (fun b : {x // x ∈ A} ↦ ⟪n b.1, applyMatrix C δε⟫_ℝ) := by
  let Amat := elastoplasticActiveMatrix C n m h A
  let rhs : {x // x ∈ A} → ℝ := fun b ↦ ⟪n b.1, applyMatrix C δε⟫_ℝ
  have hexp : ∀ a : {x // x ∈ A},
      ⟪n a.1, applyMatrix C (δε - ∑ b : {x // x ∈ A}, δlam b • m b.1)⟫_ℝ -
          ∑ b : {x // x ∈ A}, h a.1 b.1 * δlam b =
        rhs a - (Amat *ᵥ δlam) a := by
    intro a
    have hlin : applyMatrix C (δε - ∑ b : {x // x ∈ A}, δlam b • m b.1) =
        applyMatrix C δε - ∑ b : {x // x ∈ A}, δlam b • applyMatrix C (m b.1) := by
      rw [applyMatrix_sub_right]
      congr 1
      clear a
      induction (Finset.univ : Finset {x // x ∈ A}) using Finset.cons_induction_on with
      | empty => simp [applyMatrix_zero_right]
      | cons c s hc ih =>
          rw [Finset.sum_cons, Finset.sum_cons, applyMatrix_add_right, applyMatrix_smul_right, ih]
    rw [hlin, inner_sub_right, inner_sum]
    have hsum : (∑ b : {x // x ∈ A}, ⟪n a.1, δlam b • applyMatrix C (m b.1)⟫_ℝ) =
        ∑ b : {x // x ∈ A}, ⟪n a.1, applyMatrix C (m b.1)⟫_ℝ * δlam b :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
          real_inner_comm, mul_comm]
    rw [hsum]
    simp only [rhs, Amat, Matrix.mulVec, dotProduct, elastoplasticActiveMatrix_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  simp_rw [hexp, sub_eq_zero]
  constructor
  · intro hcons
    have hsys : Amat *ᵥ δlam = rhs := funext fun a ↦ (hcons a).symm
    calc δlam = (1 : Matrix {x // x ∈ A} {x // x ∈ A} ℝ) *ᵥ δlam := by simp
      _ = (Amat⁻¹ * Amat) *ᵥ δlam := by rw [Matrix.nonsing_inv_mul Amat hA]
      _ = Amat⁻¹ *ᵥ (Amat *ᵥ δlam) := by rw [Matrix.mulVec_mulVec]
      _ = Amat⁻¹ *ᵥ rhs := by rw [hsys]
  · intro hδ a
    rw [hδ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Amat hA, Matrix.one_mulVec]

/-- Exact action of `elastoplasticTangent C n m h A` on any strain variation `δε`, verifying
$\mathbb{C}^{\mathrm{ep}} : \delta\varepsilon =
\mathbb{C} : (\delta\varepsilon - \sum_a \delta\lambda_a \bm m_a)$ (`eq:Cep`). -/
theorem applyMatrix_elastoplasticTangent_eq {ιA ι : Type*} [Fintype ι] [DecidableEq ιA]
    (C : FourthOrderTensor ι) (n m : ιA → Matrix ι ι ℝ) (h : Matrix ιA ιA ℝ) (A : Finset ιA)
    (δε : Matrix ι ι ℝ) :
    let δlam := (elastoplasticActiveMatrix C n m h A)⁻¹ *ᵥ
      (fun b : {x // x ∈ A} ↦ ⟪n b.1, applyMatrix C δε⟫_ℝ)
    applyMatrix (elastoplasticTangent C n m h A) δε =
      applyMatrix C (δε - ∑ a : {x // x ∈ A}, δlam a • m a.1) := by
  intro δlam
  have hlin : applyMatrix C (δε - ∑ a : {x // x ∈ A}, δlam a • m a.1) =
      applyMatrix C δε - ∑ a : {x // x ∈ A}, δlam a • applyMatrix C (m a.1) := by
    rw [applyMatrix_sub_right]
    congr 1
    induction (Finset.univ : Finset {x // x ∈ A}) using Finset.cons_induction_on with
    | empty => simp [applyMatrix_zero_right]
    | cons c s hc ih =>
        rw [Finset.sum_cons, Finset.sum_cons, applyMatrix_add_right, applyMatrix_smul_right, ih]
  rw [hlin]
  ext i j
  rw [applyMatrix_apply, Matrix.sub_apply, applyMatrix_apply, Matrix.sum_apply]
  simp only [elastoplasticTangent_apply, outerProd_apply, leftContractMatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ a : {x // x ∈ A},
      (∑ b : {x // x ∈ A}, ∑ k : ι, ∑ l : ι,
        ((elastoplasticActiveMatrix C n m h A)⁻¹ a b *
          (applyMatrix C (m a.1) i j * ∑ p : ι, ∑ q : ι, n b.1 p q * C p q k l)) * δε k l) =
      δlam a * applyMatrix C (m a.1) i j := by
    intro a
    simp only [δlam, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← frobenius_inner_leftContractMatrix]
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [leftContractMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact hterm a

/-- Major symmetry of the continuum elastoplastic tangent under associated flow (`m_a = n_a`),
major-symmetric elasticity `HasMajorSymm C`, and symmetric hardening `h_{ab} = h_{ba}`. -/
theorem hasMajorSymm_elastoplasticTangent {ιA ι : Type*} [Fintype ι] [DecidableEq ιA]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (n m : ιA → Matrix ι ι ℝ)
    {h : Matrix ιA ιA ℝ} (A : Finset ιA)
    (hassoc : ∀ a ∈ A, m a = n a) (hh_symm : ∀ a ∈ A, ∀ b ∈ A, h a b = h b a) :
    HasMajorSymm (elastoplasticTangent C n m h A) := by
  let Amat := elastoplasticActiveMatrix C n m h A
  have hAmat_symm : Amat.IsSymm := by
    ext a b
    dsimp only [Amat]
    rw [Matrix.transpose_apply, elastoplasticActiveMatrix_apply, elastoplasticActiveMatrix_apply,
      hassoc a.1 a.2, hassoc b.1 b.2, frobenius_inner_applyMatrix_of_hasMajorSymm hC,
      real_inner_comm, hh_symm b.1 b.2 a.1 a.2]
  have hAinv_symm : Amat⁻¹.IsSymm := Matrix.IsSymm.inv hAmat_symm
  rw [Elasticity.hasMajorSymm_iff]
  intro i j k l
  simp only [elastoplasticTangent_apply, outerProd_apply,
    leftContractMatrix_eq_applyMatrix_of_hasMajorSymm hC]
  rw [(Elasticity.hasMajorSymm_iff.mp hC) i j k l]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hinv_eq : Amat⁻¹ a b = Amat⁻¹ b a := congrFun (congrFun hAinv_symm.eq.symm a) b
  rw [hinv_eq, hassoc a.1 a.2, hassoc b.1 b.2]
  ring

/-- Non-associated flow generally yields a nonsymmetric elastoplastic tangent (`¬ HasMajorSymm`):
explicit `Fin 2` counterexample with identity elasticity, zero hardening, `n = diag(1, 0)`,
and `m = diag(1, 1)`. -/
theorem not_hasMajorSymm_elastoplasticTangent_nonassoc_fin_two :
    let C : FourthOrderTensor (Fin 2) := fun i j k l ↦ if i = k ∧ j = l then 1 else 0
    let n : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
    let m : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 1]
    ¬ HasMajorSymm (elastoplasticTangent C n m 0 Finset.univ) := by
  intro C n m hsymm
  have h0011 := (Elasticity.hasMajorSymm_iff.mp hsymm) 0 0 1 1
  have hC0011 : C 0 0 1 1 = 0 := by simp [C]
  have hC1100 : C 1 1 0 0 = 0 := by simp [C]
  simp only [elastoplasticTangent_apply, Finset.univ_unique, Finset.sum_singleton, outerProd_apply,
    leftContractMatrix_apply, hC0011, hC1100, zero_sub] at h0011
  simp [C, n, m, applyMatrix_apply, Fin.sum_univ_two] at h0011

end ContinuumTangent

end Papers.arxiv_2608_25991
