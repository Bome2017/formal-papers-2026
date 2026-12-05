module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.Defs
public import Papers.arxiv_2608_15837.EOSAndWaves
public import Papers.arxiv_2608_15837.SchemeDefs
public import Papers.arxiv_2608_15837.PressureWellPosedness
public import Papers.arxiv_2608_15837.PositivityAndConservation
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.Optimization.FirstOrder.SemismoothRoot
public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Nested Newton Iteration: M-Matrix Invertibility, Brugnano–Casulli & Qi–Sun (§3.5)

Formalization of all four parts of Proposition `prop:pos_newton` (`main.tex`, lines 1860–1900)
of `arXiv:2608.15837` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Branch-wise and Clarke-selection Jacobians (`lines 1862–1868, 1878–1884`)**:
   `nestedNewtonDiagSlope`, `nestedNewtonJacobian`, `IsVModClarkeSlope`, `PosDef`, Rayleigh
   coercivity `min M α₀ * (q ⬝ᵥ q) ≤ q ⬝ᵥ (J *ᵥ q)`, `IsNonsingularMMatrix`, `IsUnit`,
   `0 < J.det`, `0 ≤ J⁻¹`, and unique solvability of every Newton step `nestedNewtonStep`.
2. **Single-branch affine exactness in one Newton step (`lines 1871–1874, 1889–1890`)**:
   one step solves the unmodified affine/ideal-gas system when all initial pressures satisfy
   `pEps ≤ p₀ i` (`nestedNewtonStep_unfloored_affine_solves_unmodified`), and solves the modified
   system in `1` step on either single branch (`nestedNewtonStep_unfloored_affine_exact`,
   `nestedNewtonStep_floored_exact`, `nestedNewtonStep_unfloored_idealGas_exact`).
3. **Brugnano–Casulli (2009) finite termination (`lines 1868–1871, 1884–1889`)**:
   self-contained proof of termination in at most `Fintype.card ι + 2` steps for piecewise-linear
   `V_mod` in both the globally concave (`∀ i, α i ≤ M`) and globally convex (`∀ i, M ≤ α i`)
   regimes, including unconditional finite termination for uniform ideal gas.
4. **General `C¹` EOS local Qi–Sun semismooth Q-superlinear convergence (`lines 1874–1875,
   1890–1900`)**: proof of `IsSemismoothWrtAt` for `V_mod(p) + T p - b` at any root `pStar`
   (including degenerate kinks `pStar i = pEps`) wrt `pressureClarkeSet`, invoking
   `Optimization.exists_ball_semismoothNewton_qSuperlinear`, plus `2×2` Brugnano–Casulli and
   `C¹` Redlich–Kwong kink non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2608_15837

open PaperLib
open scoped InnerProductSpace Matrix NNReal Pointwise Topology

/-! ## 1. Branch-Wise & Clarke-Selection Newton Jacobians (`prop:pos_newton`) -/

section JacobianProperties

/-- Branch-wise diagonal slope `D_ii(p) = vModSlope (dVdp i) pEps M (p i)` (`eq:Vmod_slope`,
`prop:pos_newton`, lines 1862–1864). -/
noncomputable def nestedNewtonDiagSlope {ι : Type*} (dVdp : ι → ℝ → ℝ) (pEps M : ℝ)
    (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ vModSlope (dVdp i) pEps M (p i)

/-- Definitional unfolding of `nestedNewtonDiagSlope`. -/
theorem nestedNewtonDiagSlope_def {ι : Type*} (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (p : ι → ℝ) :
    nestedNewtonDiagSlope dVdp pEps M p = fun i ↦ vModSlope (dVdp i) pEps M (p i) := (rfl)

/-- Componentwise evaluation of `nestedNewtonDiagSlope`. -/
@[simp, grind =]
theorem nestedNewtonDiagSlope_apply {ι : Type*} (dVdp : ι → ℝ → ℝ) (pEps M : ℝ)
    (p : ι → ℝ) (i : ι) :
    nestedNewtonDiagSlope dVdp pEps M p i = if pEps ≤ p i then dVdp i (p i) else M :=
  vModSlope_apply (dVdp i) pEps M (p i)

/-- Nested Newton Jacobian `J(p) = diag(D(p)) + T` (`prop:pos_newton`, line 1865). -/
noncomputable def nestedNewtonJacobian {ι : Type*} [DecidableEq ι]
    (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (nestedNewtonDiagSlope dVdp pEps M p) + T

/-- Definitional unfolding of `nestedNewtonJacobian`. -/
theorem nestedNewtonJacobian_def {ι : Type*} [DecidableEq ι]
    (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (p : ι → ℝ) :
    nestedNewtonJacobian dVdp pEps M T p =
      Matrix.diagonal (nestedNewtonDiagSlope dVdp pEps M p) + T := (rfl)

/-- Entrywise evaluation of `nestedNewtonJacobian`. -/
@[simp, grind =]
theorem nestedNewtonJacobian_apply {ι : Type*} [DecidableEq ι]
    (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (p : ι → ℝ) (i j : ι) :
    nestedNewtonJacobian dVdp pEps M T p i j =
      (if i = j then nestedNewtonDiagSlope dVdp pEps M p i else 0) + T i j := by
  simp [nestedNewtonJacobian_def, Matrix.diagonal_apply]

/-- Scalar Clarke subdifferential predicate for `vMod V pEps M` at `p`: singleton `{dV p}` for
`p > pEps`, `{M}` for `p < pEps`, and the convex hull `uIcc (dV pEps) M` at `p = pEps`. -/
def IsVModClarkeSlope (dV : ℝ → ℝ) (pEps M p s : ℝ) : Prop :=
  (pEps < p ∧ s = dV p) ∨ (p < pEps ∧ s = M) ∨ (p = pEps ∧ s ∈ Set.uIcc (dV pEps) M)

/-- Definitional unfolding of `IsVModClarkeSlope`. -/
theorem isVModClarkeSlope_def (dV : ℝ → ℝ) (pEps M p s : ℝ) :
    IsVModClarkeSlope dV pEps M p s =
      ((pEps < p ∧ s = dV p) ∨ (p < pEps ∧ s = M) ∨ (p = pEps ∧ s ∈ Set.uIcc (dV pEps) M)) :=
  (rfl)

/-- Characterization of `IsVModClarkeSlope`. -/
@[simp, grind =]
theorem isVModClarkeSlope_iff (dV : ℝ → ℝ) (pEps M p s : ℝ) :
    IsVModClarkeSlope dV pEps M p s ↔
      (pEps < p ∧ s = dV p) ∨ (p < pEps ∧ s = M) ∨ (p = pEps ∧ s ∈ Set.uIcc (dV pEps) M) :=
  Iff.rfl

/-- Every branch-wise slope `vModSlope` belongs to `IsVModClarkeSlope`. -/
theorem vModSlope_isVModClarkeSlope (dV : ℝ → ℝ) (pEps M p : ℝ) :
    IsVModClarkeSlope dV pEps M p (vModSlope dV pEps M p) := by
  rcases lt_trichotomy p pEps with hlt | rfl | hgt
  · exact Or.inr (Or.inl ⟨hlt, by simp [vModSlope_apply, not_le.mpr hlt]⟩)
  · exact Or.inr (Or.inr ⟨rfl, by simp [vModSlope_apply, Set.left_mem_uIcc]⟩)
  · exact Or.inl ⟨hgt, by simp [vModSlope_apply, hgt.le]⟩

/-- Uniform positive lower bound `min M α₀ ≤ s` for every Clarke slope `s`. -/
theorem min_le_of_isVModClarkeSlope {dV : ℝ → ℝ} {pEps M α₀ p s : ℝ}
    (hdV : ∀ q, pEps ≤ q → α₀ ≤ dV q) (hs : IsVModClarkeSlope dV pEps M p s) :
    min M α₀ ≤ s := by
  rcases hs with ⟨hgt, rfl⟩ | ⟨_, rfl⟩ | ⟨_, hmem⟩
  · exact (min_le_right _ _).trans (hdV p hgt.le)
  · exact min_le_left _ _
  · have hmin : min (dV pEps) M ≤ s := (Set.mem_uIcc.mp hmem).elim
      (fun h ↦ (min_le_left _ _).trans h.1) (fun h ↦ (min_le_right _ _).trans h.1)
    exact (le_min (min_le_right _ _ |>.trans (hdV pEps le_rfl)) (min_le_left _ _)).trans hmin

/-- Every generalized Clarke-selection Jacobian `Matrix.diagonal d + T` is positive definite,
Rayleigh-coercive (`min M α₀ * (q ⬝ᵥ q) ≤ q ⬝ᵥ (J *ᵥ q)`), a nonsingular M-matrix, invertible with
strictly positive determinant, and has entrywise nonnegative inverse (`prop:pos_newton`, lines
1862–1884). -/
theorem clarkeSelectionJacobian_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (hZ : T.IsZMatrix)
    (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q) {p d : ι → ℝ}
    (hd : ∀ i, IsVModClarkeSlope (dVdp i) pEps M (p i) (d i)) :
    let J := Matrix.diagonal d + T
    J.IsNonsingularMMatrix ∧ J.PosDef ∧ IsUnit J ∧ 0 < J.det ∧ (∀ i j, 0 ≤ J⁻¹ i j) ∧
      (∀ q : ι → ℝ, min M α₀ * (q ⬝ᵥ q) ≤ q ⬝ᵥ (J *ᵥ q)) := by
  have hmin : 0 < min M α₀ := lt_min hM hα₀
  have hdlb : ∀ i, min M α₀ ≤ d i := fun i ↦ min_le_of_isVModClarkeSlope (hdV i) (hd i)
  have hTpsd := posSemidef_of_isSymm_of_isZMatrix_of_mulVec_ones hSymm hZ hT1
  exact ⟨add_diagonal_isNonsingularMMatrix hZ hT1 hmin hdlb,
    add_diagonal_posDef hSymm hZ hT1 hmin hdlb,
    add_diagonal_isUnit hZ hT1 hmin hdlb,
    add_diagonal_det_pos hZ hT1 hmin hdlb,
    add_diagonal_inv_nonneg hZ hT1 hmin hdlb,
    fun q ↦ add_diagonal_dotProduct_mulVec_ge hTpsd hdlb q⟩

/-- Branch-wise Newton Jacobian specialization of `clarkeSelectionJacobian_properties`. -/
theorem nestedNewtonJacobian_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (hZ : T.IsZMatrix)
    (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q) (p : ι → ℝ) :
    let J := nestedNewtonJacobian dVdp pEps M T p
    J.IsNonsingularMMatrix ∧ J.PosDef ∧ IsUnit J ∧ 0 < J.det ∧ (∀ i j, 0 ≤ J⁻¹ i j) ∧
      (∀ q : ι → ℝ, min M α₀ * (q ⬝ᵥ q) ≤ q ⬝ᵥ (J *ᵥ q)) :=
  clarkeSelectionJacobian_properties hSymm hZ hT1 dVdp hM hα₀ hdV fun i ↦
    vModSlope_isVModClarkeSlope (dVdp i) pEps M (p i)

/-- One step `p - J(p)⁻¹ *ᵥ (V_mod(p) + T *ᵥ p - b)` of the nested Newton iteration
(`prop:pos_newton`, line 1867). -/
noncomputable def nestedNewtonStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (b p : ι → ℝ) : ι → ℝ :=
  p - (nestedNewtonJacobian dVdp pEps M T p)⁻¹ *ᵥ pressureResidual V pEps M T b p

/-- Definitional unfolding of `nestedNewtonStep`. -/
theorem nestedNewtonStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (b p : ι → ℝ) :
    nestedNewtonStep V dVdp pEps M T b p =
      p - (nestedNewtonJacobian dVdp pEps M T p)⁻¹ *ᵥ pressureResidual V pEps M T b p := (rfl)

/-- Componentwise evaluation of `nestedNewtonStep`. -/
@[simp, grind =]
theorem nestedNewtonStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (b p : ι → ℝ) (i : ι) :
    nestedNewtonStep V dVdp pEps M T b p i =
      p i - ((nestedNewtonJacobian dVdp pEps M T p)⁻¹ *ᵥ pressureResidual V pEps M T b p) i :=
  (rfl)

/-- Nested Newton iterate sequence `p⁰, p¹, ...` starting at `p₀`. -/
noncomputable def nestedNewtonIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (b p₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => p₀
  | k + 1 => nestedNewtonStep V dVdp pEps M T b (nestedNewtonIter V dVdp pEps M T b p₀ k)

/-- Definitional unfolding of `nestedNewtonIter`. -/
theorem nestedNewtonIter_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (b p₀ : ι → ℝ) (k : ℕ) :
    nestedNewtonIter V dVdp pEps M T b p₀ k = match k with
      | 0 => p₀
      | k + 1 =>
        nestedNewtonStep V dVdp pEps M T b (nestedNewtonIter V dVdp pEps M T b p₀ k) := by
  cases k <;> rfl

/-- Base iterate `p⁰ = p₀`. -/
@[simp, grind =]
theorem nestedNewtonIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (b p₀ : ι → ℝ) :
    nestedNewtonIter V dVdp pEps M T b p₀ 0 = p₀ := (rfl)

/-- Step recurrence `p^{k+1} = nestedNewtonStep ... p^k`. -/
@[simp, grind =]
theorem nestedNewtonIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (b p₀ : ι → ℝ) (k : ℕ) :
    nestedNewtonIter V dVdp pEps M T b p₀ (k + 1) =
      nestedNewtonStep V dVdp pEps M T b (nestedNewtonIter V dVdp pEps M T b p₀ k) := (rfl)

/-- Any zero-residual vector is a fixed point of `nestedNewtonStep`. -/
theorem nestedNewtonStep_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V dVdp : ι → ℝ → ℝ} {pEps M : ℝ} {T : Matrix ι ι ℝ} {b p : ι → ℝ}
    (hp : pressureResidual V pEps M T b p = 0) :
    nestedNewtonStep V dVdp pEps M T b p = p := by
  simp [nestedNewtonStep_def, hp]

/-- Iterates starting at or reaching a root remain constant. -/
theorem nestedNewtonIter_eq_const_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V dVdp : ι → ℝ → ℝ} {pEps M : ℝ} {T : Matrix ι ι ℝ} {b p₀ : ι → ℝ}
    (hp₀ : pressureResidual V pEps M T b p₀ = 0) :
    ∀ k, nestedNewtonIter V dVdp pEps M T b p₀ k = p₀
  | 0 => rfl
  | k + 1 => by
      simp [nestedNewtonIter_eq_const_of_eq_zero hp₀ k, nestedNewtonStep_of_eq_zero hp₀]

/-- Once `pressureResidual` vanishes at step `m`, it vanishes at all later steps `n ≥ m`. -/
theorem nestedNewtonIter_eq_of_le_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V dVdp : ι → ℝ → ℝ} {pEps M : ℝ} {T : Matrix ι ι ℝ} {b p₀ : ι → ℝ}
    {m n : ℕ} (hm : pressureResidual V pEps M T b (nestedNewtonIter V dVdp pEps M T b p₀ m) = 0)
    (hmn : m ≤ n) :
    nestedNewtonIter V dVdp pEps M T b p₀ n = nestedNewtonIter V dVdp pEps M T b p₀ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← add_assoc, nestedNewtonIter_succ, ih (Nat.le_add_right m k),
        nestedNewtonStep_of_eq_zero hm]

/-- Fundamental linear equation satisfied by `nestedNewtonStep`: `J(p) *ᵥ (p⁺ - p) = -G(p)`. -/
theorem nestedNewtonJacobian_mulVec_step_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V dVdp : ι → ℝ → ℝ} {pEps M : ℝ} {T : Matrix ι ι ℝ} (b p : ι → ℝ)
    (hdet : IsUnit (nestedNewtonJacobian dVdp pEps M T p).det) :
    nestedNewtonJacobian dVdp pEps M T p *ᵥ (nestedNewtonStep V dVdp pEps M T b p - p) =
      -pressureResidual V pEps M T b p := by
  let J := nestedNewtonJacobian dVdp pEps M T p
  have hsub : nestedNewtonStep V dVdp pEps M T b p - p =
      -(J⁻¹ *ᵥ pressureResidual V pEps M T b p) := by
    rw [nestedNewtonStep_def]
    abel
  change J *ᵥ (nestedNewtonStep V dVdp pEps M T b p - p) = -pressureResidual V pEps M T b p
  rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

end JacobianProperties

/-! ## 2. Single-Branch Affine Exactness in One Newton Step (`prop:pos_newton`) -/

section SingleBranchExactness

/-- If all cells start on the physical branch `pEps ≤ p₀ i` where `V i` is affine
`V i q = α i * q + c i` with derivative `dVdp i (p₀ i) = α i`, then a single Newton step solves
the **unmodified** linear system `V i (p¹ i) + (T *ᵥ p¹) i = b i` identically
(`prop:pos_newton`, lines 1871–1874, 1889–1890). -/
theorem nestedNewtonStep_unfloored_affine_solves_unmodified {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V dVdp : ι → ℝ → ℝ) (α c : ι → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV_lb : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q)
    (hV_aff : ∀ i q, pEps ≤ q → V i q = α i * q + c i)
    (hdV_eq : ∀ i q, pEps ≤ q → dVdp i q = α i)
    (b p₀ : ι → ℝ) (hp₀ : ∀ i, pEps ≤ p₀ i) :
    let p₁ := nestedNewtonStep V dVdp pEps M T b p₀
    ∀ i, α i * p₁ i + c i + (T *ᵥ p₁) i = b i := by
  intro p₁ i
  have hmin : 0 < min M α₀ := lt_min hM hα₀
  have hns := add_diagonal_isNonsingularMMatrix hZ hT1 hmin
    (fun j ↦ min_le_vModSlope (hdV_lb j) (p₀ j))
  have hdet : IsUnit (nestedNewtonJacobian dVdp pEps M T p₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hns.isUnit
  have hlin := congrFun (nestedNewtonJacobian_mulVec_step_sub (V := V) b p₀ hdet) i
  have hJ : (nestedNewtonJacobian dVdp pEps M T p₀ *ᵥ (p₁ - p₀)) i =
      α i * (p₁ i - p₀ i) + (T *ᵥ p₁) i - (T *ᵥ p₀) i := by
    simp only [nestedNewtonJacobian_def, Matrix.add_mulVec, Pi.add_apply,
      Matrix.mulVec_diagonal, nestedNewtonDiagSlope_apply, ite_eq_left (hp₀ i),
      hdV_eq i (p₀ i) (hp₀ i), Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hres : (-pressureResidual V pEps M T b p₀) i =
      -(α i * p₀ i + c i + (T *ᵥ p₀) i - b i) := by
    simp only [Pi.neg_apply, pressureResidual_apply, ite_eq_left (hp₀ i), hV_aff i (p₀ i) (hp₀ i)]
  linarith

/-- One-step exactness on the physical branch: if in addition the linear solve stays on `[pEps, ∞)`,
then `1` nested Newton step solves the modified system `pressureResidual = 0` exactly. -/
theorem nestedNewtonStep_unfloored_affine_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V dVdp : ι → ℝ → ℝ) (α c : ι → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV_lb : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q)
    (hV_aff : ∀ i q, pEps ≤ q → V i q = α i * q + c i)
    (hdV_eq : ∀ i q, pEps ≤ q → dVdp i q = α i)
    (b p₀ : ι → ℝ) (hp₀ : ∀ i, pEps ≤ p₀ i)
    (hp₁ : ∀ i, pEps ≤ nestedNewtonStep V dVdp pEps M T b p₀ i) :
    pressureResidual V pEps M T b (nestedNewtonStep V dVdp pEps M T b p₀) = 0 := by
  ext i
  have heq := nestedNewtonStep_unfloored_affine_solves_unmodified hZ hT1 V dVdp α c hM hα₀
    hdV_lb hV_aff hdV_eq b p₀ hp₀ i
  simp only [pressureResidual_apply, ite_eq_left (hp₁ i),
    hV_aff i _ (hp₁ i), Pi.zero_apply]
  linarith

/-- Symmetric one-step exactness on the steep floored branch: if `∀ i, p₀ i < pEps` and
`∀ i, p₁ i ≤ pEps`, then `1` nested Newton step solves `pressureResidual = 0` exactly. -/
theorem nestedNewtonStep_floored_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV_lb : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q)
    (b p₀ : ι → ℝ) (hp₀ : ∀ i, p₀ i < pEps)
    (hp₁ : ∀ i, nestedNewtonStep V dVdp pEps M T b p₀ i ≤ pEps) :
    pressureResidual V pEps M T b (nestedNewtonStep V dVdp pEps M T b p₀) = 0 := by
  ext i
  have hmin : 0 < min M α₀ := lt_min hM hα₀
  have hns := add_diagonal_isNonsingularMMatrix hZ hT1 hmin
    (fun j ↦ min_le_vModSlope (hdV_lb j) (p₀ j))
  have hdet : IsUnit (nestedNewtonJacobian dVdp pEps M T p₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hns.isUnit
  have hlin := congrFun (nestedNewtonJacobian_mulVec_step_sub (V := V) b p₀ hdet) i
  have hJ : (nestedNewtonJacobian dVdp pEps M T p₀ *ᵥ
        (nestedNewtonStep V dVdp pEps M T b p₀ - p₀)) i =
      M * (nestedNewtonStep V dVdp pEps M T b p₀ i - p₀ i) +
        (T *ᵥ nestedNewtonStep V dVdp pEps M T b p₀) i - (T *ᵥ p₀) i := by
    simp only [nestedNewtonJacobian_def, Matrix.add_mulVec, Pi.add_apply,
      Matrix.mulVec_diagonal, nestedNewtonDiagSlope_apply, ite_eq_right (not_le.mpr (hp₀ i)),
      Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hres0 : (-pressureResidual V pEps M T b p₀) i =
      -(V i pEps + M * (p₀ i - pEps) + (T *ᵥ p₀) i - b i) := by
    simp only [Pi.neg_apply, pressureResidual_apply, ite_eq_right (not_le.mpr (hp₀ i))]
  have hres1 : pressureResidual V pEps M T b (nestedNewtonStep V dVdp pEps M T b p₀) i =
      V i pEps + M * (nestedNewtonStep V dVdp pEps M T b p₀ i - pEps) +
        (T *ᵥ nestedNewtonStep V dVdp pEps M T b p₀) i - b i := by
    rw [pressureResidual_apply]
    rcases eq_or_lt_of_le (hp₁ i) with heq | hlt
    · rw [heq, ite_eq_left le_rfl]
      ring
    · rw [ite_eq_right (not_le.mpr hlt)]
  rw [Pi.zero_apply, hres1]
  linarith

/-- Ideal-gas one-step recovery (`V q = q / (γ - 1)`, `γ > 1`): starting from any unfloored
vector `p₀ ≥ pEps`, `1` step computes the unmodified solution, and if `p₁ ≥ pEps` then `1` step
solves `vModIdeal` exactly. -/
theorem nestedNewtonStep_unfloored_idealGas_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {γ pEps M : ℝ} (hγ : 1 < γ) (hM : 0 < M)
    (b p₀ : ι → ℝ) (hp₀ : ∀ i, pEps ≤ p₀ i)
    (hp₁ : ∀ i, pEps ≤
      nestedNewtonStep (fun _ q ↦ q / (γ - 1)) (fun _ _ ↦ 1 / (γ - 1)) pEps M T b p₀ i) :
    pressureResidual (fun _ q ↦ q / (γ - 1)) pEps M T b
      (nestedNewtonStep (fun _ q ↦ q / (γ - 1)) (fun _ _ ↦ 1 / (γ - 1)) pEps M T b p₀) = 0 := by
  have hα : 0 < 1 / (γ - 1) := div_pos one_pos (sub_pos.mpr hγ)
  exact nestedNewtonStep_unfloored_affine_exact hZ hT1
    (fun _ q ↦ q / (γ - 1)) (fun _ _ ↦ 1 / (γ - 1)) (fun _ ↦ 1 / (γ - 1)) (fun _ ↦ 0)
    hM hα (fun _ _ _ ↦ le_rfl) (fun _ q _ ↦ by ring) (fun _ _ _ ↦ rfl) b p₀ hp₀ hp₁

end SingleBranchExactness

/-! ## 3. Brugnano–Casulli (2009) Finite Termination (`prop:pos_newton`) -/

section BrugnanoCasulli

private lemma vMod_affine_concave_le {α c pEps M x y : ℝ} (hαM : α ≤ M) :
    vMod (fun q ↦ α * q + c) pEps M y ≤
      vMod (fun q ↦ α * q + c) pEps M x +
        vModSlope (fun _ ↦ α) pEps M x * (y - x) := by
  rw [vMod_apply, vMod_apply, vModSlope_apply]
  split_ifs with hy hx hx <;> nlinarith

private lemma vMod_affine_convex_ge {α c pEps M x y : ℝ} (hMα : M ≤ α) :
    vMod (fun q ↦ α * q + c) pEps M x + vModSlope (fun _ ↦ α) pEps M x * (y - x) ≤
      vMod (fun q ↦ α * q + c) pEps M y := by
  rw [vMod_apply, vMod_apply, vModSlope_apply]
  split_ifs with hx hy hy <;> nlinarith

private lemma vMod_affine_same_branch_eq {α c pEps M x y : ℝ}
    (hbranch : pEps ≤ x ↔ pEps ≤ y) :
    vMod (fun q ↦ α * q + c) pEps M y =
      vMod (fun q ↦ α * q + c) pEps M x +
        vModSlope (fun _ ↦ α) pEps M x * (y - x) := by
  rw [vMod_apply, vMod_apply, vModSlope_apply]
  by_cases hx : pEps ≤ x
  · have hy : pEps ≤ y := hbranch.mp hx
    rw [ite_eq_left hy, ite_eq_left hx, ite_eq_left hx]
    ring
  · have hy : ¬ pEps ≤ y := fun h ↦ hx (hbranch.mpr h)
    rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right hx]
    ring

private lemma residual_eq_vMod_diff_after_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q) (b p : ι → ℝ) (i : ι) :
    let pNext := nestedNewtonStep V dVdp pEps M T b p
    pressureResidual V pEps M T b pNext i =
      vMod (V i) pEps M (pNext i) -
        (vMod (V i) pEps M (p i) + vModSlope (dVdp i) pEps M (p i) * (pNext i - p i)) := by
  intro pNext
  have hmin : 0 < min M α₀ := lt_min hM hα₀
  have hns := add_diagonal_isNonsingularMMatrix hZ hT1 hmin
    (fun j ↦ min_le_vModSlope (hdV j) (p j))
  have hdet : IsUnit (nestedNewtonJacobian dVdp pEps M T p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hns.isUnit
  have hlin := congrFun (nestedNewtonJacobian_mulVec_step_sub (V := V) b p hdet) i
  have hJ : (nestedNewtonJacobian dVdp pEps M T p *ᵥ (pNext - p)) i =
      vModSlope (dVdp i) pEps M (p i) * (pNext i - p i) + (T *ᵥ pNext) i - (T *ᵥ p) i := by
    simp only [nestedNewtonJacobian_def, Matrix.add_mulVec, Pi.add_apply,
      Matrix.mulVec_diagonal, nestedNewtonDiagSlope_def, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hres0 : (-pressureResidual V pEps M T b p) i =
      -(vMod (V i) pEps M (p i) + (T *ᵥ p) i - b i) := by
    rw [Pi.neg_apply, pressureResidual_def]
  have hres1 : pressureResidual V pEps M T b pNext i =
      vMod (V i) pEps M (pNext i) + (T *ᵥ pNext) i - b i := by
    rw [pressureResidual_def]
  linarith

private lemma branch_stabilize_of_mono_subset {ι : Type*} [Fintype ι]
    (S : ℕ → Finset ι) (hmono : ∀ s, 1 ≤ s → S s ⊆ S (s + 1)) :
    ∃ s, 1 ≤ s ∧ s ≤ Fintype.card ι + 1 ∧ S s = S (s + 1) := by
  by_contra hnone
  push Not at hnone
  have hcard : ∀ k : ℕ, k ≤ Fintype.card ι + 1 → (S 1).card + k ≤ (S (1 + k)).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hlt : S (1 + k) ⊂ S (1 + k + 1) := by
          refine LE.le.ssubset_of_ne (hmono (1 + k) (by omega)) ?_
          exact hnone (1 + k) (by omega) (by omega)
        have hinc : (S (1 + k)).card + 1 ≤ (S (1 + k + 1)).card := Finset.card_lt_card hlt
        have ih' := ih (Nat.le_of_succ_le hk)
        rw [← add_assoc 1 k 1]
        omega
  have hbig := hcard (Fintype.card ι + 1) le_rfl
  have hle : (S (1 + (Fintype.card ι + 1))).card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

private lemma branch_stabilize_of_anti_subset {ι : Type*} [Fintype ι]
    (S : ℕ → Finset ι) (hanti : ∀ s, 1 ≤ s → S (s + 1) ⊆ S s) :
    ∃ s, 1 ≤ s ∧ s ≤ Fintype.card ι + 1 ∧ S s = S (s + 1) := by
  classical
  let C : ℕ → Finset ι := fun s ↦ Finset.univ \ S s
  have hmono : ∀ s, 1 ≤ s → C s ⊆ C (s + 1) := fun s hs ↦
    Finset.sdiff_subset_sdiff Finset.Subset.rfl (hanti s hs)
  obtain ⟨s, hs1, hs2, heq⟩ := branch_stabilize_of_mono_subset C hmono
  have hS : S s = S (s + 1) := by
    have h1 := (Finset.sdiff_sdiff_eq_self (Finset.subset_univ (S s))).symm
    have h2 := (Finset.sdiff_sdiff_eq_self (Finset.subset_univ (S (s + 1)))).symm
    rw [h1, h2]
    exact congrArg (Finset.univ \ ·) heq
  exact ⟨s, hs1, hs2, hS⟩

/-- Combined Brugnano–Casulli (2009) finite termination theorem for piecewise-linear `V_mod`:
starting from any `p₀ : ι → ℝ`, the nested Newton iteration terminates at the exact solution in
at most `Fintype.card ι + 2` steps in both the concave (`∀ i, α i ≤ M`) and convex
(`∀ i, M ≤ α i`) regimes (`prop:pos_newton`, lines 1868–1871, 1884–1889). -/
theorem brugnano_casulli_finite_termination {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (α c : ι → ℝ) {pEps M : ℝ} (hM : 0 < M) (hα_pos : ∀ i, 0 < α i)
    (hregime : (∀ i, α i ≤ M) ∨ (∀ i, M ≤ α i)) (b p₀ : ι → ℝ) :
    let V : ι → ℝ → ℝ := fun i q ↦ α i * q + c i
    let dVdp : ι → ℝ → ℝ := fun i _ ↦ α i
    ∃ k ≤ Fintype.card ι + 2,
      pressureResidual V pEps M T b (nestedNewtonIter V dVdp pEps M T b p₀ k) = 0 ∧
      ∀ n ≥ Fintype.card ι + 2,
        pressureResidual V pEps M T b (nestedNewtonIter V dVdp pEps M T b p₀ n) = 0 := by
  intro V dVdp
  rcases isEmpty_or_nonempty ι with hemp | hne
  · refine ⟨0, Nat.zero_le _, ?_, fun n _ ↦ ?_⟩ <;> ext i <;> exact hemp.elim i
  let α₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  have hα₀ : 0 < α₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hα_pos i
  have hdV : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q := fun i _ _ ↦
    Finset.inf'_le α (Finset.mem_univ i)
  let p := nestedNewtonIter V dVdp pEps M T b p₀
  let S : ℕ → Finset ι := fun s ↦ Finset.univ.filter (fun i ↦ pEps ≤ p s i)
  have hstab : ∃ s, 1 ≤ s ∧ s ≤ Fintype.card ι + 1 ∧ S s = S (s + 1) := by
    rcases hregime with hα_le | hM_le
    · have hres_nonpos : ∀ s : ℕ, ∀ i : ι, pressureResidual V pEps M T b (p (s + 1)) i ≤ 0 :=
        fun s i ↦ by
          dsimp only [p]
          rw [nestedNewtonIter_succ,
            residual_eq_vMod_diff_after_step hZ hT1 V dVdp hM hα₀ hdV b _ i]
          exact sub_nonpos.mpr (vMod_affine_concave_le (hα_le i))
      have hmono_iter : ∀ s : ℕ, 1 ≤ s → ∀ i : ι, p s i ≤ p (s + 1) i := fun s hs i ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
        have hns := add_diagonal_isNonsingularMMatrix hZ hT1 (lt_min hM hα₀)
          (fun j ↦ min_le_vModSlope (hdV j) (p (1 + m) j))
        have hstep : p (1 + m + 1) - p (1 + m) =
            (nestedNewtonJacobian dVdp pEps M T (p (1 + m)))⁻¹ *ᵥ
              (-pressureResidual V pEps M T b (p (1 + m))) := by
          dsimp only [p]
          rw [nestedNewtonIter_succ, nestedNewtonStep_def, Matrix.mulVec_neg]
          abel
        have hdiff_nn : 0 ≤ (p (1 + m + 1) - p (1 + m)) i := by
          rw [hstep]
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hns.inv_nonneg i j) <| by
            rw [Pi.neg_apply, neg_nonneg, Nat.add_comm 1 m]
            exact hres_nonpos m j
        exact sub_nonneg.mp hdiff_nn
      exact branch_stabilize_of_mono_subset S fun s hs i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
        exact hi.trans (hmono_iter s hs i)
    · have hres_nonneg : ∀ s : ℕ, ∀ i : ι, 0 ≤ pressureResidual V pEps M T b (p (s + 1)) i :=
        fun s i ↦ by
          dsimp only [p]
          rw [nestedNewtonIter_succ,
            residual_eq_vMod_diff_after_step hZ hT1 V dVdp hM hα₀ hdV b _ i]
          exact sub_nonneg.mpr (vMod_affine_convex_ge (hM_le i))
      have hanti_iter : ∀ s : ℕ, 1 ≤ s → ∀ i : ι, p (s + 1) i ≤ p s i := fun s hs i ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
        have hns := add_diagonal_isNonsingularMMatrix hZ hT1 (lt_min hM hα₀)
          (fun j ↦ min_le_vModSlope (hdV j) (p (1 + m) j))
        have hstep : p (1 + m) - p (1 + m + 1) =
            (nestedNewtonJacobian dVdp pEps M T (p (1 + m)))⁻¹ *ᵥ
              pressureResidual V pEps M T b (p (1 + m)) := by
          dsimp only [p]
          rw [nestedNewtonIter_succ, nestedNewtonStep_def]
          abel
        have hdiff_nn : 0 ≤ (p (1 + m) - p (1 + m + 1)) i := by
          rw [hstep]
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hns.inv_nonneg i j)
            (by rw [Nat.add_comm 1 m]; exact hres_nonneg m j)
        exact sub_nonneg.mp hdiff_nn
      exact branch_stabilize_of_anti_subset S fun s hs i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
        exact hi.trans (hanti_iter s hs i)
  obtain ⟨s, hs1, hs2, hSeq⟩ := hstab
  have hbranch : ∀ i, pEps ≤ p s i ↔ pEps ≤ p (s + 1) i := fun i ↦ by
    have hm := congrArg (fun t : Finset ι ↦ i ∈ t) hSeq
    simpa [S] using hm
  have hsol_s1 : pressureResidual V pEps M T b (p (s + 1)) = 0 := by
    ext i
    dsimp only [p]
    rw [Pi.zero_apply, nestedNewtonIter_succ,
      residual_eq_vMod_diff_after_step hZ hT1 V dVdp hM hα₀ hdV b _ i]
    change vMod (fun q ↦ α i * q + c i) pEps M (p (s + 1) i) -
      (vMod (fun q ↦ α i * q + c i) pEps M (p s i) +
        vModSlope (fun _ ↦ α i) pEps M (p s i) * (p (s + 1) i - p s i)) = 0
    rw [vMod_affine_same_branch_eq (hbranch i), sub_self]
  refine ⟨s + 1, by omega, hsol_s1, fun n hn ↦ ?_⟩
  rw [nestedNewtonIter_eq_of_le_of_eq_zero hsol_s1 (by omega), hsol_s1]

/-- **Brugnano–Casulli (2009) finite termination (concave regime `∀ i, α i ≤ M`)**:
starting from any `p₀ : ι → ℝ`, the nested Newton iteration terminates at the exact solution
in at most `Fintype.card ι + 2` steps. -/
theorem brugnano_casulli_termination_concave {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (α c : ι → ℝ) {pEps M : ℝ} (hM : 0 < M) (hα_pos : ∀ i, 0 < α i) (hα_le : ∀ i, α i ≤ M)
    (b p₀ : ι → ℝ) :
    ∃ k ≤ Fintype.card ι + 2,
      pressureResidual (fun i q ↦ α i * q + c i) pEps M T b
        (nestedNewtonIter (fun i q ↦ α i * q + c i) (fun i _ ↦ α i) pEps M T b p₀ k) = 0 ∧
      ∀ n ≥ Fintype.card ι + 2,
        pressureResidual (fun i q ↦ α i * q + c i) pEps M T b
          (nestedNewtonIter (fun i q ↦ α i * q + c i) (fun i _ ↦ α i) pEps M T b p₀ n) = 0 :=
  brugnano_casulli_finite_termination hZ hT1 α c hM hα_pos (Or.inl hα_le) b p₀

/-- **Brugnano–Casulli (2009) finite termination (convex regime `∀ i, M ≤ α i`)**:
dual monotone-decreasing finite termination in at most `Fintype.card ι + 2` steps. -/
theorem brugnano_casulli_termination_convex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (α c : ι → ℝ) {pEps M : ℝ} (hM : 0 < M) (hα_pos : ∀ i, 0 < α i) (hM_le : ∀ i, M ≤ α i)
    (b p₀ : ι → ℝ) :
    ∃ k ≤ Fintype.card ι + 2,
      pressureResidual (fun i q ↦ α i * q + c i) pEps M T b
        (nestedNewtonIter (fun i q ↦ α i * q + c i) (fun i _ ↦ α i) pEps M T b p₀ k) = 0 ∧
      ∀ n ≥ Fintype.card ι + 2,
        pressureResidual (fun i q ↦ α i * q + c i) pEps M T b
          (nestedNewtonIter (fun i q ↦ α i * q + c i) (fun i _ ↦ α i) pEps M T b p₀ n) = 0 :=
  brugnano_casulli_finite_termination hZ hT1 α c hM hα_pos (Or.inr hM_le) b p₀

/-- Unconditional ideal-gas finite termination in at most `Fintype.card ι + 2` steps for any
`γ > 1`, `M > 0`, and arbitrary initial guess `p₀ : ι → ℝ`. -/
theorem brugnano_casulli_idealGas_termination {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hZ : T.IsZMatrix) (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    {γ pEps M : ℝ} (hγ : 1 < γ) (hM : 0 < M) (b p₀ : ι → ℝ) :
    ∃ k ≤ Fintype.card ι + 2,
      pressureResidual (fun _ q ↦ q / (γ - 1)) pEps M T b
        (nestedNewtonIter (fun _ q ↦ q / (γ - 1)) (fun _ _ ↦ 1 / (γ - 1)) pEps M T b p₀ k) = 0 ∧
      ∀ n ≥ Fintype.card ι + 2,
        pressureResidual (fun _ q ↦ q / (γ - 1)) pEps M T b
          (nestedNewtonIter (fun _ q ↦ q / (γ - 1))
            (fun _ _ ↦ 1 / (γ - 1)) pEps M T b p₀ n) = 0 := by
  have hα : 0 < 1 / (γ - 1) := div_pos one_pos (sub_pos.mpr hγ)
  have hreg : (∀ _ : ι, 1 / (γ - 1) ≤ M) ∨ (∀ _ : ι, M ≤ 1 / (γ - 1)) :=
    (le_total (1 / (γ - 1)) M).imp (fun h _ ↦ h) (fun h _ ↦ h)
  simpa [div_eq_mul_inv, mul_comm] using brugnano_casulli_finite_termination hZ hT1
    (fun _ ↦ 1 / (γ - 1)) (fun _ ↦ 0) hM (fun _ ↦ hα) hreg b p₀

end BrugnanoCasulli


/-! ## 4. General C¹ EOS Local Newton and Qi–Sun Semismooth Convergence (`prop:pos_newton`) -/

section QiSunSemismooth

open Filter Set

private lemma isSemismoothWrtAt_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G₁ G₂ : E → F} {𝓜₁ 𝓜₂ : E → Set (E →L[ℝ] F)} {x : E}
    (h₁ : Optimization.IsSemismoothWrtAt G₁ 𝓜₁ x)
    (h₂ : Optimization.IsSemismoothWrtAt G₂ 𝓜₂ x) :
    Optimization.IsSemismoothWrtAt (fun y ↦ G₁ y + G₂ y) (fun y ↦ 𝓜₁ y + 𝓜₂ y) x := by
  obtain ⟨⟨K₁, U₁, hU₁, hl₁⟩, hu₁, ⟨D₁, hd₁⟩, hq₁⟩ := h₁
  obtain ⟨⟨K₂, U₂, hU₂, hl₂⟩, hu₂, ⟨D₂, hd₂⟩, hq₂⟩ := h₂
  refine ⟨⟨K₁ + K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      (hl₁.mono inter_subset_left).add (hl₂.mono inter_subset_right)⟩,
    hu₁.add hu₂, ⟨fun v ↦ D₁ v + D₂ v, fun v ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · simpa [add_sub_add_comm, smul_add] using (hd₁ v).add (hd₂ v)
  · filter_upwards [hq₁ (ε / 2) (half_pos hε), hq₂ (ε / 2) (half_pos hε)] with h hh₁ hh₂ M hM
    obtain ⟨M₁, hM₁, M₂, hM₂, rfl⟩ := Set.mem_add.1 hM
    calc ‖G₁ (x + h) + G₂ (x + h) - (G₁ x + G₂ x) - (M₁ + M₂) h‖
        = ‖(G₁ (x + h) - G₁ x - M₁ h) + (G₂ (x + h) - G₂ x - M₂ h)‖ := by
            simp only [add_apply]; abel_nf
      _ ≤ ‖G₁ (x + h) - G₁ x - M₁ h‖ + ‖G₂ (x + h) - G₂ x - M₂ h‖ := norm_add_le _ _
      _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add (hh₁ M₁ hM₁) (hh₂ M₂ hM₂)
      _ = ε * ‖h‖ := by ring

private lemma isSemismoothWrtAt_blockDiag {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ι → E → F} {𝓜 : ι → E → Set (E →L[ℝ] F)} {x : PiLp 2 (fun _ : ι ↦ E)}
    (h : ∀ i, Optimization.IsSemismoothWrtAt (G i) (𝓜 i) (x i)) :
    Optimization.IsSemismoothWrtAt
      (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ WithLp.toLp 2 (fun i ↦ G i (y i)))
      (Optimization.blockDiagSet 𝓜) x := by
  classical
  choose K U hU hl using fun i ↦ (h i).1
  choose D hd using fun i ↦ (h i).2.2.1
  let Kmax : ℝ≥0 := Finset.univ.sup K
  refine ⟨⟨Kmax, ⋂ i, (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ y i) ⁻¹' U i,
      Filter.iInter_mem.2 fun i ↦
        (PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds (hU i), ?_⟩,
    ⟨(isCompact_univ_pi fun i ↦ (h i).2.1.isCompact).image Optimization.continuous_blockDiagCLM,
      fun ε hε ↦ ?_⟩,
    ⟨fun v ↦ WithLp.toLp 2 (fun i ↦ D i (v i)), fun v ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · refine lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (mul_nonneg Kmax.coe_nonneg (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 (hl i)) _
      ((mem_iInter.1 hy) i) _ ((mem_iInter.1 hz) i)
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hKi : (K i : ℝ) ≤ (Kmax : ℝ) := by
      exact_mod_cast Finset.le_sup (f := K) (Finset.mem_univ i)
    have h1 : ‖G i (y i) - G i (z i)‖ ≤ (Kmax : ℝ) * ‖y i - z i‖ :=
      hlip.trans (mul_le_mul_of_nonneg_right hKi (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  · have hev : ∀ᶠ y : PiLp 2 (fun _ : ι ↦ E) in 𝓝 x, ∀ i,
        (𝓜 i (y i)).Nonempty ∧ ∀ M ∈ 𝓜 i (y i), ∃ M₀ ∈ 𝓜 i (x i), ‖M - M₀‖ < ε :=
      Filter.eventually_all.2 fun i ↦
        (PiLp.continuous_apply 2 _ i).continuousAt.preimage_mem_nhds ((h i).2.1.2 ε hε)
    refine hev.mono fun y hy ↦ ⟨?_, fun T hT ↦ ?_⟩
    · choose M hM using fun i ↦ (hy i).1
      exact ⟨Optimization.piLpBlockDiagCLM M, Optimization.mem_blockDiagSet_iff.2 ⟨M, hM, rfl⟩⟩
    · obtain ⟨M, hM, rfl⟩ := Optimization.mem_blockDiagSet_iff.1 hT
      choose M₀ hM₀ hlt using fun i ↦ (hy i).2 (M i) (hM i)
      refine ⟨Optimization.piLpBlockDiagCLM M₀,
        Optimization.mem_blockDiagSet_iff.2 ⟨M₀, hM₀, rfl⟩, ?_⟩
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · let δ : ℝ := Finset.univ.sup' hne fun i ↦ ‖M i - M₀ i‖
        have hδ_lt : δ < ε := (Finset.sup'_lt_iff hne).2 fun i _ ↦ hlt i
        have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans
          (Finset.le_sup' (f := fun i ↦ ‖M i - M₀ i‖) (Finset.mem_univ hne.choose))
        have hsub : Optimization.piLpBlockDiagCLM M - Optimization.piLpBlockDiagCLM M₀ =
            Optimization.piLpBlockDiagCLM (fun i ↦ M i - M₀ i) := by ext z i; simp
        rw [hsub]
        exact (Optimization.norm_blockDiagCLM_le _ hδ_nn fun i ↦
          Finset.le_sup' (f := fun j ↦ ‖M j - M₀ j‖) (Finset.mem_univ i)).trans_lt hδ_lt
      · have hemp : IsEmpty ι := Finset.univ_eq_empty_iff.1
          (Finset.not_nonempty_iff_eq_empty.1 hne)
        have heq : Optimization.piLpBlockDiagCLM M - Optimization.piLpBlockDiagCLM M₀ = 0 := by
          ext z i; exact hemp.elim i
        simpa [heq] using hε
  · have hpi : Tendsto (fun t : ℝ ↦ fun i ↦ t⁻¹ • (G i (x i + t • v i) - G i (x i)))
        (𝓝[>] (0 : ℝ)) (𝓝 fun i ↦ D i (v i)) := tendsto_pi_nhds.2 fun i ↦ hd i (v i)
    exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ F)).tendsto _).comp hpi
  · have hev : ∀ᶠ h : PiLp 2 (fun _ : ι ↦ E) in 𝓝 0, ∀ i,
        ∀ M ∈ 𝓜 i (x i + h i), ‖G i (x i + h i) - G i (x i) - M (h i)‖ ≤ ε * ‖h i‖ :=
      Filter.eventually_all.2 fun i ↦
        ((by simpa using (PiLp.continuous_apply 2 _ i).tendsto (0 : PiLp 2 (fun _ : ι ↦ E)) :
          Tendsto (fun y : PiLp 2 (fun _ : ι ↦ E) ↦ y i) (𝓝 0) (𝓝 0)).eventually
            ((h i).2.2.2 ε hε))
    refine hev.mono fun h hh T hT ↦ ?_
    obtain ⟨M, hM, rfl⟩ := Optimization.mem_blockDiagSet_iff.1 hT
    refine le_of_sq_le_sq ?_ (mul_nonneg hε.le (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ‖G i (x i + h i) - G i (x i) - M i (h i)‖ ≤ ε * ‖h i‖ := hh i (M i) (hM i)
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Clarke generalized Jacobian multifunction `∂_C V_mod(q)` in `ℝ →L[ℝ] ℝ`. -/
noncomputable def vModClarkeSet (dV : ℝ → ℝ) (pEps M q : ℝ) : Set (ℝ →L[ℝ] ℝ) :=
  if pEps < q then {dV q • ContinuousLinearMap.id ℝ ℝ}
  else if q < pEps then {M • ContinuousLinearMap.id ℝ ℝ}
  else (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.uIcc (dV pEps) M

/-- Definitional unfolding of `vModClarkeSet`. -/
theorem vModClarkeSet_def (dV : ℝ → ℝ) (pEps M q : ℝ) :
    vModClarkeSet dV pEps M q =
      if pEps < q then {dV q • ContinuousLinearMap.id ℝ ℝ}
      else if q < pEps then {M • ContinuousLinearMap.id ℝ ℝ}
      else (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.uIcc (dV pEps) M := (rfl)

/-- Characterization of membership in `vModClarkeSet` via `IsVModClarkeSlope`. -/
@[simp, grind =]
theorem mem_vModClarkeSet_iff {dV : ℝ → ℝ} {pEps M q : ℝ} {A : ℝ →L[ℝ] ℝ} :
    A ∈ vModClarkeSet dV pEps M q ↔
      ∃ s : ℝ, IsVModClarkeSlope dV pEps M q s ∧ s • ContinuousLinearMap.id ℝ ℝ = A := by
  rw [vModClarkeSet_def]
  rcases lt_trichotomy q pEps with hlt | hq | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨M, Or.inr (Or.inl ⟨hlt, rfl⟩), h.symm⟩, ?_⟩
    rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact absurd h1 (not_lt.mpr hlt.le)
    · rfl
    · exact absurd hlt (lt_irrefl _)
  · subst q
    rw [ite_eq_right (lt_irrefl pEps), ite_eq_right (lt_irrefl pEps)]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, Or.inr (Or.inr ⟨rfl, hs⟩), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hs⟩
      · exact absurd h1 (lt_irrefl _)
      · exact absurd h1 (lt_irrefl _)
      · exact ⟨s, hs, rfl⟩
  · rw [ite_eq_left hgt, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨dV q, Or.inl ⟨hgt, rfl⟩, h.symm⟩, ?_⟩
    rintro ⟨s, hs, rfl⟩
    rcases hs with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd h1 (not_lt.mpr hgt.le)
    · exact absurd hgt (lt_irrefl _)

/-- Continuous linear map on `EuclideanSpace ℝ ι` induced by a matrix `T : Matrix ι ι ℝ`. -/
noncomputable def pressureLinearCLM {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  (e.symm.toLinearMap.comp (T.mulVecLin.comp e.toLinearMap)).toContinuousLinearMap

/-- Definitional unfolding of `pressureLinearCLM`. -/
theorem pressureLinearCLM_def {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    pressureLinearCLM T =
      (let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
       (e.symm.toLinearMap.comp (T.mulVecLin.comp e.toLinearMap)).toContinuousLinearMap) := (rfl)

/-- Action of `pressureLinearCLM T` on vectors in `EuclideanSpace ℝ ι`. -/
@[simp, grind =]
theorem pressureLinearCLM_apply {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ)
    (p : EuclideanSpace ℝ ι) :
    pressureLinearCLM T p = WithLp.toLp 2 (T *ᵥ p.ofLp) := (rfl)

/-- Generalized Jacobian multifunction `∂_C(V_mod + T · - b)(p)` on `EuclideanSpace ℝ ι`. -/
noncomputable def pressureClarkeSet {ι : Type*} [Fintype ι] (dVdp : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  Optimization.blockDiagSet (fun i ↦ vModClarkeSet (dVdp i) pEps M) p + {pressureLinearCLM T}

/-- Definitional unfolding of `pressureClarkeSet`. -/
theorem pressureClarkeSet_def {ι : Type*} [Fintype ι] (dVdp : ι → ℝ → ℝ) (pEps M : ℝ)
    (T : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    pressureClarkeSet dVdp pEps M T p =
      Optimization.blockDiagSet (fun i ↦ vModClarkeSet (dVdp i) pEps M) p +
        {pressureLinearCLM T} := (rfl)

/-- Characterization of membership in `pressureClarkeSet`. -/
@[simp, grind =]
theorem mem_pressureClarkeSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dVdp : ι → ℝ → ℝ} {pEps M : ℝ}
    {T : Matrix ι ι ℝ} {p : EuclideanSpace ℝ ι}
    {J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} :
    J ∈ pressureClarkeSet dVdp pEps M T p ↔
      ∃ d : ι → ℝ, (∀ i, IsVModClarkeSlope (dVdp i) pEps M (p i) (d i)) ∧
        (∀ q : EuclideanSpace ℝ ι, J q = WithLp.toLp 2 ((Matrix.diagonal d + T) *ᵥ q.ofLp)) := by
  rw [pressureClarkeSet_def, Set.mem_add]
  constructor
  · rintro ⟨D, hD, T', hT', rfl⟩
    rw [Set.mem_singleton_iff] at hT'; subst hT'
    obtain ⟨A, hA, rfl⟩ := Optimization.mem_blockDiagSet_iff.mp hD
    have hd : ∀ i, ∃ s : ℝ, IsVModClarkeSlope (dVdp i) pEps M (p i) s ∧
        s • ContinuousLinearMap.id ℝ ℝ = A i := fun i ↦ mem_vModClarkeSet_iff.mp (hA i)
    choose d hd_slope hd_eq using hd
    refine ⟨d, hd_slope, fun q ↦ ?_⟩
    ext i
    simp [← hd_eq i, Matrix.add_mulVec, Matrix.mulVec_diagonal]
  · rintro ⟨d, hd, hJ⟩
    refine ⟨Optimization.piLpBlockDiagCLM (fun i ↦ d i • ContinuousLinearMap.id ℝ ℝ), ?_,
      pressureLinearCLM T, Set.mem_singleton _, ?_⟩
    · rw [Optimization.mem_blockDiagSet_iff]
      exact ⟨_, fun i ↦ mem_vModClarkeSet_iff.mpr ⟨d i, hd i, rfl⟩, rfl⟩
    · ext q i
      simpa [Matrix.add_mulVec, Matrix.mulVec_diagonal] using
        congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) (hJ q).symm

/-- Continuous linear map realizing the branch-wise Jacobian `nestedNewtonJacobian` on
`EuclideanSpace ℝ ι`. -/
noncomputable def nestedNewtonCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ)
    (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  pressureLinearCLM (nestedNewtonJacobian dVdp pEps M T p.ofLp)

/-- Definitional unfolding of `nestedNewtonCLM`. -/
theorem nestedNewtonCLM_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    nestedNewtonCLM dVdp pEps M T p =
      pressureLinearCLM (nestedNewtonJacobian dVdp pEps M T p.ofLp) := (rfl)

/-- Action of `nestedNewtonCLM`. -/
@[simp, grind =]
theorem nestedNewtonCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (p q : EuclideanSpace ℝ ι) :
    nestedNewtonCLM dVdp pEps M T p q =
      WithLp.toLp 2 (nestedNewtonJacobian dVdp pEps M T p.ofLp *ᵥ q.ofLp) := (rfl)

/-- Branch-wise Newton Jacobian selector `nestedNewtonCLM` belongs to `pressureClarkeSet`. -/
theorem nestedNewtonCLM_mem_pressureClarkeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dVdp : ι → ℝ → ℝ) (pEps M : ℝ) (T : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    nestedNewtonCLM dVdp pEps M T p ∈ pressureClarkeSet dVdp pEps M T p :=
  mem_pressureClarkeSet_iff.mpr
    ⟨nestedNewtonDiagSlope dVdp pEps M p.ofLp,
      fun i ↦ vModSlope_isVModClarkeSlope (dVdp i) pEps M (p i), fun _ ↦ rfl⟩

/-- Every operator in `pressureClarkeSet dVdp pEps M T p` is invertible (`IsUnit`). -/
theorem pressureClarkeSet_isUnit {ι : Type*} [Fintype ι]
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (hZ : T.IsZMatrix)
    (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q) (p : EuclideanSpace ℝ ι)
    {J : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (hJ : J ∈ pressureClarkeSet dVdp pEps M T p) :
    IsUnit J := by
  classical
  obtain ⟨d, hd, hJeq⟩ := mem_pressureClarkeSet_iff.mp hJ
  have hns := (clarkeSelectionJacobian_properties hSymm hZ hT1 dVdp hM hα₀ hdV hd).1
  have hdet : IsUnit (Matrix.diagonal d + T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hns.isUnit
  rw [Optimization.isUnit_clm_iff_bijective]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hmat : (Matrix.diagonal d + T) *ᵥ x.ofLp = (Matrix.diagonal d + T) *ᵥ y.ofLp := by
      have h1 := congrArg WithLp.ofLp ((hJeq x).symm.trans (hxy.trans (hJeq y)))
      exact h1
    have hmul := congrArg (fun v ↦ (Matrix.diagonal d + T)⁻¹ *ᵥ v) hmat
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    ext i
    exact congrFun hmul i
  · refine ⟨WithLp.toLp 2 ((Matrix.diagonal d + T)⁻¹ *ᵥ y.ofLp), ?_⟩
    rw [hJeq]
    ext i
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]

/-- Equivalence between `nestedNewtonStep` and `Optimization.semismoothNewtonStep` on
`EuclideanSpace ℝ ι`. -/
theorem nestedNewtonStep_eq_semismoothNewtonStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (hZ : T.IsZMatrix)
    (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    WithLp.toLp 2 (nestedNewtonStep V dVdp pEps M T b p.ofLp) =
      Optimization.semismoothNewtonStep
        (fun q : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp))
        (nestedNewtonCLM dVdp pEps M T) p := by
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun q ↦ WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp)
  have hunit := pressureClarkeSet_isUnit hSymm hZ hT1 dVdp hM hα₀ hdV p
    (nestedNewtonCLM_mem_pressureClarkeSet dVdp pEps M T p)
  have hdet : IsUnit (nestedNewtonJacobian dVdp pEps M T p.ofLp).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (nestedNewtonJacobian_properties hSymm hZ hT1 dVdp hM hα₀ hdV p.ofLp).1.isUnit
  have hL : nestedNewtonCLM dVdp pEps M T p
        (WithLp.toLp 2 (nestedNewtonStep V dVdp pEps M T b p.ofLp) - p) = -F p := by
    rw [nestedNewtonCLM_apply]
    have hmul := nestedNewtonJacobian_mulVec_step_sub (V := V) b p.ofLp hdet
    ext i
    simp [F, hmul]
  have hR := Optimization.apply_sub_semismoothNewtonStep (F := F)
    (selectV := nestedNewtonCLM dVdp pEps M T) hunit
  have hinj : Function.Injective (nestedNewtonCLM dVdp pEps M T p) :=
    (Optimization.isUnit_clm_iff_bijective.mp hunit).1
  exact sub_left_inj.mp (hinj (hL.trans hR.symm))

/-- Iterated equivalence between `nestedNewtonIter` and `Optimization.semismoothNewtonIter`. -/
theorem nestedNewtonIter_eq_semismoothNewtonIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (hZ : T.IsZMatrix)
    (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hdV : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q) (b : ι → ℝ) (p₀ : EuclideanSpace ℝ ι) :
    ∀ k, WithLp.toLp 2 (nestedNewtonIter V dVdp pEps M T b p₀.ofLp k) =
      Optimization.semismoothNewtonIter
        (fun q : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp))
        (nestedNewtonCLM dVdp pEps M T) p₀ k
  | 0 => rfl
  | k + 1 => by
      rw [nestedNewtonIter_succ, Optimization.semismoothNewtonIter_succ,
        ← nestedNewtonIter_eq_semismoothNewtonIter hSymm hZ hT1 V dVdp hM hα₀ hdV b p₀ k]
      exact nestedNewtonStep_eq_semismoothNewtonStep hSymm hZ hT1 V dVdp hM hα₀ hdV b _

private lemma isCompactUSCAt_vModClarkeSet {dV : ℝ → ℝ} {pEps M : ℝ}
    (hdV0 : ContinuousWithinAt dV (Set.Ici pEps) pEps)
    (hdV : ∀ q, pEps < q → ContinuousAt dV q) (x : ℝ) :
    Optimization.IsCompactUSCAt (vModClarkeSet dV pEps M) x := by
  rw [Optimization.isCompactUSCAt_iff]
  rcases lt_trichotomy x pEps with hlt | hx | hgt
  · have hmem : Set.Iio pEps ∈ 𝓝 x := Iio_mem_nhds hlt
    refine ⟨by simp [vModClarkeSet_def, not_lt.mpr hlt.le, hlt], fun ε hε ↦ ?_⟩
    filter_upwards [hmem] with y hy
    have hy' : y < pEps := hy
    have hny : ¬ pEps < y := not_lt.mpr hy'.le
    refine ⟨⟨M • ContinuousLinearMap.id ℝ ℝ, by simp [vModClarkeSet_def, hny, hy']⟩,
      fun A hA ↦ ?_⟩
    simp only [vModClarkeSet_def, hny, ↓reduceIte, hy', mem_singleton_iff] at hA
    refine ⟨M • ContinuousLinearMap.id ℝ ℝ, by simp [vModClarkeSet_def, not_lt.mpr hlt.le, hlt],
      by rw [hA, sub_self, norm_zero]; exact hε⟩
  · subst x
    have hcomp : IsCompact (vModClarkeSet dV pEps M pEps) := by
      simp only [vModClarkeSet_def, lt_irrefl pEps]
      exact isCompact_uIcc.image (continuous_id.smul continuous_const)
    refine ⟨hcomp, fun ε hε ↦ ?_⟩
    have hev : ∀ᶠ y in 𝓝[Set.Ici pEps] pEps, |dV y - dV pEps| < ε :=
      (Metric.tendsto_nhds.mp hdV0) ε hε
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    filter_upwards [Metric.ball_mem_nhds pEps hδ_pos] with y hy
    rcases lt_trichotomy y pEps with hlt | hy' | hgt
    · have hny : ¬ pEps < y := not_lt.mpr hlt.le
      refine ⟨⟨M • ContinuousLinearMap.id ℝ ℝ, by simp [vModClarkeSet_def, hny, hlt]⟩,
        fun A hA ↦ ?_⟩
      simp only [vModClarkeSet_def, hny, ↓reduceIte, hlt, mem_singleton_iff] at hA
      refine ⟨M • ContinuousLinearMap.id ℝ ℝ,
        mem_vModClarkeSet_iff.mpr ⟨M, Or.inr (Or.inr ⟨rfl, Set.right_mem_uIcc⟩), rfl⟩,
        by rw [hA, sub_self, norm_zero]; exact hε⟩
    · subst y
      refine ⟨⟨M • ContinuousLinearMap.id ℝ ℝ,
        mem_vModClarkeSet_iff.mpr ⟨M, Or.inr (Or.inr ⟨rfl, Set.right_mem_uIcc⟩), rfl⟩⟩,
        fun A hA ↦ ⟨A, hA, by simpa using hε⟩⟩
    · refine ⟨⟨dV y • ContinuousLinearMap.id ℝ ℝ, by simp [vModClarkeSet_def, hgt]⟩,
        fun A hA ↦ ?_⟩
      simp only [vModClarkeSet_def, hgt, ↓reduceIte, mem_singleton_iff] at hA
      refine ⟨dV pEps • ContinuousLinearMap.id ℝ ℝ,
        mem_vModClarkeSet_iff.mpr ⟨dV pEps, Or.inr (Or.inr ⟨rfl, Set.left_mem_uIcc⟩), rfl⟩, ?_⟩
      rw [hA, ← sub_smul, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
      exact hδ ⟨hy, hgt.le⟩
  · have hmem : Set.Ioi pEps ∈ 𝓝 x := Ioi_mem_nhds hgt
    refine ⟨by simp [vModClarkeSet_def, hgt], fun ε hε ↦ ?_⟩
    have hcont : ContinuousAt (fun y : ℝ ↦ dV y • ContinuousLinearMap.id ℝ ℝ) x :=
      (hdV x hgt).smul continuousAt_const
    filter_upwards [hmem, (Metric.tendsto_nhds.mp hcont) ε hε] with y hy hdist
    have hy' : pEps < y := hy
    refine ⟨⟨dV y • ContinuousLinearMap.id ℝ ℝ, by simp [vModClarkeSet_def, hy']⟩,
      fun A hA ↦ ?_⟩
    simp only [vModClarkeSet_def, hy', ↓reduceIte, mem_singleton_iff] at hA
    refine ⟨dV x • ContinuousLinearMap.id ℝ ℝ, by simp [vModClarkeSet_def, hgt], ?_⟩
    rw [hA]
    simpa [dist_eq_norm] using hdist

private lemma hasRightDirDerivAt_vMod {V dV : ℝ → ℝ} {pEps M : ℝ}
    (hderiv0 : HasDerivWithinAt V (dV pEps) (Set.Ici pEps) pEps)
    (hderiv : ∀ q, pEps < q → HasDerivAt V (dV q) q) (x : ℝ) :
    ∃ D : ℝ → ℝ, Optimization.HasRightDirDerivAt (vMod V pEps M) D x := by
  rcases lt_trichotomy x pEps with hlt | hx | hgt
  · exact ⟨_, ((hasDerivAt_vMod_lt V (M := M) hlt).hasFDerivAt).hasRightDirDerivAt⟩
  · subst x
    refine ⟨fun v ↦ if 0 ≤ v then dV pEps * v else M * v, ?_⟩
    rw [Optimization.hasRightDirDerivAt_iff]
    intro v
    rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
    · have hnv : ¬ (0 : ℝ) ≤ v := not_le.mpr hv_neg
      simp only [hnv, ↓reduceIte]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htv : pEps + t * v < pEps := by nlinarith [ht.out]
      simp only [smul_eq_mul]
      rw [vMod_apply, ite_eq_right (not_le.mpr htv), vMod_at_pEps]
      field_simp [ht.out.ne']
      ring
    · simp [smul_eq_mul]
    · simp only [hv_pos.le, ↓reduceIte]
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
        (hasDerivWithinAt_vMod_Ici (M := M) hderiv0)
      have hmap : Tendsto (fun t : ℝ ↦ pEps + t * v)
          (𝓝[>] (0 : ℝ)) (𝓝[Set.Ici pEps \ {pEps}] pEps) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hlim : Tendsto (fun t : ℝ ↦ pEps + t * v) (𝓝 (0 : ℝ)) (𝓝 (pEps + 0 * v)) :=
            tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
          simpa using hlim.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have htv : pEps < pEps + t * v := lt_add_of_pos_right pEps (mul_pos ht.out hv_pos)
          exact ⟨htv.le, htv.ne'⟩
      have hprod : Tendsto (fun t : ℝ ↦ v * slope (vMod V pEps M) pEps (pEps + t * v))
          (𝓝[>] (0 : ℝ)) (𝓝 (v * dV pEps)) :=
        tendsto_const_nhds.mul (hslope.comp hmap)
      refine Tendsto.congr' ?_ (by rwa [mul_comm v (dV pEps)] at hprod)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht.out.ne'
      have hv0 : v ≠ 0 := hv_pos.ne'
      simp only [smul_eq_mul, slope_def_field, add_sub_cancel_left]
      rw [div_eq_mul_inv, mul_comm _ (t * v)⁻¹, ← mul_assoc,
        show v * (t * v)⁻¹ = t⁻¹ by field_simp [ht0, hv0]]
  · exact ⟨_, ((hasDerivAt_vMod_gt (M := M) hgt (hderiv x hgt)).hasFDerivAt).hasRightDirDerivAt⟩

/-- Every scalar modified internal-energy law `vMod V pEps M` with `C¹` `V` on `[pEps, ∞)` is
semismooth at every `x : ℝ` with respect to `vModClarkeSet dV pEps M` (`prop:pos_newton`, lines
1891–1900). -/
theorem isSemismoothWrtAt_vMod {V dV : ℝ → ℝ} {pEps M : ℝ}
    (hcont : ContinuousOn V (Set.Ici pEps))
    (hderiv0 : HasDerivWithinAt V (dV pEps) (Set.Ici pEps) pEps)
    (hderiv : ∀ q, pEps < q → HasDerivAt V (dV q) q)
    (hdV0 : ContinuousWithinAt dV (Set.Ici pEps) pEps)
    (hdV : ∀ q, pEps < q → ContinuousAt dV q) (x : ℝ) :
    Optimization.IsSemismoothWrtAt (vMod V pEps M) (vModClarkeSet dV pEps M) x := by
  have hdV_on : ContinuousOn dV (Set.Ici pEps) := fun q hq ↦ by
    rcases eq_or_lt_of_le hq with rfl | hgt
    · exact hdV0
    · exact (hdV q hgt).continuousWithinAt
  have hsub : Set.Icc (max pEps (x - 1)) (x + 1) ⊆ Set.Ici pEps := fun _ hq ↦
    (le_max_left _ _).trans hq.1
  have hcomp_on : ContinuousOn (fun q ↦ |dV q|) (Set.Icc (max pEps (x - 1)) (x + 1)) :=
    (hdV_on.mono hsub).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcomp_on).bddAbove
  let Kval : ℝ := max (max C |M|) 0
  let K : ℝ≥0 := ⟨Kval, le_max_right _ _⟩
  have hK_M : |M| ≤ (K : ℝ) := (le_max_right C |M|).trans (le_max_left _ _)
  have hK_dV : ∀ q, q ∈ Set.Icc (max pEps (x - 1)) (x + 1) → |dV q| ≤ (K : ℝ) := fun q hq ↦
    (hC ⟨q, hq, rfl⟩).trans ((le_max_left C |M|).trans (le_max_left _ _))
  have hlip : LipschitzOnWith K (vMod V pEps M) (Metric.ball x 1) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_
    have hxy : y ∈ Set.Icc (x - 1) (x + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; exact ⟨by linarith, by linarith⟩
    have hxz : z ∈ Set.Icc (x - 1) (x + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz; exact ⟨by linarith, by linarith⟩
    have hord : ∀ {a b : ℝ}, a ∈ Set.Icc (x - 1) (x + 1) → b ∈ Set.Icc (x - 1) (x + 1) →
        a ≤ b → |vMod V pEps M b - vMod V pEps M a| ≤ (K : ℝ) * (b - a) := by
      intro a b ha hb hab
      by_cases hpa : pEps ≤ a
      · have hpb : pEps ≤ b := hpa.trans hab
        rw [vMod_apply, vMod_apply, ite_eq_left hpb, ite_eq_left hpa]
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope V dV hlt
            (hcont.mono fun q hq ↦ hpa.trans hq.1) (fun q hq ↦ hderiv q (hpa.trans_lt hq.1))
          have hceq : V b - V a = dV c * (b - a) := by
            have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hsl.symm; linarith
          have hc_mem : c ∈ Set.Icc (max pEps (x - 1)) (x + 1) :=
            ⟨max_le (hpa.trans hc.1.le) (ha.1.trans hc.1.le), hc.2.le.trans hb.2⟩
          rw [hceq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
          exact mul_le_mul_of_nonneg_right (hK_dV c hc_mem) (sub_nonneg.mpr hab)
      · have halt : a < pEps := lt_of_not_ge hpa
        by_cases hpb : pEps ≤ b
        · have h1 : |vMod V pEps M b - V pEps| ≤ (K : ℝ) * (b - pEps) := by
            rw [vMod_apply, ite_eq_left hpb]
            rcases eq_or_lt_of_le hpb with rfl | hlt
            · simp
            · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope V dV hlt
                (hcont.mono fun q hq ↦ hq.1) (fun q hq ↦ hderiv q hq.1)
              have hceq : V b - V pEps = dV c * (b - pEps) := by
                have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hsl.symm; linarith
              have hc_mem : c ∈ Set.Icc (max pEps (x - 1)) (x + 1) :=
                ⟨max_le hc.1.le ((ha.1.trans halt.le).trans hc.1.le), hc.2.le.trans hb.2⟩
              rw [hceq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
              exact mul_le_mul_of_nonneg_right (hK_dV c hc_mem) (sub_nonneg.mpr hpb)
          have h2 : |V pEps - vMod V pEps M a| ≤ (K : ℝ) * (pEps - a) := by
            rw [vMod_apply, ite_eq_right hpa, show V pEps - (V pEps + M * (a - pEps)) =
              M * (pEps - a) by ring, abs_mul, abs_of_pos (sub_pos.mpr halt)]
            exact mul_le_mul_of_nonneg_right hK_M (sub_nonneg.mpr halt.le)
          calc |vMod V pEps M b - vMod V pEps M a|
              = |(vMod V pEps M b - V pEps) + (V pEps - vMod V pEps M a)| := by ring_nf
            _ ≤ |vMod V pEps M b - V pEps| + |V pEps - vMod V pEps M a| := abs_add_le _ _
            _ ≤ (K : ℝ) * (b - pEps) + (K : ℝ) * (pEps - a) := add_le_add h1 h2
            _ = (K : ℝ) * (b - a) := by ring
        · have hblt : b < pEps := lt_of_not_ge hpb
          rw [vMod_apply, vMod_apply, ite_eq_right hpb, ite_eq_right hpa,
            show V pEps + M * (b - pEps) - (V pEps + M * (a - pEps)) = M * (b - a) by ring,
            abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
          exact mul_le_mul_of_nonneg_right hK_M (sub_nonneg.mpr hab)
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total z y with hzy | hyz
    · rw [abs_of_nonneg (sub_nonneg.mpr hzy)]
      exact hord hxz hxy hzy
    · rw [abs_sub_comm (vMod V pEps M y), abs_sub_comm y z, abs_of_nonneg (sub_nonneg.mpr hyz)]
      exact hord hxy hxz hyz
  refine ⟨⟨K, Metric.ball x 1, Metric.ball_mem_nhds x one_pos, hlip⟩,
    isCompactUSCAt_vModClarkeSet hdV0 hdV x, hasRightDirDerivAt_vMod hderiv0 hderiv x,
    fun ε hε ↦ ?_⟩
  rcases lt_trichotomy x pEps with hlt | hx | hgt
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hlt)] with h hh A hA
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
    have hlt' : x + h < pEps := by linarith
    obtain ⟨s, hs, rfl⟩ := mem_vModClarkeSet_iff.mp hA
    rcases hs with ⟨hbad, _⟩ | ⟨_, hs_eq⟩ | ⟨heq, _⟩
    · exact absurd hbad (not_lt.mpr hlt'.le)
    · rw [vMod_apply, vMod_apply, ite_eq_right (not_le.mpr hlt'), ite_eq_right (not_le.mpr hlt)]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hs_eq]
      have h0 : V pEps + M * (x + h - pEps) - (V pEps + M * (x - pEps)) - M * h = 0 := by ring
      rw [h0, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg h)
    · exact absurd heq hlt'.ne
  · subst x
    have hev : ∀ᶠ z in 𝓝[Set.Ici pEps] pEps, |dV z - dV pEps| < ε / 2 :=
      (Metric.tendsto_nhds.mp hdV0) (ε / 2) (half_pos hε)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh A hA
    obtain ⟨s, hs, rfl⟩ := mem_vModClarkeSet_iff.mp hA
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
    · have hlt' : pEps + h < pEps := by linarith
      rcases hs with ⟨hbad, _⟩ | ⟨_, hs_eq⟩ | ⟨heq, _⟩
      · exact absurd hbad (not_lt.mpr hlt'.le)
      · rw [vMod_apply, ite_eq_right (not_le.mpr hlt'), vMod_at_pEps]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hs_eq]
        have h0 : V pEps + M * (pEps + h - pEps) - V pEps - M * h = 0 := by ring
        rw [h0, norm_zero]
        exact mul_nonneg hε.le (norm_nonneg h)
      · exact absurd heq hlt'.ne
    · simp only [add_zero, sub_self, map_zero, norm_zero, mul_zero, le_rfl]
    · have hgt' : pEps < pEps + h := by linarith
      rcases hs with ⟨_, hs_eq⟩ | ⟨hbad, _⟩ | ⟨heq, _⟩
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope V dV hgt'
          (hcont.mono fun q hq ↦ hq.1) (fun q hq ↦ hderiv q hq.1)
        have hceq : V (pEps + h) - V pEps = dV c * h := by
          have := (div_eq_iff (by linarith : pEps + h - pEps ≠ 0)).mp hsl.symm
          linarith
        have hc_dist : dist c pEps < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
          linarith [hc.2, abs_of_pos hh_pos]
        have hph_dist : dist (pEps + h) pEps < δ := by
          simpa [Real.dist_eq] using hh
        have hc_lt := hδ ⟨Metric.mem_ball.mpr hc_dist, hc.1.le⟩
        have hph_lt := hδ ⟨Metric.mem_ball.mpr hph_dist, hgt'.le⟩
        rw [vMod_apply, ite_eq_left hgt'.le, vMod_at_pEps]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hs_eq,
          Real.norm_eq_abs, hceq, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub_le (dV c) (dV pEps) (dV (pEps + h))).trans
            (by linarith [abs_sub_comm (dV pEps) (dV (pEps + h))]))
          (abs_nonneg h)
      · exact absurd hbad (not_lt.mpr hgt'.le)
      · exact absurd heq hgt'.ne'
  · have hcont_dV : ContinuousAt dV x := hdV x hgt
    have hev : ∀ᶠ z in 𝓝 x, |dV z - dV x| < ε / 2 :=
      (Metric.tendsto_nhds.mp hcont_dV) (ε / 2) (half_pos hε)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (sub_pos.mpr hgt) hδ_pos)] with h hh A hA
    obtain ⟨s, hs, rfl⟩ := mem_vModClarkeSet_iff.mp hA
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hgt' : pEps < x + h := by
      have : |h| < x - pEps := hh.trans_le (min_le_left _ _)
      linarith [(abs_lt.mp this).1]
    have hxh_ball : dist (x + h) x < δ := by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact hh.trans_le (min_le_right _ _)
    rcases hs with ⟨_, hs_eq⟩ | ⟨hbad, _⟩ | ⟨heq, _⟩
    · rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope V dV (by linarith : x + h < x)
          (hcont.mono fun q hq ↦ (hgt'.le).trans hq.1)
          (fun q hq ↦ hderiv q (lt_trans hgt' hq.1))
        have hceq : V (x + h) - V x = dV c * h := by
          have := (div_eq_iff (by linarith : x - (x + h) ≠ 0)).mp hsl.symm
          linarith
        have hc_ball : dist c x < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
          have : -(h) < δ := by
            have := (abs_lt.mp (hh.trans_le (min_le_right _ _))).1; linarith
          linarith [hc.1]
        have hc_lt := hδ (Metric.mem_ball.mpr hc_ball)
        have hxh_lt := hδ (Metric.mem_ball.mpr hxh_ball)
        rw [vMod_apply, vMod_apply, ite_eq_left hgt'.le, ite_eq_left hgt.le]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hs_eq,
          Real.norm_eq_abs, hceq, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub_le (dV c) (dV x) (dV (x + h))).trans
            (by linarith [abs_sub_comm (dV x) (dV (x + h))]))
          (abs_nonneg h)
      · simp
      · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope V dV (by linarith : x < x + h)
          (hcont.mono fun q hq ↦ hgt.le.trans hq.1)
          (fun q hq ↦ hderiv q (lt_trans hgt hq.1))
        have hceq : V (x + h) - V x = dV c * h := by
          have := (div_eq_iff (by linarith : x + h - x ≠ 0)).mp hsl.symm
          linarith
        have hc_ball : dist c x < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
          have : h < δ := by
            have := (abs_lt.mp (hh.trans_le (min_le_right _ _))).2; linarith
          linarith [hc.2]
        have hc_lt := hδ (Metric.mem_ball.mpr hc_ball)
        have hxh_lt := hδ (Metric.mem_ball.mpr hxh_ball)
        rw [vMod_apply, vMod_apply, ite_eq_left hgt'.le, ite_eq_left hgt.le]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hs_eq,
          Real.norm_eq_abs, hceq, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub_le (dV c) (dV x) (dV (x + h))).trans
            (by linarith [abs_sub_comm (dV x) (dV (x + h))]))
          (abs_nonneg h)
    · exact absurd hbad (not_lt.mpr hgt'.le)
    · exact absurd heq hgt'.ne'

/-- Global semismoothness of `p ↦ WithLp.toLp 2 (pressureResidual V pEps M T b p.ofLp)` wrt
`pressureClarkeSet dVdp pEps M T` at every point `p : EuclideanSpace ℝ ι`. -/
theorem pressureResidual_isSemismoothWrtAt {ι : Type*} [Fintype ι]
    {V dVdp : ι → ℝ → ℝ} {pEps M : ℝ}
    (hcont : ∀ i, ContinuousOn (V i) (Set.Ici pEps))
    (hderiv0 : ∀ i, HasDerivWithinAt (V i) (dVdp i pEps) (Set.Ici pEps) pEps)
    (hderiv : ∀ i, ∀ q, pEps < q → HasDerivAt (V i) (dVdp i q) q)
    (hdV0 : ∀ i, ContinuousWithinAt (dVdp i) (Set.Ici pEps) pEps)
    (hdV : ∀ i, ∀ q, pEps < q → ContinuousAt (dVdp i) q)
    (T : Matrix ι ι ℝ) (b : ι → ℝ) (p : EuclideanSpace ℝ ι) :
    Optimization.IsSemismoothWrtAt
      (fun q : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp))
      (pressureClarkeSet dVdp pEps M T) p := by
  have hdiag : Optimization.IsSemismoothWrtAt
      (fun q : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun i ↦ vMod (V i) pEps M (q i)))
      (Optimization.blockDiagSet (fun i ↦ vModClarkeSet (dVdp i) pEps M)) p :=
    isSemismoothWrtAt_blockDiag fun i ↦
      isSemismoothWrtAt_vMod (hcont i) (hderiv0 i) (hderiv i) (hdV0 i) (hdV i) (p i)
  have haff : Optimization.IsSemismoothWrtAt
      (fun q : EuclideanSpace ℝ ι ↦ pressureLinearCLM T q + (-WithLp.toLp 2 b))
      (fun _ ↦ {pressureLinearCLM T}) p :=
    (Optimization.isStronglySemismoothWrtAt_affine
      (pressureLinearCLM T) (-WithLp.toLp 2 b) p).isSemismoothWrtAt
  have hsum := isSemismoothWrtAt_add hdiag haff
  have heq : (fun q : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 (fun i ↦ vMod (V i) pEps M (q i)) +
          (pressureLinearCLM T q + (-WithLp.toLp 2 b))) =
      fun q : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp) := by
    ext q i
    simp [pressureResidual_apply, sub_eq_add_neg, add_assoc]
  simpa only [heq, ← pressureClarkeSet_def] using hsum

/-- **Local Q-superlinear convergence for general `C¹` EOS (`prop:pos_newton`, lines
1874–1875, 1890–1900)**: around the unique root `pStar` of `V_mod(p) + T *ᵥ p = b` (covering
both unfloored/floored interior roots `pStar i ≠ pEps` and degenerate kink configurations
`pStar i = pEps`), every generalized Clarke-selection Newton iteration and `nestedNewtonIter` stay
in a ball `Metric.ball pStar δ` and converge Q-superlinearly (`ConvergesQSuperlinearlyTo`) to
`pStar`. -/
theorem exists_ball_nestedNewton_qSuperlinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hSymm : T.IsSymm) (hZ : T.IsZMatrix)
    (hT1 : T *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (V dVdp : ι → ℝ → ℝ) {pEps M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hcont : ∀ i, ContinuousOn (V i) (Set.Ici pEps))
    (hderiv0 : ∀ i, HasDerivWithinAt (V i) (dVdp i pEps) (Set.Ici pEps) pEps)
    (hderiv : ∀ i, ∀ q, pEps < q → HasDerivAt (V i) (dVdp i q) q)
    (hdV0 : ∀ i, ContinuousWithinAt (dVdp i) (Set.Ici pEps) pEps)
    (hdV : ∀ i, ∀ q, pEps < q → ContinuousAt (dVdp i) q)
    (hdV_lb : ∀ i q, pEps ≤ q → α₀ ≤ dVdp i q)
    (b : ι → ℝ) :
    ∃ (pStar : EuclideanSpace ℝ ι) (δ : ℝ),
      pressureResidual V pEps M T b pStar.ofLp = 0 ∧
      (∀ q : ι → ℝ, pressureResidual V pEps M T b q = 0 → q = pStar.ofLp) ∧
      0 < δ ∧
      (∀ p₀ ∈ Metric.ball pStar δ,
        let iter : ℕ → EuclideanSpace ℝ ι :=
          fun k ↦ WithLp.toLp 2 (nestedNewtonIter V dVdp pEps M T b p₀.ofLp k)
        (∀ k, iter k ∈ Metric.ball pStar δ) ∧
          Optimization.ConvergesQSuperlinearlyTo iter pStar) ∧
      (∀ p₀ ∈ Metric.ball pStar δ,
        ∀ selectJ : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι),
        (∀ y ∈ Metric.ball pStar δ, selectJ y ∈ pressureClarkeSet dVdp pEps M T y) →
        let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
          fun q ↦ WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp)
        let iter := Optimization.semismoothNewtonIter F selectJ p₀
        (∀ k, iter k ∈ Metric.ball pStar δ) ∧
          Optimization.ConvergesQSuperlinearlyTo iter pStar) := by
  have hTpsd := posSemidef_of_isSymm_of_isZMatrix_of_mulVec_ones hSymm hZ hT1
  have hVmono : ∀ i, ∀ x ≥ pEps, ∀ y ≥ pEps, x ≤ y → α₀ * (y - x) ≤ V i y - V i x :=
    fun i ↦ strongMonotoneOn_of_hasDerivAt (hcont i) (hderiv i) (fun x hx ↦ hdV_lb i x hx.le)
  obtain ⟨pVec, hpVec, hpUniq⟩ := existsUnique_pressureSolution hM hα₀ hcont hVmono hTpsd b
  let pStar : EuclideanSpace ℝ ι := WithLp.toLp 2 pVec
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun q ↦ WithLp.toLp 2 (pressureResidual V pEps M T b q.ofLp)
  have hFStar : F pStar = 0 := by
    ext i
    dsimp [F, pStar]
    rw [hpVec]
    rfl
  have hsemi := pressureResidual_isSemismoothWrtAt (M := M) hcont hderiv0 hderiv hdV0 hdV T b pStar
  have hunit : ∀ J ∈ pressureClarkeSet dVdp pEps M T pStar, IsUnit J := fun J hJ ↦
    pressureClarkeSet_isUnit hSymm hZ hT1 dVdp hM hα₀ hdV_lb pStar hJ
  obtain ⟨δ, hδ_pos, _, hconv, _⟩ :=
    Optimization.exists_ball_semismoothNewton_qSuperlinear hFStar hsemi hunit
  refine ⟨pStar, δ, hpVec, hpUniq, hδ_pos, fun p₀ hp₀ ↦ ?_, fun p₀ hp₀ selectJ hsel ↦ ?_⟩
  · have hq := hconv p₀ hp₀ (nestedNewtonCLM dVdp pEps M T)
      (fun y _ ↦ nestedNewtonCLM_mem_pressureClarkeSet dVdp pEps M T y)
    have hiter : (fun k ↦ WithLp.toLp 2 (nestedNewtonIter V dVdp pEps M T b p₀.ofLp k)) =
        Optimization.semismoothNewtonIter F (nestedNewtonCLM dVdp pEps M T) p₀ := by
      funext k
      exact nestedNewtonIter_eq_semismoothNewtonIter hSymm hZ hT1 V dVdp hM hα₀ hdV_lb b p₀ k
    rw [hiter]
    exact ⟨hq.1, hq.2.2⟩
  · have hq := hconv p₀ hp₀ selectJ hsel
    exact ⟨hq.1, hq.2.2⟩

/-- **Non-vacuity witness (Brugnano–Casulli branch switching)**: on a `2×2` periodic ideal-gas
grid (`γ = 5/3`, `pEps = 1`, `M = 4`), starting at `p₀ ≡ 2 ≥ pEps`, the residual is nonzero
initially, finite termination solves the system in at most `6` steps, and the exact solution
switches below the floor (`min_c p_k c < pEps`). -/
theorem witness_2x2_brugnano_casulli_branch_switch :
    ∃ (G : Grid2D) (V dVdp : G.CellIdx → ℝ → ℝ) (γ pEps M : ℝ) (wx wy b p₀ : G.CellIdx → ℝ)
      (k : ℕ),
      G.Nx = 2 ∧ G.Ny = 2 ∧
      1 < γ ∧ (∀ c q, V c q = q / (γ - 1)) ∧ (∀ c q, dVdp c q = 1 / (γ - 1)) ∧
      (∀ f, 0 < wx f) ∧ (∀ f, 0 < wy f) ∧
      0 < M ∧ k ≤ Fintype.card G.CellIdx + 2 ∧
      (∀ c, pEps ≤ p₀ c) ∧
      pressureResidual V pEps M (pressureMatrix G wx wy) b p₀ ≠ 0 ∧
      pressureResidual V pEps M (pressureMatrix G wx wy) b
        (nestedNewtonIter V dVdp pEps M (pressureMatrix G wx wy) b p₀ k) = 0 ∧
      Finset.univ.inf' G.univ_cellIdx_nonempty
        (nestedNewtonIter V dVdp pEps M (pressureMatrix G wx wy) b p₀ k) < pEps := by
  let G : Grid2D :=
    { Nx := 2, Ny := 2, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1, dx_pos := one_pos, dy_pos := one_pos, dt_pos := one_pos,
      bc := .periodic }
  let γ : ℝ := 5 / 3
  let V : G.CellIdx → ℝ → ℝ := fun _ q ↦ q / (γ - 1)
  let dVdp : G.CellIdx → ℝ → ℝ := fun _ _ ↦ 1 / (γ - 1)
  let pEps : ℝ := 1
  let M : ℝ := 4
  let wx : G.CellIdx → ℝ := fun _ ↦ 1
  let wy : G.CellIdx → ℝ := fun _ ↦ 1
  let b : G.CellIdx → ℝ := fun _ ↦ 1
  let p₀ : G.CellIdx → ℝ := fun _ ↦ 2
  let T := pressureMatrix G wx wy
  have hZ := pressureMatrix_isZMatrix (G := G) (wxFace := wx) (wyFace := wy)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hT1 := pressureMatrix_mulVec_ones G wx wy
  obtain ⟨k, hk_le, hk_sol, _⟩ := brugnano_casulli_idealGas_termination hZ hT1
    (by norm_num : (1 : ℝ) < γ) (by norm_num : (0 : ℝ) < M) b p₀
  have hne0 : pressureResidual V pEps M T b p₀ ≠ 0 := by
    intro h0
    have heq := congrFun h0 G.univ_cellIdx_nonempty.choose
    have hp0T : T *ᵥ p₀ = 0 := by
      have hsc : p₀ = (2 : ℝ) • (fun _ : G.CellIdx ↦ (1 : ℝ)) := by ext _; simp [p₀]
      rw [hsc, Matrix.mulVec_smul, hT1, smul_zero]
    rw [pressureResidual_apply, congrFun hp0T _] at heq
    norm_num [V, γ, pEps, b, p₀] at heq
  have hsum_lt : ∑ c : G.CellIdx, b c < ∑ c : G.CellIdx, V c pEps :=
    Finset.sum_lt_sum (fun c _ ↦ by norm_num [V, γ, pEps, b])
      ⟨G.univ_cellIdx_nonempty.choose, G.univ_cellIdx_nonempty.choose_spec, by
        norm_num [V, γ, pEps, b]⟩
  have : Nonempty G.CellIdx := G.cellIdx_nonempty
  have hlt := pressure_min_lt_pEps_of_sum_lt (pressureMatrix_colSum_zero G wx wy)
    (fun _ q _ ↦ by dsimp [V, γ]; rw [show (5 / 3 - 1 : ℝ) = 2 / 3 by norm_num]; linarith)
    hsum_lt hk_sol
  exact ⟨G, V, dVdp, γ, pEps, M, wx, wy, b, p₀, k, rfl, rfl, by norm_num, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ ↦ one_pos, fun _ ↦ one_pos, by norm_num, hk_le,
    fun _ ↦ by norm_num [pEps, p₀], hne0, hk_sol, hlt⟩

/-- **Non-vacuity witness (C¹ nonlinear EOS at a degenerate kink `pStar c = pEps`)**:
on a `2×2` periodic grid with `V(q) = q + q^3 / 3`, `M = 4 ≠ 2 = V'(pEps)`, and root
`pStar ≡ pEps = 1`, `nestedNewtonIter` converges Q-superlinearly on a ball around the kink. -/
theorem witness_2x2_nonlinear_c1_kink_qSuperlinear :
    ∃ (G : Grid2D) (V dVdp : G.CellIdx → ℝ → ℝ) (pEps M α₀ : ℝ)
      (wx wy b : G.CellIdx → ℝ) (pStar : EuclideanSpace ℝ G.CellIdx) (δ : ℝ),
      G.Nx = 2 ∧ G.Ny = 2 ∧ (∀ f, 0 < wx f) ∧ (∀ f, 0 < wy f) ∧
      0 < M ∧ 0 < α₀ ∧ 0 < δ ∧
      (∀ c q, V c q = q + q ^ 3 / 3) ∧
      (∀ c q, HasDerivAt (V c) (dVdp c q) q) ∧
      (∀ c q, ContinuousAt (dVdp c) q) ∧
      (∀ c q, pEps ≤ q → α₀ ≤ dVdp c q) ∧
      (∀ c, dVdp c pEps ≠ dVdp c (pEps + 1)) ∧
      (∀ c, pStar c = pEps) ∧
      (∀ c, M ≠ dVdp c pEps) ∧
      pressureResidual V pEps M (pressureMatrix G wx wy) b pStar.ofLp = 0 ∧
      (∀ p₀ ∈ Metric.ball pStar δ,
        let iter : ℕ → EuclideanSpace ℝ G.CellIdx :=
          fun k ↦ WithLp.toLp 2
            (nestedNewtonIter V dVdp pEps M (pressureMatrix G wx wy) b p₀.ofLp k)
        (∀ k, iter k ∈ Metric.ball pStar δ) ∧
          Optimization.ConvergesQSuperlinearlyTo iter pStar) := by
  let G : Grid2D :=
    { Nx := 2, Ny := 2, nx_pos := by norm_num, ny_pos := by norm_num,
      dx := 1, dy := 1, dt := 1, dx_pos := one_pos, dy_pos := one_pos, dt_pos := one_pos,
      bc := .periodic }
  let V : G.CellIdx → ℝ → ℝ := fun _ q ↦ q + q ^ 3 / 3
  let dVdp : G.CellIdx → ℝ → ℝ := fun _ q ↦ 1 + q ^ 2
  let pEps : ℝ := 1
  let M : ℝ := 4
  let α₀ : ℝ := 1
  let wx : G.CellIdx → ℝ := fun _ ↦ 1
  let wy : G.CellIdx → ℝ := fun _ ↦ 1
  let b : G.CellIdx → ℝ := fun _ ↦ 4 / 3
  let T := pressureMatrix G wx wy
  have hSymm := pressureMatrix_isSymm G wx wy
  have hZ := pressureMatrix_isZMatrix (G := G) (wxFace := wx) (wyFace := wy)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hT1 := pressureMatrix_mulVec_ones G wx wy
  have hderiv_all : ∀ c : G.CellIdx, ∀ q : ℝ, HasDerivAt (V c) (dVdp c q) q := fun _ q ↦ by
    dsimp [V, dVdp]
    have hsum := (hasDerivAt_id q).add ((hasDerivAt_pow 3 q).div_const 3)
    exact hsum.congr_deriv (by ring)
  have hdV_cont : ∀ c : G.CellIdx, ∀ q : ℝ, ContinuousAt (dVdp c) q := fun _ q ↦ by
    dsimp [dVdp]; fun_prop
  have hdV_lb : ∀ c : G.CellIdx, ∀ q : ℝ, pEps ≤ q → α₀ ≤ dVdp c q := fun _ q _ ↦ by
    dsimp [dVdp, α₀]; nlinarith [sq_nonneg q]
  obtain ⟨pStar, δ, hpStar_sol, hpStar_uniq, hδ_pos, hconv, _⟩ :=
    exists_ball_nestedNewton_qSuperlinear hSymm hZ hT1 V dVdp
      (by norm_num : (0 : ℝ) < M) (by norm_num : (0 : ℝ) < α₀)
      (fun _ ↦ by dsimp [V]; fun_prop)
      (fun c ↦ (hderiv_all c pEps).hasDerivWithinAt)
      (fun c q _ ↦ hderiv_all c q)
      (fun c ↦ (hdV_cont c pEps).continuousWithinAt)
      (fun c q _ ↦ hdV_cont c q) hdV_lb b
  have hconst_sol : pressureResidual V pEps M T b (fun _ ↦ pEps) = 0 := by
    ext c
    have hTc : (T *ᵥ (fun _ ↦ pEps)) c = 0 := by
      have heq : (fun _ : G.CellIdx ↦ pEps) = pEps • (fun _ : G.CellIdx ↦ (1 : ℝ)) := by
        ext _; simp
      rw [heq, Matrix.mulVec_smul, hT1, smul_zero, Pi.zero_apply]
    rw [pressureResidual_apply, hTc]
    norm_num [V, pEps, b]
  have hpStar_eq : ∀ c, pStar c = pEps := fun c ↦
    congrFun (hpStar_uniq (fun _ ↦ pEps) hconst_sol).symm c
  exact ⟨G, V, dVdp, pEps, M, α₀, wx, wy, b, pStar, δ, rfl, rfl, fun _ ↦ one_pos,
    fun _ ↦ one_pos, by norm_num, by norm_num, hδ_pos, fun _ _ ↦ rfl, hderiv_all, hdV_cont,
    hdV_lb, fun _ ↦ by norm_num [dVdp, pEps], hpStar_eq,
    fun _ ↦ by norm_num [dVdp, M, pEps], hpStar_sol, hconv⟩

end QiSunSemismooth

end Papers.arxiv_2608_15837
