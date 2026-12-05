module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Hong Duong,
   Christian Hilbe, "Adaptive dynamics of alternating Prisoner's Dilemma with memory N",
   arXiv:2601.18671v1, https://arxiv.org/abs/2601.18671. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2601_18671.MemoryOne
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-!
# Memory-One Equilibrium Stability, Eigenvalues, and Universal Toric Invariants

Formalization of the Jacobian eigenvalue analysis on the memory-one interior equilibrium plane,
the universal quadratic invariants `F_1, F_2`, and the resulting foliation into two-dimensional
tori `S^1 × S^1` under standard Lean axioms, following Section 3 (Lemma 3.2, Theorem 3.3, and
Corollaries 3.5–3.6) of Balabanova, Duong, and Hilbe (`arXiv:2601.18671v1`).

## Main declarations

* `memoryOneJacobian`, `eigenvalueDenomF`, `eigenvalueDiscriminant`, `eigenvalueLambda1`,
  `eigenvalueLambda2`, `memoryOneJacobian_charpoly`, `eigenvalueLambda1_pos`,
  `eigenvalueLambda2_neg`: Linearization, characteristic polynomial factorization, degenerate
  saddle proof on `(0, 1)^4`, and degenerate source witness on `(0, 1)^3`.
* `invariantF1`, `invariantF2`, `invariantLevelSet`, `invariantLevelSetHomeomorphTorus`,
  `isBounded_trajectory_image`: Universal quadratic invariants `F_1, F_2`, homeomorphism of
  positive joint level sets with `S^1 × S^1`, and global boundedness of trajectories.

## Source correspondence

* Section 3, Lemma 3.2 (`main.tex`, lines 744–781, Eqs. (3.7)–(3.9)):
  `memoryOneJacobian`, `eigenvalueLambda1`, `eigenvalueLambda2`, `memoryOneJacobian_charpoly`,
  `eigenvalueDiscriminant_pos`, `eigenvalueLambda1_pos`, `eigenvalueLambda2_neg`.
* Section 3, Theorem 3.3 and Corollaries 3.5–3.6 (`main.tex`, lines 783–812):
  `invariantF1`, `invariantF2`, `invariantF1_const_along_trajectory`,
  `invariantF2_const_along_trajectory`, `invariantLevelSetHomeomorphTorus`,
  `isCompact_invariantLevelSet`, `isBounded_trajectory_image`.

## Formalization Notes

* Section 3 (`main.tex`, lines 747–749, Eq. (3.7)): `p_1 = (1 - C) p_2 + + C(p_4 - 1)` misprints
  `+ C(p_4 + 1)` from Eq. (3.6) (`paperEq37_not_equilibrium`).
* Section 3, Lemma 3.2 (`main.tex`, lines 773–780): on `(0, 1)^4`, `\lambda_2 < 0` always holds
  (`eigenvalueLambda2_neg`), so interior equilibria in `(0, 1)^4` are exclusively degenerate
  saddles; degenerate sources arise on `(p_2, p_4, c) ∈ (0, 1)^3` where `p_1 > 1`
  (`eigenvalues_pos_at_extended_witness`).
-/

public section

namespace Papers.arxiv_2601_18671

open scoped Matrix Polynomial

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i :=
  fun i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private lemma update_fin4_0 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 0 x = ![x, p 1, p 2, p 3] := by ext k; fin_cases k <;> rfl
private lemma update_fin4_1 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 1 x = ![p 0, x, p 2, p 3] := by ext k; fin_cases k <;> rfl
private lemma update_fin4_2 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 2 x = ![p 0, p 1, x, p 3] := by ext k; fin_cases k <;> rfl
private lemma update_fin4_3 (p : Fin 4 → ℝ) (x : ℝ) :
    Function.update p 3 x = ![p 0, p 1, p 2, x] := by ext k; fin_cases k <;> rfl

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num; ring

/-! ### Jacobian, eigenvalues, and degenerate saddle/source analysis -/

/-- No strictly stochastic strategy `p ∈ (0, 1)^4` satisfying `p_1 = (1 - c) p_2 + c (p_4 - 1)`
(`c ∈ (0, 1)`) is an equilibrium of the normalized `B = 1` adaptive dynamics. -/
theorem paperEq37_not_equilibrium_general {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) (hp0 : p 0 = (1 - c) * p 1 + c * (p 3 - 1)) :
    adaptiveDynamicsField 1 (bcPayoffVector 1 c) p ≠ 0 := by
  intro hzero
  have hplane := (adaptiveDynamicsField_eq_zero_iff_plane hc0 hc1 hp).mp hzero
  rw [isInteriorEquilibriumPlane_def] at hplane
  have hp0' := hplane.1
  rw [div_one] at hp0'; linarith

/-- Concrete strictly stochastic witness `p = ![27/50, 4/5, 16/25, 1/2]` at `B = 1, c = 1/5`
satisfying `p_1 = (1 - c) p_2 + c (p_4 - 1)` and `p_3 = c (1 - p_2) + p_4 (1 + c)` with nonzero
adaptive dynamics vector field. -/
theorem paperEq37_not_equilibrium :
    let c : ℝ := 1 / 5; let p : Fin 4 → ℝ := ![27 / 50, 4 / 5, 16 / 25, 1 / 2]
    0 < c ∧ c < 1 ∧ IsStrictlyStochastic 1 p ∧
      p 0 = (1 - c) * p 1 + c * (p 3 - 1) ∧ p 2 = c * (1 - p 1) + p 3 * (1 + c) ∧
      adaptiveDynamicsField 1 (bcPayoffVector 1 c) p ≠ 0 := by
  have hp : IsStrictlyStochastic 1 ![27 / 50, 4 / 5, 16 / 25, 1 / 2] := by
    rw [isStrictlyStochastic_iff]; intro i; fin_cases i <;> simp <;> norm_num
  exact ⟨by norm_num, by norm_num, hp, by norm_num, by norm_num,
    paperEq37_not_equilibrium_general (by norm_num) (by norm_num) hp (by norm_num)⟩

/-- Coordinate Jacobian matrix `J_{i, j} = \partial \dot{p}_i / \partial p_j` at `B = 1, C = c`. -/
noncomputable def memoryOneJacobian (c : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    deriv (fun x ↦ adaptiveDynamicsField 1 (bcPayoffVector 1 c) (Function.update p j x) i) (p j)
/-- Definitional expansion of `memoryOneJacobian`. -/
theorem memoryOneJacobian_def (c : ℝ) (p : Fin 4 → ℝ) :
    memoryOneJacobian c p = Matrix.of fun i j ↦
      deriv (fun x ↦ adaptiveDynamicsField 1 (bcPayoffVector 1 c) (Function.update p j x) i)
        (p j) := by rfl
/-- Entry `(i, j)` of `memoryOneJacobian c p`. -/
@[simp, grind =] theorem memoryOneJacobian_apply (c : ℝ) (p : Fin 4 → ℝ) (i j : Fin 4) :
    memoryOneJacobian c p i j =
      deriv (fun x ↦ adaptiveDynamicsField 1 (bcPayoffVector 1 c) (Function.update p j x) i)
        (p j) := by rfl

/-- Denominator polynomial `F(p_2, p_4, c) = 2 (c - 1)^2 (c + 1) (p_2 - p_4 - 1)^5 (p_2 - p_4 + 1)`
of the nonzero Jacobian eigenvalues on the interior equilibrium plane. -/
def eigenvalueDenomF (p2 p4 c : ℝ) : ℝ :=
  2 * (c - 1) ^ 2 * (c + 1) * (p2 - p4 - 1) ^ 5 * (p2 - p4 + 1)
/-- Definitional expansion of `eigenvalueDenomF`. -/
theorem eigenvalueDenomF_def (p2 p4 c : ℝ) :
    eigenvalueDenomF p2 p4 c =
      2 * (c - 1) ^ 2 * (c + 1) * (p2 - p4 - 1) ^ 5 * (p2 - p4 + 1) := by rfl
/-- Polynomial under the square root in `\lambda_1(p_2, p_4, c)` and `\lambda_2(p_2, p_4, c)`. -/
def eigenvalueDiscriminant (p2 p4 c : ℝ) : ℝ :=
  (c * (p2 - 1) ^ 2 * p4 * (c ^ 2 - 2 * c * p2 - 3) +
      (c - 1) * (p2 - 1) ^ 3 * (-c ^ 2 + c + p2 + 1) -
      p4 ^ 3 * (c * (c * (c + 6 * p2 - 2) + 4 * p2 + 1) + 2) +
      c * (p2 - 1) * p4 ^ 2 * (c * (c + 6 * p2 - 2) + 3) +
      (c + 1) * (2 * c + 1) * p4 ^ 4) ^ 2 -
    8 * c * (c ^ 2 - 1) * p4 * (p2 - p4 + 1) * (-p2 + p4 + 1) ^ 2 *
      ((c - 1) * (p2 - 1) - c * p4) * (c * ((p2 - 1) ^ 2 - p4 ^ 2) - 2 * (p2 - 1) * p4)
/-- Definitional expansion of `eigenvalueDiscriminant`. -/
theorem eigenvalueDiscriminant_def (p2 p4 c : ℝ) :
    eigenvalueDiscriminant p2 p4 c =
      (c * (p2 - 1) ^ 2 * p4 * (c ^ 2 - 2 * c * p2 - 3) +
          (c - 1) * (p2 - 1) ^ 3 * (-c ^ 2 + c + p2 + 1) -
          p4 ^ 3 * (c * (c * (c + 6 * p2 - 2) + 4 * p2 + 1) + 2) +
          c * (p2 - 1) * p4 ^ 2 * (c * (c + 6 * p2 - 2) + 3) +
          (c + 1) * (2 * c + 1) * p4 ^ 4) ^ 2 -
        8 * c * (c ^ 2 - 1) * p4 * (p2 - p4 + 1) * (-p2 + p4 + 1) ^ 2 *
          ((c - 1) * (p2 - 1) - c * p4) *
          (c * ((p2 - 1) ^ 2 - p4 ^ 2) - 2 * (p2 - 1) * p4) := by rfl
/-- Polynomial part outside the square root in the numerator of `\lambda_1` and `\lambda_2`. -/
def eigenvalueNonSqrtPart (p2 p4 c : ℝ) : ℝ :=
  2 * c ^ 2 * (p2 - p4 - 1) *
      (p2 ^ 2 * (p4 - 1) - 2 * p2 * (p4 ^ 2 + p4 - 1) + p4 ^ 3 + p4 - 1) +
    c ^ 3 * (-p2 + p4 + 1) ^ 2 * (p2 + p4 - 1) -
    c * (-(4 * p2 + 1) * p4 ^ 3 + 3 * (p2 - 1) * p4 ^ 2 - 3 * (p2 - 1) ^ 2 * p4 +
      (p2 - 1) ^ 3 * p2 + 3 * p4 ^ 4) +
    p2 ^ 4 - 2 * p2 ^ 3 + 2 * p2 - p4 ^ 4 + 2 * p4 ^ 3 - 1
/-- Definitional expansion of `eigenvalueNonSqrtPart`. -/
theorem eigenvalueNonSqrtPart_def (p2 p4 c : ℝ) :
    eigenvalueNonSqrtPart p2 p4 c =
      2 * c ^ 2 * (p2 - p4 - 1) *
          (p2 ^ 2 * (p4 - 1) - 2 * p2 * (p4 ^ 2 + p4 - 1) + p4 ^ 3 + p4 - 1) +
        c ^ 3 * (-p2 + p4 + 1) ^ 2 * (p2 + p4 - 1) -
        c * (-(4 * p2 + 1) * p4 ^ 3 + 3 * (p2 - 1) * p4 ^ 2 - 3 * (p2 - 1) ^ 2 * p4 +
          (p2 - 1) ^ 3 * p2 + 3 * p4 ^ 4) +
        p2 ^ 4 - 2 * p2 ^ 3 + 2 * p2 - p4 ^ 4 + 2 * p4 ^ 3 - 1 := by rfl
/-- First nontrivial Jacobian eigenvalue `\lambda_1(p_2, p_4, c)` on the equilibrium plane. -/
noncomputable def eigenvalueLambda1 (p2 p4 c : ℝ) : ℝ :=
  -(1 / eigenvalueDenomF p2 p4 c) *
    (eigenvalueNonSqrtPart p2 p4 c + Real.sqrt (eigenvalueDiscriminant p2 p4 c))
/-- Second nontrivial Jacobian eigenvalue `\lambda_2(p_2, p_4, c)` on the equilibrium plane. -/
noncomputable def eigenvalueLambda2 (p2 p4 c : ℝ) : ℝ :=
  (1 / eigenvalueDenomF p2 p4 c) *
    (-eigenvalueNonSqrtPart p2 p4 c + Real.sqrt (eigenvalueDiscriminant p2 p4 c))
/-- Definitional expansion of `eigenvalueLambda1`. -/
theorem eigenvalueLambda1_def (p2 p4 c : ℝ) :
    eigenvalueLambda1 p2 p4 c =
      -(1 / eigenvalueDenomF p2 p4 c) *
        (eigenvalueNonSqrtPart p2 p4 c + Real.sqrt (eigenvalueDiscriminant p2 p4 c)) := by rfl
/-- Definitional expansion of `eigenvalueLambda2`. -/
theorem eigenvalueLambda2_def (p2 p4 c : ℝ) :
    eigenvalueLambda2 p2 p4 c =
      (1 / eigenvalueDenomF p2 p4 c) *
        (-eigenvalueNonSqrtPart p2 p4 c + Real.sqrt (eigenvalueDiscriminant p2 p4 c)) := by rfl

private lemma eigenvalueLambda_eq_div (p2 p4 c : ℝ) :
    eigenvalueLambda1 p2 p4 c =
        -(eigenvalueNonSqrtPart p2 p4 c + Real.sqrt (eigenvalueDiscriminant p2 p4 c)) /
          eigenvalueDenomF p2 p4 c ∧
      eigenvalueLambda2 p2 p4 c =
        (-eigenvalueNonSqrtPart p2 p4 c + Real.sqrt (eigenvalueDiscriminant p2 p4 c)) /
          eigenvalueDenomF p2 p4 c := by
  simp only [eigenvalueLambda1_def, eigenvalueLambda2_def]; constructor <;> ring

private lemma continuous_function_update (p : Fin 4 → ℝ) (j : Fin 4) :
    Continuous (fun x : ℝ ↦ Function.update p j x) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp only [Function.update_self]; exact continuous_id'
  · simp only [Function.update_of_ne hkj]; exact continuous_const
private lemma differentiable_update_coord (p : Fin 4 → ℝ) (j k : Fin 4) :
    Differentiable ℝ (fun x ↦ Function.update p j x k) := by
  by_cases hkj : k = j
  · subst hkj; simp only [Function.update_self]; exact fun _ ↦ differentiableAt_id
  · simp only [Function.update_of_ne hkj]; exact differentiable_const _
private lemma differentiable_memoryOneNumerators_update (B C : ℝ) (p : Fin 4 → ℝ) (i j : Fin 4) :
    Differentiable ℝ (fun x ↦ memoryOneNumerators B C (Function.update p j x) i) := by
  have hup := differentiable_update_coord p j
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> {
    simp only [memoryOneNumerators_def, memoryOneBracket13_def, memoryOneBracket2_def,
      memoryOneBracket4_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fun_prop (disch := trivial)
  }
private lemma differentiable_memoryOneDenom_update (p : Fin 4 → ℝ) (j : Fin 4) :
    Differentiable ℝ (fun x ↦ memoryOneDenom (Function.update p j x)) := by
  have hup := differentiable_update_coord p j
  simp only [memoryOneDenom_def, memoryOneDenomFactor1_def, memoryOneDenomFactor2_def]
  fun_prop (disch := trivial)

/-- At any equilibrium `p` (`memoryOneNumerators 1 c p = 0`) with `(payoffDetDen 1 p p).det ≠ 0`,
each Jacobian entry equals the partial derivative of `memoryOneNumerators` divided by
`memoryOneDenom p`. -/
theorem memoryOneJacobian_apply_of_equilibrium {c : ℝ} {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) (hnum0 : memoryOneNumerators 1 c p = 0)
    (i j : Fin 4) :
    memoryOneJacobian c p i j =
      deriv (fun x ↦ memoryOneNumerators 1 c (Function.update p j x) i) (p j) /
        memoryOneDenom p := by
  have hden_ne : memoryOneDenom p ≠ 0 := (payoffDetDen_one_self_det_ne_zero_iff p).mp hdet
  have hcont : Continuous (fun x : ℝ ↦
      memoryOneDenomFactor1 (Function.update p j x) *
        memoryOneDenomFactor2 (Function.update p j x)) := by
    have hup := continuous_function_update p j
    have hc0 : ∀ k, Continuous (fun x ↦ Function.update p j x k) :=
      fun k ↦ (continuous_apply k).comp hup
    simp only [memoryOneDenomFactor1_def, memoryOneDenomFactor2_def]; fun_prop
  have hev_ne : ∀ᶠ x in nhds (p j),
      (payoffDetDen 1 (Function.update p j x) (Function.update p j x)).det ≠ 0 := by
    simp_rw [payoffDetDen_one_self_det]
    exact hcont.continuousAt.eventually_ne
      (by simpa [Function.update_eq_self, ← payoffDetDen_one_self_det] using hdet)
  have hev_eq : (fun x ↦ adaptiveDynamicsField 1 (bcPayoffVector 1 c) (Function.update p j x) i)
      =ᶠ[nhds (p j)]
      fun x ↦ memoryOneNumerators 1 c (Function.update p j x) i /
        memoryOneDenom (Function.update p j x) :=
    hev_ne.mono fun x hx ↦ by
      dsimp only; rw [adaptiveDynamicsField_one_bcPayoffVector 1 c hx, memoryOneExplicitField_apply]
  rw [memoryOneJacobian_apply, hev_eq.deriv_eq]
  have hd_num := (differentiable_memoryOneNumerators_update 1 c p i j (p j)).hasDerivAt
  have hd_den := (differentiable_memoryOneDenom_update p j (p j)).hasDerivAt
  have hquot := hd_num.div hd_den (by simpa [Function.update_eq_self] using hden_ne)
  change deriv ((fun x ↦ memoryOneNumerators 1 c (Function.update p j x) i) /
    fun x ↦ memoryOneDenom (Function.update p j x)) (p j) = _
  rw [hquot.deriv]
  simp only [Function.update_eq_self, congr_fun hnum0 i, Pi.zero_apply, zero_mul, sub_zero]
  rw [sq, mul_div_mul_right _ _ hden_ne]

private def dq1Vec (c : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(p 1 - p 3) * (1 - p 3) - 1 + c * (-2 * p 1 * p 3 + (p 1 - 1) * p 1 + p 3 ^ 2),
    p 0 * (1 - p 3) + (2 * p 1 - p 3) * (p 2 - 1) - p 2 + p 3 + 1 +
      c * (p 3 * (-2 * p 0 + 2 * p 2 + 1) + (2 * p 1 - 1) * (p 0 - p 2) - 1),
    (p 1 - p 3) * (p 1 - 1) + c * (2 * p 1 * p 3 - (p 1 - 1) * p 1 - p 3 ^ 2),
    -(p 0 * (1 - p 3) + p 1 * (p 2 - 1) - p 2 + p 3) + (p 1 - p 3) * (1 - p 0) +
      c * (-2 * p 0 * p 1 + 2 * p 1 * p 2 + p 1 + 1 + 2 * p 3 * (p 0 - p 2 - 1))]
private def dq2Vec (c : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 1 * p 2 + p 3 * (p 2 - 2 * p 0) + c * (2 * p 0 * (p 1 - p 3 - 1) +
      p 2 * (-2 * p 1 + 2 * p 3 + 1)),
    p 2 * (p 0 - p 2) + c * (p 0 ^ 2 - 2 * p 0 * p 2 + p 2 * (p 2 + 1) - 1),
    p 0 * p 1 - 2 * p 1 * p 2 - 1 + p 0 * p 3 +
      c * (p 0 * (-2 * p 1 + 2 * p 3 + 1) + (2 * p 2 + 1) * (p 1 - p 3)),
    p 0 * (p 2 - p 0) + 1 + c * (-p 0 ^ 2 + 2 * p 0 * p 2 - p 2 * (p 2 + 1) + 1)]
private def dq4Vec (c : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * p 0 * p 3 - p 2 * (p 1 + p 3) +
      c * (2 * p 0 * (-p 1 + p 3 + 1) + p 2 * (2 * p 1 - 2 * p 3 - 1)),
    -p 0 * p 2 + p 2 ^ 2 + c * (-p 0 ^ 2 + 2 * p 0 * p 2 - p 2 * (p 2 + 1) + 1),
    -p 0 * (p 1 + p 3) + 2 * p 1 * p 2 + 1 +
      c * (p 0 * (2 * p 1 - 2 * p 3 - 1) - (2 * p 2 + 1) * (p 1 - p 3)),
    (p 0 ^ 2 - 1) - p 0 * p 2 + c * (p 0 ^ 2 - 2 * p 0 * p 2 + p 2 * (p 2 + 1) - 1)]
private def memoryOneJacobianEqNum (c : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    ![p 2 * p 3 * dq1Vec c p j, (1 - p 0) * p 3 * dq2Vec c p j,
      -(p 0 - 1) * p 3 * dq1Vec c p j, (1 - p 0) * (p 1 - 1) * dq4Vec c p j] i

private noncomputable def hasDerivAt_quad_c2 (g : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  (g (x₀ + 1) + g (x₀ - 1) - 2 * g x₀) / 2
private lemma hasDerivAt_quad_fn (g : ℝ → ℝ) {x₀ c₁ : ℝ}
    (h : ∀ x, g x = g x₀ + c₁ * (x - x₀) + hasDerivAt_quad_c2 g x₀ * (x - x₀) ^ 2) :
    HasDerivAt g c₁ x₀ := by
  let c₀ := g x₀; let c₂ := hasDerivAt_quad_c2 g x₀
  rw [funext h]
  have hsub : HasDerivAt (fun x ↦ x - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  have hd : HasDerivAt (fun x ↦ c₀ + c₁ * (x - x₀) + c₂ * (x - x₀) ^ 2)
      (0 + c₁ * 1 + c₂ * (2 * (x₀ - x₀) ^ 1 * 1)) x₀ :=
    ((hasDerivAt_const x₀ c₀).add (hsub.const_mul c₁)).add ((hsub.pow 2).const_mul c₂)
  convert hd using 1; ring
private lemma hasDerivAt_brackets (c : ℝ) (p : Fin 4 → ℝ) (j : Fin 4) :
    HasDerivAt (fun x ↦ memoryOneBracket13 1 c (Function.update p j x)) (dq1Vec c p j) (p j) ∧
      HasDerivAt (fun x ↦ memoryOneBracket2 1 c (Function.update p j x)) (dq2Vec c p j) (p j) ∧
      HasDerivAt (fun x ↦ memoryOneBracket4 1 c (Function.update p j x)) (dq4Vec c p j) (p j) := by
  revert j; refine forall_fin4 ?_ ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> {
      refine hasDerivAt_quad_fn _ fun x ↦ ?_
      simp only [hasDerivAt_quad_c2, update_fin4_0, memoryOneBracket13_def, memoryOneBracket2_def,
        memoryOneBracket4_def]
      dsimp only [dq1Vec, dq2Vec, dq4Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    }
  · refine ⟨?_, ?_, ?_⟩ <;> {
      refine hasDerivAt_quad_fn _ fun x ↦ ?_
      simp only [hasDerivAt_quad_c2, update_fin4_1, memoryOneBracket13_def, memoryOneBracket2_def,
        memoryOneBracket4_def]
      dsimp only [dq1Vec, dq2Vec, dq4Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    }
  · refine ⟨?_, ?_, ?_⟩ <;> {
      refine hasDerivAt_quad_fn _ fun x ↦ ?_
      simp only [hasDerivAt_quad_c2, update_fin4_2, memoryOneBracket13_def, memoryOneBracket2_def,
        memoryOneBracket4_def]
      dsimp only [dq1Vec, dq2Vec, dq4Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    }
  · refine ⟨?_, ?_, ?_⟩ <;> {
      refine hasDerivAt_quad_fn _ fun x ↦ ?_
      simp only [hasDerivAt_quad_c2, update_fin4_3, memoryOneBracket13_def, memoryOneBracket2_def,
        memoryOneBracket4_def]
      dsimp only [dq1Vec, dq2Vec, dq4Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    }

private lemma deriv_mul_of_right_zero {u v : ℝ → ℝ} {x₀ dv : ℝ}
    (hu : DifferentiableAt ℝ u x₀) (hv : HasDerivAt v dv x₀) (hv0 : v x₀ = 0) :
    deriv (fun x ↦ u x * v x) x₀ = u x₀ * dv := by
  have hmul : HasDerivAt (fun x ↦ u x * v x) (deriv u x₀ * v x₀ + u x₀ * dv) x₀ :=
    hu.hasDerivAt.mul hv
  rw [hmul.deriv, hv0, mul_zero, zero_add]

private lemma memoryOneJacobian_eq_smul_eqNum {c : ℝ} {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    memoryOneJacobian c p = (memoryOneDenom p)⁻¹ • memoryOneJacobianEqNum c p := by
  have hnum0 := (memoryOneExplicitField_eq_zero_of_plane one_ne_zero hplane).1
  rcases memoryOneBrackets_eq_zero_of_plane one_ne_zero hplane with ⟨hb13, hb2, hb4⟩
  ext i j
  rw [memoryOneJacobian_apply_of_equilibrium hdet hnum0, Matrix.smul_apply,
    memoryOneJacobianEqNum, Matrix.of_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  rcases hasDerivAt_brackets c p j with ⟨hd13, hd2, hd4⟩
  have hup := fun k ↦ differentiable_update_coord p j k (p j)
  revert i; refine forall_fin4 ?_ ?_ ?_ ?_
  · simp_rw [memoryOneNumerators_def]; dsimp only [Matrix.cons_val_zero]
    simpa [Function.update_eq_self] using
      deriv_mul_of_right_zero ((hup 2).mul (hup 3)) hd13 (by simpa [Function.update_eq_self])
  · simp_rw [memoryOneNumerators_def]; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    simpa [Function.update_eq_self] using deriv_mul_of_right_zero
      (((differentiableAt_const 1).sub (hup 0)).mul (hup 3)) hd2
      (by simpa [Function.update_eq_self])
  · simp_rw [memoryOneNumerators_def]; dsimp only [Matrix.cons_val]
    simpa [Function.update_eq_self] using deriv_mul_of_right_zero
      ((((hup 0).sub (differentiableAt_const 1)).neg).mul (hup 3)) hd13
      (by simpa [Function.update_eq_self])
  · simp_rw [memoryOneNumerators_def]; dsimp only [Matrix.cons_val]
    simpa [Function.update_eq_self] using deriv_mul_of_right_zero
      (((differentiableAt_const 1).sub (hup 0)).mul ((hup 1).sub (differentiableAt_const 1))) hd4
      (by simpa [Function.update_eq_self])

/-- First tangent vector `(1 - c, 1, -c, 0)` spanning the interior equilibrium plane at `B = 1`. -/
def equilibriumTangent1 (c : ℝ) : Fin 4 → ℝ := ![1 - c, 1, -c, 0]
/-- Second tangent vector `(c, 0, 1 + c, 1)` spanning the interior equilibrium plane at `B = 1`. -/
def equilibriumTangent2 (c : ℝ) : Fin 4 → ℝ := ![c, 0, 1 + c, 1]
/-- Definitional expansion of `equilibriumTangent1`. -/
theorem equilibriumTangent1_def (c : ℝ) : equilibriumTangent1 c = ![1 - c, 1, -c, 0] := by rfl
/-- Definitional expansion of `equilibriumTangent2`. -/
theorem equilibriumTangent2_def (c : ℝ) : equilibriumTangent2 c = ![c, 0, 1 + c, 1] := by rfl
/-- Linear independence of `equilibriumTangent1 c` and `equilibriumTangent2 c` for every `c : ℝ`. -/
theorem linearIndependent_equilibriumTangents (c : ℝ) :
    LinearIndependent ℝ ![equilibriumTangent1 c, equilibriumTangent2 c] := by
  rw [Fintype.linearIndependent_iff]; intro a ha k
  have h1 : a 0 = 0 := by
    simpa [Fin.sum_univ_two, equilibriumTangent1, equilibriumTangent2] using congr_fun ha 1
  have h3 : a 1 = 0 := by
    simpa [Fin.sum_univ_two, equilibriumTangent1, equilibriumTangent2] using congr_fun ha 3
  fin_cases k <;> assumption

/-- On `IsInteriorEquilibriumPlane 1 c`, `equilibriumTangent1 c` lies in `ker(memoryOneJacobian)`.
-/
theorem memoryOneJacobian_mulVec_tangent1 {c : ℝ} {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    memoryOneJacobian c p *ᵥ equilibriumTangent1 c = 0 := by
  rw [memoryOneJacobian_eq_smul_eqNum hdet hplane, Matrix.smul_mulVec]
  rw [isInteriorEquilibriumPlane_def] at hplane
  rcases hplane with ⟨hp0, hp2⟩; rw [div_one] at hp0 hp2
  suffices memoryOneJacobianEqNum c p *ᵥ equilibriumTangent1 c = 0 by rw [this, smul_zero]
  funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> {
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
    dsimp only [memoryOneJacobianEqNum, dq1Vec, dq2Vec, dq4Vec, equilibriumTangent1,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp0, hp2]; ring
  }

/-- On `IsInteriorEquilibriumPlane 1 c`, `equilibriumTangent2 c` lies in `ker(memoryOneJacobian)`.
-/
theorem memoryOneJacobian_mulVec_tangent2 {c : ℝ} {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    memoryOneJacobian c p *ᵥ equilibriumTangent2 c = 0 := by
  rw [memoryOneJacobian_eq_smul_eqNum hdet hplane, Matrix.smul_mulVec]
  rw [isInteriorEquilibriumPlane_def] at hplane
  rcases hplane with ⟨hp0, hp2⟩; rw [div_one] at hp0 hp2
  suffices memoryOneJacobianEqNum c p *ᵥ equilibriumTangent2 c = 0 by rw [this, smul_zero]
  funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;> {
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply]
    dsimp only [memoryOneJacobianEqNum, dq1Vec, dq2Vec, dq4Vec, equilibriumTangent2,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp0, hp2]; ring
  }

/-- On `IsInteriorEquilibriumPlane 1 c p`, `eigenvalueDenomF (p 1) (p 3) c = 2 * memoryOneDenom p`.
-/
theorem eigenvalueDenomF_eq_two_mul_denom {c : ℝ} {p : Fin 4 → ℝ}
    (hplane : IsInteriorEquilibriumPlane 1 c p) :
    eigenvalueDenomF (p 1) (p 3) c = 2 * memoryOneDenom p := by
  rw [isInteriorEquilibriumPlane_def] at hplane
  rcases hplane with ⟨hp0, hp2⟩; rw [div_one] at hp0 hp2
  simp only [eigenvalueDenomF_def, memoryOneDenom_def, memoryOneDenomFactor1_def,
    memoryOneDenomFactor2_def, hp0, hp2]
  ring

/-- Strict negativity of `eigenvalueDenomF p2 p4 c` whenever `p2, p4, c ∈ (0, 1)`. -/
theorem eigenvalueDenomF_neg {p2 p4 c : ℝ} (hp2 : p2 ∈ Set.Ioo (0 : ℝ) 1)
    (hp4 : p4 ∈ Set.Ioo (0 : ℝ) 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    eigenvalueDenomF p2 p4 c < 0 := by
  rcases hp2 with ⟨hp2_0, hp2_1⟩; rcases hp4 with ⟨hp4_0, hp4_1⟩; rcases hc with ⟨hc_0, hc_1⟩
  rw [eigenvalueDenomF_def]
  have h1 : 0 < 2 * (c - 1) ^ 2 * (c + 1) :=
    mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero (by linarith))) (by linarith)
  have h2 : (p2 - p4 - 1) ^ 5 < 0 := Odd.pow_neg (by decide) (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) (by linarith)

private lemma eigenvalueDiscriminant_eq_sq_add (p2 p4 c : ℝ) :
    eigenvalueDiscriminant p2 p4 c =
      (-eigenvalueNonSqrtPart p2 p4 c) ^ 2 +
        8 * c * (1 - c ^ 2) * p4 * (p2 - p4 + 1) * (-p2 + p4 + 1) ^ 2 *
          (1 - ((1 - c) * p2 + c * (p4 + 1))) *
          (c * ((1 - p2) ^ 2 - p4 ^ 2) + 2 * (1 - p2) * p4) := by
  simp only [eigenvalueDiscriminant_def, eigenvalueNonSqrtPart_def]; ring

private lemma interior_discriminant_prod_pos {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {p : Fin 4 → ℝ} (hp : IsStrictlyStochastic 1 p) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    0 < 8 * c * (1 - c ^ 2) * p 3 * (p 1 - p 3 + 1) * (-p 1 + p 3 + 1) ^ 2 *
      (1 - ((1 - c) * p 1 + c * (p 3 + 1))) *
      (c * ((1 - p 1) ^ 2 - p 3 ^ 2) + 2 * (1 - p 1) * p 3) := by
  rcases hc with ⟨hc0, hc1⟩
  have hp_b := hp; rw [isStrictlyStochastic_iff] at hp_b
  have hp0 := hp_b 0; have hp1 := hp_b 1; have hp3 := hp_b 3
  rw [isInteriorEquilibriumPlane_def] at hplane
  have hp0_eq : p 0 = (1 - c) * p 1 + c * (p 3 + 1) := by simpa [div_one] using hplane.1
  let u := 1 - p 1; let v := p 3
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := hp3.1
  have hc_uv : c * (u + v) < u := by
    have : 1 - p 0 = (1 - c) * u - c * v := by rw [hp0_eq]; dsimp [u, v]; ring
    linarith [hp0.2]
  have hquad : 0 < c * (u ^ 2 - v ^ 2) + 2 * u * v := by
    rcases le_or_gt v u with hvu | huv
    · nlinarith [mul_nonneg hc0.le (show 0 ≤ u ^ 2 - v ^ 2 by nlinarith)]
    · have hlt : c * (v ^ 2 - u ^ 2) < u * (v - u) := by
        calc c * (v ^ 2 - u ^ 2) = (c * (u + v)) * (v - u) := by ring
          _ < u * (v - u) := mul_lt_mul_of_pos_right hc_uv (by linarith)
      nlinarith
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  have hf1 : 0 < p 1 - p 3 + 1 := by linarith
  have hf2 : 0 < (-p 1 + p 3 + 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hf3 : 0 < 1 - p 0 := by linarith
  have hf4 : 0 < p 3 := hp3.1
  rw [← hp0_eq]
  change 0 < 8 * c * (1 - c ^ 2) * p 3 * (p 1 - p 3 + 1) * (-p 1 + p 3 + 1) ^ 2 * (1 - p 0) *
    (c * (u ^ 2 - v ^ 2) + 2 * u * v)
  positivity

/-- Strict positivity of `eigenvalueDiscriminant (p 1) (p 3) c` on `IsInteriorEquilibriumPlane 1 c`
for strictly stochastic `p ∈ (0, 1)^4` and `c ∈ (0, 1)`. -/
theorem eigenvalueDiscriminant_pos {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    0 < eigenvalueDiscriminant (p 1) (p 3) c := by
  rw [eigenvalueDiscriminant_eq_sq_add]
  linarith [sq_nonneg (-eigenvalueNonSqrtPart (p 1) (p 3) c),
    interior_discriminant_prod_pos hc hp hplane]

private lemma abs_eigenvalueNonSqrtPart_lt_sqrt_disc {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {p : Fin 4 → ℝ} (hp : IsStrictlyStochastic 1 p) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    |eigenvalueNonSqrtPart (p 1) (p 3) c| < Real.sqrt (eigenvalueDiscriminant (p 1) (p 3) c) := by
  rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [eigenvalueDiscriminant_eq_sq_add]; linarith [interior_discriminant_prod_pos hc hp hplane]

/-- Every strictly stochastic equilibrium `p ∈ (0, 1)^4` on `IsInteriorEquilibriumPlane 1 c`
(`c ∈ (0, 1)`) has `\lambda_1(p_2, p_4, c) > 0` (excluding sinks). -/
theorem eigenvalueLambda1_pos {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    0 < eigenvalueLambda1 (p 1) (p 3) c := by
  have hp_b := hp; rw [isStrictlyStochastic_iff] at hp_b
  rw [(eigenvalueLambda_eq_div (p 1) (p 3) c).1]
  refine div_pos_of_neg_of_neg ?_ (eigenvalueDenomF_neg (hp_b 1) (hp_b 3) hc)
  linarith [abs_eigenvalueNonSqrtPart_lt_sqrt_disc hc hp hplane,
    neg_abs_le (eigenvalueNonSqrtPart (p 1) (p 3) c)]

/-- Every strictly stochastic equilibrium `p ∈ (0, 1)^4` on `IsInteriorEquilibriumPlane 1 c`
(`c ∈ (0, 1)`) has `\lambda_2(p_2, p_4, c) < 0` (every interior equilibrium in `(0, 1)^4` is a
degenerate saddle). -/
theorem eigenvalueLambda2_neg {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    eigenvalueLambda2 (p 1) (p 3) c < 0 := by
  have hp_b := hp; rw [isStrictlyStochastic_iff] at hp_b
  rw [(eigenvalueLambda_eq_div (p 1) (p 3) c).2]
  refine div_neg_of_pos_of_neg ?_ (eigenvalueDenomF_neg (hp_b 1) (hp_b 3) hc)
  linarith [abs_eigenvalueNonSqrtPart_lt_sqrt_disc hc hp hplane,
    le_abs_self (eigenvalueNonSqrtPart (p 1) (p 3) c)]

private def jacobianBasis (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 - c, c, 1, 0], ![1, 0, 0, 0], ![-c, 1 + c, 0, 1], ![0, 1, 0, 0]]
private def jacobianBasisInv (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 1], ![1, c - 1, 0, -c], ![0, c, 1, -(1 + c)]]
private lemma jacobianBasis_mul_inv (c : ℝ) : jacobianBasis c * jacobianBasisInv c = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [jacobianBasis, jacobianBasisInv, Matrix.mul_apply, Fin.sum_univ_four]
private lemma jacobianBasis_det (c : ℝ) : (jacobianBasis c).det = -1 := by
  rw [det_fin_four]
  simp only [jacobianBasis, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring
private lemma charpoly_conj_jacobianBasis (c : ℝ) (J : Matrix (Fin 4) (Fin 4) ℝ) :
    J.charpoly = (jacobianBasisInv c * J * jacobianBasis c).charpoly := by
  let P := jacobianBasis c; let M := jacobianBasisInv c * J * P
  have hrel : J * P = P * M := by
    dsimp [P, M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, jacobianBasis_mul_inv, Matrix.one_mul]
  have hdet := congrArg Matrix.det (Matrix.charmatrix_mul_map_C_of_mul_eq_mul hrel)
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hPdet : (P.map Polynomial.C).det = -1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, jacobianBasis_det, map_neg, map_one]
  change (Matrix.charmatrix J).det = (Matrix.charmatrix M).det
  rw [hPdet] at hdet; linear_combination -hdet
private lemma charpoly_of_first_two_cols_zero (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hc0 : ∀ i, M i 0 = 0) (hc1 : ∀ i, M i 1 = 0) :
    M.charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X ^ 2 - Polynomial.C (M 2 2 + M 3 3) * Polynomial.X +
          Polynomial.C (M 2 2 * M 3 3 - M 2 3 * M 3 2)) := by
  change (Matrix.charmatrix M).det = _
  rw [det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, hc0, hc1,
    map_zero, sub_zero, map_add, map_sub, map_mul]
  ring

private lemma memoryOneJacobianEqNum_conj_entries (c : ℝ) (p : Fin 4 → ℝ) :
    let M := jacobianBasisInv c * memoryOneJacobianEqNum c p * jacobianBasis c
    let A := memoryOneJacobianEqNum c p
    M 2 2 = A 0 0 + (c - 1) * A 1 0 - c * A 3 0 ∧
      M 2 3 = A 0 2 + (c - 1) * A 1 2 - c * A 3 2 ∧
      M 3 2 = c * A 1 0 + A 2 0 - (1 + c) * A 3 0 ∧
      M 3 3 = c * A 1 2 + A 2 2 - (1 + c) * A 3 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    dsimp only [jacobianBasisInv, jacobianBasis, Matrix.of_apply]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  }

/-- Characteristic polynomial of `memoryOneJacobian c p` at any strictly stochastic equilibrium
`p ∈ (0, 1)^4` on `IsInteriorEquilibriumPlane 1 c` (`c ∈ (0, 1)`): two eigenvalues are `0` and
the remaining two are `eigenvalueLambda1 (p 1) (p 3) c` and `eigenvalueLambda2 (p 1) (p 3) c`. -/
theorem memoryOneJacobian_charpoly {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) (hplane : IsInteriorEquilibriumPlane 1 c p) :
    (memoryOneJacobian c p).charpoly =
      Polynomial.X ^ 2 *
        (Polynomial.X - Polynomial.C (eigenvalueLambda1 (p 1) (p 3) c)) *
        (Polynomial.X - Polynomial.C (eigenvalueLambda2 (p 1) (p 3) c)) := by
  have hdet : (payoffDetDen 1 p p).det ≠ 0 := payoffDetDen_det_ne_zero Nat.one_pos hp hp
  have hden_ne : memoryOneDenom p ≠ 0 := memoryOneDenom_ne_zero hp
  have hF_eq : eigenvalueDenomF (p 1) (p 3) c = 2 * memoryOneDenom p :=
    eigenvalueDenomF_eq_two_mul_denom hplane
  let J := memoryOneJacobian c p
  let M := jacobianBasisInv c * J * jacobianBasis c
  let M_num := jacobianBasisInv c * memoryOneJacobianEqNum c p * jacobianBasis c
  have hM_smul : M = (memoryOneDenom p)⁻¹ • M_num := by
    dsimp [M, J, M_num]
    rw [memoryOneJacobian_eq_smul_eqNum hdet hplane, Matrix.mul_smul, Matrix.smul_mul]
  have hJP0 : ∀ i, (J * jacobianBasis c) i 0 = 0 := fun i ↦ by
    simpa [J, jacobianBasis, equilibriumTangent1, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] using congr_fun (memoryOneJacobian_mulVec_tangent1 hdet hplane) i
  have hJP1 : ∀ i, (J * jacobianBasis c) i 1 = 0 := fun i ↦ by
    simpa [J, jacobianBasis, equilibriumTangent2, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] using congr_fun (memoryOneJacobian_mulVec_tangent2 hdet hplane) i
  have hM0 : ∀ i, M i 0 = 0 := fun i ↦ by
    dsimp [M]; rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, hJP0]
  have hM1 : ∀ i, M i 1 = 0 := fun i ↦ by
    dsimp [M]; rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, hJP1]
  have hdisc_nonneg : 0 ≤ eigenvalueDiscriminant (p 1) (p 3) c :=
    (eigenvalueDiscriminant_pos hc hp hplane).le
  rcases eigenvalueLambda_eq_div (p 1) (p 3) c with ⟨hL1, hL2⟩
  rcases memoryOneJacobianEqNum_conj_entries c p with ⟨hM22, hM23, hM32, hM33⟩
  have htr_poly : M_num 2 2 + M_num 3 3 = -eigenvalueNonSqrtPart (p 1) (p 3) c := by
    rw [isInteriorEquilibriumPlane_def] at hplane
    rcases hplane with ⟨hp0, hp2⟩; rw [div_one] at hp0 hp2
    dsimp only [M_num]; rw [hM22, hM33, eigenvalueNonSqrtPart_def]
    dsimp only [memoryOneJacobianEqNum, dq1Vec, dq2Vec, dq4Vec, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp0, hp2]; ring
  have hdet_poly : M_num 2 2 * M_num 3 3 - M_num 2 3 * M_num 3 2 =
      ((eigenvalueNonSqrtPart (p 1) (p 3) c) ^ 2 - eigenvalueDiscriminant (p 1) (p 3) c) / 4 := by
    rw [isInteriorEquilibriumPlane_def] at hplane
    rcases hplane with ⟨hp0, hp2⟩; rw [div_one] at hp0 hp2
    dsimp only [M_num]; rw [hM22, hM23, hM32, hM33, eigenvalueNonSqrtPart_def,
      eigenvalueDiscriminant_def]
    dsimp only [memoryOneJacobianEqNum, dq1Vec, dq2Vec, dq4Vec, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp0, hp2]; ring
  have hsum : M 2 2 + M 3 3 =
      eigenvalueLambda1 (p 1) (p 3) c + eigenvalueLambda2 (p 1) (p 3) c := by
    rw [hM_smul, hL1, hL2, hF_eq]; simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← mul_add, htr_poly]; field_simp [hden_ne]; ring
  have hprod : M 2 2 * M 3 3 - M 2 3 * M 3 2 =
      eigenvalueLambda1 (p 1) (p 3) c * eigenvalueLambda2 (p 1) (p 3) c := by
    rw [hM_smul, hL1, hL2, hF_eq]; simp only [Matrix.smul_apply, smul_eq_mul]
    have hnum_prod :
        -(eigenvalueNonSqrtPart (p 1) (p 3) c + Real.sqrt (eigenvalueDiscriminant (p 1) (p 3) c)) *
          (-eigenvalueNonSqrtPart (p 1) (p 3) c +
            Real.sqrt (eigenvalueDiscriminant (p 1) (p 3) c)) =
        (eigenvalueNonSqrtPart (p 1) (p 3) c) ^ 2 - eigenvalueDiscriminant (p 1) (p 3) c := by
      calc -(eigenvalueNonSqrtPart (p 1) (p 3) c +
                Real.sqrt (eigenvalueDiscriminant (p 1) (p 3) c)) *
              (-eigenvalueNonSqrtPart (p 1) (p 3) c +
                Real.sqrt (eigenvalueDiscriminant (p 1) (p 3) c))
          = (eigenvalueNonSqrtPart (p 1) (p 3) c) ^ 2 -
              (Real.sqrt (eigenvalueDiscriminant (p 1) (p 3) c)) ^ 2 := by ring
        _ = (eigenvalueNonSqrtPart (p 1) (p 3) c) ^ 2 - eigenvalueDiscriminant (p 1) (p 3) c := by
            rw [Real.sq_sqrt hdisc_nonneg]
    rw [div_mul_div_comm, hnum_prod,
      show (memoryOneDenom p)⁻¹ * M_num 2 2 * ((memoryOneDenom p)⁻¹ * M_num 3 3) -
          (memoryOneDenom p)⁻¹ * M_num 2 3 * ((memoryOneDenom p)⁻¹ * M_num 3 2) =
        (memoryOneDenom p)⁻¹ ^ 2 * (M_num 2 2 * M_num 3 3 - M_num 2 3 * M_num 3 2) by ring,
      hdet_poly]
    field_simp [hden_ne]; ring
  rw [charpoly_conj_jacobianBasis c J, charpoly_of_first_two_cols_zero M hM0 hM1, hsum, hprod]
  simp only [map_add, map_mul]; ring

/-- On `(p_2, p_4, c) ∈ (0, 1)^3`, `(49/50, 1/50, 49/50)` has `p_1 > 1` and `\lambda_1 > 0,
\lambda_2 > 0` (a degenerate source outside `[0, 1]^4`). -/
theorem eigenvalues_pos_at_extended_witness :
    let p2 : ℝ := 49 / 50; let p4 : ℝ := 1 / 50; let c : ℝ := 49 / 50
    p2 ∈ Set.Ioo (0 : ℝ) 1 ∧ p4 ∈ Set.Ioo (0 : ℝ) 1 ∧ c ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 < (1 - c) * p2 + c * (p4 + 1) ∧ 0 < eigenvalueDiscriminant p2 p4 c ∧
      0 < eigenvalueLambda1 p2 p4 c ∧ 0 < eigenvalueLambda2 p2 p4 c := by
  let p2 : ℝ := 49 / 50; let p4 : ℝ := 1 / 50; let c : ℝ := 49 / 50
  have hdisc : 0 < eigenvalueDiscriminant p2 p4 c := by
    rw [eigenvalueDiscriminant_def]; dsimp [p2, p4, c]; norm_num
  have hpartA : 0 < eigenvalueNonSqrtPart p2 p4 c := by
    rw [eigenvalueNonSqrtPart_def]; dsimp [p2, p4, c]; norm_num
  have hF : eigenvalueDenomF p2 p4 c < 0 := by
    rw [eigenvalueDenomF_def]; dsimp [p2, p4, c]; norm_num
  have hsq : eigenvalueDiscriminant p2 p4 c < (eigenvalueNonSqrtPart p2 p4 c) ^ 2 := by
    rw [eigenvalueDiscriminant_def, eigenvalueNonSqrtPart_def]; dsimp [p2, p4, c]; norm_num
  have hsqrt_lt : Real.sqrt (eigenvalueDiscriminant p2 p4 c) < eigenvalueNonSqrtPart p2 p4 c :=
    (Real.sqrt_lt_sqrt hdisc.le hsq).trans_eq (Real.sqrt_sq hpartA.le)
  have hsqrt_pos : 0 < Real.sqrt (eigenvalueDiscriminant p2 p4 c) := Real.sqrt_pos.mpr hdisc
  rcases eigenvalueLambda_eq_div p2 p4 c with ⟨hL1, hL2⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, hdisc, ?_, ?_⟩
  · rw [hL1]; exact div_pos_of_neg_of_neg (by linarith) hF
  · rw [hL2]; exact div_pos_of_neg_of_neg (by linarith) hF

/-! ### Universal invariants `F_1, F_2`, toric level sets, and global boundedness -/
/-- First quadratic invariant `F_1(p) = (p_1 - 1)^2 + p_3^2` of memory-one adaptive dynamics. -/
def invariantF1 (p : Fin 4 → ℝ) : ℝ := (p 0 - 1) ^ 2 + (p 2) ^ 2
/-- Second quadratic invariant `F_2(p) = (p_2 - 1)^2 + p_4^2` of memory-one adaptive dynamics. -/
def invariantF2 (p : Fin 4 → ℝ) : ℝ := (p 1 - 1) ^ 2 + (p 3) ^ 2
/-- Definitional expansion of `invariantF1`. -/
theorem invariantF1_def (p : Fin 4 → ℝ) : invariantF1 p = (p 0 - 1) ^ 2 + (p 2) ^ 2 := by rfl
/-- Definitional expansion of `invariantF2`. -/
theorem invariantF2_def (p : Fin 4 → ℝ) : invariantF2 p = (p 1 - 1) ^ 2 + (p 3) ^ 2 := by rfl
private lemma reducedFieldNum_02_zero (f p : Fin 4 → ℝ) :
    2 * (p 0 - 1) * reducedFieldNum f p 0 + 2 * p 2 * reducedFieldNum f p 2 = 0 := by
  simp only [reducedFieldNum_def, update_fin4_0, update_fin4_2, det_fin_four,
    memoryOneReducedDetMat_def, Matrix.of_apply, Pi.one_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring
private lemma reducedFieldNum_13_zero (f p : Fin 4 → ℝ) :
    2 * (p 1 - 1) * reducedFieldNum f p 1 + 2 * p 3 * reducedFieldNum f p 3 = 0 := by
  simp only [reducedFieldNum_def, update_fin4_1, update_fin4_3, det_fin_four,
    memoryOneReducedDetMat_def, Matrix.of_apply, Pi.one_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring
/-- Orthogonality `\langle \nabla F_1(p), \dot{p} \rangle = 0` for arbitrary `f : Fin 4 → ℝ`
whenever `(payoffDetDen 1 p p).det ≠ 0`. -/
theorem invariantF1_ortho_general (f : Fin 4 → ℝ) {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) :
    2 * (p 0 - 1) * adaptiveDynamicsField 1 f p 0 +
      2 * p 2 * adaptiveDynamicsField 1 f p 2 = 0 := by
  rw [adaptiveDynamicsField_one_eq_reduced f hdet 0, adaptiveDynamicsField_one_eq_reduced f hdet 2]
  calc 2 * (p 0 - 1) * (reducedFieldNum f p 0 / (memoryOneReducedDetMat p p 1).det ^ 2) +
        2 * p 2 * (reducedFieldNum f p 2 / (memoryOneReducedDetMat p p 1).det ^ 2)
      = (2 * (p 0 - 1) * reducedFieldNum f p 0 + 2 * p 2 * reducedFieldNum f p 2) /
          (memoryOneReducedDetMat p p 1).det ^ 2 := by ring
    _ = 0 := by rw [reducedFieldNum_02_zero, zero_div]
/-- Orthogonality `\langle \nabla F_2(p), \dot{p} \rangle = 0` for arbitrary `f : Fin 4 → ℝ`
whenever `(payoffDetDen 1 p p).det ≠ 0`. -/
theorem invariantF2_ortho_general (f : Fin 4 → ℝ) {p : Fin 4 → ℝ}
    (hdet : (payoffDetDen 1 p p).det ≠ 0) :
    2 * (p 1 - 1) * adaptiveDynamicsField 1 f p 1 +
      2 * p 3 * adaptiveDynamicsField 1 f p 3 = 0 := by
  rw [adaptiveDynamicsField_one_eq_reduced f hdet 1, adaptiveDynamicsField_one_eq_reduced f hdet 3]
  calc 2 * (p 1 - 1) * (reducedFieldNum f p 1 / (memoryOneReducedDetMat p p 1).det ^ 2) +
        2 * p 3 * (reducedFieldNum f p 3 / (memoryOneReducedDetMat p p 1).det ^ 2)
      = (2 * (p 1 - 1) * reducedFieldNum f p 1 + 2 * p 3 * reducedFieldNum f p 3) /
          (memoryOneReducedDetMat p p 1).det ^ 2 := by ring
    _ = 0 := by rw [reducedFieldNum_13_zero, zero_div]
/-- Orthogonality `\langle \nabla F_1(p), \dot{p} \rangle = 0` on strictly stochastic strategies. -/
theorem invariantF1_ortho_of_strictlyStochastic (f : Fin 4 → ℝ) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) :
    2 * (p 0 - 1) * adaptiveDynamicsField 1 f p 0 +
      2 * p 2 * adaptiveDynamicsField 1 f p 2 = 0 :=
  invariantF1_ortho_general f (payoffDetDen_det_ne_zero Nat.one_pos hp hp)
/-- Orthogonality `\langle \nabla F_2(p), \dot{p} \rangle = 0` on strictly stochastic strategies. -/
theorem invariantF2_ortho_of_strictlyStochastic (f : Fin 4 → ℝ) {p : Fin 4 → ℝ}
    (hp : IsStrictlyStochastic 1 p) :
    2 * (p 1 - 1) * adaptiveDynamicsField 1 f p 1 +
      2 * p 3 * adaptiveDynamicsField 1 f p 3 = 0 :=
  invariantF2_ortho_general f (payoffDetDen_det_ne_zero Nat.one_pos hp hp)
/-- Zero time derivative of `invariantF1 ∘ γ` within `s` along any adaptive trajectory. -/
theorem hasDerivWithinAt_invariantF1_along_trajectory {f : Fin 4 → ℝ} {s : Set ℝ}
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsAdaptiveTrajectoryOn 1 f s γ) {t : ℝ} (ht : t ∈ s)
    (hdet : (payoffDetDen 1 (γ t) (γ t)).det ≠ 0) :
    HasDerivWithinAt (fun τ ↦ invariantF1 (γ τ)) 0 s t := by
  rw [isAdaptiveTrajectoryOn_def] at hγ
  convert (((hγ t ht 0).sub_const 1).pow 2).add ((hγ t ht 2).pow 2) using 1
  · rfl
  · have hortho := invariantF1_ortho_general f hdet
    ring_nf at hortho ⊢
    exact hortho.symm
/-- Zero time derivative of `invariantF2 ∘ γ` within `s` along any adaptive trajectory. -/
theorem hasDerivWithinAt_invariantF2_along_trajectory {f : Fin 4 → ℝ} {s : Set ℝ}
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsAdaptiveTrajectoryOn 1 f s γ) {t : ℝ} (ht : t ∈ s)
    (hdet : (payoffDetDen 1 (γ t) (γ t)).det ≠ 0) :
    HasDerivWithinAt (fun τ ↦ invariantF2 (γ τ)) 0 s t := by
  rw [isAdaptiveTrajectoryOn_def] at hγ
  convert (((hγ t ht 1).sub_const 1).pow 2).add ((hγ t ht 3).pow 2) using 1
  · rfl
  · have hortho := invariantF2_ortho_general f hdet
    ring_nf at hortho ⊢
    exact hortho.symm
/-- Conservation of `invariantF1` along any memory-one adaptive trajectory on a convex domain `s`.
-/
theorem invariantF1_const_along_trajectory {f : Fin 4 → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsAdaptiveTrajectoryOn 1 f s γ)
    (hdet : ∀ t ∈ s, (payoffDetDen 1 (γ t) (γ t)).det ≠ 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : invariantF1 (γ t₁) = invariantF1 (γ t₂) := by
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht ↦ hasDerivWithinAt_invariantF1_along_trajectory hγ ht (hdet t ht))
    (fun _ _ ↦ by simp) ht₂ ht₁
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
/-- Conservation of `invariantF2` along any memory-one adaptive trajectory on a convex domain `s`.
-/
theorem invariantF2_const_along_trajectory {f : Fin 4 → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsAdaptiveTrajectoryOn 1 f s γ)
    (hdet : ∀ t ∈ s, (payoffDetDen 1 (γ t) (γ t)).det ≠ 0) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : invariantF2 (γ t₁) = invariantF2 (γ t₂) := by
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht ↦ hasDerivWithinAt_invariantF2_along_trajectory hγ ht (hdet t ht))
    (fun _ _ ↦ by simp) ht₂ ht₁
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
/-- Joint level set `{p ∈ ℝ^4 | F_1(p) = C_1 ∧ F_2(p) = C_2}` of the memory-one invariants. -/
def invariantLevelSet (C1 C2 : ℝ) : Set (Fin 4 → ℝ) :=
  {p | invariantF1 p = C1 ∧ invariantF2 p = C2}
/-- Definitional expansion of `invariantLevelSet`. -/
theorem invariantLevelSet_def (C1 C2 : ℝ) :
    invariantLevelSet C1 C2 = {p | invariantF1 p = C1 ∧ invariantF2 p = C2} := by rfl
/-- Membership characterization for `invariantLevelSet C1 C2`. -/
@[simp, grind =] theorem mem_invariantLevelSet_iff (C1 C2 : ℝ) (p : Fin 4 → ℝ) :
    p ∈ invariantLevelSet C1 C2 ↔ invariantF1 p = C1 ∧ invariantF2 p = C2 := by rfl
/-- Forward invariance of `invariantLevelSet C1 C2` along trajectories on convex time domains. -/
theorem trajectory_mem_invariantLevelSet {f : Fin 4 → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsAdaptiveTrajectoryOn 1 f s γ)
    (hdet : ∀ t ∈ s, (payoffDetDen 1 (γ t) (γ t)).det ≠ 0) {C1 C2 t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hinit : γ t₀ ∈ invariantLevelSet C1 C2) {t : ℝ} (ht : t ∈ s) :
    γ t ∈ invariantLevelSet C1 C2 :=
  ⟨(invariantF1_const_along_trajectory hs hγ hdet ht ht₀).trans hinit.1,
   (invariantF2_const_along_trajectory hs hγ hdet ht ht₀).trans hinit.2⟩
private noncomputable def circleCoord (r x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x / r, y / r]
private lemma continuous_circleCoord (r : ℝ) :
    Continuous (fun xy : ℝ × ℝ ↦ circleCoord r xy.1 xy.2) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi ?_)
  exact forall_fin2 (continuous_fst.div_const r) (continuous_snd.div_const r)
private lemma circleCoord_mem_sphere {C x y : ℝ} (hC : 0 < C) (heq : x ^ 2 + y ^ 2 = C) :
    circleCoord (Real.sqrt C) x y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← Real.sqrt_one, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hC.le, heq, div_self hC.ne']
private lemma sphere_fin2_sq_add_sq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
  have h : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hsq : ‖u.1‖ ^ 2 = 1 := by rw [h, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
/-- Explicit homeomorphism between any positive joint level set `invariantLevelSet C1 C2`
(`0 < C1`, `0 < C2`) and the two-dimensional torus `S^1 × S^1`. -/
noncomputable def invariantLevelSetHomeomorphTorus {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) :
    invariantLevelSet C1 C2 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun p :=
    (⟨circleCoord (Real.sqrt C1) (p.1 0 - 1) (p.1 2), circleCoord_mem_sphere hC1 p.2.1⟩,
     ⟨circleCoord (Real.sqrt C2) (p.1 1 - 1) (p.1 3), circleCoord_mem_sphere hC2 p.2.2⟩)
  invFun uv :=
    ⟨![1 + Real.sqrt C1 * uv.1.1 0, 1 + Real.sqrt C2 * uv.2.1 0,
       Real.sqrt C1 * uv.1.1 1, Real.sqrt C2 * uv.2.1 1], by
      rw [mem_invariantLevelSet_iff, invariantF1_def, invariantF2_def]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨?_, ?_⟩
      · calc (1 + Real.sqrt C1 * uv.1.1 0 - 1) ^ 2 + (Real.sqrt C1 * uv.1.1 1) ^ 2
            = (Real.sqrt C1) ^ 2 * (uv.1.1 0 ^ 2 + uv.1.1 1 ^ 2) := by ring
          _ = C1 := by rw [Real.sq_sqrt hC1.le, sphere_fin2_sq_add_sq uv.1, mul_one]
      · calc (1 + Real.sqrt C2 * uv.2.1 0 - 1) ^ 2 + (Real.sqrt C2 * uv.2.1 1) ^ 2
            = (Real.sqrt C2) ^ 2 * (uv.2.1 0 ^ 2 + uv.2.1 1 ^ 2) := by ring
          _ = C2 := by rw [Real.sq_sqrt hC2.le, sphere_fin2_sq_add_sq uv.2, mul_one]⟩
  left_inv p := by
    have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
    have hr2 : Real.sqrt C2 ≠ 0 := (Real.sqrt_pos.mpr hC2).ne'
    ext i; revert i
    refine forall_fin4 ?_ ?_ ?_ ?_
    · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Matrix.cons_val_zero]; field_simp [hr1]; ring
    · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hr2]; ring
    · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Matrix.cons_val, Matrix.cons_val_one]; field_simp [hr1]
    · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
        Matrix.cons_val, Matrix.cons_val_one]; field_simp [hr2]
  right_inv uv := by
    have hr1 : Real.sqrt C1 ≠ 0 := (Real.sqrt_pos.mpr hC1).ne'
    have hr2 : Real.sqrt C2 ≠ 0 := (Real.sqrt_pos.mpr hC2).ne'
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext k; revert k; refine forall_fin2 ?_ ?_
      · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val]; field_simp [hr1]; ring
      · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hr1]
    · ext k; revert k; refine forall_fin2 ?_ ?_
      · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hr2]; ring
      · simp only [circleCoord, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hr2]
  continuous_toFun := by
    have hp0 : Continuous (fun p : invariantLevelSet C1 C2 ↦ p.1 0 - 1) :=
      ((continuous_apply 0).comp continuous_subtype_val).sub continuous_const
    have hp2 : Continuous (fun p : invariantLevelSet C1 C2 ↦ p.1 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    have hp1 : Continuous (fun p : invariantLevelSet C1 C2 ↦ p.1 1 - 1) :=
      ((continuous_apply 1).comp continuous_subtype_val).sub continuous_const
    have hp3 : Continuous (fun p : invariantLevelSet C1 C2 ↦ p.1 3) :=
      (continuous_apply 3).comp continuous_subtype_val
    exact Continuous.prodMk
      (((continuous_circleCoord (Real.sqrt C1)).comp (hp0.prodMk hp2)).subtype_mk _)
      (((continuous_circleCoord (Real.sqrt C2)).comp (hp1.prodMk hp3)).subtype_mk _)
  continuous_invFun := by
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let c0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    let c1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hu0 : Continuous (fun uv : S × S ↦ uv.1.1 0) :=
      c0.comp (continuous_subtype_val.comp continuous_fst)
    have hu1 : Continuous (fun uv : S × S ↦ uv.1.1 1) :=
      c1.comp (continuous_subtype_val.comp continuous_fst)
    have hv0 : Continuous (fun uv : S × S ↦ uv.2.1 0) :=
      c0.comp (continuous_subtype_val.comp continuous_snd)
    have hv1 : Continuous (fun uv : S × S ↦ uv.2.1 1) :=
      c1.comp (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk (continuous_pi (forall_fin4
      (continuous_const.add (continuous_const.mul hu0))
      (continuous_const.add (continuous_const.mul hv0))
      (continuous_const.mul hu1) (continuous_const.mul hv1))) _

/-- Every joint level set `invariantLevelSet C1 C2` is closed in `Fin 4 → ℝ`. -/
theorem isClosed_invariantLevelSet (C1 C2 : ℝ) : IsClosed (invariantLevelSet C1 C2) := by
  have hc1 : Continuous invariantF1 := by rw [funext invariantF1_def]; fun_prop
  have hc2 : Continuous invariantF2 := by rw [funext invariantF2_def]; fun_prop
  exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)

/-- Every joint level set `invariantLevelSet C1 C2` is bounded in `Fin 4 → ℝ`. -/
theorem isBounded_invariantLevelSet (C1 C2 : ℝ) :
    Bornology.IsBounded (invariantLevelSet C1 C2) := by
  let R : ℝ := 1 + Real.sqrt (max C1 0) + Real.sqrt (max C2 0)
  have hR : 0 ≤ R := by positivity
  have hsq_le {a b C : ℝ} (h : a ^ 2 + b ^ 2 = C) : |a| ≤ Real.sqrt (max C 0) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b, le_max_left C 0])
  refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := R)).subset fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  rcases hp with ⟨h1, h2⟩; rw [invariantF1_def] at h1; rw [invariantF2_def] at h2
  have h1' : p 2 ^ 2 + (p 0 - 1) ^ 2 = C1 := by linarith
  have h2' : p 3 ^ 2 + (p 1 - 1) ^ 2 = C2 := by linarith
  have hr1 : 0 ≤ Real.sqrt (max C1 0) := Real.sqrt_nonneg _
  have hr2 : 0 ≤ Real.sqrt (max C2 0) := Real.sqrt_nonneg _
  have hb0 := abs_le.mp (hsq_le h1); have hb2 := abs_le.mp (hsq_le h1')
  have hb1 := abs_le.mp (hsq_le h2); have hb3 := abs_le.mp (hsq_le h2')
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> {
    rw [Real.norm_eq_abs, abs_le]; dsimp [R]; constructor <;> linarith
  }

/-- Every joint level set `invariantLevelSet C1 C2` is compact in `Fin 4 → ℝ`. -/
theorem isCompact_invariantLevelSet (C1 C2 : ℝ) : IsCompact (invariantLevelSet C1 C2) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_invariantLevelSet C1 C2)
    (isBounded_invariantLevelSet C1 C2)

/-- Global boundedness of every memory-one adaptive trajectory on a convex time domain `s` with
nonvanishing denominator determinant (for arbitrary payoffs `f : Fin 4 → ℝ`). -/
theorem isBounded_trajectory_image {f : Fin 4 → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsAdaptiveTrajectoryOn 1 f s γ)
    (hdet : ∀ t ∈ s, (payoffDetDen 1 (γ t) (γ t)).det ≠ 0) :
    Bornology.IsBounded (γ '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  · refine (isBounded_invariantLevelSet (invariantF1 (γ t₀)) (invariantF2 (γ t₀))).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact trajectory_mem_invariantLevelSet hs hγ hdet ht₀ ⟨rfl, rfl⟩ ht

end Papers.arxiv_2601_18671
