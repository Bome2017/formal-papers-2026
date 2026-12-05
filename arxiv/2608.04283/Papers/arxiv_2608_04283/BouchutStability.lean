module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Brown, Jehanzeb Chaudhry, John
   N. Shadid, "A Weighted Upwind Vector Kinetic Lattice Boltzmann Method For Hyperbolic
   Conservation Laws", arXiv:2608.04283 (v1), https://arxiv.org/abs/2608.04283v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04283.FluxSplitting
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Bouchut Monotonicity Criteria and Sharp Diffusive Bound $0 \le c \le \frac{1}{2}(1 - \nu)$

Formalization of Section 4.2 of `Rough_Draft_Weighted_Upwinding.tex` (`arXiv:2608.04283v1`),
establishing the Bouchut monotonicity criteria for vector kinetic equilibrium distribution sets
and the sharp stability interval $0 \le c \le \frac{1}{2}(1 - \nu)$ for the D1Q3 weighted upwind
equilibrium distribution set on degree-1 homogeneous hyperbolic systems with constant Jacobian.

## Main declarations

* `jacobianMatrix`, `jacobianMatrix_eq_of_hasFDerivAt`: canonical Fréchet Jacobian matrix on
  $\mathbb{R}^p$.
* `IsBouchutMatrix`, `IsBouchutMatrix.isDiagonalizable`, `isBouchutMatrix_iff_of_conj_diagonal`:
  similarity diagonalizability with nonnegative real eigenvalues and basis-independence of the
  eigenvalue nonnegativity condition.
* `IsMonotoneNonDecreasingAt`, `IsMonotoneNonDecreasing`: Bouchut monotonicity criteria for
  vector equilibrium distribution sets $\{f_q^{\mathrm{eq}}(U)\}_{q=1}^Q$.
* `weightedUpwindEq1DSigmoid`, `weightedUpwindEq1DLimit`,
  `tendsto_weightedUpwindEq1DSigmoid_atTop`, `tendsto_jacobian_weightedUpwindEq1DSigmoid_atTop`:
  finite-$k$ and $k \to \infty$ D1Q3 weighted upwind equilibrium sets and convergence of both
  equilibrium values and Jacobian matrices.
* `weightedUpwindEq1DLimit_isMonotoneNonDecreasing_iff`,
  `weightedUpwindEq1DLimit_cfl_isMonotoneNonDecreasing_iff`, `weightedUpwind_bounding_c`,
  `bouchut_eventually_atTop_imp_bounds`: exact characterization and $k \to \infty$ necessity of
  $0 \le c \le \frac{1}{2}(1 - \nu)$.
* `acousticWave_joint_bouchut_witness`, `bouchut_abs_typo_counterexample`: joint non-vacuity and
  sharpness witnesses on the non-diagonal $2 \times 2$ acoustic wave system at the Section 5
  parameters ($\nu = 0.90$, $c = 0.05$), plus a counterexample to omitting $|\cdot|$ on
  $\lambda^j / \xi$.

## Source correspondence

* Section 4.2 (`Rough_Draft_Weighted_Upwinding.tex`, `arXiv:2608.04283v1`, lines 888--934):
  * Definition 1 (`\label{MMD}`, Bouchut Criteria): `IsBouchutMatrix`,
    `IsMonotoneNonDecreasingAt`, `IsMonotoneNonDecreasing`.
  * Theorem 4.4 (`\label{thrm: bounding_c}`, `\eqref{eq: bounded_c_value}`):
    `weightedUpwindEq1DLimit_cfl_isMonotoneNonDecreasing_iff`, `weightedUpwind_bounding_c`,
    `bouchut_eventually_atTop_imp_bounds`.
* Section 5 parameter choice ($\nu = 0.90 \implies 0 \le c \le 0.05$, line 942):
  `acousticWave_joint_bouchut_witness`.

## Formalization Notes

* In the proof of `\label{thrm: bounding_c}` (line 925), the left inequality prints
  $1 - 2c - \lambda^j / \xi \ge 0$ before rewriting to $c \le \frac{1}{2}(1 - |\lambda^j| / \xi)$;
  from $\partial_U f_2^{\mathrm{eq}} = P((1 - 2c) I - |\Lambda| / \xi) P^{-1}$ on line 919, the
  componentwise inequality is $1 - 2c - |\lambda^j| / \xi \ge 0$ (witnessed for $\lambda^j < 0$
  by `bouchut_abs_typo_counterexample`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_04283

open scoped Matrix Topology

/-! ### Canonical Jacobian Matrix and Bouchut Monotonicity Criteria -/

section BouchutCriteria

/-- Canonical $p \times p$ Jacobian matrix $\partial_U g(U)$ representing `fderiv ℝ g U` in the
standard basis of $\mathbb{R}^p$. -/
noncomputable def jacobianMatrix {p : ℕ} (g : (Fin p → ℝ) → (Fin p → ℝ))
    (U : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.toLin'.symm (fderiv ℝ g U).toLinearMap

theorem jacobianMatrix_def {p : ℕ} (g : (Fin p → ℝ) → (Fin p → ℝ)) (U : Fin p → ℝ) :
    jacobianMatrix g U = Matrix.toLin'.symm (fderiv ℝ g U).toLinearMap := by
  rfl

/-- Applying `jacobianMatrix g U` via `*ᵥ` coincides with `fderiv ℝ g U`. -/
@[simp]
theorem jacobianMatrix_mulVec {p : ℕ} (g : (Fin p → ℝ) → (Fin p → ℝ)) (U v : Fin p → ℝ) :
    jacobianMatrix g U *ᵥ v = fderiv ℝ g U v := by
  change Matrix.toLin' (Matrix.toLin'.symm (fderiv ℝ g U).toLinearMap) v = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- `Matrix.mulVecLin (jacobianMatrix g U)` equals `(fderiv ℝ g U).toLinearMap`. -/
theorem mulVecLin_jacobianMatrix {p : ℕ} (g : (Fin p → ℝ) → (Fin p → ℝ)) (U : Fin p → ℝ) :
    Matrix.mulVecLin (jacobianMatrix g U) = (fderiv ℝ g U).toLinearMap :=
  LinearEquiv.apply_symm_apply Matrix.toLin' (fderiv ℝ g U).toLinearMap

/-- If `g` has Fréchet derivative `Matrix.toLin' A` at `U`, then `jacobianMatrix g U = A`. -/
theorem jacobianMatrix_eq_of_hasFDerivAt {p : ℕ} {g : (Fin p → ℝ) → (Fin p → ℝ)}
    {A : Matrix (Fin p) (Fin p) ℝ} {U : Fin p → ℝ}
    (hg : HasFDerivAt g (Matrix.toLin' A).toContinuousLinearMap U) :
    jacobianMatrix g U = A := by
  rw [jacobianMatrix_def, hg.fderiv]
  exact LinearEquiv.symm_apply_apply Matrix.toLin' A

/-- The Jacobian matrix of a linear map `V ↦ A *ᵥ V` is identically `A`. -/
@[simp]
theorem jacobianMatrix_mulVec_const {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (U : Fin p → ℝ) :
    jacobianMatrix (fun V ↦ A *ᵥ V) U = A :=
  jacobianMatrix_eq_of_hasFDerivAt (Matrix.toLin' A).toContinuousLinearMap.hasFDerivAt

/-- A real $p \times p$ matrix satisfies the Bouchut spectral condition if it is similarity
diagonalizable over $\mathbb{R}$ with nonnegative eigenvalues. -/
def IsBouchutMatrix {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∃ (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ),
    (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * A * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d ∧
    ∀ j : Fin p, 0 ≤ d j

theorem isBouchutMatrix_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    IsBouchutMatrix A ↔
      ∃ (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ),
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * A * (P : Matrix (Fin p) (Fin p) ℝ) =
          Matrix.diagonal d ∧
        ∀ j : Fin p, 0 ≤ d j :=
  Iff.rfl

@[simp]
theorem isBouchutMatrix_iff {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    IsBouchutMatrix A ↔
      ∃ (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ),
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * A * (P : Matrix (Fin p) (Fin p) ℝ) =
          Matrix.diagonal d ∧
        ∀ j : Fin p, 0 ≤ d j :=
  Iff.rfl

/-- Every matrix satisfying `IsBouchutMatrix` is similarity diagonalizable
(`Matrix.IsDiagonalizable`). -/
theorem IsBouchutMatrix.isDiagonalizable {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsBouchutMatrix A) : A.IsDiagonalizable := by
  obtain ⟨P, d, hdiag, _⟩ := hA
  exact (PaperLib.Matrix.isDiagonalizable_iff A).mpr ⟨P, d, hdiag⟩

private lemma diagonal_similar_eigenvalue_mem {p : ℕ} {d d' : Fin p → ℝ}
    {Q : (Matrix (Fin p) (Fin p) ℝ)ˣ}
    (hQ : (↑Q⁻¹ : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d *
      (Q : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal d')
    (j : Fin p) : ∃ i : Fin p, d' j = d i := by
  let v : Fin p → ℝ := (Q : Matrix (Fin p) (Fin p) ℝ) *ᵥ Pi.single j 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsingle : (Pi.single j (1 : ℝ) : Fin p → ℝ) = 0 := by
      calc
        Pi.single j (1 : ℝ) =
            (↑Q⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ v := by
          simp only [v, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    have h10 : (1 : ℝ) = 0 := by simpa using congrFun hsingle j
    exact one_ne_zero h10
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv_ne
  have hintertwine :
      Matrix.diagonal d * (Q : Matrix (Fin p) (Fin p) ℝ) =
        (Q : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d' := by
    calc
      Matrix.diagonal d * (Q : Matrix (Fin p) (Fin p) ℝ) =
          (Q : Matrix (Fin p) (Fin p) ℝ) *
            ((↑Q⁻¹ : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d *
              (Q : Matrix (Fin p) (Fin p) ℝ)) := by
        simp [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d' := by rw [hQ]
  have heig :
      ((Matrix.diagonal d * (Q : Matrix (Fin p) (Fin p) ℝ)) *ᵥ Pi.single j 1) i =
        (((Q : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d') *ᵥ Pi.single j 1) i := by
    rw [hintertwine]
  have hlhs :
      ((Matrix.diagonal d * (Q : Matrix (Fin p) (Fin p) ℝ)) *ᵥ Pi.single j 1) i =
        d i * v i := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hrhs :
      (((Q : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d') *ᵥ Pi.single j 1) i =
        d' j * v i := by
    have hdiag_single : Matrix.diagonal d' *ᵥ (Pi.single j (1 : ℝ)) = d' j • Pi.single j 1 := by
      ext k
      by_cases hkj : k = j <;> simp [Matrix.mulVec_diagonal, hkj]
    rw [← Matrix.mulVec_mulVec, hdiag_single, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hlhs, hrhs] at heig
  exact ⟨i, (mul_right_cancel₀ hvi heig).symm⟩

/-- Basis-independent characterization of `IsBouchutMatrix`: once `P⁻¹ * A * P = Matrix.diagonal d`
for *some* invertible eigenvector matrix `P`, `IsBouchutMatrix A` holds if and only if every entry
`d j` is nonnegative. -/
theorem isBouchutMatrix_iff_of_conj_diagonal {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    {P : (Matrix (Fin p) (Fin p) ℝ)ˣ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * A * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    IsBouchutMatrix A ↔ ∀ j : Fin p, 0 ≤ d j := by
  constructor
  · rintro ⟨P', d', hdiag', hd'⟩ j
    let Q : (Matrix (Fin p) (Fin p) ℝ)ˣ := P'⁻¹ * P
    have hQinv : (↑Q⁻¹ : Matrix (Fin p) (Fin p) ℝ) =
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * (P' : Matrix (Fin p) (Fin p) ℝ) := by
      apply Units.inv_eq_of_mul_eq_one_right
      simp [Q, Matrix.mul_assoc]
    have hsim : (↑Q⁻¹ : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d' *
        (Q : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal d := by
      rw [hQinv, Units.val_mul, ← hdiag']
      calc
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * (P' : Matrix (Fin p) (Fin p) ℝ) *
            ((↑P'⁻¹ : Matrix (Fin p) (Fin p) ℝ) * A * (P' : Matrix (Fin p) (Fin p) ℝ)) *
            ((↑P'⁻¹ : Matrix (Fin p) (Fin p) ℝ) * (P : Matrix (Fin p) (Fin p) ℝ)) =
          (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
            ((P' : Matrix (Fin p) (Fin p) ℝ) * (↑P'⁻¹ : Matrix (Fin p) (Fin p) ℝ)) * A *
            ((P' : Matrix (Fin p) (Fin p) ℝ) * (↑P'⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *
            (P : Matrix (Fin p) (Fin p) ℝ) := by
          simp only [Matrix.mul_assoc]
        _ = (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * A * (P : Matrix (Fin p) (Fin p) ℝ) := by simp
        _ = Matrix.diagonal d := hdiag
    obtain ⟨i, hi⟩ := diagonal_similar_eigenvalue_mem hsim j
    rw [hi]
    exact hd' i
  · exact fun hd ↦ ⟨P, d, hdiag, hd⟩

/-- **Bouchut Criteria** at state `U`: an equilibrium distribution set
$\{f_q^{\mathrm{eq}}(U)\}_{q=1}^Q$ is monotone non-decreasing at `U` if every component
$f_q^{\mathrm{eq}}$ is Fréchet differentiable at `U` and its Jacobian
$\partial_U f_q^{\mathrm{eq}}(U)$ is similarity diagonalizable with nonnegative real eigenvalues. -/
def IsMonotoneNonDecreasingAt {p Q : ℕ}
    (fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)) (U : Fin p → ℝ) : Prop :=
  ∀ q : Fin Q,
    DifferentiableAt ℝ (fun V ↦ fEq V q) U ∧
      IsBouchutMatrix (jacobianMatrix (fun V ↦ fEq V q) U)

theorem isMonotoneNonDecreasingAt_def {p Q : ℕ}
    (fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)) (U : Fin p → ℝ) :
    IsMonotoneNonDecreasingAt fEq U ↔
      ∀ q : Fin Q,
        DifferentiableAt ℝ (fun V ↦ fEq V q) U ∧
          IsBouchutMatrix (jacobianMatrix (fun V ↦ fEq V q) U) :=
  Iff.rfl

@[simp]
theorem isMonotoneNonDecreasingAt_iff {p Q : ℕ}
    (fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)) (U : Fin p → ℝ) :
    IsMonotoneNonDecreasingAt fEq U ↔
      ∀ q : Fin Q,
        DifferentiableAt ℝ (fun V ↦ fEq V q) U ∧
          IsBouchutMatrix (jacobianMatrix (fun V ↦ fEq V q) U) :=
  Iff.rfl

/-- **Bouchut Criteria** globally on $\mathbb{R}^p$: $\{f_q^{\mathrm{eq}}(U)\}_{q=1}^Q$ is
monotone non-decreasing if `IsMonotoneNonDecreasingAt fEq U` holds for all $U \in \mathbb{R}^p$. -/
def IsMonotoneNonDecreasing {p Q : ℕ}
    (fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)) : Prop :=
  ∀ U : Fin p → ℝ, IsMonotoneNonDecreasingAt fEq U

theorem isMonotoneNonDecreasing_def {p Q : ℕ}
    (fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)) :
    IsMonotoneNonDecreasing fEq ↔ ∀ U : Fin p → ℝ, IsMonotoneNonDecreasingAt fEq U :=
  Iff.rfl

@[simp]
theorem isMonotoneNonDecreasing_iff {p Q : ℕ}
    (fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)) :
    IsMonotoneNonDecreasing fEq ↔ ∀ U : Fin p → ℝ, IsMonotoneNonDecreasingAt fEq U :=
  Iff.rfl

end BouchutCriteria

/-! ### Sigmoid and $k \to \infty$ Limit Weighted Upwind Equilibria and Sharp Bound on $c$ -/

section BoundingC

variable {p : ℕ}

/-- Finite-$k$ D1Q3 weighted upwind equilibrium distribution set constructed with sigmoid-weighted
partial fluxes `weightedFluxPos` and `weightedFluxNeg`. -/
noncomputable def weightedUpwindEq1DSigmoid (c ξ k lamMax : ℝ)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ)
    (F : (Fin p → ℝ) → (Fin p → ℝ)) : (Fin p → ℝ) → Fin 3 → (Fin p → ℝ) :=
  weightedUpwindEq1D c ξ
    (fun U ↦ weightedFluxPos k lamMax P d (F U))
    (fun U ↦ weightedFluxNeg k lamMax P d (F U))

theorem weightedUpwindEq1DSigmoid_def (c ξ k lamMax : ℝ)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ)
    (F : (Fin p → ℝ) → (Fin p → ℝ)) :
    weightedUpwindEq1DSigmoid c ξ k lamMax P d F =
      weightedUpwindEq1D c ξ
        (fun U ↦ weightedFluxPos k lamMax P d (F U))
        (fun U ↦ weightedFluxNeg k lamMax P d (F U)) := by
  rfl

/-- Limiting ($k \to \infty$) D1Q3 weighted upwind equilibrium distribution set constructed with
discontinuous eigenvalue partial fluxes `discontinuousFluxPos` and `discontinuousFluxNeg`. -/
noncomputable def weightedUpwindEq1DLimit (c ξ : ℝ)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ)
    (F : (Fin p → ℝ) → (Fin p → ℝ)) : (Fin p → ℝ) → Fin 3 → (Fin p → ℝ) :=
  weightedUpwindEq1D c ξ
    (fun U ↦ discontinuousFluxPos P d (F U))
    (fun U ↦ discontinuousFluxNeg P d (F U))

theorem weightedUpwindEq1DLimit_def (c ξ : ℝ)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ)
    (F : (Fin p → ℝ) → (Fin p → ℝ)) :
    weightedUpwindEq1DLimit c ξ P d F =
      weightedUpwindEq1D c ξ
        (fun U ↦ discontinuousFluxPos P d (F U))
        (fun U ↦ discontinuousFluxNeg P d (F U)) := by
  rfl

/-- A differentiable degree-1 homogeneous map $F : \mathbb{R}^p \to \mathbb{R}^p$ with constant
Jacobian `J` satisfies $F(U) = J U$ for every $U \in \mathbb{R}^p$. -/
theorem homogeneous_eq_mulVec_of_const_jacobian {F : (Fin p → ℝ) → (Fin p → ℝ)}
    {J : Matrix (Fin p) (Fin p) ℝ} (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U : Fin p → ℝ, jacobianMatrix F U = J) (U : Fin p → ℝ) :
    F U = J *ᵥ U := by
  have hf := IsHomogeneousMap.fderiv_apply_self hF (hdiff U)
  rw [← jacobianMatrix_mulVec F U U, hJ U] at hf
  exact hf.symm

/-- Pointwise $k \to \infty$ convergence of `weightedUpwindEq1DSigmoid` to
`weightedUpwindEq1DLimit` on any differentiable degree-1 homogeneous system with constant
diagonalizable Jacobian and `0 < lamMax`. -/
theorem tendsto_weightedUpwindEq1DSigmoid_atTop {c ξ lamMax : ℝ} (hmax : 0 < lamMax)
    {F : (Fin p → ℝ) → (Fin p → ℝ)} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ}
    (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U, jacobianMatrix F U = J)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d)
    (U : Fin p → ℝ) (q : Fin 3) :
    Filter.Tendsto (fun k : ℝ ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F U q)
      Filter.atTop (nhds (weightedUpwindEq1DLimit c ξ P d F U q)) := by
  have hFU : F U = J *ᵥ U := homogeneous_eq_mulVec_of_const_jacobian hF hdiff hJ U
  have hpos := tendsto_weightedFluxPos_atTop_mulVec hmax P hdiag U
  have hneg := tendsto_weightedFluxNeg_atTop_mulVec hmax P hdiag U
  rw [← hFU] at hpos hneg
  simp_rw [weightedUpwindEq1DSigmoid_def, weightedUpwindEq1DLimit_def]
  rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · simp only [weightedUpwindEq1D_zero]
    exact tendsto_const_nhds.add (hpos.const_smul ξ⁻¹)
  · simp only [weightedUpwindEq1D_one]
    exact tendsto_const_nhds.sub ((hpos.sub hneg).const_smul ξ⁻¹)
  · simp only [weightedUpwindEq1D_two]
    exact tendsto_const_nhds.sub (hneg.const_smul ξ⁻¹)

private lemma weightedFluxPos_mulVec_eq (k lamMax : ℝ) (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (U : Fin p → ℝ) :
    weightedFluxPos k lamMax P d (J *ᵥ U) =
      ((P : Matrix (Fin p) (Fin p) ℝ) *
        Matrix.diagonal (fun j ↦ sigmoidWeight k (d j) lamMax * d j) *
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ U := by
  rw [weightedFluxPos_apply, ← sum_mul_expansionCoeff_smul_rightEigenvector P _ U]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedCoeffPos_apply, expansionCoeff_mulVec_eq P hdiag U j, mul_assoc]

private lemma weightedFluxNeg_mulVec_eq (k lamMax : ℝ) (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (U : Fin p → ℝ) :
    weightedFluxNeg k lamMax P d (J *ᵥ U) =
      ((P : Matrix (Fin p) (Fin p) ℝ) *
        Matrix.diagonal (fun j ↦ (1 - sigmoidWeight k (d j) lamMax) * d j) *
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ U := by
  rw [weightedFluxNeg_apply, ← sum_mul_expansionCoeff_smul_rightEigenvector P _ U]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedCoeffNeg_apply, expansionCoeff_mulVec_eq P hdiag U j, mul_assoc]

private lemma conj_WeightedDiag_eq {P : (Matrix (Fin p) (Fin p) ℝ)ˣ} (a b : ℝ) (w : Fin p → ℝ) :
    (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        (a • (1 : Matrix (Fin p) (Fin p) ℝ) +
          b • ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal w *
            (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *
        (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun j ↦ a + b * w j) := by
  have h1 : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
      (a • (1 : Matrix (Fin p) (Fin p) ℝ)) * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun _ ↦ a) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, Units.inv_mul]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
      (b • ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal w *
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *
      (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun j ↦ b * w j) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hconj :
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
          ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal w *
            (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *
          (P : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal w := by
      calc
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
            ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal w *
              (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *
            (P : Matrix (Fin p) (Fin p) ℝ) =
          ((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * (P : Matrix (Fin p) (Fin p) ℝ)) *
            Matrix.diagonal w *
            ((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * (P : Matrix (Fin p) (Fin p) ℝ)) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal w := by simp
    rw [hconj]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma linear_combo_eq_mulVec (a b : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) (V : Fin p → ℝ) :
    a • V + b • (M *ᵥ V) = (a • (1 : Matrix (Fin p) (Fin p) ℝ) + b • M) *ᵥ V := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Explicit Jacobian matrices of the three limiting ($k \to \infty$) D1Q3 weighted upwind
equilibrium components on a degree-1 homogeneous constant-Jacobian system:
- $q = 0$: $P\,\mathrm{diag}(c + \xi^{-1} \max(\lambda^j, 0))\,P^{-1}$,
- $q = 1$: $P\,\mathrm{diag}((1 - 2c) - \xi^{-1} |\lambda^j|)\,P^{-1}$,
- $q = 2$: $P\,\mathrm{diag}(c - \xi^{-1} \min(\lambda^j, 0))\,P^{-1}$. -/
theorem jacobianMatrix_weightedUpwindEq1DLimit (c ξ : ℝ)
    {F : (Fin p → ℝ) → (Fin p → ℝ)} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ}
    (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U, jacobianMatrix F U = J)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d)
    (U : Fin p → ℝ) :
    (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        jacobianMatrix (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V 0) U *
        (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun j ↦ c + ξ⁻¹ * max (d j) 0) ∧
    (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        jacobianMatrix (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V 1) U *
        (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun j ↦ (1 - 2 * c) - ξ⁻¹ * |d j|) ∧
    (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        jacobianMatrix (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V 2) U *
        (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun j ↦ c - ξ⁻¹ * min (d j) 0) := by
  have hFU : ∀ V, F V = J *ᵥ V := homogeneous_eq_mulVec_of_const_jacobian hF hdiff hJ
  have h0 : (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V 0) =
      fun V ↦ (c • (1 : Matrix (Fin p) (Fin p) ℝ) +
        ξ⁻¹ • ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ max (d j) 0) *
          (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
    ext V i
    rw [weightedUpwindEq1DLimit_def, weightedUpwindEq1D_zero, hFU V,
      discontinuousFluxPos_mulVec P hdiag V, linear_combo_eq_mulVec]
  have h1 : (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V 1) =
      fun V ↦ ((1 - 2 * c) • (1 : Matrix (Fin p) (Fin p) ℝ) +
        (-ξ⁻¹) • ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ |d j|) *
          (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
    ext V i
    rw [weightedUpwindEq1DLimit_def, weightedUpwindEq1D_one, hFU V,
      discontinuousFluxPos_mulVec P hdiag V, discontinuousFluxNeg_mulVec P hdiag V]
    have hdiff_abs :
        ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ max (d j) 0) *
            (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V -
          ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ min (d j) 0) *
            (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V =
        ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ |d j|) *
            (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V := by
      rw [← Matrix.sub_mulVec, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hd_abs :
          Matrix.diagonal (fun j ↦ max (d j) 0) - Matrix.diagonal (fun j ↦ min (d j) 0) =
            Matrix.diagonal (fun j ↦ |d j|) := by
        ext r s
        by_cases hrs : r = s
        · subst hrs
          simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
          rcases le_or_gt 0 (d r) with hr | hr
          · rw [max_eq_left hr, min_eq_right hr, sub_zero, abs_of_nonneg hr]
          · rw [max_eq_right hr.le, min_eq_left hr.le, zero_sub, abs_of_neg hr]
        · simp [hrs]
      rw [hd_abs]
    rw [hdiff_abs, sub_eq_add_neg, ← neg_smul, linear_combo_eq_mulVec]
  have h2 : (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V 2) =
      fun V ↦ (c • (1 : Matrix (Fin p) (Fin p) ℝ) +
        (-ξ⁻¹) • ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ min (d j) 0) *
          (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
    ext V i
    rw [weightedUpwindEq1DLimit_def, weightedUpwindEq1D_two, hFU V,
      discontinuousFluxNeg_mulVec P hdiag V, sub_eq_add_neg, ← neg_smul, linear_combo_eq_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
  · rw [h1, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
    ext r s; by_cases hrs : r = s <;> simp [hrs, sub_eq_add_neg, neg_mul]
  · rw [h2, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
    ext r s; by_cases hrs : r = s <;> simp [hrs, sub_eq_add_neg, neg_mul]

private lemma tendsto_diagonal_of_forall {g : ℝ → Fin p → ℝ} {g₀ : Fin p → ℝ}
    (hg : ∀ r : Fin p, Filter.Tendsto (fun k ↦ g k r) Filter.atTop (nhds (g₀ r))) :
    Filter.Tendsto (fun k ↦ Matrix.diagonal (g k)) Filter.atTop (nhds (Matrix.diagonal g₀)) := by
  have hcont : Continuous (Matrix.diagonal : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) :=
    continuous_matrix fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; simpa only [Matrix.diagonal_apply_eq] using continuous_apply r
      · simpa only [Matrix.diagonal_apply_ne _ hrs] using continuous_const
  exact hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hg)

/-- Entrywise $k \to \infty$ convergence of the Jacobians of `weightedUpwindEq1DSigmoid` to the
Jacobians of `weightedUpwindEq1DLimit` on any differentiable degree-1 homogeneous system with
constant diagonalizable Jacobian and `0 < lamMax`. -/
theorem tendsto_jacobian_weightedUpwindEq1DSigmoid_atTop {c ξ lamMax : ℝ} (hmax : 0 < lamMax)
    {F : (Fin p → ℝ) → (Fin p → ℝ)} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ}
    (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U, jacobianMatrix F U = J)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d)
    (U : Fin p → ℝ) (q : Fin 3) :
    Filter.Tendsto
      (fun k : ℝ ↦ (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F V q) U *
        (P : Matrix (Fin p) (Fin p) ℝ))
      Filter.atTop
      (nhds ((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        jacobianMatrix (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V q) U *
        (P : Matrix (Fin p) (Fin p) ℝ))) := by
  have hFU : ∀ V, F V = J *ᵥ V := homogeneous_eq_mulVec_of_const_jacobian hF hdiff hJ
  obtain ⟨hlim0, hlim1, hlim2⟩ :=
    jacobianMatrix_weightedUpwindEq1DLimit c ξ P hF hdiff hJ hdiag U
  have hsig_pos : ∀ j : Fin p,
      Filter.Tendsto (fun k : ℝ ↦ sigmoidWeight k (d j) lamMax * d j)
        Filter.atTop (nhds (max (d j) 0)) := by
    intro j
    rcases lt_trichotomy (d j) 0 with hneg | hzero | hpos
    · rw [max_eq_right hneg.le]
      have ht : Filter.Tendsto (fun k : ℝ ↦ sigmoidWeight k (d j) lamMax) Filter.atTop (nhds 0) :=
        Real.tendsto_sigmoid_atBot.comp
          (Filter.tendsto_id.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hneg hmax))
      simpa using ht.mul_const (d j)
    · simp [hzero]
    · rw [max_eq_left hpos.le]
      have ht : Filter.Tendsto (fun k : ℝ ↦ sigmoidWeight k (d j) lamMax) Filter.atTop (nhds 1) :=
        Real.tendsto_sigmoid_atTop.comp
          (Filter.tendsto_id.atTop_mul_const (div_pos hpos hmax))
      simpa using ht.mul_const (d j)
  have hsig_neg : ∀ j : Fin p,
      Filter.Tendsto (fun k : ℝ ↦ (1 - sigmoidWeight k (d j) lamMax) * d j)
        Filter.atTop (nhds (min (d j) 0)) := by
    intro j
    have heq : (fun k : ℝ ↦ (1 - sigmoidWeight k (d j) lamMax) * d j) =
        fun k ↦ d j - sigmoidWeight k (d j) lamMax * d j := by ext k; ring
    have hmin : min (d j) 0 = d j - max (d j) 0 := by
      rcases le_or_gt 0 (d j) with h | h
      · rw [min_eq_right h, max_eq_left h, sub_self]
      · rw [min_eq_left h.le, max_eq_right h.le, sub_zero]
    rw [heq, hmin]
    exact tendsto_const_nhds.sub (hsig_pos j)
  rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
  · have hjac : ∀ k : ℝ,
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
          jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F V 0) U *
          (P : Matrix (Fin p) (Fin p) ℝ) =
        Matrix.diagonal (fun j ↦ c + ξ⁻¹ * (sigmoidWeight k (d j) lamMax * d j)) := by
      intro k
      have h0 : (fun V ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F V 0) =
          fun V ↦ (c • (1 : Matrix (Fin p) (Fin p) ℝ) +
            ξ⁻¹ • ((P : Matrix (Fin p) (Fin p) ℝ) *
              Matrix.diagonal (fun j ↦ sigmoidWeight k (d j) lamMax * d j) *
              (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
        ext V i
        rw [weightedUpwindEq1DSigmoid_def, weightedUpwindEq1D_zero, hFU V,
          weightedFluxPos_mulVec_eq k lamMax P hdiag V, linear_combo_eq_mulVec]
      rw [h0, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
    simp_rw [hjac, hlim0]
    exact tendsto_diagonal_of_forall fun r ↦ tendsto_const_nhds.add ((hsig_pos r).const_mul ξ⁻¹)
  · have hjac : ∀ k : ℝ,
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
          jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F V 1) U *
          (P : Matrix (Fin p) (Fin p) ℝ) =
        Matrix.diagonal (fun j ↦ (1 - 2 * c) + (-ξ⁻¹) *
          (sigmoidWeight k (d j) lamMax * d j -
            (1 - sigmoidWeight k (d j) lamMax) * d j)) := by
      intro k
      have h1 : (fun V ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F V 1) =
          fun V ↦ ((1 - 2 * c) • (1 : Matrix (Fin p) (Fin p) ℝ) +
            (-ξ⁻¹) • ((P : Matrix (Fin p) (Fin p) ℝ) *
              Matrix.diagonal (fun j ↦ sigmoidWeight k (d j) lamMax * d j -
                (1 - sigmoidWeight k (d j) lamMax) * d j) *
              (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
        ext V i
        rw [weightedUpwindEq1DSigmoid_def, weightedUpwindEq1D_one, hFU V,
          weightedFluxPos_mulVec_eq k lamMax P hdiag V,
          weightedFluxNeg_mulVec_eq k lamMax P hdiag V]
        have hdiff_k :
            ((P : Matrix (Fin p) (Fin p) ℝ) *
                Matrix.diagonal (fun j ↦ sigmoidWeight k (d j) lamMax * d j) *
                (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V -
              ((P : Matrix (Fin p) (Fin p) ℝ) *
                Matrix.diagonal (fun j ↦ (1 - sigmoidWeight k (d j) lamMax) * d j) *
                (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V =
            ((P : Matrix (Fin p) (Fin p) ℝ) *
                Matrix.diagonal (fun j ↦ sigmoidWeight k (d j) lamMax * d j -
                  (1 - sigmoidWeight k (d j) lamMax) * d j) *
                (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V := by
          rw [← Matrix.sub_mulVec, ← Matrix.sub_mul, ← Matrix.mul_sub]
          have hd_sub :
              Matrix.diagonal (fun j ↦ sigmoidWeight k (d j) lamMax * d j) -
                Matrix.diagonal (fun j ↦ (1 - sigmoidWeight k (d j) lamMax) * d j) =
              Matrix.diagonal (fun j ↦ sigmoidWeight k (d j) lamMax * d j -
                (1 - sigmoidWeight k (d j) lamMax) * d j) := by
            ext r s; by_cases hrs : r = s <;> simp [hrs]
          rw [hd_sub]
        rw [hdiff_k, sub_eq_add_neg, ← neg_smul, linear_combo_eq_mulVec]
      rw [h1, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
    simp_rw [hjac, hlim1]
    refine tendsto_diagonal_of_forall fun r ↦ ?_
    have habs : max (d r) 0 - min (d r) 0 = |d r| := by
      rcases le_or_gt 0 (d r) with hr | hr
      · rw [max_eq_left hr, min_eq_right hr, sub_zero, abs_of_nonneg hr]
      · rw [max_eq_right hr.le, min_eq_left hr.le, zero_sub, abs_of_neg hr]
    rw [show (1 - 2 * c) - ξ⁻¹ * |d r| =
        (1 - 2 * c) + (-ξ⁻¹) * (max (d r) 0 - min (d r) 0) by rw [habs]; ring]
    exact tendsto_const_nhds.add (((hsig_pos r).sub (hsig_neg r)).const_mul (-ξ⁻¹))
  · have hjac : ∀ k : ℝ,
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
          jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F V 2) U *
          (P : Matrix (Fin p) (Fin p) ℝ) =
        Matrix.diagonal (fun j ↦ c + (-ξ⁻¹) *
          ((1 - sigmoidWeight k (d j) lamMax) * d j)) := by
      intro k
      have h2 : (fun V ↦ weightedUpwindEq1DSigmoid c ξ k lamMax P d F V 2) =
          fun V ↦ (c • (1 : Matrix (Fin p) (Fin p) ℝ) +
            (-ξ⁻¹) • ((P : Matrix (Fin p) (Fin p) ℝ) *
              Matrix.diagonal (fun j ↦ (1 - sigmoidWeight k (d j) lamMax) * d j) *
              (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
        ext V i
        rw [weightedUpwindEq1DSigmoid_def, weightedUpwindEq1D_two, hFU V,
          weightedFluxNeg_mulVec_eq k lamMax P hdiag V, sub_eq_add_neg, ← neg_smul,
          linear_combo_eq_mulVec]
      rw [h2, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
    simp_rw [hjac, hlim2]
    refine tendsto_diagonal_of_forall fun r ↦ ?_
    rw [show c - ξ⁻¹ * min (d r) 0 = c + (-ξ⁻¹) * min (d r) 0 by ring]
    exact tendsto_const_nhds.add ((hsig_neg r).const_mul (-ξ⁻¹))

/-- **General Bouchut monotonicity characterization** for the $k \to \infty$ D1Q3 weighted upwind
equilibrium set (`0 < ξ`): on a nonempty system (`[NeZero p]`) with degree-1 homogeneous flux `F`
and constant diagonalizable Jacobian `J`, `weightedUpwindEq1DLimit c ξ P d F` is monotone
non-decreasing if and only if $0 \le c \le \frac{1}{2}(1 - \max_j |\lambda^j| / \xi)$. -/
theorem weightedUpwindEq1DLimit_isMonotoneNonDecreasing_iff [NeZero p] {c ξ : ℝ} (hξ : 0 < ξ)
    {F : (Fin p → ℝ) → (Fin p → ℝ)} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ}
    (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U, jacobianMatrix F U = J)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    IsMonotoneNonDecreasing (weightedUpwindEq1DLimit c ξ P d F) ↔
      0 ≤ c ∧ c ≤ (1 / 2 : ℝ) * (1 - maxAbsEig d / ξ) := by
  have hFU : ∀ V, F V = J *ᵥ V := homogeneous_eq_mulVec_of_const_jacobian hF hdiff hJ
  have hlin_diff : ∀ (U : Fin p → ℝ) (q : Fin 3),
      DifferentiableAt ℝ (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V q) U := by
    intro U q
    have hpos_lin : Differentiable ℝ (fun V ↦ discontinuousFluxPos P d (F V)) := by
      have hfn : (fun V ↦ discontinuousFluxPos P d (F V)) =
          ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ max (d j) 0) *
            (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)).mulVecLin.toContinuousLinearMap :=
        funext fun V ↦ by rw [hFU V, discontinuousFluxPos_mulVec P hdiag V]; rfl
      rw [hfn]; exact ContinuousLinearMap.differentiable _
    have hneg_lin : Differentiable ℝ (fun V ↦ discontinuousFluxNeg P d (F V)) := by
      have hfn : (fun V ↦ discontinuousFluxNeg P d (F V)) =
          ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal (fun j ↦ min (d j) 0) *
            (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)).mulVecLin.toContinuousLinearMap :=
        funext fun V ↦ by rw [hFU V, discontinuousFluxNeg_mulVec P hdiag V]; rfl
      rw [hfn]; exact ContinuousLinearMap.differentiable _
    rw [weightedUpwindEq1DLimit_def]
    rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
    · simp only [weightedUpwindEq1D_zero]
      exact (differentiableAt_id.const_smul c).add ((hpos_lin U).const_smul ξ⁻¹)
    · simp only [weightedUpwindEq1D_one]
      exact (differentiableAt_id.const_smul (1 - 2 * c)).sub
        (((hpos_lin U).sub (hneg_lin U)).const_smul ξ⁻¹)
    · simp only [weightedUpwindEq1D_two]
      exact (differentiableAt_id.const_smul c).sub ((hneg_lin U).const_smul ξ⁻¹)
  constructor
  · intro hmono
    obtain ⟨h0, h1, h2⟩ := jacobianMatrix_weightedUpwindEq1DLimit c ξ P hF hdiff hJ hdiag 0
    have hb0 := (isBouchutMatrix_iff_of_conj_diagonal h0).mp (hmono 0 0).2
    have hb1 := (isBouchutMatrix_iff_of_conj_diagonal h1).mp (hmono 0 1).2
    have hb2 := (isBouchutMatrix_iff_of_conj_diagonal h2).mp (hmono 0 2).2
    have hc_nonneg : 0 ≤ c := by
      rcases le_or_gt 0 (d 0) with hd0 | hd0
      · have h20 := hb2 0
        rw [min_eq_right hd0, mul_zero, sub_zero] at h20
        exact h20
      · have h00 := hb0 0
        rw [max_eq_right hd0.le, mul_zero, add_zero] at h00
        exact h00
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |d j|)
    have hmax_eq : |d j₀| = maxAbsEig d := by rw [maxAbsEig_apply]; exact hj₀.symm
    have h1j := hb1 j₀
    rw [hmax_eq, ← div_eq_inv_mul] at h1j
    exact ⟨hc_nonneg, by linarith⟩
  · rintro ⟨hc0, hchi⟩ U q
    obtain ⟨h0, h1, h2⟩ := jacobianMatrix_weightedUpwindEq1DLimit c ξ P hF hdiff hJ hdiag U
    refine ⟨hlin_diff U q, ?_⟩
    rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
    · refine (isBouchutMatrix_iff_of_conj_diagonal h0).mpr fun j ↦ ?_
      have hpos : 0 ≤ ξ⁻¹ * max (d j) 0 := mul_nonneg (inv_nonneg.mpr hξ.le) (le_max_right _ _)
      linarith
    · refine (isBouchutMatrix_iff_of_conj_diagonal h1).mpr fun j ↦ ?_
      have hj_le : ξ⁻¹ * |d j| ≤ maxAbsEig d / ξ := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_maxAbsEig d j) (inv_nonneg.mpr hξ.le)
      linarith
    · refine (isBouchutMatrix_iff_of_conj_diagonal h2).mpr fun j ↦ ?_
      have hmin : min (d j) 0 ≤ 0 := min_le_right _ _
      have hnonpos : ξ⁻¹ * min (d j) 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hξ.le) hmin
      linarith

/-- **CFL-parameterized Bouchut monotonicity equivalence**: under the CFL lattice speed
$\xi = \max_j |\lambda^j| / \nu$ (`cflLatticeSpeed (maxAbsEig d) ν`) with `0 < ν` and
`0 < maxAbsEig d`, the $k \to \infty$ D1Q3 weighted upwind equilibrium set is monotone
non-decreasing if and only if $0 \le c \le \frac{1}{2}(1 - \nu)$. -/
theorem weightedUpwindEq1DLimit_cfl_isMonotoneNonDecreasing_iff [NeZero p]
    {c ν : ℝ} (hν : 0 < ν)
    {F : (Fin p → ℝ) → (Fin p → ℝ)} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ}
    (hmax : 0 < maxAbsEig d)
    (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U, jacobianMatrix F U = J)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    IsMonotoneNonDecreasing
        (weightedUpwindEq1DLimit c (cflLatticeSpeed (maxAbsEig d) ν) P d F) ↔
      0 ≤ c ∧ c ≤ (1 / 2 : ℝ) * (1 - ν) := by
  have hξ : 0 < cflLatticeSpeed (maxAbsEig d) ν := by
    rw [cflLatticeSpeed_apply]
    exact div_pos hmax hν
  rw [weightedUpwindEq1DLimit_isMonotoneNonDecreasing_iff hξ P hF hdiff hJ hdiag]
  have hdiv : maxAbsEig d / cflLatticeSpeed (maxAbsEig d) ν = ν := by
    rw [cflLatticeSpeed_apply]
    field_simp [hmax.ne', hν.ne']
  rw [hdiv]

/-- Forward implication of the Bouchut bound on $c$: if the $k \to \infty$ D1Q3 weighted upwind
equilibrium set is monotone non-decreasing under $\xi = \max_j |\lambda^j| / \nu$ (`0 < ν`,
`0 < maxAbsEig d`), then $0 \le c \le \frac{1}{2}(1 - \nu)$. -/
theorem weightedUpwind_bounding_c [NeZero p] {c ν : ℝ} (hν : 0 < ν)
    {F : (Fin p → ℝ) → (Fin p → ℝ)} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ}
    (hmax : 0 < maxAbsEig d)
    (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U, jacobianMatrix F U = J)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d)
    (hmono : IsMonotoneNonDecreasing
      (weightedUpwindEq1DLimit c (cflLatticeSpeed (maxAbsEig d) ν) P d F)) :
    0 ≤ c ∧ c ≤ (1 / 2 : ℝ) * (1 - ν) :=
  (weightedUpwindEq1DLimit_cfl_isMonotoneNonDecreasing_iff hν P hmax hF hdiff hJ hdiag).mp hmono

/-- Asymptotic finite-$k$ necessity: if the finite-$k$ sigmoid weighted upwind equilibrium set
`weightedUpwindEq1DSigmoid` satisfies `IsMonotoneNonDecreasing` eventually as $k \to \infty$ under
$\xi = \max_j |\lambda^j| / \nu$ (`0 < ν`, `0 < maxAbsEig d`), then
$0 \le c \le \frac{1}{2}(1 - \nu)$. -/
theorem bouchut_eventually_atTop_imp_bounds [NeZero p] {c ν : ℝ} (hν : 0 < ν)
    {F : (Fin p → ℝ) → (Fin p → ℝ)} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ}
    (hmax : 0 < maxAbsEig d)
    (hF : IsHomogeneousMap ℝ F) (hdiff : Differentiable ℝ F)
    (hJ : ∀ U, jacobianMatrix F U = J)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d)
    (hevent : ∀ᶠ k : ℝ in Filter.atTop,
      IsMonotoneNonDecreasing
        (weightedUpwindEq1DSigmoid c (cflLatticeSpeed (maxAbsEig d) ν) k (maxAbsEig d) P d F)) :
    0 ≤ c ∧ c ≤ (1 / 2 : ℝ) * (1 - ν) := by
  let ξ := cflLatticeSpeed (maxAbsEig d) ν
  have hFU : ∀ V, F V = J *ᵥ V := homogeneous_eq_mulVec_of_const_jacobian hF hdiff hJ
  suffices hlim : IsMonotoneNonDecreasing (weightedUpwindEq1DLimit c ξ P d F) from
    weightedUpwind_bounding_c hν P hmax hF hdiff hJ hdiag hlim
  have hξ : 0 < ξ := div_pos hmax hν
  rw [weightedUpwindEq1DLimit_isMonotoneNonDecreasing_iff hξ P hF hdiff hJ hdiag]
  obtain ⟨hlim0, hlim1, hlim2⟩ :=
    jacobianMatrix_weightedUpwindEq1DLimit c ξ P hF hdiff hJ hdiag 0
  have htend := fun q ↦
    tendsto_jacobian_weightedUpwindEq1DSigmoid_atTop (c := c) (ξ := ξ) hmax P hF hdiff hJ hdiag 0 q
  have hdiag_nonneg : ∀ (q : Fin 3) (j : Fin p),
      0 ≤ ((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        jacobianMatrix (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V q) 0 *
        (P : Matrix (Fin p) (Fin p) ℝ)) j j := by
    intro q j
    have ht_entry :
        Filter.Tendsto
          (fun k : ℝ ↦ ((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
            jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V q) 0 *
            (P : Matrix (Fin p) (Fin p) ℝ)) j j)
          Filter.atTop
          (nhds (((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
            jacobianMatrix (fun V ↦ weightedUpwindEq1DLimit c ξ P d F V q) 0 *
            (P : Matrix (Fin p) (Fin p) ℝ)) j j)) :=
      ((continuous_id (X := Matrix (Fin p) (Fin p) ℝ)).matrix_elem j j).continuousAt.tendsto.comp
        (htend q)
    refine ge_of_tendsto ht_entry ?_
    filter_upwards [hevent] with k hk
    have hbm : IsBouchutMatrix
        (jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V q) 0) :=
      (hk 0 q).2
    rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
    · have hconj :
          (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
            jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V 0) 0 *
            (P : Matrix (Fin p) (Fin p) ℝ) =
          Matrix.diagonal (fun r ↦ c + ξ⁻¹ * (sigmoidWeight k (d r) (maxAbsEig d) * d r)) := by
        have hfn : (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V 0) =
            fun V ↦ (c • (1 : Matrix (Fin p) (Fin p) ℝ) +
              ξ⁻¹ • ((P : Matrix (Fin p) (Fin p) ℝ) *
                Matrix.diagonal (fun r ↦ sigmoidWeight k (d r) (maxAbsEig d) * d r) *
                (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
          ext V i
          rw [weightedUpwindEq1DSigmoid_def, weightedUpwindEq1D_zero, hFU V,
            weightedFluxPos_mulVec_eq k (maxAbsEig d) P hdiag V, linear_combo_eq_mulVec]
        rw [hfn, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
      have hj := (isBouchutMatrix_iff_of_conj_diagonal hconj).mp hbm j
      rw [hconj, Matrix.diagonal_apply_eq]; exact hj
    · have hconj :
          (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
            jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V 1) 0 *
            (P : Matrix (Fin p) (Fin p) ℝ) =
          Matrix.diagonal (fun r ↦ (1 - 2 * c) + (-ξ⁻¹) *
            (sigmoidWeight k (d r) (maxAbsEig d) * d r -
              (1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r)) := by
        have hfn : (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V 1) =
            fun V ↦ ((1 - 2 * c) • (1 : Matrix (Fin p) (Fin p) ℝ) +
              (-ξ⁻¹) • ((P : Matrix (Fin p) (Fin p) ℝ) *
                Matrix.diagonal (fun r ↦ sigmoidWeight k (d r) (maxAbsEig d) * d r -
                  (1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r) *
                (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
          ext V i
          rw [weightedUpwindEq1DSigmoid_def, weightedUpwindEq1D_one, hFU V,
            weightedFluxPos_mulVec_eq k (maxAbsEig d) P hdiag V,
            weightedFluxNeg_mulVec_eq k (maxAbsEig d) P hdiag V]
          have hdiff_k :
              ((P : Matrix (Fin p) (Fin p) ℝ) *
                  Matrix.diagonal (fun r ↦ sigmoidWeight k (d r) (maxAbsEig d) * d r) *
                  (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V -
                ((P : Matrix (Fin p) (Fin p) ℝ) *
                  Matrix.diagonal (fun r ↦ (1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r) *
                  (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V =
              ((P : Matrix (Fin p) (Fin p) ℝ) *
                  Matrix.diagonal (fun r ↦ sigmoidWeight k (d r) (maxAbsEig d) * d r -
                    (1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r) *
                  (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ V := by
            rw [← Matrix.sub_mulVec, ← Matrix.sub_mul, ← Matrix.mul_sub]
            have hd_sub :
                Matrix.diagonal (fun r ↦ sigmoidWeight k (d r) (maxAbsEig d) * d r) -
                  Matrix.diagonal (fun r ↦ (1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r) =
                Matrix.diagonal (fun r ↦ sigmoidWeight k (d r) (maxAbsEig d) * d r -
                  (1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r) := by
              ext a b; by_cases hab : a = b <;> simp [hab]
            rw [hd_sub]
          rw [hdiff_k, sub_eq_add_neg, ← neg_smul, linear_combo_eq_mulVec]
        rw [hfn, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
      have hj := (isBouchutMatrix_iff_of_conj_diagonal hconj).mp hbm j
      rw [hconj, Matrix.diagonal_apply_eq]; exact hj
    · have hconj :
          (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
            jacobianMatrix (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V 2) 0 *
            (P : Matrix (Fin p) (Fin p) ℝ) =
          Matrix.diagonal (fun r ↦ c + (-ξ⁻¹) *
            ((1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r)) := by
        have hfn : (fun V ↦ weightedUpwindEq1DSigmoid c ξ k (maxAbsEig d) P d F V 2) =
            fun V ↦ (c • (1 : Matrix (Fin p) (Fin p) ℝ) +
              (-ξ⁻¹) • ((P : Matrix (Fin p) (Fin p) ℝ) *
                Matrix.diagonal (fun r ↦ (1 - sigmoidWeight k (d r) (maxAbsEig d)) * d r) *
                (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ))) *ᵥ V := by
          ext V i
          rw [weightedUpwindEq1DSigmoid_def, weightedUpwindEq1D_two, hFU V,
            weightedFluxNeg_mulVec_eq k (maxAbsEig d) P hdiag V, sub_eq_add_neg, ← neg_smul,
            linear_combo_eq_mulVec]
        rw [hfn, jacobianMatrix_mulVec_const, conj_WeightedDiag_eq]
      have hj := (isBouchutMatrix_iff_of_conj_diagonal hconj).mp hbm j
      rw [hconj, Matrix.diagonal_apply_eq]; exact hj
  have hb0 : ∀ j : Fin p, 0 ≤ c + ξ⁻¹ * max (d j) 0 := fun j ↦ by
    have h := hdiag_nonneg 0 j; rwa [hlim0, Matrix.diagonal_apply_eq] at h
  have hb1 : ∀ j : Fin p, 0 ≤ (1 - 2 * c) - ξ⁻¹ * |d j| := fun j ↦ by
    have h := hdiag_nonneg 1 j; rwa [hlim1, Matrix.diagonal_apply_eq] at h
  have hb2 : ∀ j : Fin p, 0 ≤ c - ξ⁻¹ * min (d j) 0 := fun j ↦ by
    have h := hdiag_nonneg 2 j; rwa [hlim2, Matrix.diagonal_apply_eq] at h
  have hc_nonneg : 0 ≤ c := by
    rcases le_or_gt 0 (d 0) with hd0 | hd0
    · have h20 := hb2 0; rw [min_eq_right hd0, mul_zero, sub_zero] at h20; exact h20
    · have h00 := hb0 0; rw [max_eq_right hd0.le, mul_zero, add_zero] at h00; exact h00
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |d j|)
  have hmax_eq : |d j₀| = maxAbsEig d := by rw [maxAbsEig_apply]; exact hj₀.symm
  have h1j := hb1 j₀
  rw [hmax_eq, ← div_eq_inv_mul] at h1j
  exact ⟨hc_nonneg, by linarith⟩

end BoundingC

/-! ### Joint Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-diagonal $2 \times 2$ acoustic wave Jacobian
$J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def acousticWaveMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Invertible right-eigenvector matrix unit for `acousticWaveMatrix` with eigenvalues $(1, -1)$. -/
noncomputable def acousticWaveEigenUnit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := Matrix.of ![![1, 1], ![1, -1]]
  inv := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -(1 / 2)]]
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num

/-- **Joint intended-domain witness and sharpness**: on the non-diagonal 2-component linear
acoustic wave system $F(U) = \begin{pmatrix} U_1 \\ U_0 \end{pmatrix}$ ($\lambda = \pm 1$) at CFL
number $\nu = 0.90$:
1. $J$ is genuinely non-diagonal (`¬ acousticWaveMatrix.IsDiag`),
2. $F$ is degree-1 homogeneous, smooth, and has constant Jacobian $J$ diagonalized by
   `acousticWaveEigenUnit`,
3. the diffusive parameter $c = 0.05 = \frac{1}{2}(1 - 0.90)$ satisfies `IsMonotoneNonDecreasing`,
4. $c = 0.10 > 0.05$ and $c = -0.05 < 0$ both violate `IsMonotoneNonDecreasing`. -/
theorem acousticWave_joint_bouchut_witness :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun U ↦ acousticWaveMatrix *ᵥ U
    let d : Fin 2 → ℝ := ![1, -1]
    ¬ acousticWaveMatrix.IsDiag ∧
      IsHomogeneousMap ℝ F ∧
      Differentiable ℝ F ∧
      (∀ U, jacobianMatrix F U = acousticWaveMatrix) ∧
      (↑acousticWaveEigenUnit⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * acousticWaveMatrix *
          (acousticWaveEigenUnit : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal d ∧
      maxAbsEig d = 1 ∧
      IsMonotoneNonDecreasing
        (weightedUpwindEq1DLimit (1 / 20) (cflLatticeSpeed 1 (9 / 10))
          acousticWaveEigenUnit d F) ∧
      ¬ IsMonotoneNonDecreasing
        (weightedUpwindEq1DLimit (1 / 10) (cflLatticeSpeed 1 (9 / 10))
          acousticWaveEigenUnit d F) ∧
      ¬ IsMonotoneNonDecreasing
        (weightedUpwindEq1DLimit (-(1 / 20)) (cflLatticeSpeed 1 (9 / 10))
          acousticWaveEigenUnit d F) := by
  intro F d
  have hnot_diag : ¬ acousticWaveMatrix.IsDiag := by
    intro hd
    have h01 : acousticWaveMatrix 0 1 = 0 := hd (by decide)
    norm_num [acousticWaveMatrix] at h01
  have hhom : IsHomogeneousMap ℝ F :=
    fun r U ↦ Matrix.mulVec_smul acousticWaveMatrix r U
  have hdiff : Differentiable ℝ F :=
    (Matrix.toLin' acousticWaveMatrix).toContinuousLinearMap.differentiable
  have hjac : ∀ U, jacobianMatrix F U = acousticWaveMatrix :=
    jacobianMatrix_mulVec_const acousticWaveMatrix
  have hconj :
      (↑acousticWaveEigenUnit⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * acousticWaveMatrix *
        (acousticWaveEigenUnit : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      norm_num [acousticWaveEigenUnit, acousticWaveMatrix, d]
  have hmax : maxAbsEig d = 1 := by
    apply le_antisymm
    · rw [maxAbsEig_apply, Finset.sup'_le_iff]
      intro j _; fin_cases j <;> norm_num [d]
    · have h0 := abs_le_maxAbsEig d 0
      norm_num [d] at h0
      exact h0
  have hmax_pos : 0 < maxAbsEig d := by rw [hmax]; exact one_pos
  have hiff : ∀ c : ℝ,
      IsMonotoneNonDecreasing
        (weightedUpwindEq1DLimit c (cflLatticeSpeed 1 (9 / 10)) acousticWaveEigenUnit d F) ↔
        0 ≤ c ∧ c ≤ (1 / 2 : ℝ) * (1 - 9 / 10) := by
    intro c
    have hcfl := weightedUpwindEq1DLimit_cfl_isMonotoneNonDecreasing_iff (c := c)
      (by norm_num : (0 : ℝ) < 9 / 10) acousticWaveEigenUnit hmax_pos hhom hdiff hjac hconj
    rwa [hmax] at hcfl
  refine ⟨hnot_diag, hhom, hdiff, hjac, hconj, hmax, ?_, ?_, ?_⟩
  · rw [hiff]; norm_num
  · rw [hiff]; norm_num
  · rw [hiff]; norm_num

/-- Counterexample witnessing that for a negative eigenvalue ($\lambda = -1$, $\xi = 1$,
$c = 1 / 4$), the misprinted condition $1 - 2c - \lambda / \xi \ge 0$ holds ($3 / 2 \ge 0$),
whereas $1 - 2c - |\lambda| / \xi = -1 / 2 < 0$ and `IsMonotoneNonDecreasing` fails. -/
theorem bouchut_abs_typo_counterexample :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun U ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ U
    let d : Fin 1 → ℝ := ![-1]
    0 ≤ (1 : ℝ) - 2 * (1 / 4) - d 0 / 1 ∧
      (1 : ℝ) - 2 * (1 / 4) - |d 0| / 1 < 0 ∧
      ¬ IsMonotoneNonDecreasing
        (weightedUpwindEq1DLimit (1 / 4) 1 (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) d F) := by
  intro F d
  have hhom : IsHomogeneousMap ℝ F :=
    fun r U ↦ Matrix.mulVec_smul (-1 : Matrix (Fin 1) (Fin 1) ℝ) r U
  have hdiff : Differentiable ℝ F :=
    (Matrix.toLin' (-1 : Matrix (Fin 1) (Fin 1) ℝ)).toContinuousLinearMap.differentiable
  have hjac : ∀ U, jacobianMatrix F U = (-1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    jacobianMatrix_mulVec_const (-1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hconj :
      (↑(1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ)⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) *
        (-1 : Matrix (Fin 1) (Fin 1) ℝ) *
        ((1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.diagonal d := by
    ext i j; fin_cases i; fin_cases j; simp [d]
  have hmax : maxAbsEig d = 1 := by
    apply le_antisymm
    · rw [maxAbsEig_apply, Finset.sup'_le_iff]; intro j _; fin_cases j; norm_num [d]
    · have h0 := abs_le_maxAbsEig d 0; norm_num [d] at h0; exact h0
  refine ⟨by norm_num [d], by norm_num [d], ?_⟩
  rw [weightedUpwindEq1DLimit_isMonotoneNonDecreasing_iff one_pos
    (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) hhom hdiff hjac hconj, hmax]
  norm_num

end Witnesses

end Papers.arxiv_2608_04283
