module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.Analysis.ODE.PowerLawKinetics
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2609_07265.BifurcationConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Mass-Action Reaction Networks, Stoichiometric Restrictions, and Higher Derivatives

Formalization of Sections 3.1, 4.1, and the mass-action derivative formulas of Section 5.1 of
Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `PosOrthant`, `vecMatPow`, `fderiv_vecMatPow`, `posStoichClass`: positive orthant, matrix
  exponentiation $x^M$, Fréchet derivative, and positive stoichiometric classes $S_K$.
- `exponentMatrix`, `exponentMatrixReal`, `productMatrix`, `massActionMap`, `HasRank`,
  `IsFullRankNetwork`, `IsQuadraticNetwork`, `IsBimolecularNetwork`: mass-action ODE $g(x, \kappa)$
  and structural network classes on `ODE.MassActionNetwork`.
- `fderiv_massActionMap_fst`, `fderiv_massActionMap_snd`, `quadForm_massActionMap`,
  `quadForm_massActionMap_diag`, `cubicForm_massActionMap_diag`,
  `dirParamStateJac_massActionMap`: first, second, third, and mixed state-parameter derivatives of
  $g(x, \kappa)$.
- `IsConservationMatrix`, `stoichRestrictedMap`, `IsDegenerateEquilibrium`, `IsDegenerateNetwork`,
  `rank_jacobian_dichotomy_of_finrank_ker_inf_eq_one`: conservation laws, stoichiometric
  restriction $\tilde{g}_K$, degenerate equilibria/networks, and Remark `\label{simplydegen}`.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`):
  - Section 3.1 (lines 250–253): `PosOrthant`, `vecMatPow`.
  - Section 4.1 (lines 453–485): `\label{eqODE}`,
    `stoichRestrictedMap`, `IsDegenerateEquilibrium`, `IsDegenerateNetwork`, `\label{simplydegen}`.
  - Section 5.1 (lines 814–829, 1088): `\label{eqwbhat1}`,
    `dirParamStateJac_massActionMap`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

private lemma mulVec_diagonal_eq {α m : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring α] (v w : m → α) : Matrix.diagonal v *ᵥ w = v * w :=
  funext (Matrix.mulVec_diagonal v w)

/-- Given a matrix `A`, a basis of `ker Aᵀ` can be arranged as the rows of a matrix `B`. -/
theorem exists_row_basis_of_ker_transpose {α β : Type*} [Fintype α] [Finite β]
    (A : Matrix α β ℝ) {r : ℕ}
    (hr : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = r) :
    ∃ B : Matrix (Fin r) α ℝ,
      LinearIndependent ℝ B ∧ Submodule.span ℝ (Set.range B) = LinearMap.ker Aᵀ.mulVecLin := by
  have := Fintype.ofFinite β
  let K := LinearMap.ker Aᵀ.mulVecLin
  let b : Module.Basis (Fin r) ℝ K := Module.finBasisOfFinrankEq ℝ K hr
  let B : Matrix (Fin r) α ℝ := Matrix.of fun i j ↦ (b i : α → ℝ) j
  refine ⟨B, b.linearIndependent.map' K.subtype K.ker_subtype, ?_⟩
  change Submodule.span ℝ (Set.range (K.subtype ∘ b)) = K
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- If the rows of `B` form a basis of `ker Aᵀ`, then `im A = ker B`. -/
theorem range_eq_ker_of_row_basis {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) {d : ℕ} (B : Matrix (Fin d) α ℝ) (hli : LinearIndependent ℝ B)
    (hspan : Submodule.span ℝ (Set.range B) = LinearMap.ker Aᵀ.mulVecLin)
    (hr : A.rank + d = Fintype.card α) :
    LinearMap.range A.mulVecLin = LinearMap.ker B.mulVecLin := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
    have hi : B i ∈ LinearMap.ker Aᵀ.mulVecLin := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hi
    change (B i) ⬝ᵥ (A *ᵥ x) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose A (B i), hi, zero_dotProduct]
  have hBr : B.rank = d := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin d)
  have hrn : B.rank + Module.finrank ℝ (LinearMap.ker B.mulVecLin) = Fintype.card α := by
    change Module.finrank ℝ (LinearMap.range B.mulVecLin) + _ = _
    rw [B.mulVecLin.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
  exact Submodule.eq_of_le_of_finrank_eq hle (by change A.rank = _; omega)

/-- Row count of a basis matrix `B` for `ker Aᵀ`. -/
theorem card_eq_of_row_basis {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) {d : ℕ} (B : Matrix (Fin d) α ℝ) (hli : LinearIndependent ℝ B)
    (hspan : Submodule.span ℝ (Set.range B) = LinearMap.ker Aᵀ.mulVecLin) :
    d = Fintype.card α - A.rank := by
  have hker : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = d := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hrn := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, hker, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-! ## Positive Orthant and Matrix Exponentiation -/

section PosOrthant

/-- The strictly positive orthant $\mathbb{R}^d_+ = \{x : \mathrm{Fin}\,d \to \mathbb{R} \mid
\forall i,\,0 < x_i\}$. -/
def PosOrthant (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 < x i}
theorem posOrthant_def (d : ℕ) : PosOrthant d = {x | ∀ i, 0 < x i} := by rfl
@[simp, grind =]
theorem mem_posOrthant_iff {d : ℕ} {x : Fin d → ℝ} : x ∈ PosOrthant d ↔ ∀ i, 0 < x i := Iff.rfl

/-- The strictly positive orthant is open in `Fin d → ℝ`. -/
theorem isOpen_posOrthant (d : ℕ) : IsOpen (PosOrthant d) := by
  have heq : PosOrthant d = ⋂ i : Fin d, {x : Fin d → ℝ | 0 < x i} := by ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- The all-ones vector lies in `PosOrthant d`. -/
theorem one_mem_posOrthant (d : ℕ) : (1 : Fin d → ℝ) ∈ PosOrthant d := fun _ ↦ one_pos

/-- Pointwise multiplication preserves `PosOrthant d`. -/
theorem mul_mem_posOrthant {d : ℕ} {x y : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (hy : y ∈ PosOrthant d) : x * y ∈ PosOrthant d := fun i ↦ mul_pos (hx i) (hy i)

/-- Pointwise inversion preserves `PosOrthant d`. -/
theorem inv_mem_posOrthant {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d) :
    x⁻¹ ∈ PosOrthant d := fun i ↦ inv_pos.mpr (hx i)

/-- Pointwise division preserves `PosOrthant d`. -/
theorem div_mem_posOrthant {d : ℕ} {x y : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (hy : y ∈ PosOrthant d) : x / y ∈ PosOrthant d := fun i ↦ div_pos (hx i) (hy i)

/-- Every coordinate of `x ∈ PosOrthant d` is nonzero. -/
theorem posOrthant_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d) (i : Fin d) :
    x i ≠ 0 := (hx i).ne'

end PosOrthant

section VecMatPow

/-- Entrywise matrix exponentiation $x^M$ sending row $r$ to `powerLawMonomial (M r) x`. -/
def vecMatPow {d : ℕ} {ι : Type*} (x : Fin d → ℝ) (M : Matrix ι (Fin d) ℝ) : ι → ℝ :=
  fun r ↦ powerLawMonomial (M r) x
theorem vecMatPow_def {d : ℕ} {ι : Type*} (x : Fin d → ℝ) (M : Matrix ι (Fin d) ℝ) :
    vecMatPow x M = fun r ↦ powerLawMonomial (M r) x := by rfl
@[simp, grind =]
theorem vecMatPow_apply {d : ℕ} {ι : Type*} (x : Fin d → ℝ) (M : Matrix ι (Fin d) ℝ) (r : ι) :
    vecMatPow x M r = powerLawMonomial (M r) x := by rfl

/-- For `x ∈ PosOrthant d`, every coordinate of `vecMatPow x M` is strictly positive. -/
theorem vecMatPow_pos {d : ℕ} {ι : Type*} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (M : Matrix ι (Fin d) ℝ) (r : ι) : 0 < vecMatPow x M r := powerLawMonomial_pos (M r) hx

/-- `vecMatPow` maps `PosOrthant d` into `PosOrthant k`. -/
theorem vecMatPow_mem_posOrthant {d k : ℕ} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (M : Matrix (Fin k) (Fin d) ℝ) : vecMatPow x M ∈ PosOrthant k := vecMatPow_pos hx M

/-- For `x ∈ PosOrthant d`, every coordinate of `vecMatPow x M` is nonzero. -/
theorem vecMatPow_ne_zero {d : ℕ} {ι : Type*} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (M : Matrix ι (Fin d) ℝ) (r : ι) : vecMatPow x M r ≠ 0 := (vecMatPow_pos hx M r).ne'

@[simp, grind =] theorem vecMatPow_one {d : ℕ} (x : Fin d → ℝ) :
    vecMatPow x (1 : Matrix (Fin d) (Fin d) ℝ) = x := by
  ext r; rw [vecMatPow_apply, powerLawMonomial_def, Finset.prod_eq_single r]
  · simp [Real.rpow_one]
  · intro j _ hjr; simp [Matrix.one_apply_ne (Ne.symm hjr)]
  · intro hr; exact absurd (Finset.mem_univ r) hr

@[simp, grind =] theorem vecMatPow_zero {d : ℕ} {ι : Type*} (x : Fin d → ℝ) :
    vecMatPow x (0 : Matrix ι (Fin d) ℝ) = 1 := by
  ext r; simp [vecMatPow_apply, powerLawMonomial_def]

/-- Matrix-exponentiation addition law on `PosOrthant`: $x^{M_1 + M_2} = x^{M_1} \circ x^{M_2}$. -/
theorem vecMatPow_add {d : ℕ} {ι : Type*} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (M₁ M₂ : Matrix ι (Fin d) ℝ) :
    vecMatPow x (M₁ + M₂) = vecMatPow x M₁ * vecMatPow x M₂ := by
  ext r; simp only [vecMatPow_apply, powerLawMonomial_def, Pi.mul_apply, Matrix.add_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_add (hx j) (M₁ r j) (M₂ r j)

/-- Matrix-exponentiation negation law on `PosOrthant`: $x^{-M} = (x^M)^{-1}$. -/
theorem vecMatPow_neg {d : ℕ} {ι : Type*} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (M : Matrix ι (Fin d) ℝ) : vecMatPow x (-M) = (vecMatPow x M)⁻¹ := by
  ext r; simp only [vecMatPow_apply, powerLawMonomial_def, Pi.inv_apply, Matrix.neg_apply,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_neg (hx j).le (M r j)

/-- Matrix-exponentiation subtraction law on `PosOrthant`: $x^{M_1 - M_2} = x^{M_1} / x^{M_2}$. -/
theorem vecMatPow_sub {d : ℕ} {ι : Type*} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (M₁ M₂ : Matrix ι (Fin d) ℝ) :
    vecMatPow x (M₁ - M₂) = vecMatPow x M₁ / vecMatPow x M₂ := by
  rw [sub_eq_add_neg, vecMatPow_add hx, vecMatPow_neg hx, div_eq_mul_inv]

/-- Base-product law on `PosOrthant`: $(x \circ y)^M = x^M \circ y^M$. -/
theorem vecMatPow_mul_vec {d : ℕ} {ι : Type*} {x y : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (hy : y ∈ PosOrthant d) (M : Matrix ι (Fin d) ℝ) :
    vecMatPow (x * y) M = vecMatPow x M * vecMatPow y M := by
  ext r; simp only [vecMatPow_apply, powerLawMonomial_def, Pi.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Real.mul_rpow (hx j).le (hy j).le

/-- Base-inversion law on `PosOrthant`: $(x^{-1})^M = (x^M)^{-1}$. -/
theorem vecMatPow_inv_vec {d : ℕ} {ι : Type*} {x : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (M : Matrix ι (Fin d) ℝ) : vecMatPow x⁻¹ M = (vecMatPow x M)⁻¹ := by
  ext r; simp only [vecMatPow_apply, powerLawMonomial_def, Pi.inv_apply, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Real.inv_rpow (hx j).le (M r j)

/-- Base-quotient law on `PosOrthant`: $(x / y)^M = x^M / y^M$. -/
theorem vecMatPow_div_vec {d : ℕ} {ι : Type*} {x y : Fin d → ℝ} (hx : x ∈ PosOrthant d)
    (hy : y ∈ PosOrthant d) (M : Matrix ι (Fin d) ℝ) :
    vecMatPow (x / y) M = vecMatPow x M / vecMatPow y M := by
  rw [div_eq_mul_inv, vecMatPow_mul_vec hx (inv_mem_posOrthant hy), vecMatPow_inv_vec hy,
    div_eq_mul_inv]

/-- Nested matrix-power associativity on `PosOrthant`: $(x^{M_1})^{M_2} = x^{M_2 M_1}$. -/
theorem vecMatPow_vecMatPow {d₁ d₂ : ℕ} {ι : Type*} {x : Fin d₁ → ℝ} (hx : x ∈ PosOrthant d₁)
    (M₁ : Matrix (Fin d₂) (Fin d₁) ℝ) (M₂ : Matrix ι (Fin d₂) ℝ) :
    vecMatPow (vecMatPow x M₁) M₂ = vecMatPow x (M₂ * M₁) := by
  ext r
  rw [vecMatPow_apply, vecMatPow_apply,
    powerLawMonomial_eq_exp_sum_log (M₂ r) (vecMatPow_pos hx M₁),
    powerLawMonomial_eq_exp_sum_log ((M₂ * M₁) r) hx]
  congr 1
  have hlog (k : Fin d₂) : Real.log (vecMatPow x M₁ k) = ∑ j : Fin d₁, M₁ k j * Real.log (x j) := by
    rw [vecMatPow_apply, powerLawMonomial_eq_exp_sum_log (M₁ k) hx, Real.log_exp]
  simp_rw [hlog, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Smoothness (`C^∞`) of `x ↦ vecMatPow x M` at any `x₀ ∈ PosOrthant d`. -/
theorem contDiffAt_vecMatPow {d : ℕ} {ι : Type*} [Fintype ι] (M : Matrix ι (Fin d) ℝ)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ PosOrthant d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x ↦ vecMatPow x M) x₀ :=
  contDiffAt_pi.mpr fun r ↦ contDiffAt_powerLawMonomial (M r) hx₀

/-- First Fréchet derivative of `x ↦ vecMatPow x M` on `PosOrthant d`:
$D(x \mapsto x^M)(x_0)\,dx = x_0^M \circ (M (dx / x_0))$. -/
theorem fderiv_vecMatPow {d : ℕ} {ι : Type*} [Finite ι] (M : Matrix ι (Fin d) ℝ)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ PosOrthant d) (dx : Fin d → ℝ) :
    fderiv ℝ (fun x ↦ vecMatPow x M) x₀ dx = vecMatPow x₀ M * (M *ᵥ (dx / x₀)) := by
  have := Fintype.ofFinite ι
  have hdiff : ∀ r : ι, DifferentiableAt ℝ (fun x ↦ vecMatPow x M r) x₀ := fun r ↦
    (contDiffAt_powerLawMonomial (M r) hx₀).differentiableAt (by simp)
  rw [fderiv_pi hdiff]; ext r
  simp only [ContinuousLinearMap.pi_apply, Pi.mul_apply, vecMatPow_apply]
  rw [fderiv_powerLawMonomial_apply (M r) hx₀ dx, powerLawMoment1_eq_dotProduct, relDir_def]; rfl

/-- Diagonal-matrix form of `fderiv_vecMatPow`. -/
theorem fderiv_vecMatPow_eq_diagonal {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι (Fin d) ℝ) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ PosOrthant d) (dx : Fin d → ℝ) :
    fderiv ℝ (fun x ↦ vecMatPow x M) x₀ dx =
      Matrix.diagonal (vecMatPow x₀ M) *ᵥ (M *ᵥ (dx / x₀)) := by
  rw [fderiv_vecMatPow M hx₀ dx, mulVec_diagonal_eq]

end VecMatPow

/-- Positive stoichiometric class $S_K = \{x \in \mathbb{R}^n_+ \mid Z x = K\}$. -/
def posStoichClass {n d : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (K : Fin d → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ PosOrthant n | Z *ᵥ x = K}
theorem posStoichClass_def {n d : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (K : Fin d → ℝ) :
    posStoichClass Z K = {x ∈ PosOrthant n | Z *ᵥ x = K} := by rfl
@[simp, grind =] theorem mem_posStoichClass_iff {n d : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (K : Fin d → ℝ) (x : Fin n → ℝ) :
    x ∈ posStoichClass Z K ↔ x ∈ PosOrthant n ∧ Z *ᵥ x = K := Iff.rfl

/-! ## Mass-Action Networks, Structural Classes, and Higher Derivatives -/

section KineticsAndStructure

variable {n m : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R)

/-- The $m \times n$ integer exponent matrix $A$ of source complex stoichiometries. -/
def exponentMatrix : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun j i ↦ M.complexMatrix i (M.sourceComplex j)
theorem exponentMatrix_def :
    exponentMatrix M = Matrix.of fun j i ↦ M.complexMatrix i (M.sourceComplex j) := by rfl
@[simp, grind =] theorem exponentMatrix_apply (j : Fin m) (i : Fin n) :
    exponentMatrix M j i = M.complexMatrix i (M.sourceComplex j) := by rfl

/-- Real-valued cast `A : Matrix (Fin m) (Fin n) ℝ` of the exponent matrix. -/
def exponentMatrixReal : Matrix (Fin m) (Fin n) ℝ := (exponentMatrix M).map Nat.cast
theorem exponentMatrixReal_def : exponentMatrixReal M = (exponentMatrix M).map Nat.cast := by rfl
@[simp, grind =] theorem exponentMatrixReal_apply (j : Fin m) (i : Fin n) :
    exponentMatrixReal M j i = (M.complexMatrix i (M.sourceComplex j) : ℝ) := by rfl

/-- The $m \times n$ integer product matrix ($\Gamma^\top + A$) of target complex stoichiometries.
-/
def productMatrix : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun j i ↦ M.complexMatrix i (M.targetComplex j)
theorem productMatrix_def :
    productMatrix M = Matrix.of fun j i ↦ M.complexMatrix i (M.targetComplex j) := by rfl
@[simp, grind =] theorem productMatrix_apply (j : Fin m) (i : Fin n) :
    productMatrix M j i = M.complexMatrix i (M.targetComplex j) := by rfl

/-- Real cast of `productMatrix M` equals `(M.stoichiometricMatrixRing ℝ)ᵀ + exponentMatrixReal M`.
-/
theorem productMatrix_map_real_eq :
    (productMatrix M).map (Nat.cast : ℕ → ℝ) =
      (M.stoichiometricMatrixRing ℝ)ᵀ + exponentMatrixReal M := by
  ext j i; simp [MassActionNetwork.stoichiometricMatrixRing_apply]

/-- Parameterized mass-action vector field $g(x, \kappa)$ on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
def massActionMap (p : (Fin n → ℝ) × (Fin m → ℝ)) : Fin n → ℝ :=
  (M.withRate p.2).massActionDrift p.1
theorem massActionMap_def (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    massActionMap M p = (M.withRate p.2).massActionDrift p.1 := by rfl
@[simp, grind =]
theorem massActionMap_apply (x : Fin n → ℝ) (k : Fin m → ℝ) (i : Fin n) :
    massActionMap M (x, k) i =
      ∑ j : Fin m, M.stoichiometricMatrixRing ℝ i j *
        (k j * M.complexMonomial x (M.sourceComplex j)) := by
  rw [massActionMap_def, MassActionNetwork.massActionDrift_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MassActionNetwork.massActionFlux_def, MassActionNetwork.stoichiometricMatrixRing_withRate,
    MassActionNetwork.withRate_rate, MassActionNetwork.complexMonomial_withRate,
    MassActionNetwork.withRate_sourceComplex]

@[simp, grind =]
theorem massActionMap_withRate {S : Type*} (k' : Fin m → S) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    massActionMap (M.withRate k') p = massActionMap M p := by rfl

/-- Matrix-exponentiation form of the mass-action ODE: $g(x, \kappa) = \Gamma(\kappa \circ x^A)$. -/
theorem massActionMap_eq_mulVec (x : Fin n → ℝ) (k : Fin m → ℝ) :
    massActionMap M (x, k) =
      M.stoichiometricMatrixRing ℝ *ᵥ (k * vecMatPow x (exponentMatrixReal M)) := by
  ext i; rw [massActionMap_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Pi.mul_apply, vecMatPow_apply, powerLawMonomial_def, exponentMatrixReal_apply,
    Real.rpow_natCast, M.complexMonomial_def]

/-- Identification of `massActionMap M (x, k)` with `ODE.powerLawDrift`. -/
theorem massActionMap_eq_powerLawDrift (x : Fin n → ℝ) (k : Fin m → ℝ) :
    massActionMap M (x, k) =
      powerLawDrift (M.stoichiometricMatrixRing ℝ) (exponentMatrixReal M) k x := by
  rw [massActionMap_def]
  exact (powerLawDrift_eq_massActionDrift (M.withRate k) (exponentMatrixReal M)
    (fun i j ↦ by simp) x).symm

/-- Every value of `massActionMap M` lies in `M.stoichiometricSubspace ℝ`. -/
theorem massActionMap_mem_stoichiometricSubspace (x : Fin n → ℝ) (k : Fin m → ℝ) :
    massActionMap M (x, k) ∈ M.stoichiometricSubspace ℝ := by
  rw [massActionMap_def, ← MassActionNetwork.stoichiometricSubspace_withRate (M := M) (k := k)]
  exact (M.withRate k).massActionDrift_mem_stoichiometricSubspace x

/-- Joint smoothness of `massActionMap M`. -/
theorem contDiff_massActionMap : ContDiff ℝ ⊤ (massActionMap M) := by
  rw [contDiff_pi]; intro i
  have hfun : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ massActionMap M p i) =
      fun p ↦ ∑ j : Fin m, M.stoichiometricMatrixRing ℝ i j *
        (p.2 j * ∏ l : Fin n, p.1 l ^ M.complexMatrix l (M.sourceComplex j)) := by
    ext p; rw [massActionMap_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [MassActionNetwork.complexMonomial_def]
  rw [hfun]
  refine ContDiff.sum fun j _ ↦ contDiff_const.mul
    (((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp contDiff_snd).mul
      (contDiff_prod fun l _ ↦ ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l).comp contDiff_fst).pow _))

/-- `M.stoichiometricRank ℝ` equals `(M.stoichiometricMatrixRing ℝ).rank`. -/
theorem stoichiometricRank_eq_rank :
    M.stoichiometricRank ℝ = (M.stoichiometricMatrixRing ℝ).rank := by
  rw [MassActionNetwork.stoichiometricRank_def,
    MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin, Matrix.rank]

/-- `M.stoichiometricRank ℝ` is at most the species count `n`. -/
theorem stoichiometricRank_le_species : M.stoichiometricRank ℝ ≤ n := by
  rw [stoichiometricRank_eq_rank]
  exact (M.stoichiometricMatrixRing ℝ).rank_le_card_height.trans (Fintype.card_fin n).le

/-- `M.stoichiometricRank ℝ` is at most the reaction count `m`. -/
theorem stoichiometricRank_le_reactions : M.stoichiometricRank ℝ ≤ m := by
  rw [stoichiometricRank_eq_rank]
  exact (M.stoichiometricMatrixRing ℝ).rank_le_card_width.trans (Fintype.card_fin m).le

/-- A network has stoichiometric rank `r` over `ℝ`. -/
def HasRank (r : ℕ) : Prop := M.stoichiometricRank ℝ = r
theorem hasRank_def (r : ℕ) : HasRank M r = (M.stoichiometricRank ℝ = r) := by rfl
@[simp, grind =] theorem hasRank_iff (r : ℕ) :
    HasRank M r ↔ (M.stoichiometricMatrixRing ℝ).rank = r := by
  rw [hasRank_def, stoichiometricRank_eq_rank]

/-- A network has full rank when its stoichiometric rank equals the number of species `n`. -/
def IsFullRankNetwork : Prop := M.stoichiometricRank ℝ = n
theorem isFullRankNetwork_def : IsFullRankNetwork M = (M.stoichiometricRank ℝ = n) := by rfl
@[simp, grind =] theorem isFullRankNetwork_iff :
    IsFullRankNetwork M ↔ M.stoichiometricRank ℝ = n := Iff.rfl

/-- `IsFullRankNetwork M` holds iff `M.stoichiometricSubspace ℝ = ⊤`. -/
theorem isFullRankNetwork_iff_stoichiometricSubspace_eq_top :
    IsFullRankNetwork M ↔ M.stoichiometricSubspace ℝ = ⊤ := by
  rw [isFullRankNetwork_iff, MassActionNetwork.stoichiometricRank_def]
  exact ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun ℝ).symm),
    fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun]⟩

/-- A network is quadratic if every source complex has total molecularity at most `2`. -/
def IsQuadraticNetwork : Prop := ∀ j : Fin m, ∑ i : Fin n, exponentMatrix M j i ≤ 2
theorem isQuadraticNetwork_def :
    IsQuadraticNetwork M = (∀ j : Fin m, ∑ i : Fin n, exponentMatrix M j i ≤ 2) := by rfl
@[simp, grind =] theorem isQuadraticNetwork_iff :
    IsQuadraticNetwork M ↔ ∀ j : Fin m, ∑ i : Fin n, exponentMatrix M j i ≤ 2 := Iff.rfl

/-- A network is bimolecular if source and product complexes have molecularity at most `2`. -/
def IsBimolecularNetwork : Prop :=
  IsQuadraticNetwork M ∧ ∀ j : Fin m, ∑ i : Fin n, productMatrix M j i ≤ 2
theorem isBimolecularNetwork_def :
    IsBimolecularNetwork M =
      (IsQuadraticNetwork M ∧ ∀ j : Fin m, ∑ i : Fin n, productMatrix M j i ≤ 2) := by rfl
@[simp, grind =] theorem isBimolecularNetwork_iff :
    IsBimolecularNetwork M ↔
      IsQuadraticNetwork M ∧ ∀ j : Fin m, ∑ i : Fin n, productMatrix M j i ≤ 2 := Iff.rfl

/-- Every bimolecular network is quadratic. -/
theorem IsBimolecularNetwork.isQuadraticNetwork {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (h : IsBimolecularNetwork M) : IsQuadraticNetwork M := (isBimolecularNetwork_iff M).mp h |>.1

end KineticsAndStructure

section Derivatives

variable {n m : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R)

private lemma iteratedFDeriv_massActionMap_fst_eq {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    (k₀ : Fin m → ℝ) (r : ℕ) (v : Fin r → Fin n → ℝ) :
    iteratedFDeriv ℝ r (fun x ↦ massActionMap M (x, k₀)) x₀ v =
      M.stoichiometricMatrixRing ℝ *ᵥ fun j ↦
        iteratedFDeriv ℝ r (fun y ↦ powerLawRate (exponentMatrixReal M) k₀ y j) x₀ v := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (M.stoichiometricMatrixRing ℝ).mulVecLin.toContinuousLinearMap
  let Rmap : (Fin n → ℝ) → (Fin m → ℝ) := fun x j ↦ powerLawRate (exponentMatrixReal M) k₀ x j
  have hcomp : (fun x ↦ massActionMap M (x, k₀)) = L ∘ Rmap := by
    ext x i; rw [massActionMap_eq_powerLawDrift]; rfl
  have hR : ContDiffAt ℝ (⊤ : ℕ∞) Rmap x₀ :=
    contDiffAt_pi.mpr fun j ↦ contDiffAt_powerLawRate (exponentMatrixReal M) k₀ hx₀ j
  rw [hcomp, L.iteratedFDeriv_comp_left hR (WithTop.coe_le_coe.mpr le_top)]
  change M.stoichiometricMatrixRing ℝ *ᵥ ((iteratedFDeriv ℝ r Rmap x₀) v) = _
  congr 1; ext j
  let πj : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j
  exact (DFunLike.congr_fun
    (πj.iteratedFDeriv_comp_left hR (i := r) (WithTop.coe_le_coe.mpr le_top)) v).symm

/-- State Fréchet derivative of `massActionMap M` at `x₀ ∈ PosOrthant n`:
$g_x(x_0, \kappa_0)\,dx = \Gamma D_{\kappa_0 \circ x_0^A} A (dx / x_0)$. -/
theorem fderiv_massActionMap_fst {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) (k₀ : Fin m → ℝ)
    (dx : Fin n → ℝ) :
    fderiv ℝ (fun x ↦ massActionMap M (x, k₀)) x₀ dx =
      M.stoichiometricMatrixRing ℝ *ᵥ
        (Matrix.diagonal (k₀ * vecMatPow x₀ (exponentMatrixReal M)) *ᵥ
          (exponentMatrixReal M *ᵥ (dx / x₀))) := by
  have h1 := iteratedFDeriv_massActionMap_fst_eq M hx₀ k₀ 1 ![dx]
  have hf : fderiv ℝ (fun x ↦ massActionMap M (x, k₀)) x₀ dx =
      iteratedFDeriv ℝ 1 (fun x ↦ massActionMap M (x, k₀)) x₀ ![dx] := by
    simp [iteratedFDeriv_one_apply]
  rw [hf, h1, mulVec_diagonal_eq]; congr 1; ext j
  have hfj : iteratedFDeriv ℝ 1 (fun y ↦ powerLawRate (exponentMatrixReal M) k₀ y j) x₀ ![dx] =
      fderiv ℝ (fun y ↦ powerLawRate (exponentMatrixReal M) k₀ y j) x₀ dx := by
    simp [iteratedFDeriv_one_apply]
  rw [hfj, fderiv_powerLawRate_apply (exponentMatrixReal M) k₀ hx₀ j dx, powerLawRate_def,
    powerLawMoment1_eq_dotProduct, relDir_def]; rfl

/-- Entrywise-multiplication form of `stateJac (massActionMap M)` at `x₀ ∈ PosOrthant n`. -/
theorem stateJac_massActionMap {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) (k₀ : Fin m → ℝ)
    (dx : Fin n → ℝ) :
    stateJac (massActionMap M) (x₀, k₀) dx =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) * (exponentMatrixReal M *ᵥ (dx / x₀))) := by
  rw [stateJac_apply, fderiv_massActionMap_fst M hx₀ k₀ dx, mulVec_diagonal_eq]

/-- General rate Fréchet derivative of `massActionMap M`: $g_\kappa(x_0, \kappa_0)\,d\kappa =
\Gamma(x_0^A \circ d\kappa)$. -/
theorem fderiv_massActionMap_snd_general (x₀ : Fin n → ℝ) (k₀ dk : Fin m → ℝ) :
    fderiv ℝ (fun k ↦ massActionMap M (x₀, k)) k₀ dk =
      M.stoichiometricMatrixRing ℝ *ᵥ (vecMatPow x₀ (exponentMatrixReal M) * dk) := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (M.stoichiometricMatrixRing ℝ *
      Matrix.diagonal (vecMatPow x₀ (exponentMatrixReal M))).mulVecLin.toContinuousLinearMap
  have hfun : (fun k ↦ massActionMap M (x₀, k)) = ⇑L := by
    ext k i; rw [massActionMap_eq_mulVec]
    change (M.stoichiometricMatrixRing ℝ *ᵥ (k * vecMatPow x₀ (exponentMatrixReal M))) i =
      ((M.stoichiometricMatrixRing ℝ *
        Matrix.diagonal (vecMatPow x₀ (exponentMatrixReal M))) *ᵥ k) i
    rw [← Matrix.mulVec_mulVec, mulVec_diagonal_eq, mul_comm k]
  rw [hfun, ContinuousLinearMap.fderiv]
  change (M.stoichiometricMatrixRing ℝ *
    Matrix.diagonal (vecMatPow x₀ (exponentMatrixReal M))) *ᵥ dk = _
  rw [← Matrix.mulVec_mulVec, mulVec_diagonal_eq]

/-- Rate Fréchet derivative of `massActionMap M` at `k₀ ∈ PosOrthant m`:
$g_\kappa(x_0, \kappa_0)\,d\kappa = \Gamma D_{\kappa_0 \circ x_0^A} (d\kappa / \kappa_0)$. -/
theorem fderiv_massActionMap_snd (x₀ : Fin n → ℝ) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m)
    (dk : Fin m → ℝ) :
    fderiv ℝ (fun k ↦ massActionMap M (x₀, k)) k₀ dk =
      M.stoichiometricMatrixRing ℝ *ᵥ
        (Matrix.diagonal (k₀ * vecMatPow x₀ (exponentMatrixReal M)) *ᵥ (dk / k₀)) := by
  rw [fderiv_massActionMap_snd_general M x₀ k₀ dk, mulVec_diagonal_eq]; congr 1; ext j
  simp only [Pi.mul_apply, Pi.div_apply]; have hkj := posOrthant_ne_zero hk₀ j; field_simp

/-- `paramDeriv (massActionMap M)` at `k₀ ∈ PosOrthant m`. -/
theorem paramDeriv_massActionMap (x₀ : Fin n → ℝ) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m)
    (dk : Fin m → ℝ) :
    paramDeriv (massActionMap M) (x₀, k₀) dk =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) * (dk / k₀)) := by
  rw [paramDeriv_apply, fderiv_massActionMap_snd M x₀ hk₀ dk, mulVec_diagonal_eq]

/-- `paramPartial (massActionMap M)` at `k₀ ∈ PosOrthant m`. -/
theorem paramPartial_massActionMap (x₀ : Fin n → ℝ) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m)
    (i : Fin m) :
    paramPartial (massActionMap M) (x₀, k₀) i =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) * (Pi.single i 1 / k₀)) := by
  rw [paramPartial_def, paramDeriv_massActionMap M x₀ hk₀]

/-- `dirParamDeriv (massActionMap M)` at `k₀ ∈ PosOrthant m`. -/
theorem dirParamDeriv_massActionMap (x₀ : Fin n → ℝ) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m)
    (i j : Fin m) (K₁ K₂ : ℝ) :
    dirParamDeriv (massActionMap M) (x₀, k₀) i j K₁ K₂ =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) *
          ((K₁ • Pi.single i 1 + K₂ • Pi.single j 1) / k₀)) := by
  rw [dirParamDeriv_eq_paramDeriv, paramDeriv_massActionMap M x₀ hk₀]

/-- Second Taylor bilinear form $\widehat{B}(\hat{q}, \hat{h})$ of `massActionMap M` at
`x₀ ∈ PosOrthant n`. -/
theorem quadForm_massActionMap {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    (k₀ : Fin m → ℝ) (qHat hHat : Fin n → ℝ) :
    quadForm (massActionMap M) (x₀, k₀) qHat hHat =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) *
          ((exponentMatrixReal M *ᵥ (qHat / x₀)) * (exponentMatrixReal M *ᵥ (hHat / x₀)) -
            exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat / x₀)))) := by
  rw [quadForm_def, iteratedFDeriv_massActionMap_fst_eq M hx₀ k₀ 2 ![qHat, hHat]]; congr 1; ext j
  rw [iteratedFDeriv_two_powerLawRate_apply (exponentMatrixReal M) k₀ hx₀ j qHat hHat,
    powerLawRate_def, powerLawMoment1_eq_dotProduct, powerLawMoment1_eq_dotProduct]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, relDir_apply, vecMatPow_apply,
    Matrix.mulVec, dotProduct]
  congr 2; congr 1; exact funext fun i ↦ by ring

/-- Diagonal second Taylor form $\widehat{B}(\hat{q}, \hat{q})$ of `massActionMap M`. -/
theorem quadForm_massActionMap_diag {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    (k₀ : Fin m → ℝ) (qHat : Fin n → ℝ) :
    quadForm (massActionMap M) (x₀, k₀) qHat qHat =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) *
          ((exponentMatrixReal M *ᵥ (qHat / x₀)) ^ 2 -
            exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) := by
  rw [quadForm_massActionMap M hx₀ k₀ qHat qHat]; simp only [← sq]

/-- Diagonal third Taylor form $\widehat{C}(\hat{q}, \hat{q}, \hat{q})$ of `massActionMap M`. -/
theorem cubicForm_massActionMap_diag {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    (k₀ : Fin m → ℝ) (qHat : Fin n → ℝ) :
    cubicForm (massActionMap M) (x₀, k₀) qHat qHat qHat =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) *
          ((exponentMatrixReal M *ᵥ (qHat / x₀)) ^ 3 -
            3 • ((exponentMatrixReal M *ᵥ (qHat / x₀)) *
              (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) +
            2 • (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 3)))) := by
  rw [cubicForm_def, iteratedFDeriv_massActionMap_fst_eq M hx₀ k₀ 3 ![qHat, qHat, qHat]]
  congr 1; ext j
  rw [iteratedFDeriv_three_powerLawRate_diag (exponentMatrixReal M) k₀ hx₀ j qHat,
    powerLawRate_def, powerLawMoment1_eq_dotProduct, powerLawMoment2_eq_sum_relDir,
    powerLawMoment3_eq_sum_relDir]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.div_apply,
    Pi.smul_apply, relDir_apply, vecMatPow_apply, Matrix.mulVec, dotProduct]; ring

/-- Mixed directional parameter-state derivative $\mathcal{D}[\partial_x g]\hat{q}$ of
`massActionMap M` at `(x₀, k₀) ∈ PosOrthant n × PosOrthant m`:
$\mathcal{D}[\partial_x g]\hat{q} = \Gamma(c_0 \circ \hat{v} \circ \theta)$. -/
theorem dirParamStateJac_massActionMap {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) (i j : Fin m) (K₁ K₂ : ℝ) (qHat : Fin n → ℝ) :
    dirParamStateJac (massActionMap M) (x₀, k₀) i j K₁ K₂ qHat =
      M.stoichiometricMatrixRing ℝ *ᵥ
        ((k₀ * vecMatPow x₀ (exponentMatrixReal M)) *
          ((exponentMatrixReal M *ᵥ (qHat / x₀)) *
            ((K₁ • Pi.single i 1 + K₂ • Pi.single j 1) / k₀))) := by
  let w : Fin m → ℝ := vecMatPow x₀ (exponentMatrixReal M) * (exponentMatrixReal M *ᵥ (qHat / x₀))
  let L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (M.stoichiometricMatrixRing ℝ * Matrix.diagonal w).mulVecLin.toContinuousLinearMap
  have hfun : (fun k ↦ stateJac (massActionMap M) (x₀, k) qHat) = ⇑L := by
    ext1 k; rw [stateJac_massActionMap M hx₀ k qHat]
    change M.stoichiometricMatrixRing ℝ *ᵥ
        ((k * vecMatPow x₀ (exponentMatrixReal M)) * (exponentMatrixReal M *ᵥ (qHat / x₀))) =
      (M.stoichiometricMatrixRing ℝ * Matrix.diagonal w) *ᵥ k
    rw [← Matrix.mulVec_mulVec, mulVec_diagonal_eq]
    congr 1; ext l; simp only [w, Pi.mul_apply]; ring
  rw [dirParamStateJac_eq_fderiv, hfun, ContinuousLinearMap.fderiv]
  change (M.stoichiometricMatrixRing ℝ * Matrix.diagonal w) *ᵥ
      (K₁ • Pi.single i 1 + K₂ • Pi.single j 1) = _
  rw [← Matrix.mulVec_mulVec, mulVec_diagonal_eq]
  congr 1; ext l
  have hkl := posOrthant_ne_zero hk₀ l
  simp only [w, Pi.mul_apply, Pi.div_apply]; field_simp

/-- The state Fréchet derivative of `massActionMap M` maps into `M.stoichiometricSubspace ℝ`. -/
theorem fderiv_massActionMap_fst_mem_stoichiometricSubspace (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (dx : Fin n → ℝ) :
    fderiv ℝ (fun x ↦ massActionMap M (x, k₀)) x₀ dx ∈ M.stoichiometricSubspace ℝ := by
  let L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (M.stoichiometricMatrixRing ℝ).mulVecLin.toContinuousLinearMap
  let Rmap : (Fin n → ℝ) → (Fin m → ℝ) := fun x j ↦ k₀ j * M.complexMonomial x (M.sourceComplex j)
  have hcomp : (fun x ↦ massActionMap M (x, k₀)) = L ∘ Rmap := by
    ext x i; rw [massActionMap_apply]; rfl
  have hR : DifferentiableAt ℝ Rmap x₀ := differentiableAt_pi.mpr fun j ↦
    ((contDiff_const.mul (M.contDiff_complexMonomial (M.sourceComplex j))).differentiable
      (by simp) x₀)
  rw [hcomp, (L.hasFDerivAt.comp x₀ hR.hasFDerivAt).fderiv,
    MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin]
  exact ⟨fderiv ℝ Rmap x₀ dx, rfl⟩

/-- `range (stateJac (massActionMap M) (x₀, k₀)) ≤ M.stoichiometricSubspace ℝ`. -/
theorem range_fderiv_massActionMap_fst_le (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    LinearMap.range (fderiv ℝ (fun x ↦ massActionMap M (x, k₀)) x₀).toLinearMap ≤
      M.stoichiometricSubspace ℝ := by
  rintro _ ⟨dx, rfl⟩; exact fderiv_massActionMap_fst_mem_stoichiometricSubspace M x₀ k₀ dx

end Derivatives

/-! ## Conservation Laws, Stoichiometric Classes, and Degeneracy -/

section ConservationAndRestriction

variable {n m : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R)

/-- A conservation matrix `Z : Matrix (Fin d) (Fin n) ℝ` has rows forming a basis of `ker Γᵀ`. -/
def IsConservationMatrix {d : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  LinearIndependent ℝ Z ∧
    Submodule.span ℝ (Set.range Z) = LinearMap.ker (M.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin
theorem isConservationMatrix_def {d : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) :
    IsConservationMatrix M Z =
      (LinearIndependent ℝ Z ∧
        Submodule.span ℝ (Set.range Z) =
          LinearMap.ker (M.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin) := by rfl
@[simp, grind =] theorem isConservationMatrix_iff {d : ℕ} {Z : Matrix (Fin d) (Fin n) ℝ} :
    IsConservationMatrix M Z ↔
      LinearIndependent ℝ Z ∧
        Submodule.span ℝ (Set.range Z) =
          LinearMap.ker (M.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin := Iff.rfl

/-- Row count of a conservation matrix equals `n - M.stoichiometricRank ℝ`. -/
theorem IsConservationMatrix.card_eq {M : MassActionNetwork (Fin n) κ (Fin m) R} {d : ℕ}
    {Z : Matrix (Fin d) (Fin n) ℝ} (hZ : IsConservationMatrix M Z) :
    d = n - M.stoichiometricRank ℝ := by
  rcases (isConservationMatrix_iff M).mp hZ with ⟨hli, hsp⟩
  have h := card_eq_of_row_basis (M.stoichiometricMatrixRing ℝ) Z hli hsp
  rw [stoichiometricRank_eq_rank]; simpa using h

/-- Rank of a conservation matrix equals its row count `d`. -/
theorem IsConservationMatrix.rank_eq {M : MassActionNetwork (Fin n) κ (Fin m) R} {d : ℕ}
    {Z : Matrix (Fin d) (Fin n) ℝ} (hZ : IsConservationMatrix M Z) : Z.rank = d := by
  rcases (isConservationMatrix_iff M).mp hZ with ⟨hli, -⟩
  rw [Matrix.rank_eq_finrank_span_row]; exact (finrank_span_eq_card hli).trans (Fintype.card_fin d)

/-- Existence of a conservation matrix of size `(n - r) × n`. -/
theorem exists_isConservationMatrix :
    ∃ Z : Matrix (Fin (n - M.stoichiometricRank ℝ)) (Fin n) ℝ, IsConservationMatrix M Z := by
  have hrn := (M.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, ← stoichiometricRank_eq_rank M,
    Module.finrank_fin_fun, add_comm] at hrn
  obtain ⟨Z, h1, h2⟩ := exists_row_basis_of_ker_transpose (M.stoichiometricMatrixRing ℝ)
    (Nat.eq_sub_of_add_eq hrn)
  exact ⟨Z, (isConservationMatrix_iff M).mpr ⟨h1, h2⟩⟩

/-- Orthogonality to a conservation matrix characterizes `M.stoichiometricSubspace ℝ`. -/
theorem IsConservationMatrix.mulVec_eq_zero_iff {M : MassActionNetwork (Fin n) κ (Fin m) R} {d : ℕ}
    {Z : Matrix (Fin d) (Fin n) ℝ} (hZ : IsConservationMatrix M Z) (v : Fin n → ℝ) :
    Z *ᵥ v = 0 ↔ v ∈ M.stoichiometricSubspace ℝ := by
  rcases (isConservationMatrix_iff M).mp hZ with ⟨hli, hsp⟩
  have hr : (M.stoichiometricMatrixRing ℝ).rank + d = Fintype.card (Fin n) := by
    rw [← stoichiometricRank_eq_rank M, hZ.card_eq, Fintype.card_fin]
    exact Nat.add_sub_of_le (stoichiometricRank_le_species M)
  have heq := range_eq_ker_of_row_basis (M.stoichiometricMatrixRing ℝ) Z hli hsp hr
  rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker (f := Z.mulVecLin), ← heq,
    ← M.stoichiometricSubspace_eq_range_mulVecLin]

/-- `ker Z.mulVecLin = M.stoichiometricSubspace ℝ`. -/
theorem IsConservationMatrix.ker_mulVecLin {M : MassActionNetwork (Fin n) κ (Fin m) R} {d : ℕ}
    {Z : Matrix (Fin d) (Fin n) ℝ} (hZ : IsConservationMatrix M Z) :
    LinearMap.ker Z.mulVecLin = M.stoichiometricSubspace ℝ := by
  ext v; exact hZ.mulVec_eq_zero_iff v

/-- Intrinsic stoichiometric-class characterization:
$S_{Z x_0} = \{x \in \mathbb{R}^n_+ \mid x - x_0 \in \mathrm{im}\,\Gamma\}$. -/
theorem posStoichClass_eq_of_isConservationMatrix {d : ℕ} {Z : Matrix (Fin d) (Fin n) ℝ}
    (hZ : IsConservationMatrix M Z) (x₀ : Fin n → ℝ) :
    posStoichClass Z (Z *ᵥ x₀) = {x ∈ PosOrthant n | x - x₀ ∈ M.stoichiometricSubspace ℝ} := by
  ext x; simp only [mem_posStoichClass_iff, Set.mem_sep_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, hZ.mulVec_eq_zero_iff]

/-- Restriction $\tilde{g}_K$ of the mass-action vector field around $x_0$ to $\mathrm{im}\,\Gamma$.
-/
def stoichRestrictedMap (x₀ : Fin n → ℝ)
    (p : M.stoichiometricSubspace ℝ × (Fin m → ℝ)) : M.stoichiometricSubspace ℝ :=
  ⟨massActionMap M (x₀ + p.1.1, p.2), massActionMap_mem_stoichiometricSubspace M (x₀ + p.1.1) p.2⟩
theorem stoichRestrictedMap_def (x₀ : Fin n → ℝ)
    (p : M.stoichiometricSubspace ℝ × (Fin m → ℝ)) :
    stoichRestrictedMap M x₀ p =
      ⟨massActionMap M (x₀ + p.1.1, p.2),
        massActionMap_mem_stoichiometricSubspace M (x₀ + p.1.1) p.2⟩ := by rfl
@[simp, grind =] theorem coe_stoichRestrictedMap (x₀ : Fin n → ℝ)
    (p : M.stoichiometricSubspace ℝ × (Fin m → ℝ)) :
    (stoichRestrictedMap M x₀ p : Fin n → ℝ) = massActionMap M (x₀ + p.1.1, p.2) := by rfl

/-- Smoothness (`C^∞`) of `stoichRestrictedMap M x₀`. -/
theorem contDiff_stoichRestrictedMap (x₀ : Fin n → ℝ) :
    ContDiff ℝ ⊤ (stoichRestrictedMap M x₀) := by
  obtain ⟨T, hT⟩ := (M.stoichiometricSubspace ℝ).exists_isCompl
  let projL : (Fin n → ℝ) →L[ℝ] M.stoichiometricSubspace ℝ :=
    ((M.stoichiometricSubspace ℝ).projectionOnto T hT).toContinuousLinearMap
  let ι : M.stoichiometricSubspace ℝ →L[ℝ] (Fin n → ℝ) := (M.stoichiometricSubspace ℝ).subtypeL
  have hcomp : stoichRestrictedMap M x₀ =
      projL ∘ (fun p : M.stoichiometricSubspace ℝ × (Fin m → ℝ) ↦
        massActionMap M (x₀ + ι p.1, p.2)) := by
    ext1 p; exact ((M.stoichiometricSubspace ℝ).projectionOnto_apply_left hT
      (stoichRestrictedMap M x₀ p)).symm
  rw [hcomp]
  exact projL.contDiff.comp ((contDiff_massActionMap M).comp
    ((contDiff_const.add (ι.contDiff.comp contDiff_fst)).prodMk contDiff_snd))

/-- Iterated state Fréchet derivatives of `stoichRestrictedMap M x₀` at `(0, k₀)` agree with
those of `massActionMap M` at `(x₀, k₀)` restricted to `M.stoichiometricSubspace ℝ`. -/
theorem coe_iteratedFDeriv_stoichRestrictedMap_fst (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) (r : ℕ)
    (v : Fin r → M.stoichiometricSubspace ℝ) :
    (iteratedFDeriv ℝ r (fun u ↦ stoichRestrictedMap M x₀ (u, k₀)) 0 v : Fin n → ℝ) =
      iteratedFDeriv ℝ r (fun x ↦ massActionMap M (x, k₀)) x₀ (fun i ↦ (v i).1) := by
  let ι : M.stoichiometricSubspace ℝ →L[ℝ] (Fin n → ℝ) := (M.stoichiometricSubspace ℝ).subtypeL
  let f : M.stoichiometricSubspace ℝ → M.stoichiometricSubspace ℝ :=
    fun u ↦ stoichRestrictedMap M x₀ (u, k₀)
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ massActionMap M (x, k₀)
  let gShift : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ g (x₀ + z)
  have hf : ContDiff ℝ ⊤ f :=
    (contDiff_stoichRestrictedMap M x₀).comp (contDiff_id.prodMk contDiff_const)
  have hg : ContDiff ℝ ⊤ g := (contDiff_massActionMap M).comp (contDiff_id.prodMk contDiff_const)
  have hadd : ContDiff ℝ ⊤ (fun z : Fin n → ℝ ↦ x₀ + z) := contDiff_const.add contDiff_id
  have hgShift : ContDiff ℝ ⊤ gShift := hg.comp hadd
  have hfg : ι ∘ f = gShift ∘ ι := rfl
  have hlhs := ι.iteratedFDeriv_comp_left (hf.contDiffAt (x := 0)) (le_top : (r : WithTop ℕ∞) ≤ ⊤)
  have hrhs := ι.iteratedFDeriv_comp_right hgShift 0 (le_top : (r : WithTop ℕ∞) ≤ ⊤)
  have htrans := DFunLike.congr_fun hlhs v
  rw [hfg, DFunLike.congr_fun hrhs v] at htrans
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) r x₀ (0 : Fin n → ℝ)
  simpa [ι, f, g, gShift, hshift] using htrans.symm

@[simp] theorem coe_stateJac_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (u : M.stoichiometricSubspace ℝ) :
    (stateJac (stoichRestrictedMap M x₀) (0, k₀) u : Fin n → ℝ) =
      stateJac (massActionMap M) (x₀, k₀) u.1 := by
  rw [stateJac_apply, stateJac_apply]
  simpa [iteratedFDeriv_one_apply] using coe_iteratedFDeriv_stoichRestrictedMap_fst M x₀ k₀ 1 ![u]

@[simp] theorem coe_quadForm_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (u v : M.stoichiometricSubspace ℝ) :
    ((quadForm (stoichRestrictedMap M x₀) (0, k₀) u v : M.stoichiometricSubspace ℝ) :
        Fin n → ℝ) =
      quadForm (massActionMap M) (x₀, k₀) u.1 v.1 := by
  rw [quadForm_def, quadForm_def]
  have h2 := coe_iteratedFDeriv_stoichRestrictedMap_fst M x₀ k₀ 2 ![u, v]
  convert h2 using 2; ext i; fin_cases i <;> rfl

@[simp] theorem coe_cubicForm_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (u v w : M.stoichiometricSubspace ℝ) :
    ((cubicForm (stoichRestrictedMap M x₀) (0, k₀) u v w : M.stoichiometricSubspace ℝ) :
        Fin n → ℝ) =
      cubicForm (massActionMap M) (x₀, k₀) u.1 v.1 w.1 := by
  rw [cubicForm_def, cubicForm_def]
  have h3 := coe_iteratedFDeriv_stoichRestrictedMap_fst M x₀ k₀ 3 ![u, v, w]
  convert h3 using 2; ext i; fin_cases i <;> rfl

@[simp] theorem coe_paramDeriv_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ dk : Fin m → ℝ) :
    (paramDeriv (stoichRestrictedMap M x₀) (0, k₀) dk : Fin n → ℝ) =
      paramDeriv (massActionMap M) (x₀, k₀) dk := by
  rw [paramDeriv_apply, paramDeriv_apply]
  let ι : M.stoichiometricSubspace ℝ →L[ℝ] (Fin n → ℝ) := (M.stoichiometricSubspace ℝ).subtypeL
  let fk : (Fin m → ℝ) → M.stoichiometricSubspace ℝ := fun k ↦ stoichRestrictedMap M x₀ (0, k)
  have hfk : DifferentiableAt ℝ fk k₀ :=
    ((contDiff_stoichRestrictedMap M x₀).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) k₀
  have hcomp : ι ∘ fk = fun k ↦ massActionMap M (x₀, k) := by ext k i; simp [ι, fk]
  rw [← hcomp, (ι.hasFDerivAt.comp k₀ hfk.hasFDerivAt).fderiv]; rfl

@[simp] theorem coe_paramPartial_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (i : Fin m) :
    ((paramPartial (stoichRestrictedMap M x₀) (0, k₀) i : M.stoichiometricSubspace ℝ) :
        Fin n → ℝ) =
      paramPartial (massActionMap M) (x₀, k₀) i := by
  rw [paramPartial_def, paramPartial_def, coe_paramDeriv_stoichRestrictedMap]

@[simp] theorem coe_dirParamDeriv_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (i j : Fin m) (K₁ K₂ : ℝ) :
    ((dirParamDeriv (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂ : M.stoichiometricSubspace ℝ) :
        Fin n → ℝ) =
      dirParamDeriv (massActionMap M) (x₀, k₀) i j K₁ K₂ := by
  rw [dirParamDeriv_eq_paramDeriv, dirParamDeriv_eq_paramDeriv, coe_paramDeriv_stoichRestrictedMap]

@[simp] theorem coe_dirParamStateJac_stoichRestrictedMap {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n)
    (k₀ : Fin m → ℝ) (i j : Fin m) (K₁ K₂ : ℝ) (u : M.stoichiometricSubspace ℝ) :
    ((dirParamStateJac (stoichRestrictedMap M x₀) (0, k₀) i j K₁ K₂ u :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) =
      dirParamStateJac (massActionMap M) (x₀, k₀) i j K₁ K₂ u.1 := by
  let w : Fin m → ℝ := vecMatPow x₀ (exponentMatrixReal M) * (exponentMatrixReal M *ᵥ (u.1 / x₀))
  let L : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (M.stoichiometricMatrixRing ℝ * Matrix.diagonal w).mulVecLin.toContinuousLinearMap
  obtain ⟨T, hT⟩ := (M.stoichiometricSubspace ℝ).exists_isCompl
  let projL : (Fin n → ℝ) →L[ℝ] M.stoichiometricSubspace ℝ :=
    ((M.stoichiometricSubspace ℝ).projectionOnto T hT).toContinuousLinearMap
  have hgu : (fun k ↦ stateJac (massActionMap M) (x₀, k) u.1) = ⇑L := by
    ext1 k; rw [stateJac_massActionMap M hx₀ k u.1]
    change M.stoichiometricMatrixRing ℝ *ᵥ
        ((k * vecMatPow x₀ (exponentMatrixReal M)) * (exponentMatrixReal M *ᵥ (u.1 / x₀))) =
      (M.stoichiometricMatrixRing ℝ * Matrix.diagonal w) *ᵥ k
    rw [← Matrix.mulVec_mulVec, mulVec_diagonal_eq]
    congr 1; ext l; simp only [w, Pi.mul_apply]; ring
  have hsu : (fun k ↦ stateJac (stoichRestrictedMap M x₀) (0, k) u) = ⇑(projL.comp L) := by
    ext1 k
    have hval := coe_stateJac_stoichRestrictedMap M x₀ k u
    have hproj := (M.stoichiometricSubspace ℝ).projectionOnto_apply_left hT
      (stateJac (stoichRestrictedMap M x₀) (0, k) u)
    exact hproj.symm.trans (congrArg projL (hval.trans (congrFun hgu k)))
  rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv, hsu, hgu,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  have hmem : L (K₁ • Pi.single i 1 + K₂ • Pi.single j 1) ∈ M.stoichiometricSubspace ℝ := by
    rw [MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin]
    exact ⟨Matrix.diagonal w *ᵥ (K₁ • Pi.single i 1 + K₂ • Pi.single j 1),
      by simp [L, Matrix.mulVec_mulVec]⟩
  exact congrArg Subtype.val ((M.stoichiometricSubspace ℝ).projectionOnto_apply_left hT ⟨_, hmem⟩)

/-- Kernel membership for `stateJac (stoichRestrictedMap M x₀) (0, k₀)`. -/
theorem mem_ker_stateJac_stoichRestrictedMap_iff (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (u : M.stoichiometricSubspace ℝ) :
    u ∈ LinearMap.ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap ↔
      stateJac (massActionMap M) (x₀, k₀) u.1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← Subtype.coe_inj,
    coe_stateJac_stoichRestrictedMap]; rfl

/-- Image of `ker (stateJac (stoichRestrictedMap M x₀) (0, k₀))` in `Fin n → ℝ` is
`ker J_g ⊓ im Γ`. -/
theorem map_ker_stateJac_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    (LinearMap.ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap).map
        (M.stoichiometricSubspace ℝ).subtype =
      LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊓
        M.stoichiometricSubspace ℝ := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨u, hu, hru⟩ ↦ hru ▸ ⟨(mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ u).mp hu, u.2⟩,
    fun ⟨hy1, hy2⟩ ↦ ⟨⟨y, hy2⟩, (mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ ⟨y, hy2⟩).mpr hy1,
      rfl⟩⟩

/-- Image of `range (stateJac (stoichRestrictedMap M x₀) (0, k₀))` in `Fin n → ℝ` is `im (J_g Γ)`.
-/
theorem map_range_stateJac_stoichRestrictedMap (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    (LinearMap.range (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap).map
        (M.stoichiometricSubspace ℝ).subtype =
      LinearMap.range
        ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; rw [coe_stateJac_stoichRestrictedMap]
    have hu : u.1 ∈ LinearMap.range (M.stoichiometricMatrixRing ℝ).mulVecLin := by
      rw [← M.stoichiometricSubspace_eq_range_mulVecLin]; exact u.2
    obtain ⟨z, hzu⟩ := hu; exact ⟨z, congrArg _ hzu⟩
  · rintro ⟨z, hz⟩
    have hzm : M.stoichiometricMatrixRing ℝ *ᵥ z ∈ M.stoichiometricSubspace ℝ := by
      rw [M.stoichiometricSubspace_eq_range_mulVecLin]; exact ⟨z, rfl⟩
    exact ⟨_, ⟨⟨_, hzm⟩, rfl⟩, (coe_stateJac_stoichRestrictedMap M x₀ k₀ ⟨_, hzm⟩).trans hz⟩

/-- Range membership for `stateJac (stoichRestrictedMap M x₀) (0, k₀)` iff `v.1 ∈ im (J_g Γ)`. -/
theorem mem_range_stateJac_stoichRestrictedMap_iff (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (v : M.stoichiometricSubspace ℝ) :
    v ∈ LinearMap.range (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap ↔
      v.1 ∈ LinearMap.range
        ((stateJac (massActionMap M) (x₀, k₀)).toLinearMap.comp
          (M.stoichiometricMatrixRing ℝ).mulVecLin) := by
  rw [← map_range_stateJac_stoichRestrictedMap M x₀ k₀, Submodule.mem_map]
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hwv⟩ ↦ (Subtype.val_injective hwv) ▸ hw⟩

/-- `SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀)` iff `dim (ker J_g ⊓ im Γ) = 1`. -/
theorem satisfiesB0_stoichRestrictedMap_iff (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀) ↔
      Module.finrank ℝ
        ↥(LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊓
          M.stoichiometricSubspace ℝ) = 1 := by
  rw [satisfiesB0_iff, ← map_ker_stateJac_stoichRestrictedMap M x₀ k₀]
  have heq := (Submodule.equivMapOfInjective (M.stoichiometricSubspace ℝ).subtype
    (M.stoichiometricSubspace ℝ).injective_subtype
    (LinearMap.ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap)).finrank_eq
  rw [heq]

/-- An equilibrium `(x₀, k₀)` is degenerate if `x₀ ∈ PosOrthant n`, `k₀ ∈ PosOrthant m`,
`massActionMap M (x₀, k₀) = 0`, and `ker J_g ⊓ im Γ` is nontrivial. -/
def IsDegenerateEquilibrium (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) : Prop :=
  x₀ ∈ PosOrthant n ∧ k₀ ∈ PosOrthant m ∧ massActionMap M (x₀, k₀) = 0 ∧
    ∃ q : M.stoichiometricSubspace ℝ,
      q ≠ 0 ∧ stateJac (massActionMap M) (x₀, k₀) q.1 = 0
theorem isDegenerateEquilibrium_def (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    IsDegenerateEquilibrium M x₀ k₀ =
      (x₀ ∈ PosOrthant n ∧ k₀ ∈ PosOrthant m ∧ massActionMap M (x₀, k₀) = 0 ∧
        ∃ q : M.stoichiometricSubspace ℝ,
          q ≠ 0 ∧ stateJac (massActionMap M) (x₀, k₀) q.1 = 0) := by rfl
@[simp, grind =] theorem isDegenerateEquilibrium_iff {x₀ : Fin n → ℝ} {k₀ : Fin m → ℝ} :
    IsDegenerateEquilibrium M x₀ k₀ ↔
      x₀ ∈ PosOrthant n ∧ k₀ ∈ PosOrthant m ∧ massActionMap M (x₀, k₀) = 0 ∧
        ∃ q : M.stoichiometricSubspace ℝ,
          q ≠ 0 ∧ stateJac (massActionMap M) (x₀, k₀) q.1 = 0 := Iff.rfl

/-- `IsDegenerateEquilibrium` in terms of `ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)) ≠ ⊥`.
-/
theorem isDegenerateEquilibrium_iff_ker_nontrivial (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ) :
    IsDegenerateEquilibrium M x₀ k₀ ↔
      x₀ ∈ PosOrthant n ∧ k₀ ∈ PosOrthant m ∧ massActionMap M (x₀, k₀) = 0 ∧
        LinearMap.ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap ≠ ⊥ := by
  rw [isDegenerateEquilibrium_iff, Submodule.ne_bot_iff]
  simp only [mem_ker_stateJac_stoichRestrictedMap_iff]
  exact ⟨fun ⟨h1, h2, h3, q, hq, hf⟩ ↦ ⟨h1, h2, h3, q, hf, hq⟩,
    fun ⟨h1, h2, h3, q, hf, hq⟩ ↦ ⟨h1, h2, h3, q, hq, hf⟩⟩

/-- A mass-action network is degenerate if every positive equilibrium for every positive rate
vector is degenerate. -/
def IsDegenerateNetwork : Prop :=
  ∀ x₀ ∈ PosOrthant n, ∀ k₀ ∈ PosOrthant m,
    massActionMap M (x₀, k₀) = 0 → IsDegenerateEquilibrium M x₀ k₀
theorem isDegenerateNetwork_def :
    IsDegenerateNetwork M =
      (∀ x₀ ∈ PosOrthant n, ∀ k₀ ∈ PosOrthant m,
        massActionMap M (x₀, k₀) = 0 → IsDegenerateEquilibrium M x₀ k₀) := by rfl
@[simp, grind =] theorem isDegenerateNetwork_iff :
    IsDegenerateNetwork M ↔
      ∀ x₀ ∈ PosOrthant n, ∀ k₀ ∈ PosOrthant m,
        massActionMap M (x₀, k₀) = 0 → IsDegenerateEquilibrium M x₀ k₀ := Iff.rfl

/-- Remark `\label{simplydegen}`: rank dichotomy when $\dim(\ker J^{(g)} \cap \mathrm{im}\,\Gamma)
= 1$: either $\mathrm{rank}\,J^{(g)} = r$ and $\ker J^{(g)} + \mathrm{im}\,\Gamma \ne \mathbb{R}^n$,
or $\mathrm{rank}\,J^{(g)} = r - 1$ and $\ker J^{(g)} + \mathrm{im}\,\Gamma = \mathbb{R}^n$. -/
theorem rank_jacobian_dichotomy_of_finrank_ker_inf_eq_one (x₀ : Fin n → ℝ) (k₀ : Fin m → ℝ)
    (h1 : Module.finrank ℝ
      ↥(LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊓
        M.stoichiometricSubspace ℝ) = 1) :
    ((LinearMap.toMatrix' (stateJac (massActionMap M) (x₀, k₀)).toLinearMap).rank =
        M.stoichiometricRank ℝ ∧
      (LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊔
        M.stoichiometricSubspace ℝ : Submodule ℝ (Fin n → ℝ)) ≠ ⊤) ∨
    ((LinearMap.toMatrix' (stateJac (massActionMap M) (x₀, k₀)).toLinearMap).rank =
        M.stoichiometricRank ℝ - 1 ∧
      (LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊔
        M.stoichiometricSubspace ℝ : Submodule ℝ (Fin n → ℝ)) = ⊤) := by
  set Jg := (stateJac (massActionMap M) (x₀, k₀)).toLinearMap
  have hrpos : 1 ≤ M.stoichiometricRank ℝ := by
    rw [MassActionNetwork.stoichiometricRank_def, ← h1]; exact Submodule.finrank_mono inf_le_right
  have hrank_eq : (LinearMap.toMatrix' Jg).rank = Module.finrank ℝ (LinearMap.range Jg) := by
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hle : (LinearMap.toMatrix' Jg).rank ≤ M.stoichiometricRank ℝ := by
    rw [hrank_eq, MassActionNetwork.stoichiometricRank_def]
    have hrange_le : LinearMap.range Jg ≤ M.stoichiometricSubspace ℝ := by
      rintro _ ⟨dx, rfl⟩
      simpa [Jg, stateJac_apply] using
        fderiv_massActionMap_fst_mem_stoichiometricSubspace M x₀ k₀ dx
    exact Submodule.finrank_mono hrange_le
  have hrn : (LinearMap.toMatrix' Jg).rank + Module.finrank ℝ (LinearMap.ker Jg) = n := by
    rw [hrank_eq, Jg.finrank_range_add_finrank_ker, Module.finrank_fin_fun]
  have hsup : Module.finrank ℝ ↥(LinearMap.ker Jg ⊔ M.stoichiometricSubspace ℝ) ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_mono
      (le_top (a := (LinearMap.ker Jg ⊔ M.stoichiometricSubspace ℝ : Submodule ℝ (Fin n → ℝ))))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker Jg)
    (M.stoichiometricSubspace ℝ)
  rw [h1, ← MassActionNetwork.stoichiometricRank_def] at hdim
  rcases (by omega : (LinearMap.toMatrix' Jg).rank = M.stoichiometricRank ℝ ∨
      (LinearMap.toMatrix' Jg).rank = M.stoichiometricRank ℝ - 1) with htop | hsub
  · refine Or.inl ⟨htop, fun heq ↦ ?_⟩
    rw [heq, finrank_top, Module.finrank_fin_fun] at hdim; omega
  · refine Or.inr ⟨hsub, Submodule.eq_top_of_finrank_eq ?_⟩
    rw [Module.finrank_fin_fun]; omega

end ConservationAndRestriction

end Papers.arxiv_2609_07265
