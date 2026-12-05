module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Driscoll, Sigal Gottlieb, Zachary J.
   Grant, César Herrera, Tej Sai Kakumanu, Michael H. Sawicki, Monica Stephens, "Stable
   corrections for perturbed diagonally implicit Runge--Kutta methods", arXiv:2603.24451,
   https://arxiv.org/abs/2603.24451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Perturbed Diagonally Implicit Runge–Kutta Definitions, Step Error, and Implicit Monotonicity

Core problem assumptions, perturbed diagonally implicit Runge–Kutta (DIRK) stage and step
formulations, single-step perturbation error growth, and implicit stage resolvent monotonicity on
real inner product spaces.

## Main declarations

- `Papers.arxiv_2603_24451.IsContractive`, `Papers.arxiv_2603_24451.HasBoundedDerivative`,
  `Papers.arxiv_2603_24451.HasBoundedDerivative.norm_sub_le`: dissipative inner-product
  contractivity and global Fréchet derivative bound with mean-value Lipschitz transfer.
- `Papers.arxiv_2603_24451.HasPerturbedDIRKCoeffs`,
  `Papers.arxiv_2603_24451.HasPositiveDiag`,
  `Papers.arxiv_2603_24451.burrageButcherMatrix_eq_diag_mul`: structural and algebraic
  $B$-stability coefficient conditions for DIRK Butcher tableaux.
- `Papers.arxiv_2603_24451.perturbation`,
  `Papers.arxiv_2603_24451.IsMPDIRKStageSolution`,
  `Papers.arxiv_2603_24451.IsMPDIRKStageSolution.stage_eq_sub_perturbation`,
  `Papers.arxiv_2603_24451.stage_error_eq`, `Papers.arxiv_2603_24451.step_error_eq`:
  mixed-accuracy / perturbed DIRK internal stages and exact stage/step error decompositions.
- `Papers.arxiv_2603_24451.norm_step_error_sq_le_of_lipschitz`,
  `Papers.arxiv_2603_24451.lemma1_norm_step_error_sq_le`: single-step squared norm perturbation
  error bound for algebraically stable DIRK schemes.
- `Papers.arxiv_2603_24451.prop1_norm_sub_le_of_isContractive`: non-expansiveness of the backward
  Euler / implicit stage operator `(I - δ f)⁻¹` for contractive vector fields.

## Source correspondence

- `main.tex` (`arXiv:2603.24451`, Section 2):
  - `\label{contractivity}` (`main.tex:202-205`): `IsContractive`.
  - `\label{Derivative}` (`main.tex:207-209`): `HasBoundedDerivative`,
    `HasBoundedDerivative.norm_sub_le`.
  - `\label{DIRK}` (`main.tex:217-222`): `isStageSolution_iff_sum_Iic`.
  - `\label{Coefficients}` (`main.tex:228-235`): `HasPerturbedDIRKCoeffs`,
    `burrageButcherMatrix_eq_diag_mul`.
  - `\label{MPDIRK}` (`main.tex:244-258`): `perturbation`, `IsMPDIRKStageSolution`,
    `IsMPDIRKStageSolution.stage_eq_sub_perturbation`.
  - `\label{errors}` (`main.tex:274-282`): `stage_error_eq`, `step_error_eq`.
  - `\label{lem1}`, `\label{boundMPcont}` (`main.tex:295-360`):
    `norm_step_error_sq_le_of_lipschitz`, `lemma1_norm_step_error_sq_le`.
  - `\label{prop1}`, `\label{ImplicitStageBound}` (`main.tex:427-451`):
    `prop1_norm_sub_le_of_isContractive`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` regarding strict diagonal positivity
in general stage-error elimination).
-/

public section

namespace Papers.arxiv_2603_24451

open scoped Matrix

/-! ### Dissipative Vector Fields and Bounded Derivatives -/

section VectorFieldAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-sided dissipative / contractive vector field condition `⟪x - y, f x - f y⟫_ℝ ≤ 0` for all
`x, y : H`. -/
def IsContractive (f : H → H) : Prop :=
  ∀ x y : H, @inner ℝ H _ (x - y) (f x - f y) ≤ 0

/-- Definitional equality unfolding `IsContractive`. -/
lemma isContractive_def (f : H → H) :
    IsContractive f = ∀ x y : H, @inner ℝ H _ (x - y) (f x - f y) ≤ 0 := by rfl

@[simp, grind =] lemma isContractive_iff {f : H → H} :
    IsContractive f ↔ ∀ x y : H, @inner ℝ H _ (x - y) (f x - f y) ≤ 0 := by rfl

/-- Symmetry of the dissipative inner-product inequality in its two arguments. -/
theorem IsContractive.inner_sub_left_le_zero {f : H → H} (hf : IsContractive f) (x y : H) :
    @inner ℝ H _ (f x - f y) (x - y) ≤ 0 := by
  rw [real_inner_comm]
  exact hf x y

/-- The zero vector field is contractive on any real inner product space. -/
theorem isContractive_zero : IsContractive (0 : H → H) := by
  intro x y
  simp

/-- Negative scalar multiples `-c • id` with `0 ≤ c` are contractive on any real inner product
space. -/
theorem isContractive_neg_smul_id {c : ℝ} (hc : 0 ≤ c) :
    IsContractive (fun y : H ↦ -c • y) := by
  intro x y
  have hsub : -c • x - -c • y = -c • (x - y) := by
    rw [← smul_sub]
  rw [hsub, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg ‖x - y‖)

/-- On any nontrivial real inner product space, both contractive and non-contractive vector fields
exist. -/
theorem exists_isContractive_and_not [Nontrivial H] :
    (∃ f : H → H, IsContractive f) ∧ (∃ f : H → H, ¬ IsContractive f) := by
  refine ⟨⟨0, isContractive_zero⟩, ⟨id, ?_⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  intro h
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hle := h v 0
  simp only [sub_zero, id_eq, real_inner_self_eq_norm_sq] at hle
  linarith

end VectorFieldAssumptions

section BoundedDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global differentiability with uniformly bounded Fréchet derivative `‖f'(y)‖ ≤ L` across `E`. -/
def HasBoundedDerivative (f : E → E) (L : ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ y : E, ‖fderiv ℝ f y‖ ≤ L

/-- Definitional equality unfolding `HasBoundedDerivative`. -/
lemma hasBoundedDerivative_def (f : E → E) (L : ℝ) :
    HasBoundedDerivative f L = (Differentiable ℝ f ∧ ∀ y : E, ‖fderiv ℝ f y‖ ≤ L) := by rfl

@[simp, grind =] lemma hasBoundedDerivative_iff {f : E → E} {L : ℝ} :
    HasBoundedDerivative f L ↔ Differentiable ℝ f ∧ ∀ y : E, ‖fderiv ℝ f y‖ ≤ L := by rfl

/-- Mean-value theorem Lipschitz bound `‖f z - f y‖ ≤ L * ‖z - y‖` induced by
`HasBoundedDerivative f L`. -/
theorem HasBoundedDerivative.norm_sub_le {f : E → E} {L : ℝ} (hf : HasBoundedDerivative f L)
    (z y : E) : ‖f z - f y‖ ≤ L * ‖z - y‖ := by
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hf.1 x) (fun x _ ↦ hf.2 x)
    (Set.mem_univ y) (Set.mem_univ z)

/-- A uniform Fréchet derivative bound `HasBoundedDerivative f L` forces `0 ≤ L`. -/
theorem HasBoundedDerivative.nonneg {f : E → E} {L : ℝ} (hf : HasBoundedDerivative f L) :
    0 ≤ L := by
  exact le_trans (norm_nonneg _) (hf.2 0)

end BoundedDerivative

/-! ### DIRK Coefficient Conditions and Burrage–Butcher Matrix Identity -/

section TableauConditions

variable {s : ℕ}

/-- Structural and algebraic $B$-stability conditions on an `s`-stage DIRK Butcher tableau:
lower triangularity (`a_{ij} = 0` for `i < j`), non-negative diagonal entries `0 ≤ a_{ii}` and
weights `0 ≤ b_i`, row-sum node consistency `c_i = ∑_j a_{ij}` with pairwise distinct nodes `c_i`,
and positive semidefiniteness of the Burrage–Butcher matrix `M = B A + Aᵀ B - b bᵀ`. -/
def HasPerturbedDIRKCoeffs (T : ButcherTableau s) : Prop :=
  T.IsDiagonallyImplicit ∧
    (∀ i : Fin s, 0 ≤ T.matrix i i) ∧
    (∀ i : Fin s, 0 ≤ T.weights i) ∧
    T.IsNodeConsistent ∧
    Function.Injective T.nodes ∧
    T.burrageButcherMatrix.PosSemidef

/-- Definitional equality unfolding `HasPerturbedDIRKCoeffs`. -/
lemma hasPerturbedDIRKCoeffs_def (T : ButcherTableau s) :
    HasPerturbedDIRKCoeffs T =
      (T.IsDiagonallyImplicit ∧
        (∀ i : Fin s, 0 ≤ T.matrix i i) ∧
        (∀ i : Fin s, 0 ≤ T.weights i) ∧
        T.IsNodeConsistent ∧
        Function.Injective T.nodes ∧
        T.burrageButcherMatrix.PosSemidef) := by rfl

@[simp, grind =] lemma hasPerturbedDIRKCoeffs_iff {T : ButcherTableau s} :
    HasPerturbedDIRKCoeffs T ↔
      T.IsDiagonallyImplicit ∧
        (∀ i : Fin s, 0 ≤ T.matrix i i) ∧
        (∀ i : Fin s, 0 ≤ T.weights i) ∧
        T.IsNodeConsistent ∧
        Function.Injective T.nodes ∧
        T.burrageButcherMatrix.PosSemidef := by rfl

/-- Projection to `ButcherTableau.IsDiagonallyImplicit`. -/
theorem HasPerturbedDIRKCoeffs.isDiagonallyImplicit {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) : T.IsDiagonallyImplicit := by exact hT.1

/-- Projection to non-negativity of the diagonal Butcher entries `0 ≤ a_{ii}`. -/
theorem HasPerturbedDIRKCoeffs.diag_nonneg {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) (i : Fin s) : 0 ≤ T.matrix i i := by exact hT.2.1 i

/-- Projection to non-negativity of the quadrature weights `0 ≤ b_i`. -/
theorem HasPerturbedDIRKCoeffs.weights_nonneg {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) (i : Fin s) : 0 ≤ T.weights i := by exact hT.2.2.1 i

/-- Projection to `ButcherTableau.IsNodeConsistent`. -/
theorem HasPerturbedDIRKCoeffs.isNodeConsistent {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) : T.IsNodeConsistent := by exact hT.2.2.2.1

/-- Projection to injectivity (distinctness) of the abscissas `c_i`. -/
theorem HasPerturbedDIRKCoeffs.nodes_injective {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) : Function.Injective T.nodes := by exact hT.2.2.2.2.1

/-- Projection to `PosSemidef` of `T.burrageButcherMatrix`. -/
theorem HasPerturbedDIRKCoeffs.posSemidef_burrageButcherMatrix {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) : T.burrageButcherMatrix.PosSemidef := by exact hT.2.2.2.2.2

/-- Every tableau satisfying `HasPerturbedDIRKCoeffs` is algebraically stable. -/
theorem HasPerturbedDIRKCoeffs.isAlgebraicallyStable {T : ButcherTableau s}
    (hT : HasPerturbedDIRKCoeffs T) : T.IsAlgebraicallyStable := by
  exact ⟨hT.weights_nonneg, hT.posSemidef_burrageButcherMatrix⟩

/-- Matrix-product identity `B A + Aᵀ B - b bᵀ = T.burrageButcherMatrix` where `B = diag(b)`. -/
theorem burrageButcherMatrix_eq_diag_mul (T : ButcherTableau s) :
    Matrix.diagonal T.weights * T.matrix + T.matrixᵀ * Matrix.diagonal T.weights -
      Matrix.vecMulVec T.weights T.weights = T.burrageButcherMatrix := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply, Matrix.vecMulVec_apply, ButcherTableau.burrageButcherMatrix_apply]
  ring

/-- Strict positivity `0 < a_{ii}` of all diagonal entries of a DIRK Butcher matrix, ensuring
invertibility of `A` and eliminating explicit stage coupling. -/
def HasPositiveDiag (T : ButcherTableau s) : Prop :=
  ∀ i : Fin s, 0 < T.matrix i i

/-- Definitional equality unfolding `HasPositiveDiag`. -/
lemma hasPositiveDiag_def (T : ButcherTableau s) :
    HasPositiveDiag T = ∀ i : Fin s, 0 < T.matrix i i := by rfl

@[simp, grind =] lemma hasPositiveDiag_iff {T : ButcherTableau s} :
    HasPositiveDiag T ↔ ∀ i : Fin s, 0 < T.matrix i i := by rfl

/-- Strict diagonal positivity implies non-negative diagonal entries. -/
theorem HasPositiveDiag.diag_nonneg {T : ButcherTableau s} (hpos : HasPositiveDiag T)
    (i : Fin s) : 0 ≤ T.matrix i i := by exact (hpos i).le

/-- Every diagonally implicit Butcher tableau with strictly positive diagonal entries has
invertible Butcher matrix (`IsUnit T.matrix.det`). -/
theorem HasPositiveDiag.isUnit_det {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) : IsUnit T.matrix.det := by
  have htri : T.matrix.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hdirk i j hij
  rw [Matrix.det_of_isLowerTriangular T.matrix htri]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne')

end TableauConditions

/-! ### Exact and Mixed-Accuracy / Perturbed DIRK Formulations and Error Equations -/

section PerturbationOp

variable {E : Type*} [AddCommGroup E]

/-- Stage perturbation operator `h(y) = f(y) - fApprox(y)` induced by replacing `f` with an
inexpensive approximation `fApprox` inside implicit stage solves. -/
def perturbation (f fApprox : E → E) (y : E) : E :=
  f y - fApprox y

/-- Definitional equality unfolding `perturbation`. -/
lemma perturbation_def (f fApprox : E → E) :
    perturbation f fApprox = fun y ↦ f y - fApprox y := by rfl

@[simp, grind =] lemma perturbation_apply (f fApprox : E → E) (y : E) :
    perturbation f fApprox y = f y - fApprox y := by rfl

/-- Vanishing of `perturbation` when the stage approximation equals `f`. -/
lemma perturbation_self (f : E → E) (y : E) :
    perturbation f f y = 0 := by exact sub_self (f y)

end PerturbationOp

section PerturbedDIRK

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a diagonally implicit Butcher tableau, `T.IsStageSolution` is equivalent to the lower
triangular sum `z^{(i)} = z_n + dt • ∑_{j ≤ i} a_{ij} • f(z^{(j)})`. -/
theorem isStageSolution_iff_sum_Iic {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    {f : E → E} {dt : ℝ} {z_n : E} {zStage : Fin s → E} :
    T.IsStageSolution f dt z_n zStage ↔
      ∀ i : Fin s, zStage i = z_n + dt • ∑ j ∈ Finset.Iic i, T.matrix i j • f (zStage j) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ j ∈ Finset.Iic i, T.matrix i j • f (zStage j)) =
      ∑ j : Fin s, T.matrix i j • f (zStage j) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hij : i < j := not_le.mp (by simpa using hj)
    rw [hdirk i j hij, zero_smul]
  rw [hsum, eq_comm]

/-- Internal stage relation for the perturbed / mixed-accuracy DIRK scheme:
`y^{(i)} = y_n + dt • (∑_{j < i} a_{ij} • f(y^{(j)}) + a_{ii} • fApprox(y^{(i)}))`, paired with
the high-accuracy output step `T.stageOut f dt y_n yStage`. -/
def IsMPDIRKStageSolution (T : ButcherTableau s) (f fApprox : E → E) (dt : ℝ) (y_n : E)
    (yStage : Fin s → E) : Prop :=
  ∀ i : Fin s,
    yStage i = y_n + dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yStage j)) +
      T.matrix i i • fApprox (yStage i))

/-- Definitional equality unfolding `IsMPDIRKStageSolution`. -/
lemma isMPDIRKStageSolution_def (T : ButcherTableau s) (f fApprox : E → E) (dt : ℝ) (y_n : E)
    (yStage : Fin s → E) :
    IsMPDIRKStageSolution T f fApprox dt y_n yStage =
      ∀ i : Fin s,
        yStage i = y_n + dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yStage j)) +
          T.matrix i i • fApprox (yStage i)) := by rfl

@[simp, grind =] lemma isMPDIRKStageSolution_iff {T : ButcherTableau s} {f fApprox : E → E}
    {dt : ℝ} {y_n : E} {yStage : Fin s → E} :
    IsMPDIRKStageSolution T f fApprox dt y_n yStage ↔
      ∀ i : Fin s,
        yStage i = y_n + dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yStage j)) +
          T.matrix i i • fApprox (yStage i)) := by rfl

private lemma sum_Iio_add_diag_eq_sum_Iic (T : ButcherTableau s) (g : Fin s → E) (i : Fin s) :
    (∑ j ∈ Finset.Iio i, T.matrix i j • g j) + T.matrix i i • g i =
      ∑ j ∈ Finset.Iic i, T.matrix i j • g j := by
  have hmem : i ∉ Finset.Iio i := by simp
  have hins : insert i (Finset.Iio i) = Finset.Iic i := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [← hins, Finset.sum_insert hmem, add_comm]

private lemma sum_Iic_eq_sum_univ_of_dirk {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    (g : Fin s → E) (i : Fin s) :
    (∑ j ∈ Finset.Iic i, T.matrix i j • g j) = ∑ j : Fin s, T.matrix i j • g j := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hij : i < j := not_le.mp (by simpa using hj)
  rw [hdirk i j hij, zero_smul]

/-- When `fApprox = f`, `IsMPDIRKStageSolution` on a diagonally implicit tableau coincides with
`ButcherTableau.IsStageSolution`. -/
theorem isMPDIRKStageSolution_self_iff {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    {f : E → E} {dt : ℝ} {y_n : E} {yStage : Fin s → E} :
    IsMPDIRKStageSolution T f f dt y_n yStage ↔ T.IsStageSolution f dt y_n yStage := by
  rw [isMPDIRKStageSolution_iff, isStageSolution_iff_sum_Iic hdirk]
  refine forall_congr' fun i ↦ ?_
  rw [sum_Iio_add_diag_eq_sum_Iic]

/-- Perturbation-form internal stage identity (`main.tex` Eq. (2.5)) in lower-triangular form:
`y^{(i)} = y_n + dt • ∑_{j ≤ i} a_{ij} • f(y^{(j)}) - (dt * a_{ii}) • h(y^{(i)})`. -/
theorem IsMPDIRKStageSolution.stage_eq_sum_Iic_sub_perturbation {T : ButcherTableau s}
    {f fApprox : E → E} {dt : ℝ} {y_n : E} {yStage : Fin s → E}
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage) (i : Fin s) :
    yStage i = y_n + dt • (∑ j ∈ Finset.Iic i, T.matrix i j • f (yStage j)) -
      (dt * T.matrix i i) • perturbation f fApprox (yStage i) := by
  have hi := hy i
  have hfApprox : fApprox (yStage i) = f (yStage i) - perturbation f fApprox (yStage i) := by
    simp [perturbation_apply]
  rw [hfApprox, smul_sub, ← add_sub_assoc, sum_Iio_add_diag_eq_sum_Iic, smul_sub, smul_smul] at hi
  nth_rw 1 [hi]
  abel

/-- Full-sum perturbation-form internal stage identity (`main.tex` Eq. (2.5)) for a diagonally
implicit tableau:
`y^{(i)} = y_n + dt • ∑_j a_{ij} • f(y^{(j)}) - (dt * a_{ii}) • h(y^{(i)})`. -/
theorem IsMPDIRKStageSolution.stage_eq_sub_perturbation {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) {f fApprox : E → E} {dt : ℝ} {y_n : E} {yStage : Fin s → E}
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage) (i : Fin s) :
    yStage i = y_n + dt • (∑ j : Fin s, T.matrix i j • f (yStage j)) -
      (dt * T.matrix i i) • perturbation f fApprox (yStage i) := by
  nth_rw 1 [hy.stage_eq_sum_Iic_sub_perturbation i]
  rw [sum_Iic_eq_sum_univ_of_dirk hdirk]

/-- Internal stage difference equation (`main.tex` Eq. (2.6a)) between exact DIRK stages `zStage`
and perturbed DIRK stages `yStage`. -/
theorem stage_error_eq {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    {f fApprox : E → E} {dt : ℝ} {z_n y_n : E} {zStage yStage : Fin s → E}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage) (i : Fin s) :
    zStage i - yStage i =
      (z_n - y_n) + dt • (∑ j ∈ Finset.Iic i, T.matrix i j • (f (zStage j) - f (yStage j))) +
        (dt * T.matrix i i) • perturbation f fApprox (yStage i) := by
  have hzi := (isStageSolution_iff_sum_Iic hdirk).mp hz i
  have hyi := hy.stage_eq_sum_Iic_sub_perturbation i
  have hsum : dt • (∑ j ∈ Finset.Iic i, T.matrix i j • f (zStage j)) -
      dt • (∑ j ∈ Finset.Iic i, T.matrix i j • f (yStage j)) =
      dt • ∑ j ∈ Finset.Iic i, T.matrix i j • (f (zStage j) - f (yStage j)) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub]
  calc
    zStage i - yStage i
      = (z_n + dt • ∑ j ∈ Finset.Iic i, T.matrix i j • f (zStage j)) -
          (y_n + dt • (∑ j ∈ Finset.Iic i, T.matrix i j • f (yStage j)) -
            (dt * T.matrix i i) • perturbation f fApprox (yStage i)) := by
          congr 1
    _ = (z_n - y_n) +
          (dt • (∑ j ∈ Finset.Iic i, T.matrix i j • f (zStage j)) -
            dt • (∑ j ∈ Finset.Iic i, T.matrix i j • f (yStage j))) +
          (dt * T.matrix i i) • perturbation f fApprox (yStage i) := by abel
    _ = (z_n - y_n) + dt • (∑ j ∈ Finset.Iic i, T.matrix i j • (f (zStage j) - f (yStage j))) +
          (dt * T.matrix i i) • perturbation f fApprox (yStage i) := by rw [hsum]

/-- Full-sum stage difference equation between exact DIRK stages and perturbed DIRK stages. -/
theorem stage_error_eq_sum_univ {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    {f fApprox : E → E} {dt : ℝ} {z_n y_n : E} {zStage yStage : Fin s → E}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage) (i : Fin s) :
    zStage i - yStage i =
      (z_n - y_n) + dt • (∑ j : Fin s, T.matrix i j • (f (zStage j) - f (yStage j))) +
        (dt * T.matrix i i) • perturbation f fApprox (yStage i) := by
  rw [stage_error_eq hdirk hz hy i, sum_Iic_eq_sum_univ_of_dirk hdirk]

/-- Step-output difference equation (`main.tex` Eq. (2.6b)) between exact and perturbed DIRK
updates. -/
theorem step_error_eq (T : ButcherTableau s) {f : E → E} {dt : ℝ} {z_n y_n : E}
    (zStage yStage : Fin s → E) :
    T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage =
      (z_n - y_n) + dt • ∑ i : Fin s, T.weights i • (f (zStage i) - f (yStage i)) := by
  rw [ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply, add_sub_add_comm, ← smul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]

end PerturbedDIRK

/-! ### Lemma 1 (Single-Step Perturbation Error Bound) and Proposition 1 (Stage Monotonicity) -/

section SingleStepAndStageMonotonicity

variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact Burrage–Butcher polarization identity for perturbed DIRK stages before applying
dissipativity and Cauchy–Schwarz (`main.tex:335-337`). -/
theorem norm_step_error_sq_eq {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    {f fApprox : H → H} {dt : ℝ} {z_n y_n : H} {zStage yStage : Fin s → H}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 =
      ‖z_n - y_n‖ ^ 2 -
        (∑ i : Fin s, ∑ j : Fin s,
          T.burrageButcherMatrix i j *
            @inner ℝ H _ (dt • (f (zStage i) - f (yStage i)))
              (dt • (f (zStage j) - f (yStage j)))) +
        2 * ∑ i : Fin s, T.weights i *
          @inner ℝ H _ (dt • (f (zStage i) - f (yStage i)))
            ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i)) := by
  let d0 : H := z_n - y_n
  let ψ : Fin s → H := fun i ↦ dt • (f (zStage i) - f (yStage i))
  have hout : T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage =
      d0 + ∑ i : Fin s, T.weights i • ψ i := by
    rw [step_error_eq, Finset.smul_sum]
    simp_rw [smul_comm dt]
    rfl
  have hd0 : ∀ i : Fin s, d0 =
      ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i)) -
        ∑ j : Fin s, T.matrix i j • ψ j := fun i ↦ by
    have hdiff := stage_error_eq_sum_univ hdirk hz hy i
    have hpsi : dt • (∑ j : Fin s, T.matrix i j • (f (zStage j) - f (yStage j))) =
        ∑ j : Fin s, T.matrix i j • ψ j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ smul_comm dt (T.matrix i j) _
    dsimp only [d0]
    rw [hpsi] at hdiff
    calc
      z_n - y_n = (zStage i - yStage i) -
          ((∑ j : Fin s, T.matrix i j • ψ j) +
            (dt * T.matrix i i) • perturbation f fApprox (yStage i)) := by
        rw [hdiff]; abel
      _ = ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i)) -
          ∑ j : Fin s, T.matrix i j • ψ j := by abel
  rw [hout, @norm_add_sq_real H, ← real_inner_self_eq_norm_sq (∑ i : Fin s, T.weights i • ψ i)]
  have hcross : 2 * @inner ℝ H _ d0 (∑ i : Fin s, T.weights i • ψ i) =
      2 * (∑ i : Fin s, T.weights i *
        @inner ℝ H _ (ψ i)
          ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i))) -
      ∑ i : Fin s, ∑ j : Fin s,
        (T.weights i * T.matrix i j + T.weights j * T.matrix j i) *
          @inner ℝ H _ (ψ i) (ψ j) := by
    rw [inner_sum]
    simp_rw [real_inner_smul_right]
    have hterm : ∀ i : Fin s, T.weights i * @inner ℝ H _ d0 (ψ i) =
        T.weights i * @inner ℝ H _ (ψ i)
          ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i)) -
        ∑ j : Fin s, T.weights i * T.matrix i j * @inner ℝ H _ (ψ i) (ψ j) := fun i ↦ by
      nth_rw 1 [hd0 i]
      rw [inner_sub_left, real_inner_comm _ (ψ i), sum_inner]
      simp_rw [real_inner_smul_left, real_inner_comm _ (ψ i)]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsymm : (∑ i : Fin s, ∑ j : Fin s,
          (T.weights i * T.matrix i j + T.weights j * T.matrix j i) *
            @inner ℝ H _ (ψ i) (ψ j)) =
        2 * ∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.matrix i j * @inner ℝ H _ (ψ i) (ψ j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin s, ∑ j : Fin s,
            T.weights j * T.matrix j i * @inner ℝ H _ (ψ i) (ψ j)) =
          ∑ i : Fin s, ∑ j : Fin s,
            T.weights i * T.matrix i j * @inner ℝ H _ (ψ i) (ψ j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm (ψ j) (ψ i)]
      rw [hswap]; ring
    rw [hsymm]; ring
  have hquad : @inner ℝ H _ (∑ i : Fin s, T.weights i • ψ i) (∑ i : Fin s, T.weights i • ψ i) =
      ∑ i : Fin s, ∑ j : Fin s, (T.weights i * T.weights j) * @inner ℝ H _ (ψ i) (ψ j) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right]
    ring
  rw [hcross, hquad]
  simp_rw [ButcherTableau.burrageButcherMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Single-Step Perturbation Error Bound (Lipschitz Form)**: for an algebraically stable DIRK
scheme with non-negative diagonal entries, contractive and `L`-Lipschitz `f`, step size `0 ≤ dt`,
and stage perturbations bounded by `‖h(y^{(i)})‖ ≤ ε_i`,
`‖z_{n+1} - y_{n+1}‖^2 ≤ ‖z_n - y_n‖^2 + 2 dt^2 L ∑_i ε_i b_i a_{ii} ‖z^{(i)} - y^{(i)}‖`. -/
theorem norm_step_error_sq_le_of_lipschitz {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (halg : T.IsAlgebraicallyStable) {f fApprox : H → H} {L dt : ℝ} {ε : Fin s → ℝ}
    (hdt : 0 ≤ dt) (hL : 0 ≤ L) (hcontr : IsContractive f)
    (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    {z_n y_n : H} {zStage yStage : Fin s → H}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 ≤
      ‖z_n - y_n‖ ^ 2 +
        2 * dt ^ 2 * L *
          ∑ i : Fin s, ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖ := by
  rw [norm_step_error_sq_eq hdirk hz hy]
  have hM : 0 ≤ ∑ i : Fin s, ∑ j : Fin s,
      T.burrageButcherMatrix i j *
        @inner ℝ H _ (dt • (f (zStage i) - f (yStage i)))
          (dt • (f (zStage j) - f (yStage j))) :=
    halg.2.sum_inner_nonneg fun i ↦ dt • (f (zStage i) - f (yStage i))
  have hterm : ∀ i : Fin s,
      T.weights i * @inner ℝ H _ (dt • (f (zStage i) - f (yStage i)))
          ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i)) ≤
        dt ^ 2 * L * (ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖) := fun i ↦ by
    have hb_i : 0 ≤ T.weights i := halg.1 i
    have ha_i : 0 ≤ T.matrix i i := hdiag i
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    have hdiss_i : dt * @inner ℝ H _ (f (zStage i) - f (yStage i)) (zStage i - yStage i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdt (hcontr.inner_sub_left_le_zero (zStage i) (yStage i))
    have hcs : -@inner ℝ H _ (f (zStage i) - f (yStage i))
          (perturbation f fApprox (yStage i)) ≤
        (L * ‖zStage i - yStage i‖) * ε i := by
      have h1 : -@inner ℝ H _ (f (zStage i) - f (yStage i))
            (perturbation f fApprox (yStage i)) ≤
          ‖f (zStage i) - f (yStage i)‖ * ‖perturbation f fApprox (yStage i)‖ := by
        calc
          -@inner ℝ H _ (f (zStage i) - f (yStage i)) (perturbation f fApprox (yStage i))
            ≤ |@inner ℝ H _ (f (zStage i) - f (yStage i)) (perturbation f fApprox (yStage i))| :=
              neg_le_abs _
          _ ≤ ‖f (zStage i) - f (yStage i)‖ * ‖perturbation f fApprox (yStage i)‖ :=
              abs_real_inner_le_norm _ _
      exact le_trans h1 (mul_le_mul (hlip (zStage i) (yStage i)) (hpert i) (norm_nonneg _)
        (mul_nonneg hL (norm_nonneg _)))
    have hprod_nonneg : 0 ≤ T.weights i * dt * (dt * T.matrix i i) := by positivity
    calc
      T.weights i * (dt * @inner ℝ H _ (f (zStage i) - f (yStage i)) (zStage i - yStage i) -
          dt * ((dt * T.matrix i i) *
            @inner ℝ H _ (f (zStage i) - f (yStage i)) (perturbation f fApprox (yStage i))))
        = T.weights i * (dt * @inner ℝ H _ (f (zStage i) - f (yStage i)) (zStage i - yStage i)) +
            (T.weights i * dt * (dt * T.matrix i i)) *
              (-@inner ℝ H _ (f (zStage i) - f (yStage i))
                (perturbation f fApprox (yStage i))) := by ring
      _ ≤ 0 + (T.weights i * dt * (dt * T.matrix i i)) *
            ((L * ‖zStage i - yStage i‖) * ε i) :=
          add_le_add (mul_nonpos_of_nonneg_of_nonpos hb_i hdiss_i)
            (mul_le_mul_of_nonneg_left hcs hprod_nonneg)
      _ = dt ^ 2 * L * (ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖) := by ring
  have hsum_le : 2 * (∑ i : Fin s, T.weights i *
        @inner ℝ H _ (dt • (f (zStage i) - f (yStage i)))
          ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i))) ≤
      2 * dt ^ 2 * L *
        ∑ i : Fin s, ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖ := by
    calc
      2 * (∑ i : Fin s, T.weights i *
          @inner ℝ H _ (dt • (f (zStage i) - f (yStage i)))
            ((zStage i - yStage i) - (dt * T.matrix i i) • perturbation f fApprox (yStage i)))
        ≤ 2 * ∑ i : Fin s, dt ^ 2 * L *
            (ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = 2 * dt ^ 2 * L *
            ∑ i : Fin s, ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖ := by
          rw [← Finset.mul_sum]; ring
  linarith

/-- **Single-Step Perturbation Error Bound**: under the
contractive Fréchet-bounded ODE hypotheses and DIRK coefficient conditions `HasPerturbedDIRKCoeffs`,
the single-step squared error between exact DIRK and mixed-accuracy DIRK satisfies
`‖z_{n+1} - y_{n+1}‖^2 ≤ ‖z_n - y_n‖^2 + 2 dt^2 L ∑_i ε_i b_i a_{ii} ‖z^{(i)} - y^{(i)}‖`. -/
theorem lemma1_norm_step_error_sq_le {T : ButcherTableau s} (hT : HasPerturbedDIRKCoeffs T)
    {f fApprox : H → H} {L dt : ℝ} {ε : Fin s → ℝ}
    (hdt : 0 ≤ dt) (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    {z_n y_n : H} {zStage yStage : Fin s → H}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin s, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 ≤
      ‖z_n - y_n‖ ^ 2 +
        2 * dt ^ 2 * L *
          ∑ i : Fin s, ε i * T.weights i * T.matrix i i * ‖zStage i - yStage i‖ := by
  exact norm_step_error_sq_le_of_lipschitz hT.isDiagonallyImplicit hT.diag_nonneg
    hT.isAlgebraicallyStable hdt hf.nonneg hcontr hf.norm_sub_le hz hy hpert

/-- **Implicit Stage Monotonicity Bound**: for any
contractive function `f : H → H`, non-negative scalar `0 ≤ δ`, and states `y, z : H`,
`‖z - y‖ ≤ ‖(z - y) - δ • (f z - f y)‖`. -/
theorem prop1_norm_sub_le_of_isContractive {f : H → H} (hcontr : IsContractive f) {δ : ℝ}
    (hδ : 0 ≤ δ) (y z : H) :
    ‖z - y‖ ≤ ‖(z - y) - δ • (f z - f y)‖ := by
  have hsq : ‖z - y‖ ^ 2 ≤ ‖(z - y) - δ • (f z - f y)‖ ^ 2 := by
    rw [norm_sub_sq_real (z - y) (δ • (f z - f y)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hδ]
    have hdiss : @inner ℝ H _ (z - y) (f z - f y) ≤ 0 := hcontr z y
    have h1 : 0 ≤ -2 * δ * @inner ℝ H _ (z - y) (f z - f y) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hdiss
    have h2 : 0 ≤ (δ * ‖f z - f y‖) ^ 2 := sq_nonneg _
    linarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

end SingleStepAndStageMonotonicity

end Papers.arxiv_2603_24451

end
