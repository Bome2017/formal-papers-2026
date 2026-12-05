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
public import Papers.arxiv_2607_17339.FloquetForm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Section 5.1 Example: Forced Mathematical Pendulum (Index-3 DAE vs. Minimal ODE)

Formalization of Section 5.1 of Alexander Schütz, Fabia Bayer, and Remco I. Leine,
*Koopman-based stability analysis of differential-algebraic equations with applications to
frictional multibody systems* (`arXiv:2607.17339`, `main.tex`,
lines 576–700, `fig:ex:pendulum:sys`).

## Source correspondence

* `\label{eq:Examples:PendulumODE}`: `MathematicalPendulum`, `pendulumBench`,
  `pendulumForcing`, `pendulumODE`, `IsPendulumODESol`, `isPendulumODESol_iff_isFirstOrderDAESol`.
* `\label{eq:Examples:PendulumDAE}`: `pendulumPseudoMass`, `pendulumConstraint`, `pendulumWPos`,
  `pendulumConstraint_Wpos`, `pendulumDAE_RHS`, `pendulumPolarToCartesian`,
  `pendulumPolarToCartesian_solves_DAE`, `pendulumODE_of_DAE_polar`.
* Linearized DAE (`lines 634–640, 670–672`): `pendulumJacobian`, `pendulumLinearJ`,
  `pendulumLinearV`, `pendulum_admissibleSubspace_finrank`,
  `pendulum_daeMonodromy_rootMultiplicity_ge`, `pendulumLinearDAE_sol_of_linearODE`,
  `pendulumEquilibrium_linearDAE`.
* `\label{eq:Examples:duffing}` (`lines 685–689`): `pendulumDuffingAcc`,
  `pendulumDuffingResidual`, `pendulumDuffing_error_bound`.
-/

public section

namespace Papers.arxiv_2607_17339

open Complex Filter Topology
open scoped Matrix

section Helpers

private lemma isUnit_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (t : ℝ) : IsUnit (NormedSpace.exp ((t : ℂ) • Q)) :=
  have hmul (a : ℂ) : NormedSpace.exp (a • Q) * NormedSpace.exp (-a • Q) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left _).smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  ⟨⟨_, _, hmul _, by simpa using hmul (-(t : ℂ))⟩, rfl⟩

private lemma posDef_one_fin {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  rw [Matrix.one_mulVec, show star x ⬝ᵥ x = ∑ i : Fin n, x i ^ 2 from by simp [dotProduct, sq]]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩

private lemma hasDerivAt_exp_smul_entry_c {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • B) i j)
      ((B * NormedSpace.exp ((t : ℂ) • B)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let coord : Matrix n n ℂ →L[ℝ] ℂ :=
    { toLinearMap := ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      cont := continuous_id.matrix_elem i j }
  have hc (s : ℝ) : (s : ℂ) • B = s • B := by
    rw [← algebraMap_smul ℂ s B, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_eq_complex_ofReal]
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • B))
      (B * NormedSpace.exp ((t : ℂ) • B)) t := by
    simp_rw [hc]; exact hasDerivAt_exp_smul_const' B t
  exact coord.hasFDerivAt.comp_hasDerivAt t hexp

private lemma hasDerivAt_exp_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (ξ : n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • Q) *ᵥ ξ)
      (Q *ᵥ (NormedSpace.exp ((t : ℂ) • Q) *ᵥ ξ)) t := by
  rw [Matrix.mulVec_mulVec, hasDerivAt_pi]; intro i
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (hasDerivAt_exp_smul_entry_c Q t i j).mul_const (ξ j)

private lemma hasDerivAt_exp_smul_col {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (j : Fin m)
    (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((s : ℂ) • Q)).col j)
      (Q *ᵥ (NormedSpace.exp ((t : ℂ) • Q)).col j) t := by
  have hcol (s : ℝ) : NormedSpace.exp ((s : ℂ) • Q) *ᵥ Pi.single j 1 =
      (NormedSpace.exp ((s : ℂ) • Q)).col j := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simpa only [← hcol] using hasDerivAt_exp_smul_mulVec Q (Pi.single j 1) t

private lemma eq_exp_smul_mulVec_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) {v : ℝ → n → ℂ} (hv : ∀ t : ℝ, HasDerivAt v (Q *ᵥ v t) t) (t : ℝ) :
    v t = NormedSpace.exp ((t : ℂ) • Q) *ᵥ v 0 := by
  let E : ℝ → Matrix n n ℂ := fun s ↦ NormedSpace.exp (-(s : ℂ) • Q)
  have hE (s : ℝ) (i j : n) : HasDerivAt (fun r : ℝ ↦ E r i j) ((E s * (-Q)) i j) s := by
    have h1 := hasDerivAt_exp_smul_entry_c (-Q) s i j
    rw [(((Commute.refl (-Q)).smul_right (s : ℂ)).exp_right).eq] at h1
    simpa only [E, smul_neg, neg_smul] using h1
  have hg (s : ℝ) : HasDerivAt (fun r ↦ E r *ᵥ v r) 0 s := by
    rw [hasDerivAt_pi]; intro i
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hE s i j).fun_mul ((hasDerivAt_pi.mp (hv s)) j)).congr_deriv ?_
    simp only [Finset.sum_add_distrib]
    change ((E s * (-Q)) *ᵥ v s) i + (E s *ᵥ (Q *ᵥ v s)) i = 0
    rw [mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Pi.neg_apply, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  have hadd : NormedSpace.exp ((t : ℂ) • Q) * E t = 1 := by
    dsimp only [E]
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left _).smul_right _),
      neg_smul, add_neg_cancel, NormedSpace.exp_zero]
  rw [← Matrix.one_mulVec (v t), ← hadd, ← Matrix.mulVec_mulVec, hconst]; simp [E]

end Helpers

/-! ## 1. Section 5.1: Forced Mathematical Pendulum -/

section ForcedPendulum

/-- Physical parameters `(m, l, g, d, A, ω, θ)` of the forced damped mathematical pendulum. -/
@[ext]
structure MathematicalPendulum where
  /-- Point mass `m`. -/ m : ℝ
  /-- Massless rod length `l`. -/ l : ℝ
  /-- Gravitational acceleration `g`. -/ g : ℝ
  /-- Rotational viscous damping constant `d`. -/ d : ℝ
  /-- Harmonic horizontal forcing amplitude `A`. -/ A : ℝ
  /-- Harmonic forcing angular frequency `ω`. -/ ω : ℝ
  /-- Harmonic forcing phase shift `θ`. -/ θ : ℝ

/-- Benchmark parameter set `m = 1, l = 1, g = 10, d = 0.1, A = 3, ω = 1, θ = 0`. -/
def pendulumBench : MathematicalPendulum :=
  { m := 1, l := 1, g := 10, d := 0.1, A := 3, ω := 1, θ := 0 }
theorem pendulumBench_def : pendulumBench = MathematicalPendulum.mk 1 1 10 0.1 3 1 0 := by rfl

/-- Harmonic horizontal forcing `F(t) = A * sin(ω * t + θ)`. -/
noncomputable def pendulumForcing (p : MathematicalPendulum) (t : ℝ) : ℝ :=
  p.A * Real.sin (p.ω * t + p.θ)
theorem pendulumForcing_def (p : MathematicalPendulum) (t : ℝ) :
    pendulumForcing p t = p.A * Real.sin (p.ω * t + p.θ) := by rfl
@[simp] theorem pendulumForcing_apply (p : MathematicalPendulum) (t : ℝ) :
    pendulumForcing p t = p.A * Real.sin (p.ω * t + p.θ) := by rfl

/-- Strict positivity of the physical and forcing parameters in `pendulumBench`. -/
theorem pendulumBench_pos :
    0 < pendulumBench.m ∧ 0 < pendulumBench.l ∧ 0 < pendulumBench.g ∧
      0 < pendulumBench.d ∧ 0 < pendulumBench.A ∧ 0 < pendulumBench.ω := by
  rw [pendulumBench_def]; norm_num

/-- For `pendulumBench`, `pendulumForcing pendulumBench t = 3 * Real.sin t`. -/
theorem pendulumBench_forcing (t : ℝ) : pendulumForcing pendulumBench t = 3 * Real.sin t := by
  simp [pendulumForcing_apply, pendulumBench_def]

/-- When `p.ω ≠ 0`, `pendulumForcing p` is periodic with period `2π / p.ω`. -/
theorem pendulumForcing_periodic (p : MathematicalPendulum) (hω : p.ω ≠ 0) :
    Function.Periodic (pendulumForcing p) (2 * Real.pi / p.ω) := fun t ↦ by
  simp only [pendulumForcing_apply]
  rw [show p.ω * (t + 2 * Real.pi / p.ω) + p.θ = p.ω * t + p.θ + 2 * Real.pi by
    rw [mul_add, mul_div_cancel₀ _ hω]; ring, Real.sin_add_two_pi]

/-- Periodicity of `pendulumForcing pendulumBench` with period `2π`. -/
theorem pendulumBench_periodic :
    Function.Periodic (pendulumForcing pendulumBench) (2 * Real.pi) := fun t ↦ by
  simp [pendulumBench_def, Real.sin_add_two_pi]

/-- Uniform magnitude bound `|pendulumForcing p t| ≤ |p.A|`. -/
theorem pendulumForcing_abs_le (p : MathematicalPendulum) (t : ℝ) :
    |pendulumForcing p t| ≤ |p.A| := by
  rw [pendulumForcing_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Minimal-coordinate first-order ODE vector field
`(φ̇, (F l cos φ - m g l sin φ - d φ̇)/(m l^2))`. -/
noncomputable def pendulumODE (p : MathematicalPendulum) (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, (pendulumForcing p t * p.l * Real.cos (x 0) - p.m * p.g * p.l * Real.sin (x 0) -
    p.d * x 1) / (p.m * p.l ^ 2)]
theorem pendulumODE_def (p : MathematicalPendulum) (t : ℝ) (x : Fin 2 → ℝ) :
    pendulumODE p t x = ![x 1, (pendulumForcing p t * p.l * Real.cos (x 0) -
      p.m * p.g * p.l * Real.sin (x 0) - p.d * x 1) / (p.m * p.l ^ 2)] := by rfl
@[simp] theorem pendulumODE_apply_zero (p : MathematicalPendulum) (t : ℝ) (x : Fin 2 → ℝ) :
    pendulumODE p t x 0 = x 1 := by rfl
@[simp] theorem pendulumODE_apply_one (p : MathematicalPendulum) (t : ℝ) (x : Fin 2 → ℝ) :
    pendulumODE p t x 1 = (pendulumForcing p t * p.l * Real.cos (x 0) -
      p.m * p.g * p.l * Real.sin (x 0) - p.d * x 1) / (p.m * p.l ^ 2) := by rfl

/-- Classical global solution `φ : ℝ → ℝ` of the minimal-coordinate pendulum ODE. -/
def IsPendulumODESol (p : MathematicalPendulum) (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt φ (deriv φ t) t ∧
    HasDerivAt (deriv φ) ((pendulumForcing p t * p.l * Real.cos (φ t) -
      p.m * p.g * p.l * Real.sin (φ t) - p.d * deriv φ t) / (p.m * p.l ^ 2)) t
theorem isPendulumODESol_def (p : MathematicalPendulum) (φ : ℝ → ℝ) :
    IsPendulumODESol p φ = (∀ t : ℝ, HasDerivAt φ (deriv φ t) t ∧
      HasDerivAt (deriv φ) ((pendulumForcing p t * p.l * Real.cos (φ t) -
        p.m * p.g * p.l * Real.sin (φ t) - p.d * deriv φ t) / (p.m * p.l ^ 2)) t) := by rfl
@[simp, grind =] theorem isPendulumODESol_iff (p : MathematicalPendulum) (φ : ℝ → ℝ) :
    IsPendulumODESol p φ ↔ ∀ t : ℝ, HasDerivAt φ (deriv φ t) t ∧
      HasDerivAt (deriv φ) ((pendulumForcing p t * p.l * Real.cos (φ t) -
        p.m * p.g * p.l * Real.sin (φ t) - p.d * deriv φ t) / (p.m * p.l ^ 2)) t := Iff.rfl

/-- Equivalence between `IsPendulumODESol p φ` and the first-order DAE formulation with
`A = 1`. -/
theorem isPendulumODESol_iff_isFirstOrderDAESol (p : MathematicalPendulum) (φ : ℝ → ℝ) :
    IsPendulumODESol p φ ↔ IsFirstOrderDAESol (1 : Matrix (Fin 2) (Fin 2) ℝ) (pendulumODE p)
      (fun t ↦ ![φ t, deriv φ t]) := by
  rw [isPendulumODESol_iff, isFirstOrderDAESol_one_iff]
  refine forall_congr' fun t ↦ ?_; rw [hasDerivAt_pi, Fin.forall_fin_two]; simp

/-- Singular pseudo-mass matrix `diag(1, 1, 1, 1, 0)` of the Cartesian pendulum DAE. -/
def pendulumPseudoMass : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![1, 1, 1, 1, 0]
theorem pendulumPseudoMass_def : pendulumPseudoMass = Matrix.diagonal ![1, 1, 1, 1, 0] := by rfl
@[simp] theorem pendulumPseudoMass_apply (i j : Fin 5) :
    pendulumPseudoMass i j = if i = j then (![(1 : ℝ), 1, 1, 1, 0]) i else 0 := by
  rw [pendulumPseudoMass_def, Matrix.diagonal_apply]

/-- Identification of `pendulumPseudoMass` with `pseudoMassMatrixFin 1 1`. -/
theorem pendulumPseudoMass_eq_pseudoMassMatrixFin :
    pendulumPseudoMass = pseudoMassMatrixFin (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
  have hs : ∀ i : Fin 5, (stateSumEquiv 2 1).symm i = (![Sum.inl 0, Sum.inl 1,
      Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), Sum.inr (Sum.inr 0)] :
      Fin 5 → Fin 2 ⊕ Fin 2 ⊕ Fin 1) i := fun i ↦ by
    rw [Equiv.symm_apply_eq]; fin_cases i <;> dsimp <;>
      first | (rw [stateSumEquiv_inl]; rfl) | (rw [stateSumEquiv_inr_inl]; rfl) |
        (rw [stateSumEquiv_inr_inr]; rfl)
  ext i j; rw [pendulumPseudoMass_apply, pseudoMassMatrixFin_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, pseudoMassMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [hs]

/-- The pendulum pseudo-mass matrix has rank `4 = 5 - 1`. -/
theorem pendulumPseudoMass_rank : pendulumPseudoMass.rank = 4 := by
  rw [pendulumPseudoMass_eq_pseudoMassMatrixFin]
  exact rank_pseudoMassMatrixFin_of_posDef posDef_one_fin 1

/-- Holonomic rod-length constraint `g(q) = q₁^2 + q₂^2 - l^2` for the pendulum. -/
def pendulumConstraint (l : ℝ) (q : Fin 2 → ℝ) : ℝ := q 0 ^ 2 + q 1 ^ 2 - l ^ 2
theorem pendulumConstraint_def (l : ℝ) (q : Fin 2 → ℝ) :
    pendulumConstraint l q = q 0 ^ 2 + q 1 ^ 2 - l ^ 2 := by rfl
@[simp] theorem pendulumConstraint_apply (l : ℝ) (q : Fin 2 → ℝ) :
    pendulumConstraint l q = q 0 ^ 2 + q 1 ^ 2 - l ^ 2 := by rfl

/-- Generalized constraint force direction `W_pos(q) = (∂g/∂q)ᵀ = [2 q₁, 2 q₂]ᵀ`. -/
def pendulumWPos (q : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2 * q 0], ![2 * q 1]]
theorem pendulumWPos_def (q : Fin 2 → ℝ) :
    pendulumWPos q = Matrix.of ![![2 * q 0], ![2 * q 1]] := by rfl
@[simp] theorem pendulumWPos_apply (q : Fin 2 → ℝ) (i : Fin 2) (j : Fin 1) :
    pendulumWPos q i j = ![![2 * q 0], ![2 * q 1]] i j := by rfl

/-- The Fréchet derivative of `q ↦ ![pendulumConstraint l q]` at `q` is `(pendulumWPos q)ᵀ`. -/
theorem pendulumConstraint_Wpos (l : ℝ) (q : Fin 2 → ℝ) :
    HasFDerivAt (fun q' : Fin 2 → ℝ ↦ ![pendulumConstraint l q'])
      ((pendulumWPos q)ᵀ.mulVecLin.toContinuousLinearMap) q := by
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have hsc : HasFDerivAt (pendulumConstraint l)
      ((2 • p₀ q ^ (2 - 1)) • p₀ + (2 • p₁ q ^ (2 - 1)) • p₁) q := by
    rw [show pendulumConstraint l = fun q' ↦ q' 0 ^ 2 + q' 1 ^ 2 - l ^ 2 from
      funext (pendulumConstraint_def l)]
    exact (((p₀.hasFDerivAt (x := q)).pow 2).fun_add
      ((p₁.hasFDerivAt (x := q)).pow 2)).sub_const (l ^ 2)
  refine ((hasFDerivAt_pi.mpr fun _ ↦ hsc).congr_of_eventuallyEq (Eventually.of_forall fun q' ↦
    by ext i; fin_cases i; rfl)).congr_fderiv ?_
  ext v i; fin_cases i
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.transpose_apply, pendulumWPos_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, p₀, p₁,
    Nat.add_one_sub_one, pow_one, Fin.isValue]
  ring

/-- Right-hand side of the Cartesian index-3 pendulum DAE on `Fin 5 → ℝ`. -/
noncomputable def pendulumDAE_RHS (p : MathematicalPendulum) (t : ℝ) (x : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  ![x 2, x 3, (2 * x 0 * x 4 + pendulumForcing p t - (p.d / p.l ^ 2) * x 2) / p.m,
    (2 * x 1 * x 4 - p.m * p.g - (p.d / p.l ^ 2) * x 3) / p.m, x 0 ^ 2 + x 1 ^ 2 - p.l ^ 2]
theorem pendulumDAE_RHS_def (p : MathematicalPendulum) (t : ℝ) (x : Fin 5 → ℝ) :
    pendulumDAE_RHS p t x = ![x 2, x 3,
      (2 * x 0 * x 4 + pendulumForcing p t - (p.d / p.l ^ 2) * x 2) / p.m,
      (2 * x 1 * x 4 - p.m * p.g - (p.d / p.l ^ 2) * x 3) / p.m,
      x 0 ^ 2 + x 1 ^ 2 - p.l ^ 2] := by rfl
@[simp] theorem pendulumDAE_RHS_apply (p : MathematicalPendulum) (t : ℝ) (x : Fin 5 → ℝ)
    (i : Fin 5) :
    pendulumDAE_RHS p t x i = (![x 2, x 3,
      (2 * x 0 * x 4 + pendulumForcing p t - (p.d / p.l ^ 2) * x 2) / p.m,
      (2 * x 1 * x 4 - p.m * p.g - (p.d / p.l ^ 2) * x 3) / p.m,
      x 0 ^ 2 + x 1 ^ 2 - p.l ^ 2]) i := by rfl

/-- When `p.ω ≠ 0`, `pendulumDAE_RHS p · x` is `(2π / p.ω)`-periodic in `t`. -/
theorem pendulumDAE_RHS_periodic (p : MathematicalPendulum) (hω : p.ω ≠ 0) (x : Fin 5 → ℝ) :
    Function.Periodic (fun t ↦ pendulumDAE_RHS p t x) (2 * Real.pi / p.ω) := fun t ↦ by
  ext i; fin_cases i <;> simp only [pendulumDAE_RHS_apply, pendulumForcing_periodic p hω t]

/-- Polar-to-Cartesian state lifting `(φ, φ̇) ↦ (q₁, q₂, q̇₁, q̇₂, λ)` with
`q₁ = l sin φ`, `q₂ = -l cos φ`. -/
noncomputable def pendulumPolarToCartesian (p : MathematicalPendulum) (t φ φdot : ℝ) :
    Fin 5 → ℝ :=
  ![p.l * Real.sin φ, -p.l * Real.cos φ, p.l * Real.cos φ * φdot, p.l * Real.sin φ * φdot,
    -(p.m * p.l * φdot ^ 2 + pendulumForcing p t * Real.sin φ +
      p.m * p.g * Real.cos φ) / (2 * p.l)]
theorem pendulumPolarToCartesian_def (p : MathematicalPendulum) (t φ φdot : ℝ) :
    pendulumPolarToCartesian p t φ φdot = ![p.l * Real.sin φ, -p.l * Real.cos φ,
      p.l * Real.cos φ * φdot, p.l * Real.sin φ * φdot, -(p.m * p.l * φdot ^ 2 +
        pendulumForcing p t * Real.sin φ + p.m * p.g * Real.cos φ) / (2 * p.l)] := by rfl
@[simp] theorem pendulumPolarToCartesian_apply (p : MathematicalPendulum) (t φ φdot : ℝ)
    (i : Fin 5) :
    pendulumPolarToCartesian p t φ φdot i = (![p.l * Real.sin φ, -p.l * Real.cos φ,
      p.l * Real.cos φ * φdot, p.l * Real.sin φ * φdot, -(p.m * p.l * φdot ^ 2 +
        pendulumForcing p t * Real.sin φ + p.m * p.g * Real.cos φ) / (2 * p.l)]) i := by rfl

/-- Recovery of `tan φ = q₁ / (-q₂)` along `pendulumPolarToCartesian` when `l ≠ 0` and
`cos φ ≠ 0`. -/
theorem pendulumPolarToCartesian_tan (p : MathematicalPendulum) (hl : p.l ≠ 0) (t φ φdot : ℝ)
    (hcos : Real.cos φ ≠ 0) :
    pendulumPolarToCartesian p t φ φdot 0 / (-pendulumPolarToCartesian p t φ φdot 1) =
      Real.tan φ := by
  simp only [pendulumPolarToCartesian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_mul, neg_neg, Real.tan_eq_sin_div_cos]
  field_simp [hl, hcos]

private lemma hasDerivAt_pendulumForcing (p : MathematicalPendulum) (t : ℝ) :
    HasDerivAt (pendulumForcing p) (p.A * p.ω * Real.cos (p.ω * t + p.θ)) t := by
  rw [show pendulumForcing p = fun s ↦ p.A * Real.sin (p.ω * s + p.θ) from
    funext (pendulumForcing_apply p)]
  exact ((by simpa using ((hasDerivAt_id t).const_mul p.ω).add_const p.θ :
    HasDerivAt (fun s ↦ p.ω * s + p.θ) p.ω t).sin.const_mul p.A).congr_deriv (by ring)

private lemma pendulumDAE_eq_comp {p : MathematicalPendulum} {t : ℝ} {x dx : Fin 5 → ℝ}
    (heq : pendulumPseudoMass *ᵥ dx = pendulumDAE_RHS p t x) :
    dx 0 = x 2 ∧ dx 1 = x 3 ∧
    dx 2 = (2 * x 0 * x 4 + pendulumForcing p t - (p.d / p.l ^ 2) * x 2) / p.m ∧
    dx 3 = (2 * x 1 * x 4 - p.m * p.g - (p.d / p.l ^ 2) * x 3) / p.m :=
  ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun heq 0,
   by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun heq 1,
   by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun heq 2,
   by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congrFun heq 3⟩

/-- Forward ODE–DAE equivalence: every minimal-coordinate solution `φ` lifts via
`pendulumPolarToCartesian` to a solution of the Cartesian index-3 pendulum DAE. -/
theorem pendulumPolarToCartesian_solves_DAE (p : MathematicalPendulum) (hm : p.m ≠ 0)
    (hl : p.l ≠ 0) {φ : ℝ → ℝ} (hφ : IsPendulumODESol p φ) :
    IsFirstOrderDAESol pendulumPseudoMass (pendulumDAE_RHS p)
      (fun t ↦ pendulumPolarToCartesian p t (φ t) (deriv φ t)) := by
  rw [isPendulumODESol_iff] at hφ; rw [isFirstOrderDAESol_iff]; intro t
  obtain ⟨hdφ, hdφ'⟩ := hφ t; set φ₀ := φ t; set φ₁ := deriv φ t
  set φ₂ := (pendulumForcing p t * p.l * Real.cos φ₀ - p.m * p.g * p.l * Real.sin φ₀ -
    p.d * φ₁) / (p.m * p.l ^ 2)
  have hsin := hdφ.sin; have hcos := hdφ.cos
  have hlam : DifferentiableAt ℝ (fun s ↦ pendulumPolarToCartesian p s (φ s) (deriv φ s) 4) t :=
    ((((hdφ'.differentiableAt.pow 2).const_mul (p.m * p.l)).fun_add
      ((hasDerivAt_pendulumForcing p t).differentiableAt.fun_mul hsin.differentiableAt)).fun_add
      (hcos.differentiableAt.const_mul (p.m * p.g))).neg.div_const (2 * p.l)
  set dx : Fin 5 → ℝ := ![p.l * Real.cos φ₀ * φ₁, p.l * Real.sin φ₀ * φ₁,
    p.l * (-Real.sin φ₀ * φ₁) * φ₁ + p.l * Real.cos φ₀ * φ₂,
    p.l * (Real.cos φ₀ * φ₁) * φ₁ + p.l * Real.sin φ₀ * φ₂,
    deriv (fun s ↦ pendulumPolarToCartesian p s (φ s) (deriv φ s) 4) t]
  refine ⟨dx, ?_, ?_⟩
  · rw [show (fun s ↦ pendulumPolarToCartesian p s (φ s) (deriv φ s)) = fun s ↦
        ![p.l * Real.sin (φ s), -p.l * Real.cos (φ s), p.l * Real.cos (φ s) * deriv φ s,
          p.l * Real.sin (φ s) * deriv φ s, pendulumPolarToCartesian p s (φ s) (deriv φ s) 4]
      from funext fun s ↦ by ext i; fin_cases i <;> rfl, hasDerivAt_pi]
    intro i; fin_cases i
    · exact (hsin.const_mul p.l).congr_deriv (by dsimp [dx]; ring)
    · exact (hcos.const_mul (-p.l)).congr_deriv (by dsimp [dx]; ring)
    · exact (hcos.const_mul p.l).fun_mul hdφ'
    · exact (hsin.const_mul p.l).fun_mul hdφ'
    · exact hlam.hasDerivAt
  · ext i; fin_cases i <;>
      simp [pendulumPseudoMass_apply, pendulumDAE_RHS_apply, pendulumPolarToCartesian_apply,
        dx, φ₂, Matrix.mulVec, dotProduct] <;>
      · field_simp [hm, hl]; ring_nf; simp only [Real.sin_sq]; ring

/-- Converse DAE–ODE equivalence: any solution `x` of the Cartesian pendulum DAE realizing
`q₁ = l sin φ`, `q₂ = -l cos φ` recovers an ODE solution `φ` and equals
`pendulumPolarToCartesian p t (φ t) (deriv φ t)`. -/
theorem pendulumODE_of_DAE_polar (p : MathematicalPendulum) (hm : p.m ≠ 0) (hl : p.l ≠ 0)
    {x : ℝ → Fin 5 → ℝ} {φ : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hx : IsFirstOrderDAESol pendulumPseudoMass (pendulumDAE_RHS p) x)
    (hq0 : ∀ t : ℝ, x t 0 = p.l * Real.sin (φ t))
    (hq1 : ∀ t : ℝ, x t 1 = -p.l * Real.cos (φ t)) :
    IsPendulumODESol p φ ∧ ∀ t : ℝ, x t = pendulumPolarToCartesian p t (φ t) (deriv φ t) := by
  rw [isFirstOrderDAESol_iff] at hx
  have hv_eq (t : ℝ) : x t 2 = p.l * Real.cos (φ t) * deriv φ t ∧
      x t 3 = p.l * Real.sin (φ t) * deriv φ t := by
    obtain ⟨dx, hdx, heq⟩ := hx t; have hdx_pi := hasDerivAt_pi.mp hdx
    obtain ⟨h0, h1, _, _⟩ := pendulumDAE_eq_comp heq
    exact ⟨((by simpa only [← hq0, h0] using hdx_pi 0 :
          HasDerivAt (fun s ↦ p.l * Real.sin (φ s)) (x t 2) t).unique
        ((hφ_diff t).hasDerivAt.sin.const_mul p.l)).trans (by ring),
      ((by simpa only [← hq1, h1] using hdx_pi 1 :
          HasDerivAt (fun s ↦ -p.l * Real.cos (φ s)) (x t 3) t).unique
        ((hφ_diff t).hasDerivAt.cos.const_mul (-p.l))).trans (by ring)⟩
  have hderiv_id (s : ℝ) : deriv φ s =
      (Real.cos (φ s) * x s 2 + Real.sin (φ s) * x s 3) / p.l := by
    rw [(hv_eq s).1, (hv_eq s).2]; field_simp [hl]; ring_nf; simp only [Real.sin_sq]; ring
  have hlam_eq (t : ℝ) : x t 4 = -(p.m * p.l * deriv φ t ^ 2 +
      pendulumForcing p t * Real.sin (φ t) + p.m * p.g * Real.cos (φ t)) / (2 * p.l) ∧
      HasDerivAt (deriv φ) ((pendulumForcing p t * p.l * Real.cos (φ t) -
        p.m * p.g * p.l * Real.sin (φ t) - p.d * deriv φ t) / (p.m * p.l ^ 2)) t := by
    obtain ⟨dx, hdx, heq⟩ := hx t; have hdx_pi := hasDerivAt_pi.mp hdx
    obtain ⟨_, _, h2, h3⟩ := pendulumDAE_eq_comp heq
    have hcos_d := (hφ_diff t).hasDerivAt.cos; have hsin_d := (hφ_diff t).hasDerivAt.sin
    set acc := (pendulumForcing p t * p.l * Real.cos (φ t) -
      p.m * p.g * p.l * Real.sin (φ t) - p.d * deriv φ t) / (p.m * p.l ^ 2)
    have hacc_ode : HasDerivAt (deriv φ) acc t :=
      ((by simpa only [← funext hderiv_id] using (((hcos_d.fun_mul (hdx_pi 2)).fun_add
          (hsin_d.fun_mul (hdx_pi 3))).div_const p.l).congr_deriv (by ring) :
          HasDerivAt (deriv φ) (((-Real.sin (φ t) * deriv φ t) * x t 2 +
            Real.cos (φ t) * dx 2 + (Real.cos (φ t) * deriv φ t) * x t 3 +
            Real.sin (φ t) * dx 3) / p.l) t)).congr_deriv (by
        rw [h2, h3, (hv_eq t).1, (hv_eq t).2, hq0 t, hq1 t]
        dsimp only [acc]; field_simp [hm, hl]; ring_nf; simp only [Real.sin_sq]; ring)
    have hdx2 : dx 2 = p.l * (-Real.sin (φ t) * deriv φ t) * deriv φ t +
        p.l * Real.cos (φ t) * acc :=
      (by simpa only [funext fun s ↦ (hv_eq s).1] using hdx_pi 2 :
        HasDerivAt (fun s ↦ p.l * Real.cos (φ s) * deriv φ s) (dx 2) t).unique
        (((hcos_d.const_mul p.l).fun_mul hacc_ode).congr_deriv (by ring))
    have hdx3 : dx 3 = p.l * (Real.cos (φ t) * deriv φ t) * deriv φ t +
        p.l * Real.sin (φ t) * acc :=
      (by simpa only [funext fun s ↦ (hv_eq s).2] using hdx_pi 3 :
        HasDerivAt (fun s ↦ p.l * Real.sin (φ s) * deriv φ s) (dx 3) t).unique
        (((hsin_d.const_mul p.l).fun_mul hacc_ode).congr_deriv (by ring))
    have hp1 : Real.sin (φ t) * dx 2 - Real.cos (φ t) * dx 3 = -p.l * deriv φ t ^ 2 := by
      rw [hdx2, hdx3]; linear_combination -p.l * deriv φ t ^ 2 * Real.sin_sq_add_cos_sq (φ t)
    have hp2 : p.m * (Real.sin (φ t) * dx 2 - Real.cos (φ t) * dx 3) =
        2 * p.l * x t 4 + pendulumForcing p t * Real.sin (φ t) +
          p.m * p.g * Real.cos (φ t) := by
      rw [h2, h3, hq0 t, hq1 t, (hv_eq t).1, (hv_eq t).2, pendulumForcing_apply]
      field_simp [hm, hl]; ring_nf; simp only [Real.sin_sq]; ring
    exact ⟨eq_div_of_mul_eq (mul_ne_zero two_ne_zero hl)
      (by linear_combination -(hp2 - p.m * hp1)), hacc_ode⟩
  refine ⟨(isPendulumODESol_iff p φ).mpr fun t ↦ ⟨(hφ_diff t).hasDerivAt, (hlam_eq t).2⟩,
    fun t ↦ ?_⟩
  ext i; fin_cases i <;>
    simp [pendulumPolarToCartesian_apply, hq0 t, hq1 t, (hv_eq t).1, (hv_eq t).2, (hlam_eq t).1]

/-- State-space Jacobian `∂f/∂x` of `pendulumDAE_RHS p t` at `x : Fin 5 → ℝ`. -/
noncomputable def pendulumJacobian (p : MathematicalPendulum) (x : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![2 * x 4 / p.m, 0, -(p.d / p.l ^ 2) / p.m, 0, 2 * x 0 / p.m],
    ![0, 2 * x 4 / p.m, 0, -(p.d / p.l ^ 2) / p.m, 2 * x 1 / p.m],
    ![2 * x 0, 2 * x 1, 0, 0, 0]]
theorem pendulumJacobian_def (p : MathematicalPendulum) (x : Fin 5 → ℝ) :
    pendulumJacobian p x = Matrix.of ![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![2 * x 4 / p.m, 0, -(p.d / p.l ^ 2) / p.m, 0, 2 * x 0 / p.m],
      ![0, 2 * x 4 / p.m, 0, -(p.d / p.l ^ 2) / p.m, 2 * x 1 / p.m],
      ![2 * x 0, 2 * x 1, 0, 0, 0]] := by rfl
@[simp] theorem pendulumJacobian_apply (p : MathematicalPendulum) (x : Fin 5 → ℝ)
    (i j : Fin 5) :
    pendulumJacobian p x i j = (![![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![2 * x 4 / p.m, 0, -(p.d / p.l ^ 2) / p.m, 0, 2 * x 0 / p.m],
      ![0, 2 * x 4 / p.m, 0, -(p.d / p.l ^ 2) / p.m, 2 * x 1 / p.m],
      ![2 * x 0, 2 * x 1, 0, 0, 0]]) i j := by rfl

/-- Complexified linearized DAE coefficient matrix `J(t)` along a curve `φ₀ : ℝ → ℝ`. -/
noncomputable def pendulumLinearJ (p : MathematicalPendulum) (φ₀ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  (pendulumJacobian p (pendulumPolarToCartesian p t (φ₀ t) (deriv φ₀ t))).map Complex.ofReal
theorem pendulumLinearJ_def (p : MathematicalPendulum) (φ₀ : ℝ → ℝ) (t : ℝ) :
    pendulumLinearJ p φ₀ t = (pendulumJacobian p
      (pendulumPolarToCartesian p t (φ₀ t) (deriv φ₀ t))).map Complex.ofReal := by rfl
@[simp] theorem pendulumLinearJ_apply (p : MathematicalPendulum) (φ₀ : ℝ → ℝ) (t : ℝ)
    (i j : Fin 5) :
    pendulumLinearJ p φ₀ t i j =
      (pendulumJacobian p (pendulumPolarToCartesian p t (φ₀ t) (deriv φ₀ t)) i j : ℂ) := by rfl

/-- Fréchet differentiability of `pendulumDAE_RHS p t` with derivative `pendulumJacobian p x`. -/
theorem hasFDerivAt_pendulumDAE_RHS (p : MathematicalPendulum) (t : ℝ) (x : Fin 5 → ℝ) :
    HasFDerivAt (pendulumDAE_RHS p t)
      ((pendulumJacobian p x).mulVecLin.toContinuousLinearMap) x := by
  let proj (k : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k
  have hp (k : Fin 5) : HasFDerivAt (fun y : Fin 5 → ℝ ↦ y k) (proj k) x :=
    (proj k).hasFDerivAt (x := x)
  let J := (pendulumJacobian p x).mulVecLin.toContinuousLinearMap
  have hc (i : Fin 5) {f' : (Fin 5 → ℝ) →L[ℝ] ℝ}
      (h : HasFDerivAt (fun y ↦ pendulumDAE_RHS p t y i) f' x)
      (hf : ∀ v, f' v = (pendulumJacobian p x *ᵥ v) i) :
      HasFDerivAt (fun y ↦ pendulumDAE_RHS p t y i) (proj i ∘L J) x :=
    h.congr_fderiv (by ext v; simpa [proj, J] using hf v)
  suffices hpi : HasFDerivAt (pendulumDAE_RHS p t)
      (ContinuousLinearMap.pi fun i ↦ proj i ∘L J) x from
    hpi.congr_fderiv (by ext v i; rfl)
  rw [hasFDerivAt_pi]; intro i; fin_cases i
  · exact hc 0 (hp 2) fun v ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, proj]
  · exact hc 1 (hp 3) fun v ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, proj]
  · exact hc 2 (((((((hp 0).const_mul 2).fun_mul (hp 4)).add_const
        (pendulumForcing p t)).fun_sub ((hp 2).const_mul (p.d / p.l ^ 2))).const_mul p.m⁻¹
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp; ring))
      fun v ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, proj]; ring
  · exact hc 3 (((((((hp 1).const_mul 2).fun_mul (hp 4)).sub_const (p.m * p.g)).fun_sub
        ((hp 3).const_mul (p.d / p.l ^ 2))).const_mul p.m⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp; ring))
      fun v ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, proj]; ring
  · exact hc 4 ((((hp 0).pow 2).fun_add ((hp 1).pow 2)).sub_const (p.l ^ 2)) fun v ↦ by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, proj]

/-- Invertible `5 × 5` coordinate basis `V(t)` for the linearized pendulum DAE whose first `2`
columns span the admissible subspace `𝒜(t)` (tangent variations wrt `δφ` and `δφ̇`) and with
`det V(t) = l^2`. -/
noncomputable def pendulumLinearV (p : MathematicalPendulum) (φ₀ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  let φ := φ₀ t; let φd := deriv φ₀ t
  let α₀ : ℂ := ((p.m * p.g * Real.sin φ - pendulumForcing p t * Real.cos φ) / (2 * p.l) : ℝ)
  Matrix.of ![![(p.l * Real.cos φ : ℂ), 0, (Real.sin φ : ℂ), 0, 0],
    ![(p.l * Real.sin φ : ℂ), 0, -(Real.cos φ : ℂ), 0, 0],
    ![(-p.l * Real.sin φ * φd : ℂ), (p.l * Real.cos φ : ℂ), 0, -(Real.sin φ : ℂ), 0],
    ![(p.l * Real.cos φ * φd : ℂ), (p.l * Real.sin φ : ℂ), 0, (Real.cos φ : ℂ), 0],
    ![α₀, (-(p.m * φd) : ℝ), 0, 0, 1]]
theorem pendulumLinearV_def (p : MathematicalPendulum) (φ₀ : ℝ → ℝ) (t : ℝ) :
    pendulumLinearV p φ₀ t =
      let φ := φ₀ t; let φd := deriv φ₀ t
      let α₀ : ℂ :=
        ((p.m * p.g * Real.sin φ - pendulumForcing p t * Real.cos φ) / (2 * p.l) : ℝ)
      Matrix.of ![![(p.l * Real.cos φ : ℂ), 0, (Real.sin φ : ℂ), 0, 0],
        ![(p.l * Real.sin φ : ℂ), 0, -(Real.cos φ : ℂ), 0, 0],
        ![(-p.l * Real.sin φ * φd : ℂ), (p.l * Real.cos φ : ℂ), 0, -(Real.sin φ : ℂ), 0],
        ![(p.l * Real.cos φ * φd : ℂ), (p.l * Real.sin φ : ℂ), 0, (Real.cos φ : ℂ), 0],
        ![α₀, (-(p.m * φd) : ℝ), 0, 0, 1]] := by rfl
@[simp] theorem pendulumLinearV_apply (p : MathematicalPendulum) (φ₀ : ℝ → ℝ) (t : ℝ)
    (i j : Fin 5) :
    pendulumLinearV p φ₀ t i j =
      let φ := φ₀ t; let φd := deriv φ₀ t
      let α₀ : ℂ :=
        ((p.m * p.g * Real.sin φ - pendulumForcing p t * Real.cos φ) / (2 * p.l) : ℝ)
      (![![(p.l * Real.cos φ : ℂ), 0, (Real.sin φ : ℂ), 0, 0],
        ![(p.l * Real.sin φ : ℂ), 0, -(Real.cos φ : ℂ), 0, 0],
        ![(-p.l * Real.sin φ * φd : ℂ), (p.l * Real.cos φ : ℂ), 0, -(Real.sin φ : ℂ), 0],
        ![(p.l * Real.cos φ * φd : ℂ), (p.l * Real.sin φ : ℂ), 0, (Real.cos φ : ℂ), 0],
        ![α₀, (-(p.m * φd) : ℝ), 0, 0, 1]]) i j := by rfl

/-- Exact determinant `(pendulumLinearV p φ₀ t).det = (p.l : ℂ) ^ 2`. -/
theorem pendulumLinearV_det (p : MathematicalPendulum) (φ₀ : ℝ → ℝ) (t : ℝ) :
    (pendulumLinearV p φ₀ t).det = (p.l : ℂ) ^ 2 := by
  let φ := φ₀ t; let φd := deriv φ₀ t
  let α₀ : ℂ := ((p.m * p.g * Real.sin φ - pendulumForcing p t * Real.cos φ) / (2 * p.l) : ℝ)
  let R : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
    ![(p.l * Real.cos φ : ℂ), 0, (Real.sin φ : ℂ), 0, 0],
    ![(p.l * Real.sin φ : ℂ), 0, -(Real.cos φ : ℂ), 0, 0],
    ![(-p.l * Real.sin φ * φd : ℂ), (p.l * Real.cos φ : ℂ), 0, -(Real.sin φ : ℂ), 0],
    ![(p.l * Real.cos φ * φd : ℂ), (p.l * Real.sin φ : ℂ), 0, (Real.cos φ : ℂ), 0],
    ![0, 0, 0, 0, 1]]
  let E : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![α₀, (-(p.m * φd) : ℝ), 0, 0, 1]]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E fun i j hij ↦ by
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [E]]
    simp [E, Fin.prod_univ_five]
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 1 2; let R' := R.submatrix id σ
  have hR'_det : R'.det = -R.det := by
    have h := Matrix.det_permute' σ R
    rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)] at h
    simpa [R', Matrix.submatrix_id_id] using h
  let e₅ : (Fin 2 ⊕ Fin 2) ⊕ Fin 1 ≃ Fin 5 :=
    (finSumFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv
  have he₅ : ∀ x, e₅ x = Sum.elim (Sum.elim ![0, 1] ![2, 3]) ![4] x := by
    rintro ((i | i) | i) <;> fin_cases i <;> rfl
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
    ![![(p.l * Real.cos φ : ℂ), (Real.sin φ : ℂ)], ![(p.l * Real.sin φ : ℂ), -(Real.cos φ : ℂ)]]
  let B₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
    ![![(p.l * Real.cos φ : ℂ), -(Real.sin φ : ℂ)], ![(p.l * Real.sin φ : ℂ), (Real.cos φ : ℂ)]]
  let B₂₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(-p.l * Real.sin φ * φd : ℂ), 0], ![(p.l * Real.cos φ * φd : ℂ), 0]]
  have hR'_blk : R'.reindex e₅.symm e₅.symm =
      Matrix.fromBlocks (Matrix.fromBlocks B₁ 0 B₂₁ B₂) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext ((i | i) | i) ((j | j) | j) <;> fin_cases i <;> fin_cases j <;>
      simp [R', R, σ, he₅, B₁, B₂, B₂₁, Equiv.swap_apply_def]
  have hsc : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  have hB₁ : B₁.det = -(p.l : ℂ) := by
    rw [Matrix.det_fin_two]; simp only [B₁, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination -(p.l : ℂ) * hsc
  have hB₂ : B₂.det = (p.l : ℂ) := by
    rw [Matrix.det_fin_two]; simp only [B₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination (p.l : ℂ) * hsc
  have hR'_val : R'.det = -(p.l : ℂ) ^ 2 := by
    rw [← Matrix.det_reindex_self e₅.symm R', hR'_blk, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, hB₁, hB₂]; ring
  rw [show pendulumLinearV p φ₀ t = R * E from by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, E, Matrix.mul_apply, Fin.sum_univ_five,
      φ, φd, α₀], Matrix.det_mul, hE_det, mul_one, ← neg_neg R.det, ← hR'_det, hR'_val, neg_neg]

/-- Invertibility of `pendulumLinearV p φ₀ t` whenever `p.l ≠ 0`. -/
theorem pendulumLinearV_isUnit (p : MathematicalPendulum) (hl : p.l ≠ 0) (φ₀ : ℝ → ℝ) (t : ℝ) :
    IsUnit (pendulumLinearV p φ₀ t) := by
  rw [Matrix.isUnit_iff_isUnit_det, pendulumLinearV_det, isUnit_iff_ne_zero]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hl)

/-- Periodicity of `pendulumLinearV p φ₀` when `φ₀` is `(2π / p.ω)`-periodic and
differentiable. -/
theorem pendulumLinearV_periodic (p : MathematicalPendulum) (hω : p.ω ≠ 0) {φ₀ : ℝ → ℝ}
    (hper : Function.Periodic φ₀ (2 * Real.pi / p.ω)) :
    Function.Periodic (pendulumLinearV p φ₀) (2 * Real.pi / p.ω) := fun t ↦ by
  have hd : deriv φ₀ (t + 2 * Real.pi / p.ω) = deriv φ₀ t := by
    rw [← deriv_comp_add_const φ₀ (2 * Real.pi / p.ω) t]
    exact congrFun (congrArg deriv (funext fun s ↦ hper s)) t
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [pendulumLinearV_apply, hper t, pendulumForcing_periodic p hω t, hd]

/-- The linearized pendulum admissible subspace `𝒜(t)` has constant dimension `r = 2` whenever
`p.l ≠ 0`. -/
theorem pendulum_admissibleSubspace_finrank (p : MathematicalPendulum) (hl : p.l ≠ 0)
    (φ₀ : ℝ → ℝ) (t : ℝ) :
    Module.finrank ℂ (admissibleSubspace (pendulumLinearV p φ₀)
      (finSumFinEquiv : Fin 2 ⊕ Fin (5 - 2) ≃ Fin 5) t) = 2 :=
  finrank_admissibleSubspace (pendulumLinearV_isUnit p hl φ₀) _ t

/-- For any `T`-periodic curve `φ₀` (`T = 2π / p.ω`) and `2 × 2` fundamental matrix `Ψ`, the DAE
monodromy characteristic polynomial has root multiplicity `≥ 3` at `0` (and exactly `3` when
`Ψ` is pointwise invertible). -/
theorem pendulum_daeMonodromy_rootMultiplicity_ge (p : MathematicalPendulum) (hl : p.l ≠ 0)
    (hω : p.ω ≠ 0) {φ₀ : ℝ → ℝ} (hper : Function.Periodic φ₀ (2 * Real.pi / p.ω))
    (Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) :
    let e : Fin 2 ⊕ Fin (5 - 2) ≃ Fin 5 := finSumFinEquiv
    let M := daeMonodromy (pendulumLinearV p φ₀) Ψ e (2 * Real.pi / p.ω)
    3 ≤ Polynomial.rootMultiplicity 0 M.charpoly ∧
      ((∀ t, IsUnit (Ψ t)) → Polynomial.rootMultiplicity 0 M.charpoly = 3) := by
  intro e M
  have hVper := pendulumLinearV_periodic p hω hper
  have hV0 := pendulumLinearV_isUnit p hl φ₀ 0
  have hdvd : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ 3 ∣ M.charpoly := by
    rw [map_zero, sub_zero, show M.charpoly =
      (Ψ (2 * Real.pi / p.ω) * (Ψ 0)⁻¹).charpoly * Polynomial.X ^ 3 from by
        simpa [M] using charpoly_daeMonodromy hV0 Ψ e hVper]
    exact dvd_mul_left _ _
  exact ⟨(Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic M).ne_zero).mpr hdvd,
    fun hΨ ↦ by simpa [M] using rootMultiplicity_zero_daeMonodromy hV0 hΨ e hVper⟩

/-- Along any solution `φ₀` of the nonlinear pendulum ODE, any solution `δφ` of the linearized
pendulum ODE lifts via the first two columns of `pendulumLinearV p φ₀` to a solution of the
linearized DAE `A *ᵥ ẏ = J(t) *ᵥ y`. -/
theorem pendulumLinearDAE_sol_of_linearODE (p : MathematicalPendulum) (hm : p.m ≠ 0)
    (hl : p.l ≠ 0) {φ₀ : ℝ → ℝ} (hφ₀ : IsPendulumODESol p φ₀) {δφ : ℝ → ℂ}
    (hδφ_diff : Differentiable ℝ δφ)
    (hδφ : ∀ t : ℝ, HasDerivAt (deriv δφ)
      ((-(pendulumForcing p t * p.l * Real.sin (φ₀ t) +
          p.m * p.g * p.l * Real.cos (φ₀ t)) / (p.m * p.l ^ 2) : ℂ) * δφ t -
        ((p.d / (p.m * p.l ^ 2) : ℝ) : ℂ) * deriv δφ t) t) :
    let e : Fin 2 ⊕ Fin (5 - 2) ≃ Fin 5 := finSumFinEquiv
    let y : ℝ → Fin 5 → ℂ := fun t ↦
      δφ t • (daeBasisCols (pendulumLinearV p φ₀) e t).col 0 +
      deriv δφ t • (daeBasisCols (pendulumLinearV p φ₀) e t).col 1
    IsLinearDAESol (pendulumPseudoMass.map Complex.ofReal) (pendulumLinearJ p φ₀) y := by
  intro e y; rw [isPendulumODESol_iff] at hφ₀; rw [isLinearDAESol_iff]; intro t
  obtain ⟨hdφ₀, hdφ₀'⟩ := hφ₀ t; set φ := φ₀ t; set φd := deriv φ₀ t; set dδφ := deriv δφ t
  set φdd := (pendulumForcing p t * p.l * Real.cos φ - p.m * p.g * p.l * Real.sin φ -
    p.d * φd) / (p.m * p.l ^ 2)
  set ddδφ : ℂ := (-(pendulumForcing p t * p.l * Real.sin φ +
      p.m * p.g * p.l * Real.cos φ) / (p.m * p.l ^ 2) : ℂ) * δφ t -
    ((p.d / (p.m * p.l ^ 2) : ℝ) : ℂ) * dδφ
  let L : ℂ := p.l; let c : ℂ := Real.cos φ; let s : ℂ := Real.sin φ
  have hcos : HasDerivAt (fun r ↦ (Real.cos (φ₀ r) : ℂ)) (-s * (φd : ℂ)) t :=
    (hdφ₀.cos.ofReal_comp).congr_deriv (by simp [φ, φd, s])
  have hsin : HasDerivAt (fun r ↦ (Real.sin (φ₀ r) : ℂ)) (c * (φd : ℂ)) t :=
    (hdφ₀.sin.ofReal_comp).congr_deriv (by simp [φ, φd, c])
  have hφd_c : HasDerivAt (fun r ↦ ((deriv φ₀ r : ℝ) : ℂ)) (φdd : ℂ) t := hdφ₀'.ofReal_comp
  have hdδφ_c : HasDerivAt δφ dδφ t := (hδφ_diff t).hasDerivAt
  have he0 : e (Sum.inl 0) = 0 := rfl; have he1 : e (Sum.inl 1) = 1 := rfl
  have hy_eval (r : ℝ) : y r = ![L * (Real.cos (φ₀ r) : ℂ) * δφ r,
      L * (Real.sin (φ₀ r) : ℂ) * δφ r,
      -(L * (Real.sin (φ₀ r) : ℂ) * ((deriv φ₀ r : ℝ) : ℂ)) * δφ r +
        L * (Real.cos (φ₀ r) : ℂ) * deriv δφ r,
      L * (Real.cos (φ₀ r) : ℂ) * ((deriv φ₀ r : ℝ) : ℂ) * δφ r +
        L * (Real.sin (φ₀ r) : ℂ) * deriv δφ r,
      (((p.m * p.g * Real.sin (φ₀ r) - pendulumForcing p r * Real.cos (φ₀ r)) /
          (2 * p.l) : ℝ) : ℂ) * δφ r - (p.m : ℂ) * ((deriv φ₀ r : ℝ) : ℂ) * deriv δφ r] := by
    ext i; fin_cases i <;> simp [y, daeBasisCols_apply, he0, he1, pendulumLinearV_apply,
      L, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc, sub_eq_add_neg]
  have hy4 : DifferentiableAt ℝ (fun r ↦ y r 4) t := by
    simp only [hy_eval, Matrix.cons_val]
    have hF := (hasDerivAt_pendulumForcing p t).ofReal_comp.differentiableAt
    have hd_num : DifferentiableAt ℝ (fun r ↦ (((p.m * p.g * Real.sin (φ₀ r) -
          pendulumForcing p r * Real.cos (φ₀ r)) / (2 * p.l) : ℝ) : ℂ)) t :=
      (((hsin.differentiableAt.const_mul ((p.m * p.g : ℝ) : ℂ)).fun_sub
        (hF.fun_mul hcos.differentiableAt)).div_const ((2 * p.l : ℝ) : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp [Complex.ofReal_div, Complex.ofReal_sub])
    exact (hd_num.fun_mul hdδφ_c.differentiableAt).fun_sub
      ((hφd_c.differentiableAt.const_mul (p.m : ℂ)).fun_mul (hδφ t).differentiableAt)
  set dy : Fin 5 → ℂ := ![-L * s * (φd : ℂ) * δφ t + L * c * dδφ,
    L * c * (φd : ℂ) * δφ t + L * s * dδφ,
    -(L * (c * (φd : ℂ)) * (φd : ℂ) * δφ t + L * s * (φdd : ℂ) * δφ t +
        L * s * (φd : ℂ) * dδφ) + (-L * s * (φd : ℂ) * dδφ + L * c * ddδφ),
    (L * (-s * (φd : ℂ)) * (φd : ℂ) * δφ t + L * c * (φdd : ℂ) * δφ t +
        L * c * (φd : ℂ) * dδφ) + (L * c * (φd : ℂ) * dδφ + L * s * ddδφ),
    deriv (fun r ↦ y r 4) t]
  have hcong (k : Fin 5) {g : ℝ → ℂ} {d : ℂ} (h : HasDerivAt g d t)
      (heq : ∀ r, y r k = g r) (hd : d = dy k) : HasDerivAt (fun r ↦ y r k) (dy k) t :=
    (h.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv hd
  refine ⟨dy, hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hcong 0 ((hcos.const_mul L).fun_mul hdδφ_c) (fun r ↦ by simp [hy_eval])
        (by dsimp [dy]; ring)
    · exact hcong 1 ((hsin.const_mul L).fun_mul hdδφ_c) (fun r ↦ by simp [hy_eval])
        (by dsimp [dy]; ring)
    · exact hcong 2 ((((hsin.const_mul L).fun_mul hφd_c).fun_mul hdδφ_c).neg.fun_add
        ((hcos.const_mul L).fun_mul (hδφ t))) (fun r ↦ by simp [hy_eval]) (by dsimp [dy]; ring)
    · exact hcong 3 ((((hcos.const_mul L).fun_mul hφd_c).fun_mul hdδφ_c).fun_add
        ((hsin.const_mul L).fun_mul (hδφ t))) (fun r ↦ by simp [hy_eval]) (by dsimp [dy]; ring)
    · exact hy4.hasDerivAt
  · have hm_c : (p.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    have hl_c : (p.l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    ext i; fin_cases i <;>
      simp only [pendulumPseudoMass_apply, pendulumLinearJ_apply, pendulumJacobian_apply,
        pendulumPolarToCartesian_apply, hy_eval, dy, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        Matrix.map_apply, Matrix.cons_val, Fin.isValue] <;>
      · dsimp only [L, c, s, φ, φd, φdd, ddδφ, dδφ]; push_cast; field_simp [hm_c, hl_c]; ring

/-- Equilibrium `A = 0, φ₀ ≡ 0` linearized DAE verification: constructs the explicit `2 × 2`
fundamental matrix `Ψ(t) = exp(t Q)` of the damped pendulum around the downward equilibrium,
verifies `IsLinearDAESol`, spanning of all `IsLinearDAESol` trajectories, `finrank = 2`, and
exact projection multiplier multiplicity `rootMultiplicity 0 = 3`. -/
theorem pendulumEquilibrium_linearDAE (p : MathematicalPendulum) (hA : p.A = 0)
    (hm : p.m ≠ 0) (hl : p.l ≠ 0) (T : ℝ) :
    let A := pendulumPseudoMass.map Complex.ofReal
    let J := pendulumLinearJ p (fun _ ↦ 0)
    let V := pendulumLinearV p (fun _ ↦ 0)
    let Q : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![0, 1], ![-(p.g / p.l : ℝ), -(p.d / (p.m * p.l ^ 2) : ℝ)]]
    let Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ NormedSpace.exp ((t : ℂ) • Q)
    let e : Fin 2 ⊕ Fin (5 - 2) ≃ Fin 5 := finSumFinEquiv
    IsPendulumODESol p (fun _ ↦ 0) ∧ (∀ t : ℝ, V t = V 0) ∧ (∀ t : ℝ, IsUnit (Ψ t)) ∧
      Module.finrank ℂ (admissibleSubspace V e 0) = 2 ∧
      (∀ j : Fin 2, IsLinearDAESol A J (daeFundaCol V Ψ e j)) ∧
      (∀ w : ℝ → Fin 5 → ℂ, IsLinearDAESol A J w →
        ∃ c : Fin 2 → ℂ, ∀ t : ℝ, w t = ∑ j : Fin 2, c j • daeFundaCol V Ψ e j t) ∧
      Polynomial.rootMultiplicity 0 (daeMonodromy V Ψ e T).charpoly = 3 := by
  intro A J V Q Ψ e
  have hm_c : (p.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hl_c : (p.l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have hφ₀ : IsPendulumODESol p (fun _ ↦ 0) := (isPendulumODESol_iff p _).mpr fun t ↦
    ⟨by simpa using hasDerivAt_const t (0 : ℝ), by
      simpa [pendulumForcing_apply, hA, deriv_const] using hasDerivAt_const t (0 : ℝ)⟩
  have hVconst (t : ℝ) : V t = V 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [V, hA]
  have hΨu (t : ℝ) : IsUnit (Ψ t) := isUnit_exp_smul Q t
  have hVper : Function.Periodic V T := fun t ↦ by rw [hVconst (t + T), hVconst t]
  have hV0 := pendulumLinearV_isUnit p hl (fun _ ↦ 0) 0
  have hAmul (v : Fin 5 → ℂ) : A *ᵥ v = ![v 0, v 1, v 2, v 3, 0] := by
    ext i; fin_cases i <;>
      simp [A, pendulumPseudoMass_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have hJmul (t : ℝ) (v : Fin 5 → ℂ) : J t *ᵥ v = ![v 2, v 3,
      -((p.g / p.l : ℝ) : ℂ) * v 0 - ((p.d / (p.m * p.l ^ 2) : ℝ) : ℂ) * v 2,
      -((p.g / p.l : ℝ) : ℂ) * v 1 - ((p.d / (p.m * p.l ^ 2) : ℝ) : ℂ) * v 3 -
        ((2 * p.l / p.m : ℝ) : ℂ) * v 4, -2 * (p.l : ℂ) * v 1] := by
    ext i; fin_cases i <;> simp [J, pendulumLinearJ_apply, pendulumJacobian_apply,
      pendulumPolarToCartesian_apply, pendulumForcing_apply, hA, deriv_const, Matrix.mulVec,
      dotProduct, Fin.sum_univ_five, sub_eq_add_neg] <;> field_simp [hm_c, hl_c]
  have he0 : e (Sum.inl 0) = 0 := rfl; have he1 : e (Sum.inl 1) = 1 := rfl
  have hcol_eval (j : Fin 2) (t : ℝ) :
      daeFundaCol V Ψ e j t = ![(p.l : ℂ) * Ψ t 0 j, 0, (p.l : ℂ) * Ψ t 1 j, 0, 0] := by
    ext i; fin_cases i <;> simp [daeFundaCol_apply, daeBasisCols_apply, Matrix.mul_apply,
      Fin.sum_univ_two, he0, he1, V, hA, mul_comm]
  have hcols (j : Fin 2) : IsLinearDAESol A J (daeFundaCol V Ψ e j) := by
    rw [isLinearDAESol_iff]; intro t
    have hd_pi := hasDerivAt_pi.mp (hasDerivAt_exp_smul_col Q j t)
    rw [funext (hcol_eval j)]
    refine ⟨![(p.l : ℂ) * (Q *ᵥ (Ψ t).col j) 0, 0, (p.l : ℂ) * (Q *ᵥ (Ψ t).col j) 1, 0, 0],
      hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp <;> first
        | exact (hd_pi _).const_mul (p.l : ℂ)
        | exact hasDerivAt_const t (0 : ℂ)
    · rw [hAmul, hJmul]; ext i; fin_cases i <;>
        simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hspan (w : ℝ → Fin 5 → ℂ) (hw : IsLinearDAESol A J w) :
      ∃ c : Fin 2 → ℂ, ∀ t : ℝ, w t = ∑ j : Fin 2, c j • daeFundaCol V Ψ e j t := by
    rw [isLinearDAESol_iff] at hw
    have hw1 (s : ℝ) : w s 1 = 0 := by
      obtain ⟨_, _, hcs⟩ := hw s; rw [hAmul, hJmul] at hcs; simpa [hl_c] using congrFun hcs 4
    have hw3 (s : ℝ) : w s 3 = 0 := by
      obtain ⟨dws, hdws, hcs⟩ := hw s; rw [hAmul, hJmul] at hcs
      rw [← (by simpa using congrFun hcs 1 : dws 1 = w s 3),
        (by simpa only [funext hw1] using (hasDerivAt_pi.mp hdws) 1 :
          HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) (dws 1) s).unique (hasDerivAt_const s 0)]
    have hw_eq (t : ℝ) : w t 1 = 0 ∧ w t 3 = 0 ∧ w t 4 = 0 ∧
        HasDerivAt (fun s ↦ ![w s 0, w s 2]) (Q *ᵥ ![w t 0, w t 2]) t := by
      obtain ⟨dw, hdw, heq⟩ := hw t; have hd_pi := hasDerivAt_pi.mp hdw; rw [hAmul, hJmul] at heq
      have hdw3 : dw 3 = 0 := (by simpa only [funext hw3] using hd_pi 3 :
        HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) (dw 3) t).unique (hasDerivAt_const t 0)
      refine ⟨hw1 t, hw3 t, by simpa [hdw3, hw1 t, hw3 t, hm_c, hl_c] using congrFun heq 3,
        hasDerivAt_pi.mpr fun i ↦ ?_⟩; fin_cases i
      · simpa [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          (by simpa using congrFun heq 0 : dw 0 = w t 2)] using hd_pi 0
      · exact (hd_pi 2).congr_deriv (by
          have h2 := congrFun heq 2; dsimp at h2; rw [h2]
          simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg])
    have hode := eq_exp_smul_mulVec_of_hasDerivAt Q (fun s ↦ (hw_eq s).2.2.2)
    refine ⟨![w 0 0 / (p.l : ℂ), w 0 2 / (p.l : ℂ)], fun t ↦ ?_⟩
    have h0t := congrFun (hode t) 0; have h2t := congrFun (hode t) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0t h2t
    change w t 0 = Ψ t 0 0 * w 0 0 + Ψ t 0 1 * w 0 2 at h0t
    change w t 2 = Ψ t 1 0 * w 0 0 + Ψ t 1 1 * w 0 2 at h2t
    ext i; fin_cases i <;> simp [hcol_eval, Fin.sum_univ_two, (hw_eq t).1, (hw_eq t).2.1,
      (hw_eq t).2.2.1, h0t, h2t] <;> field_simp [hl_c]
  exact ⟨hφ₀, hVconst, hΨu, finrank_admissibleSubspace (pendulumLinearV_isUnit p hl _) _ 0,
    hcols, hspan, by simpa using rootMultiplicity_zero_daeMonodromy hV0 hΨu e hVper⟩

/-- Duffing cubic-softening acceleration `(F(t)/(m l))(1 - φ^2/2) - (g/l)(φ - φ^3/6) -
(d/(m l^2)) φ̇`. -/
noncomputable def pendulumDuffingAcc (p : MathematicalPendulum) (t φ φdot : ℝ) : ℝ :=
  (pendulumForcing p t / (p.m * p.l)) * (1 - φ ^ 2 / 2) -
    (p.g / p.l) * (φ - φ ^ 3 / 6) - (p.d / (p.m * p.l ^ 2)) * φdot
theorem pendulumDuffingAcc_def (p : MathematicalPendulum) (t φ φdot : ℝ) :
    pendulumDuffingAcc p t φ φdot = (pendulumForcing p t / (p.m * p.l)) * (1 - φ ^ 2 / 2) -
      (p.g / p.l) * (φ - φ ^ 3 / 6) - (p.d / (p.m * p.l ^ 2)) * φdot := by rfl
@[simp] theorem pendulumDuffingAcc_apply (p : MathematicalPendulum) (t φ φdot : ℝ) :
    pendulumDuffingAcc p t φ φdot = (pendulumForcing p t / (p.m * p.l)) * (1 - φ ^ 2 / 2) -
      (p.g / p.l) * (φ - φ ^ 3 / 6) - (p.d / (p.m * p.l ^ 2)) * φdot := by rfl

/-- Residual `φ̈ + (d/(m l^2)) φ̇ + (g/l)(φ - φ^3/6) - (F(t)/(m l))(1 - φ^2/2)` of the Duffing
approximation. -/
noncomputable def pendulumDuffingResidual (p : MathematicalPendulum) (t φ φdot φddot : ℝ) : ℝ :=
  φddot + (p.d / (p.m * p.l ^ 2)) * φdot + (p.g / p.l) * (φ - φ ^ 3 / 6) -
    (pendulumForcing p t / (p.m * p.l)) * (1 - φ ^ 2 / 2)
theorem pendulumDuffingResidual_def (p : MathematicalPendulum) (t φ φdot φddot : ℝ) :
    pendulumDuffingResidual p t φ φdot φddot = φddot + (p.d / (p.m * p.l ^ 2)) * φdot +
      (p.g / p.l) * (φ - φ ^ 3 / 6) -
      (pendulumForcing p t / (p.m * p.l)) * (1 - φ ^ 2 / 2) := by rfl
@[simp] theorem pendulumDuffingResidual_apply (p : MathematicalPendulum) (t φ φdot φddot : ℝ) :
    pendulumDuffingResidual p t φ φdot φddot = φddot + (p.d / (p.m * p.l ^ 2)) * φdot +
      (p.g / p.l) * (φ - φ ^ 3 / 6) -
      (pendulumForcing p t / (p.m * p.l)) * (1 - φ ^ 2 / 2) := by rfl

/-- Exact `O(|φ|^4)` Taylor truncation error bound between the full pendulum ODE acceleration and
the Duffing softening approximation for `|φ| ≤ 1`. -/
theorem pendulumDuffing_error_bound (p : MathematicalPendulum) (hm : p.m ≠ 0) (hl : p.l ≠ 0)
    (t φ φdot : ℝ) (hφ : |φ| ≤ 1) :
    |pendulumODE p t ![φ, φdot] 1 - pendulumDuffingAcc p t φ φdot| ≤
      (|p.A| / (|p.m| * |p.l|) * (5 / 96) + |p.g| / |p.l| / 100) * |φ| ^ 4 ∧
      |pendulumDuffingResidual p t φ φdot (pendulumODE p t ![φ, φdot] 1)| ≤
        (|p.A| / (|p.m| * |p.l|) * (5 / 96) + |p.g| / |p.l| / 100) * |φ| ^ 4 := by
  have heq : pendulumODE p t ![φ, φdot] 1 - pendulumDuffingAcc p t φ φdot =
      (pendulumForcing p t / (p.m * p.l)) * (Real.cos φ - (1 - φ ^ 2 / 2)) -
        (p.g / p.l) * (Real.sin φ - (φ - φ ^ 3 / 6)) := by
    simp only [pendulumODE_apply_one, pendulumDuffingAcc_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hm, hl]; ring
  have hsin : |Real.sin φ - (φ - φ ^ 3 / 6)| ≤ |φ| ^ 4 / 100 := by
    have hpow : |φ| ^ 5 ≤ |φ| ^ 4 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg φ) 4) hφ
    linarith [Real.sin_bound hφ]
  have hbound : |pendulumODE p t ![φ, φdot] 1 - pendulumDuffingAcc p t φ φdot| ≤
      (|p.A| / (|p.m| * |p.l|) * (5 / 96) + |p.g| / |p.l| / 100) * |φ| ^ 4 := by
    rw [heq]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul p.m p.l]
    have h1 : |pendulumForcing p t| / (|p.m| * |p.l|) * |Real.cos φ - (1 - φ ^ 2 / 2)| ≤
        (|p.A| / (|p.m| * |p.l|)) * (|φ| ^ 4 * (5 / 96)) :=
      mul_le_mul (div_le_div_of_nonneg_right (pendulumForcing_abs_le p t) (by positivity))
        (Real.cos_bound hφ) (abs_nonneg _) (by positivity)
    exact (add_le_add h1 (mul_le_mul_of_nonneg_left hsin (by positivity))).trans_eq (by ring)
  exact ⟨hbound, by rwa [show pendulumDuffingResidual p t φ φdot (pendulumODE p t ![φ, φdot] 1) =
    pendulumODE p t ![φ, φdot] 1 - pendulumDuffingAcc p t φ φdot by
      simp [pendulumDuffingResidual_apply, pendulumDuffingAcc_apply]; ring]⟩

end ForcedPendulum

end Papers.arxiv_2607_17339
