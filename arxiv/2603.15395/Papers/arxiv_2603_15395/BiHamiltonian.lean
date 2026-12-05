module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjib Dey, Andreas Fring,
   "Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative
   Hamiltonians", arXiv:2603.15395 (v1), https://arxiv.org/abs/2603.15395, DOI:
   https://doi.org/10.3390/universe12070200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import Papers.arxiv_2603_15395.MadelungBohm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Bi-Hamiltonian Structure and Bohmian Inequivalence for the Degenerate PU Oscillator

Under standard Lean axioms, this module formalizes Section 4 (`PUBohmian.tex:541-667`,
`arXiv:2603.15395v1`) on the bi-Hamiltonian formulations $(H_g, J_g)$ and $(H_2, J_2)$ of the
degenerate Pais--Uhlenbeck oscillator, their classical phase-space equivalence, and the resulting
inequivalence of their Bohmian velocity fields, quantum--classical separations, and quantum
potentials.

## Main declarations

* `Papers.arxiv_2603_15395.bihamPhaseEquiv`: canonical continuous linear equivalence
  `(EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Fin 4 → ℝ)` identifying
  `TauCeti.stdSymplecticForm` with `bihamJg`.
* `Papers.arxiv_2603_15395.bihamHg`, `bihamH2`, `bihamJg`, `bihamJ2`: bi-Hamiltonian pair
  `\eqref{Hgbiham}` and Poisson tensors (`isPoissonOperatorField_bihamJg`,
  `isPoissonOperatorField_bihamJ2`, `bihamJ2_det`).
* `Papers.arxiv_2603_15395.biham_classical_equivalence`, `biham_poisson_commute`,
  `biham_divergence_zero`, `bihamHg_classical_traj_iff_bihamH2`: classical flow equivalence
  `\eqref{classequiv}`, Poisson involution, and Liouville incompressibility.
* `Papers.arxiv_2603_15395.bihamGg`, `bihamG2`, `bihamCg`, `bihamC2`,
  `biham_kinetic_diff_isUnit`: quadratic decomposition and invertibility of `G_g - G_2`.
* `Papers.arxiv_2603_15395.bohmianVelocity_biham_ne_of_grad_ne_zero`,
  `bohmianVelocity_biham_canonical_ne_of_grad_ne_zero`,
  `bohmianTrajectory_biham_ne_of_same_init`,
  `bohmianTrajectory_biham_canonical_ne_of_same_init`, `bihamQuantumPotential_ne_somewhere`,
  `bihamTrajQuantumPotential_ne_of_same_init`,
  `bihamTrajQuantumPotential_repaired_ne_of_same_init`: Bohmian velocity, trajectory, and
  quantum potential inequivalence (`\eqref{guidance-biham}`--`\eqref{QB-alpha}`).
* `Papers.arxiv_2603_15395.erratum_biham_factor_two_mismatch`,
  `erratum_biham_canonical_quantization`: Case-1 source discrepancies for the factor-of-2 convention
  between $H_g$ and literal `\eqref{guidance-biham}`/`\eqref{Qalpha}`, and the canonical
  quantization matrix mismatch $(2 G_2)(2 C_2) = (\nu^2 - \Omega) I_2$.

## Source correspondence

`PUBohmian.tex`, Section 4 (`\eqref{Hgbiham}`,
`\eqref{classequiv}`, `\eqref{metrics-biham}`, `\eqref{guidance-biham}`, `\eqref{Delta-alpha}`,
`\eqref{Qalpha}`, `\eqref{QB-alpha}`).

## Formalization notes

See `Papers/arxiv_2603_15395/README.md` (`## Formalization Notes`) for the factor-of-2
discrepancy between the dropped $1/2$ in $H_g$ and the literal formulas `\eqref{guidance-biham}`
and `\eqref{Qalpha}`, and for the canonical-quantization contrast between
$4 G_2 C_2 = (\nu^2 - \Omega) I_2$ and $4 G_g C_g$.
-/

public section

namespace Papers.arxiv_2603_15395

open Real PaperLib
open scoped InnerProductSpace

section PhaseSpaceBridge

/-- Canonical continuous linear equivalence identifying `(q, p)` in
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` with `z = (x, y, p_x, p_y)` in
`Fin 4 → ℝ`. -/
noncomputable def bihamPhaseEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Fin 4 → ℝ) where
  toFun qp i := if i = 0 then qp.1 0 else if i = 1 then qp.1 1 else if i = 2 then qp.2 0
    else qp.2 1
  invFun z :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then z 0 else z 1),
     (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then z 2 else z 3))
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i <;> fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (ContinuousLinearMap.fst ℝ _ _)).continuous
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.snd ℝ _ _)).continuous
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (ContinuousLinearMap.snd ℝ _ _)).continuous
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_ <;>
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_) <;>
      fin_cases i <;> exact continuous_apply _

theorem bihamPhaseEquiv_def :
    (bihamPhaseEquiv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → (Fin 4 → ℝ)) =
      fun qp i ↦ if i = 0 then qp.1 0 else if i = 1 then qp.1 1 else if i = 2 then qp.2 0
        else qp.2 1 := by rfl

@[simp]
theorem bihamPhaseEquiv_apply
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    bihamPhaseEquiv qp i =
      if i = 0 then qp.1 0 else if i = 1 then qp.1 1 else if i = 2 then qp.2 0
        else qp.2 1 := by rfl

@[simp]
theorem bihamPhaseEquiv_symm_fst (z : Fin 4 → ℝ) (i : Fin 2) :
    (bihamPhaseEquiv.symm z).1 i = if i = 0 then z 0 else z 1 := by rfl

@[simp]
theorem bihamPhaseEquiv_symm_snd (z : Fin 4 → ℝ) (i : Fin 2) :
    (bihamPhaseEquiv.symm z).2 i = if i = 0 then z 2 else z 3 := by rfl

end PhaseSpaceBridge

section BiHamiltonianPair

/-- Ghost Hamiltonian $H_g(x, y, p_x, p_y) = p_x^2 - p_y^2 + \nu^2 x^2 + \Omega y^2 -
(\nu^2 + \Omega) x y$ (`\eqref{Hgbiham}`). -/
def bihamHg (ν Ω : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  z 2 ^ 2 - z 3 ^ 2 + ν ^ 2 * z 0 ^ 2 + Ω * z 1 ^ 2 - (ν ^ 2 + Ω) * z 0 * z 1

theorem bihamHg_def (ν Ω : ℝ) :
    bihamHg ν Ω = fun z ↦
      z 2 ^ 2 - z 3 ^ 2 + ν ^ 2 * z 0 ^ 2 + Ω * z 1 ^ 2 - (ν ^ 2 + Ω) * z 0 * z 1 := by rfl

@[simp]
theorem bihamHg_apply (ν Ω : ℝ) (z : Fin 4 → ℝ) :
    bihamHg ν Ω z =
      z 2 ^ 2 - z 3 ^ 2 + ν ^ 2 * z 0 ^ 2 + Ω * z 1 ^ 2 - (ν ^ 2 + Ω) * z 0 * z 1 := by rfl

/-- Partner bi-Hamiltonian $H_2(x, y, p_x, p_y)$ (`PUBohmian.tex:553-557`), defined off
$\nu^2 = \Omega$. -/
noncomputable def bihamH2 (ν Ω : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  (1 / (2 * Real.sqrt 2)) *
    (((ν ^ 2 - 3 * Ω) / (ν ^ 2 - Ω)) * z 2 ^ 2 - 2 * ((ν ^ 2 + Ω) / (ν ^ 2 - Ω)) * z 2 * z 3 +
      ((Ω - 3 * ν ^ 2) / (ν ^ 2 - Ω)) * z 3 ^ 2 + (1 / 2) * (3 * ν ^ 2 - Ω) * z 0 ^ 2 -
      (ν ^ 2 + Ω) * z 0 * z 1 + (1 / 2) * (3 * Ω - ν ^ 2) * z 1 ^ 2)

theorem bihamH2_def (ν Ω : ℝ) :
    bihamH2 ν Ω = fun z ↦ (1 / (2 * Real.sqrt 2)) *
      (((ν ^ 2 - 3 * Ω) / (ν ^ 2 - Ω)) * z 2 ^ 2 -
        2 * ((ν ^ 2 + Ω) / (ν ^ 2 - Ω)) * z 2 * z 3 +
        ((Ω - 3 * ν ^ 2) / (ν ^ 2 - Ω)) * z 3 ^ 2 + (1 / 2) * (3 * ν ^ 2 - Ω) * z 0 ^ 2 -
        (ν ^ 2 + Ω) * z 0 * z 1 + (1 / 2) * (3 * Ω - ν ^ 2) * z 1 ^ 2) := by rfl

@[simp]
theorem bihamH2_apply (ν Ω : ℝ) (z : Fin 4 → ℝ) :
    bihamH2 ν Ω z = (1 / (2 * Real.sqrt 2)) *
      (((ν ^ 2 - 3 * Ω) / (ν ^ 2 - Ω)) * z 2 ^ 2 -
        2 * ((ν ^ 2 + Ω) / (ν ^ 2 - Ω)) * z 2 * z 3 +
        ((Ω - 3 * ν ^ 2) / (ν ^ 2 - Ω)) * z 3 ^ 2 + (1 / 2) * (3 * ν ^ 2 - Ω) * z 0 ^ 2 -
        (ν ^ 2 + Ω) * z 0 * z 1 + (1 / 2) * (3 * Ω - ν ^ 2) * z 1 ^ 2) := by rfl

/-- Canonical $4 \times 4$ symplectic Poisson tensor $J_g$ (`PUBohmian.tex:560-567`). -/
def bihamJg : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1 else 0

theorem bihamJg_def :
    bihamJg = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
      else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1 else 0 := by rfl

@[simp]
theorem bihamJg_apply (i j : Fin 4) :
    bihamJg i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
      else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1 else 0 := by rfl

/-- Second Poisson tensor $J_2(\nu, \Omega)$ for $H_2$ (`PUBohmian.tex:568-575`). -/
noncomputable def bihamJ2 (ν Ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / (Real.sqrt 2 * (ν ^ 2 - Ω))) • Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 3 * ν ^ 2 - Ω else if i = 0 ∧ j = 3 then -(ν ^ 2 + Ω)
    else if i = 1 ∧ j = 2 then ν ^ 2 + Ω else if i = 1 ∧ j = 3 then ν ^ 2 - 3 * Ω
    else if i = 2 ∧ j = 0 then Ω - 3 * ν ^ 2 else if i = 2 ∧ j = 1 then -(ν ^ 2 + Ω)
    else if i = 3 ∧ j = 0 then ν ^ 2 + Ω else if i = 3 ∧ j = 1 then 3 * Ω - ν ^ 2 else 0

theorem bihamJ2_def (ν Ω : ℝ) :
    bihamJ2 ν Ω = (1 / (Real.sqrt 2 * (ν ^ 2 - Ω))) • Matrix.of fun i j ↦
      if i = 0 ∧ j = 2 then 3 * ν ^ 2 - Ω else if i = 0 ∧ j = 3 then -(ν ^ 2 + Ω)
      else if i = 1 ∧ j = 2 then ν ^ 2 + Ω else if i = 1 ∧ j = 3 then ν ^ 2 - 3 * Ω
      else if i = 2 ∧ j = 0 then Ω - 3 * ν ^ 2 else if i = 2 ∧ j = 1 then -(ν ^ 2 + Ω)
      else if i = 3 ∧ j = 0 then ν ^ 2 + Ω else if i = 3 ∧ j = 1 then 3 * Ω - ν ^ 2 else 0 := by
  rfl

@[simp]
theorem bihamJ2_apply (ν Ω : ℝ) (i j : Fin 4) :
    bihamJ2 ν Ω i j = (1 / (Real.sqrt 2 * (ν ^ 2 - Ω))) *
      (if i = 0 ∧ j = 2 then 3 * ν ^ 2 - Ω else if i = 0 ∧ j = 3 then -(ν ^ 2 + Ω)
       else if i = 1 ∧ j = 2 then ν ^ 2 + Ω else if i = 1 ∧ j = 3 then ν ^ 2 - 3 * Ω
       else if i = 2 ∧ j = 0 then Ω - 3 * ν ^ 2 else if i = 2 ∧ j = 1 then -(ν ^ 2 + Ω)
       else if i = 3 ∧ j = 0 then ν ^ 2 + Ω else if i = 3 ∧ j = 1 then 3 * Ω - ν ^ 2
       else 0) := by rfl

theorem bihamJg_transpose_eq_neg : bihamJg.transpose = -bihamJg := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bihamJ2_transpose_eq_neg (ν Ω : ℝ) :
    (bihamJ2 ν Ω).transpose = -bihamJ2 ν Ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem isPoissonOperatorField_bihamJg :
    Dynamics.IsPoissonOperatorField (fun _ : Fin 4 → ℝ ↦ bihamJg) :=
  Dynamics.isPoissonOperatorField_const_of_transpose_eq_neg bihamJg_transpose_eq_neg

theorem isPoissonOperatorField_bihamJ2 (ν Ω : ℝ) :
    Dynamics.IsPoissonOperatorField (fun _ : Fin 4 → ℝ ↦ bihamJ2 ν Ω) :=
  Dynamics.isPoissonOperatorField_const_of_transpose_eq_neg (bihamJ2_transpose_eq_neg ν Ω)

theorem bihamJg_sq : bihamJg * bihamJg = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem bihamJg_transpose_mul_self : bihamJg.transpose * bihamJg = 1 := by
  rw [bihamJg_transpose_eq_neg, neg_mul, bihamJg_sq, neg_neg]

/-- Under `bihamPhaseEquiv`, `TauCeti.stdSymplecticForm` coincides with the matrix pairing
`u ⬝ᵥ bihamJg *ᵥ w`. -/
theorem stdSymplecticForm_eq_dotProduct_bihamJg
    (u w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    TauCeti.stdSymplecticForm u w =
      dotProduct (bihamPhaseEquiv u) (bihamJg.mulVec (bihamPhaseEquiv w)) := by
  rw [TauCeti.stdSymplecticForm_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  ring

/-- `TauCeti.stdSymplecticForm.hamiltonianVectorField` pulls back via `bihamPhaseEquiv` to
`Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg)`. -/
theorem bihamPhaseEquiv_hamiltonianVectorField (H : (Fin 4 → ℝ) → ℝ)
    (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    bihamPhaseEquiv
        (TauCeti.stdSymplecticForm.hamiltonianVectorField (H ∘ bihamPhaseEquiv) qp) =
      Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) H (bihamPhaseEquiv qp) := by
  have hsym :
      TauCeti.stdSymplecticForm.hamiltonianVectorField (H ∘ bihamPhaseEquiv) qp =
        bihamPhaseEquiv.symm
          (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) H (bihamPhaseEquiv qp)) := by
    symm
    rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    rw [stdSymplecticForm_eq_dotProduct_bihamJg, ContinuousLinearEquiv.apply_symm_apply,
      Dynamics.noncanonicalHamiltonianVec_def]
    by_cases hH : DifferentiableAt ℝ H (bihamPhaseEquiv qp)
    · have hcomp : fderiv ℝ (H ∘ bihamPhaseEquiv) qp v =
          fderiv ℝ H (bihamPhaseEquiv qp) (bihamPhaseEquiv v) := by
        rw [(hH.hasFDerivAt.comp qp bihamPhaseEquiv.hasFDerivAt).fderiv]; rfl
      rw [hcomp, Dynamics.fderiv_apply_eq_dotProduct_grad, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, bihamJg_transpose_mul_self,
        Matrix.one_mulVec]
    · have hH' : ¬ DifferentiableAt ℝ (H ∘ bihamPhaseEquiv) qp := by
        intro hd; apply hH
        have heq : (H ∘ bihamPhaseEquiv) ∘ bihamPhaseEquiv.symm = H := by ext z; simp
        rw [← heq]
        have hd' : DifferentiableAt ℝ (H ∘ bihamPhaseEquiv)
            (bihamPhaseEquiv.symm (bihamPhaseEquiv qp)) := by
          simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd
        exact hd'.comp (bihamPhaseEquiv qp) bihamPhaseEquiv.symm.differentiableAt
      have hgrad0 : Dynamics.grad H (bihamPhaseEquiv qp) = 0 := by
        ext i; rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply,
          fderiv_zero_of_not_differentiableAt hH]; rfl
      rw [hgrad0, Matrix.mulVec_zero, zero_dotProduct,
        fderiv_zero_of_not_differentiableAt hH']; rfl
  rw [hsym, ContinuousLinearEquiv.apply_symm_apply]

/-- `TauCeti.stdSymplecticForm.poissonBracket` pulls back via `bihamPhaseEquiv` to
`Dynamics.noncanonicalBracket (fun _ ↦ bihamJg)`. -/
theorem stdSymplecticForm_poissonBracket_eq_noncanonicalBracket
    (F G : (Fin 4 → ℝ) → ℝ) (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    TauCeti.stdSymplecticForm.poissonBracket (F ∘ bihamPhaseEquiv) (G ∘ bihamPhaseEquiv) qp =
      Dynamics.noncanonicalBracket (fun _ ↦ bihamJg) F G (bihamPhaseEquiv qp) := by
  rw [TauCeti.SymplecticForm.poissonBracket_def, stdSymplecticForm_eq_dotProduct_bihamJg,
    bihamPhaseEquiv_hamiltonianVectorField, bihamPhaseEquiv_hamiltonianVectorField,
    Dynamics.noncanonicalHamiltonianVec_def, Dynamics.noncanonicalHamiltonianVec_def,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    bihamJg_transpose_mul_self, Matrix.one_mulVec, Dynamics.noncanonicalBracket_apply]

/-- Canonical Hamilton's equations `IsClassicalHamiltonianTraj` in `(q, p)` coordinates are
equivalent to integral curves of `Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) H`. -/
theorem biham_isClassicalHamiltonianTraj_iff {H : (Fin 4 → ℝ) → ℝ} (hH : Differentiable ℝ H)
    (q p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsClassicalHamiltonianTraj (fun q' p' ↦ H (bihamPhaseEquiv (q', p'))) q p ↔
      ∀ t, HasDerivAt (fun τ ↦ bihamPhaseEquiv (q τ, p τ))
        (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) H
          (bihamPhaseEquiv (q t, p t))) t := by
  have hvec : ∀ t,
      bihamPhaseEquiv
          (gradient (fun p' ↦ H (bihamPhaseEquiv (q t, p'))) (p t),
           -gradient (fun q' ↦ H (bihamPhaseEquiv (q', p t))) (q t)) =
        Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) H
          (bihamPhaseEquiv (q t, p t)) := by
    intro t
    have hcomp : DifferentiableAt ℝ (H ∘ bihamPhaseEquiv) (q t, p t) :=
      (hH (bihamPhaseEquiv (q t, p t))).comp (q t, p t) bihamPhaseEquiv.differentiableAt
    have h1p : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, p t))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) (q t) :=
      (hasFDerivAt_id (𝕜 := ℝ) (q t)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (p t) (q t))
    have h1 := hcomp.hasFDerivAt.comp (q t) h1p
    have h2p : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (q t, y))
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) (p t) :=
      (hasFDerivAt_const (𝕜 := ℝ) (q t) (p t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (p t))
    have h2 := hcomp.hasFDerivAt.comp (p t) h2p
    dsimp only [Function.comp_def] at h1 h2
    have hfd : HasFDerivAt (H ∘ bihamPhaseEquiv)
        ((innerSL ℝ (gradient (fun q' ↦ H (bihamPhaseEquiv (q', p t))) (q t))).coprod
          (innerSL ℝ (gradient (fun p' ↦ H (bihamPhaseEquiv (q t, p'))) (p t)))) (q t, p t) :=
      hcomp.hasFDerivAt.congr_fderiv (by
        apply ContinuousLinearMap.ext
        rintro ⟨u, v⟩
        rw [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
          ← h1.differentiableAt.hasGradientAt.fderiv_apply,
          ← h2.differentiableAt.hasGradientAt.fderiv_apply, h1.fderiv, h2.fderiv,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
          zero_apply, zero_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
        rfl)
    rw [← bihamPhaseEquiv_hamiltonianVectorField,
      TauCeti.stdSymplecticForm_hamiltonianVectorField hfd]
  rw [isClassicalHamiltonianTraj_iff]
  refine forall_congr' fun t ↦ ?_
  rw [← hvec t]
  constructor
  · rintro ⟨hq, hp⟩
    exact bihamPhaseEquiv.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hp)
  · intro hd
    have hqp : HasDerivAt (fun τ ↦ (q τ, p τ))
        (gradient (fun p' ↦ H (bihamPhaseEquiv (q t, p'))) (p t),
         -gradient (fun q' ↦ H (bihamPhaseEquiv (q', p t))) (q t)) t := by
      have hc := bihamPhaseEquiv.symm.hasFDerivAt.comp_hasDerivAt t hd
      dsimp only [Function.comp_def] at hc
      simpa using hc
    have hq : HasDerivAt q (gradient (fun p' ↦ H (bihamPhaseEquiv (q t, p'))) (p t)) t :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hqp
    have hp : HasDerivAt p (-gradient (fun q' ↦ H (bihamPhaseEquiv (q', p t))) (q t)) t :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hqp
    exact ⟨hq, hp⟩

/-- Off the degenerate locus $\nu^2 = \Omega$, $J_2(\nu, \Omega)$ has determinant $4$ and is
therefore non-degenerate. -/
theorem bihamJ2_det {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) : (bihamJ2 ν Ω).det = 4 := by
  rw [bihamJ2_def, Matrix.det_smul, Fintype.card_fin]
  have hAdet : (Matrix.of fun i j : Fin 4 ↦
      if i = 0 ∧ j = 2 then 3 * ν ^ 2 - Ω else if i = 0 ∧ j = 3 then -(ν ^ 2 + Ω)
      else if i = 1 ∧ j = 2 then ν ^ 2 + Ω else if i = 1 ∧ j = 3 then ν ^ 2 - 3 * Ω
      else if i = 2 ∧ j = 0 then Ω - 3 * ν ^ 2 else if i = 2 ∧ j = 1 then -(ν ^ 2 + Ω)
      else if i = 3 ∧ j = 0 then ν ^ 2 + Ω else if i = 3 ∧ j = 1 then 3 * Ω - ν ^ 2
      else 0).det = 16 * (ν ^ 2 - Ω) ^ 4 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Fin.succAbove]
    ring
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [hAdet]
  field_simp [h, hsq2_ne]
  rw [h4]
  norm_num

end BiHamiltonianPair

section ClassicalEquivalence

private lemma partialDeriv_coord_sq (k i : Fin 4) (z : Fin 4 → ℝ) :
    Dynamics.partialDeriv k (fun y : Fin 4 → ℝ ↦ y i ^ 2) z =
      if k = i then 2 * z i else 0 := by
  have heq : (fun y : Fin 4 → ℝ ↦ y i ^ 2) = fun y ↦ y i * y i := funext fun y ↦ sq (y i)
  have hi : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) z :=
    (hasFDerivAt_apply (𝕜 := ℝ) i z).differentiableAt
  rw [heq, Dynamics.partialDeriv_mul k hi hi]
  by_cases hki : k = i
  · subst hki; rw [Dynamics.partialDeriv_coord_self, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
    ring
  · rw [Dynamics.partialDeriv_coord_of_ne hki, ite_eq_right_iff.mpr fun hc ↦ (hki hc).elim]; ring

private lemma partialDeriv_coord_mul_coord (k i j : Fin 4) (z : Fin 4 → ℝ) :
    Dynamics.partialDeriv k (fun y : Fin 4 → ℝ ↦ y i * y j) z =
      (if k = i then z j else 0) + (if k = j then z i else 0) := by
  have hc : ∀ m : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y m) z :=
    fun m ↦ (hasFDerivAt_apply (𝕜 := ℝ) m z).differentiableAt
  rw [Dynamics.partialDeriv_mul k (hc i) (hc j)]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj
    rw [Dynamics.partialDeriv_coord_self, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]; ring
  · subst hki
    rw [Dynamics.partialDeriv_coord_self, Dynamics.partialDeriv_coord_of_ne hkj,
      ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, ite_eq_right_iff.mpr fun hc ↦ (hkj hc).elim]
    ring
  · subst hkj
    rw [Dynamics.partialDeriv_coord_of_ne hki, Dynamics.partialDeriv_coord_self,
      ite_eq_right_iff.mpr fun hc ↦ (hki hc).elim, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
    ring
  · rw [Dynamics.partialDeriv_coord_of_ne hki, Dynamics.partialDeriv_coord_of_ne hkj,
      ite_eq_right_iff.mpr fun hc ↦ (hki hc).elim, ite_eq_right_iff.mpr fun hc ↦ (hkj hc).elim]
    ring

private lemma partialDeriv_quad4 (k : Fin 4) (s c2 c23 c3 c0 c01 c1 : ℝ) (z : Fin 4 → ℝ) :
    Dynamics.partialDeriv k
      (fun y : Fin 4 → ℝ ↦ s * (c2 * y 2 ^ 2 + c23 * (y 2 * y 3) + c3 * y 3 ^ 2 +
        c0 * y 0 ^ 2 + c01 * (y 0 * y 1) + c1 * y 1 ^ 2)) z =
      s * (if k = 0 then 2 * c0 * z 0 + c01 * z 1
        else if k = 1 then 2 * c1 * z 1 + c01 * z 0
        else if k = 2 then 2 * c2 * z 2 + c23 * z 3
        else 2 * c3 * z 3 + c23 * z 2) := by
  have hc : ∀ m : Fin 4, DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y m) z :=
    fun m ↦ (hasFDerivAt_apply (𝕜 := ℝ) m z).differentiableAt
  have hd2 := ((hc 2).fun_pow 2).const_mul c2
  have hd23 := ((hc 2).fun_mul (hc 3)).const_mul c23
  have hd3 := ((hc 3).fun_pow 2).const_mul c3
  have hd0 := ((hc 0).fun_pow 2).const_mul c0
  have hd01 := ((hc 0).fun_mul (hc 1)).const_mul c01
  have hd1 := ((hc 1).fun_pow 2).const_mul c1
  rw [Dynamics.partialDeriv_const_mul,
    Dynamics.partialDeriv_add k ((((hd2.fun_add hd23).fun_add hd3).fun_add hd0).fun_add hd01) hd1,
    Dynamics.partialDeriv_add k (((hd2.fun_add hd23).fun_add hd3).fun_add hd0) hd01,
    Dynamics.partialDeriv_add k ((hd2.fun_add hd23).fun_add hd3) hd0,
    Dynamics.partialDeriv_add k (hd2.fun_add hd23) hd3,
    Dynamics.partialDeriv_add k hd2 hd23,
    Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul,
    Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul,
    Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_const_mul,
    partialDeriv_coord_sq, partialDeriv_coord_mul_coord, partialDeriv_coord_sq,
    partialDeriv_coord_sq, partialDeriv_coord_mul_coord, partialDeriv_coord_sq]
  congr 1
  fin_cases k <;> simp <;> ring

private lemma grad_bihamHg (ν Ω : ℝ) (z : Fin 4 → ℝ) :
    Dynamics.grad (bihamHg ν Ω) z =
      fun i ↦ if i = 0 then 2 * ν ^ 2 * z 0 - (ν ^ 2 + Ω) * z 1
        else if i = 1 then 2 * Ω * z 1 - (ν ^ 2 + Ω) * z 0
        else if i = 2 then 2 * z 2 else -2 * z 3 := by
  have hfn : bihamHg ν Ω = fun y ↦ (1 : ℝ) *
      (1 * y 2 ^ 2 + 0 * (y 2 * y 3) + (-1) * y 3 ^ 2 +
        ν ^ 2 * y 0 ^ 2 + (-(ν ^ 2 + Ω)) * (y 0 * y 1) + Ω * y 1 ^ 2) := by
    ext y; simp [bihamHg_apply]; ring
  ext i
  rw [Dynamics.grad_apply, hfn, partialDeriv_quad4]
  fin_cases i <;> simp <;> ring

private lemma grad_bihamH2 (ν Ω : ℝ) (z : Fin 4 → ℝ) :
    Dynamics.grad (bihamH2 ν Ω) z =
      fun i ↦ (1 / (2 * Real.sqrt 2)) *
        (if i = 0 then (3 * ν ^ 2 - Ω) * z 0 - (ν ^ 2 + Ω) * z 1
         else if i = 1 then (3 * Ω - ν ^ 2) * z 1 - (ν ^ 2 + Ω) * z 0
         else if i = 2 then 2 * ((ν ^ 2 - 3 * Ω) / (ν ^ 2 - Ω)) * z 2 -
           2 * ((ν ^ 2 + Ω) / (ν ^ 2 - Ω)) * z 3
         else 2 * ((Ω - 3 * ν ^ 2) / (ν ^ 2 - Ω)) * z 3 -
           2 * ((ν ^ 2 + Ω) / (ν ^ 2 - Ω)) * z 2) := by
  have hfn : bihamH2 ν Ω = fun y ↦ (1 / (2 * Real.sqrt 2)) *
      (((ν ^ 2 - 3 * Ω) / (ν ^ 2 - Ω)) * y 2 ^ 2 +
        (-2 * ((ν ^ 2 + Ω) / (ν ^ 2 - Ω))) * (y 2 * y 3) +
        ((Ω - 3 * ν ^ 2) / (ν ^ 2 - Ω)) * y 3 ^ 2 +
        ((1 / 2) * (3 * ν ^ 2 - Ω)) * y 0 ^ 2 + (-(ν ^ 2 + Ω)) * (y 0 * y 1) +
        ((1 / 2) * (3 * Ω - ν ^ 2)) * y 1 ^ 2) := by
    ext y; simp [bihamH2_apply]; ring
  ext i
  rw [Dynamics.grad_apply, hfn, partialDeriv_quad4]
  fin_cases i <;> simp <;> ring

/-- **Classical equivalence (`\eqref{classequiv}`, `PUBohmian.tex:577-584`).**
Off $\nu^2 = \Omega$, $(H_g, J_g)$ and $(H_2, J_2)$ generate the exact same phase-space vector
field on $\mathbb{R}^4$. -/
theorem biham_classical_equivalence {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) (z : Fin 4 → ℝ) :
    Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) (bihamHg ν Ω) z =
      Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω) z := by
  ext i
  rw [Dynamics.noncanonicalHamiltonianVec_apply, Dynamics.noncanonicalHamiltonianVec_apply,
    grad_bihamHg, grad_bihamH2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp <;> field_simp [h, hsq_ne] <;> ring_nf <;> rw [hsq] <;> ring

/-- Equivalence of classical integral curves for $(H_g, J_g)$ and $(H_2, J_2)$. -/
theorem biham_classical_trajectories_iff {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) (z : ℝ → Fin 4 → ℝ) :
    (∀ t, HasDerivAt z
      (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) (bihamHg ν Ω) (z t)) t) ↔
    (∀ t, HasDerivAt z
      (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω) (z t)) t) := by
  simp_rw [biham_classical_equivalence h]

/-- **Bi-Hamiltonian Poisson involution (`PUBohmian.tex:577-584`).**
Off $\nu^2 = \Omega$, $H_g$ and $H_2$ Poisson-commute with respect to both $J_g$ and $J_2$. -/
theorem biham_poisson_commute {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) (z : Fin 4 → ℝ) :
    Dynamics.noncanonicalBracket (fun _ ↦ bihamJg) (bihamHg ν Ω) (bihamH2 ν Ω) z = 0 ∧
    Dynamics.noncanonicalBracket (fun _ ↦ bihamJ2 ν Ω) (bihamHg ν Ω) (bihamH2 ν Ω) z = 0 := by
  have hsymJg : Dynamics.IsSkewSymmetricOperatorField (fun _ : Fin 4 → ℝ ↦ bihamJg) :=
    fun _ ↦ bihamJg_transpose_eq_neg
  have hXg := biham_classical_equivalence h z
  refine ⟨?_, ?_⟩
  · rw [hsymJg.noncanonicalBracket_swap, Dynamics.noncanonicalBracket_apply]
    change -(Dynamics.grad (bihamH2 ν Ω) z ⬝ᵥ
      Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) (bihamHg ν Ω) z) = 0
    rw [hXg, Dynamics.noncanonicalHamiltonianVec_def,
      Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg (bihamJ2_transpose_eq_neg ν Ω),
      neg_zero]
  · rw [Dynamics.noncanonicalBracket_apply]
    change Dynamics.grad (bihamHg ν Ω) z ⬝ᵥ
      Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω) z = 0
    rw [← hXg, Dynamics.noncanonicalHamiltonianVec_def,
      Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg bihamJg_transpose_eq_neg]

theorem contDiff_bihamHg (ν Ω : ℝ) : ContDiff ℝ 2 (bihamHg ν Ω) := by
  rw [bihamHg_def]
  have hp : ∀ k : Fin 4, ContDiff ℝ 2 (fun z : Fin 4 → ℝ ↦ z k) :=
    fun k ↦ contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k
  exact (((((hp 2).pow 2).sub ((hp 3).pow 2)).add (contDiff_const.mul ((hp 0).pow 2))).add
    (contDiff_const.mul ((hp 1).pow 2))).sub ((contDiff_const.mul (hp 0)).mul (hp 1))

theorem contDiff_bihamH2 (ν Ω : ℝ) : ContDiff ℝ 2 (bihamH2 ν Ω) := by
  rw [bihamH2_def]
  have hp : ∀ k : Fin 4, ContDiff ℝ 2 (fun z : Fin 4 → ℝ ↦ z k) :=
    fun k ↦ contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k
  refine contDiff_const.mul ?_
  exact ((((((contDiff_const.mul ((hp 2).pow 2)).sub ((contDiff_const.mul (hp 2)).mul (hp 3))).add
    (contDiff_const.mul ((hp 3).pow 2))).add (contDiff_const.mul ((hp 0).pow 2))).sub
    ((contDiff_const.mul (hp 0)).mul (hp 1))).add (contDiff_const.mul ((hp 1).pow 2)))

/-- Equivalence of `IsClassicalHamiltonianTraj` for $H_g$ with the $(H_2, J_2)$ classical flow
off $\nu^2 = \Omega$. -/
theorem bihamHg_classical_traj_iff_bihamH2 {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    (q p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsClassicalHamiltonianTraj (fun q' p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q', p'))) q p ↔
      ∀ t, HasDerivAt (fun τ ↦ bihamPhaseEquiv (q τ, p τ))
        (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω)
          (bihamPhaseEquiv (q t, p t))) t := by
  rw [biham_isClassicalHamiltonianTraj_iff ((contDiff_bihamHg ν Ω).differentiable (by norm_num))]
  simp_rw [biham_classical_equivalence h]

/-- Liouville divergence-free property of the common classical bi-Hamiltonian vector field. -/
theorem biham_divergence_zero (ν Ω : ℝ) (z : Fin 4 → ℝ) :
    Dynamics.divergence
      (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJg) (bihamHg ν Ω)) z = 0 :=
  Dynamics.divergence_noncanonicalHamiltonianVec_const bihamJg_transpose_eq_neg
    (contDiff_bihamHg ν Ω).contDiffAt

/-- Liouville divergence-free property of the $(H_2, J_2)$ Hamiltonian vector field. -/
theorem biham_divergence_zero_H2 (ν Ω : ℝ) (z : Fin 4 → ℝ) :
    Dynamics.divergence
      (Dynamics.noncanonicalHamiltonianVec (fun _ ↦ bihamJ2 ν Ω) (bihamH2 ν Ω)) z = 0 :=
  Dynamics.divergence_noncanonicalHamiltonianVec_const (bihamJ2_transpose_eq_neg ν Ω)
    (contDiff_bihamH2 ν Ω).contDiffAt

end ClassicalEquivalence

section KineticAndBohmianInequivalence

/-- Kinetic tensor $G_g = \mathrm{diag}(1, -1)$ for $H_g$ (`\eqref{metrics-biham}`). -/
def bihamGg : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

theorem bihamGg_def :
    bihamGg = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by rfl

@[simp]
theorem bihamGg_apply (i j : Fin 2) :
    bihamGg i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by rfl

/-- Kinetic tensor $G_2(\nu, \Omega)$ for $H_2$ (`\eqref{metrics-biham}`). -/
noncomputable def bihamG2 (ν Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (2 * Real.sqrt 2 * (ν ^ 2 - Ω))) • Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then ν ^ 2 - 3 * Ω else if i = 1 ∧ j = 1 then Ω - 3 * ν ^ 2
    else -(ν ^ 2 + Ω)

theorem bihamG2_def (ν Ω : ℝ) :
    bihamG2 ν Ω = (1 / (2 * Real.sqrt 2 * (ν ^ 2 - Ω))) • Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then ν ^ 2 - 3 * Ω else if i = 1 ∧ j = 1 then Ω - 3 * ν ^ 2
      else -(ν ^ 2 + Ω) := by rfl

@[simp]
theorem bihamG2_apply (ν Ω : ℝ) (i j : Fin 2) :
    bihamG2 ν Ω i j = (1 / (2 * Real.sqrt 2 * (ν ^ 2 - Ω))) *
      (if i = 0 ∧ j = 0 then ν ^ 2 - 3 * Ω else if i = 1 ∧ j = 1 then Ω - 3 * ν ^ 2
       else -(ν ^ 2 + Ω)) := by rfl

/-- Potential quadratic-form matrix $C_g(\nu, \Omega)$ for $H_g$ (`\eqref{Hgbiham}`). -/
noncomputable def bihamCg (ν Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then ν ^ 2 else if i = 1 ∧ j = 1 then Ω else -((ν ^ 2 + Ω) / 2)

theorem bihamCg_def (ν Ω : ℝ) :
    bihamCg ν Ω = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then ν ^ 2 else if i = 1 ∧ j = 1 then Ω else -((ν ^ 2 + Ω) / 2) := by rfl

@[simp]
theorem bihamCg_apply (ν Ω : ℝ) (i j : Fin 2) :
    bihamCg ν Ω i j =
      if i = 0 ∧ j = 0 then ν ^ 2 else if i = 1 ∧ j = 1 then Ω else -((ν ^ 2 + Ω) / 2) := by rfl

/-- Potential quadratic-form matrix $C_2(\nu, \Omega)$ for $H_2$ (`PUBohmian.tex:555-556`). -/
noncomputable def bihamC2 (ν Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (4 * Real.sqrt 2)) • Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 * ν ^ 2 - Ω else if i = 1 ∧ j = 1 then 3 * Ω - ν ^ 2
    else -(ν ^ 2 + Ω)

theorem bihamC2_def (ν Ω : ℝ) :
    bihamC2 ν Ω = (1 / (4 * Real.sqrt 2)) • Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3 * ν ^ 2 - Ω else if i = 1 ∧ j = 1 then 3 * Ω - ν ^ 2
      else -(ν ^ 2 + Ω) := by rfl

@[simp]
theorem bihamC2_apply (ν Ω : ℝ) (i j : Fin 2) :
    bihamC2 ν Ω i j = (1 / (4 * Real.sqrt 2)) *
      (if i = 0 ∧ j = 0 then 3 * ν ^ 2 - Ω else if i = 1 ∧ j = 1 then 3 * Ω - ν ^ 2
       else -(ν ^ 2 + Ω)) := by rfl

theorem bihamGg_isSymm : bihamGg.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bihamG2_isSymm (ν Ω : ℝ) : (bihamG2 ν Ω).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bihamCg_isSymm (ν Ω : ℝ) : (bihamCg ν Ω).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem bihamC2_isSymm (ν Ω : ℝ) : (bihamC2 ν Ω).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Quadratic-form decomposition $H_g(q, p) = p^\top G_g p + q^\top C_g q$. -/
theorem bihamHg_eq_quad (ν Ω : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    bihamHg ν Ω (bihamPhaseEquiv (q, p)) =
      ⟪p, Matrix.toEuclideanCLM (𝕜 := ℝ) bihamGg p⟫_ℝ +
        ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (bihamCg ν Ω) q⟫_ℝ := by
  simp only [bihamHg_apply, PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  simp
  ring

/-- Quadratic-form decomposition $H_2(q, p) = p^\top G_2 p + q^\top C_2 q$ off $\nu^2 = \Omega$. -/
theorem bihamH2_eq_quad {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) (q p : EuclideanSpace ℝ (Fin 2)) :
    bihamH2 ν Ω (bihamPhaseEquiv (q, p)) =
      ⟪p, Matrix.toEuclideanCLM (𝕜 := ℝ) (bihamG2 ν Ω) p⟫_ℝ +
        ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (bihamC2 ν Ω) q⟫_ℝ := by
  simp only [bihamH2_apply, PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply,
    RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
  simp
  field_simp [h, hsq_ne]
  ring

theorem bihamGg_det : bihamGg.det = -1 := by
  rw [Matrix.det_fin_two]; simp

theorem bihamG2_det {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) : (bihamG2 ν Ω).det = -(1 / 2) := by
  rw [Matrix.det_fin_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
  simp; field_simp [h, hsq_ne]; ring_nf; rw [hsq]; ring

/-- Determinant identity $\det(G_g - G_2) = \sqrt{2} - 3/2$ off $\nu^2 = \Omega$. -/
theorem biham_kinetic_diff_det {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) :
    (bihamGg - bihamG2 ν Ω).det = Real.sqrt 2 - 3 / 2 := by
  rw [Matrix.det_fin_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Matrix.sub_apply, bihamGg_apply, bihamG2_apply]
  simp
  field_simp [h, hsq_ne]
  ring_nf
  rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 * Real.sqrt 2 ^ 2 by ring, hsq]
  ring

/-- Because $\det(G_g - G_2) = \sqrt{2} - 3/2 \ne 0$, $G_g - G_2$ is invertible for all
$\nu^2 \ne \Omega$. -/
theorem biham_kinetic_diff_det_ne_zero {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) :
    (bihamGg - bihamG2 ν Ω).det ≠ 0 := by
  rw [biham_kinetic_diff_det h]
  intro h0
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) (sub_eq_zero.mp h0)
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

theorem biham_kinetic_diff_isUnit {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) :
    IsUnit (bihamGg - bihamG2 ν Ω) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (biham_kinetic_diff_det_ne_zero h).isUnit

/-- **Bohmian velocity inequivalence (`\eqref{guidance-biham}`, `PUBohmian.tex:608-615`).**
At every `(q, t)` where $\nabla S(q, t) \ne 0$, the Bohmian velocities for $G_g$ and $G_2$
differ strictly. -/
theorem bohmianVelocity_biham_ne_of_grad_ne_zero {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    (S : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hgrad : gradient (fun x ↦ S x t) q ≠ 0) :
    bohmianVelocity bihamGg S q t ≠ bohmianVelocity (bihamG2 ν Ω) S q t := by
  intro heq; apply hgrad
  rw [bohmianVelocity_apply, bohmianVelocity_apply] at heq
  have hsub : Matrix.toEuclideanCLM (𝕜 := ℝ) (bihamGg - bihamG2 ν Ω)
      (gradient (fun x ↦ S x t) q) = 0 := by rw [map_sub, sub_apply, heq, sub_self]
  apply ((bihamGg - bihamG2 ν Ω).toEuclideanCLE (biham_kinetic_diff_det_ne_zero h)).injective
  simpa [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply] using hsub

/-- Canonical-quantization scaled version of `bohmianVelocity_biham_ne_of_grad_ne_zero` for
$2 G_g$ versus $2 G_2$. -/
theorem bohmianVelocity_biham_canonical_ne_of_grad_ne_zero {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    (S : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hgrad : gradient (fun x ↦ S x t) q ≠ 0) :
    bohmianVelocity ((2 : ℝ) • bihamGg) S q t ≠
      bohmianVelocity ((2 : ℝ) • bihamG2 ν Ω) S q t := by
  intro heq
  apply bohmianVelocity_biham_ne_of_grad_ne_zero h S q t hgrad
  rw [bohmianVelocity_apply, bohmianVelocity_apply] at heq ⊢
  simp only [map_smul] at heq
  exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0) heq

/-- **Bohmian trajectory inequivalence (`\eqref{guidance-biham}`, `PUBohmian.tex:608-615`).**
Even when the Bohmian trajectories $q_{B,g}$ and $q_{B,2}$ share the same initial position
$q_{B,g}(t_0) = q_{B,2}(t_0)$ and the same nonzero initial phase gradient at $t_0$, their
velocities at $t_0$ and hence the trajectories themselves must differ. -/
theorem bohmianTrajectory_biham_ne_of_same_init {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    {Sg S2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {qBg qB2 : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hg : IsBohmianTrajectory bihamGg Sg qBg)
    (h2 : IsBohmianTrajectory (bihamG2 ν Ω) S2 qB2)
    (hinit : qBg t₀ = qB2 t₀)
    (hgrad_eq : gradient (fun x ↦ Sg x t₀) (qBg t₀) = gradient (fun x ↦ S2 x t₀) (qBg t₀))
    (hgrad_ne : gradient (fun x ↦ Sg x t₀) (qBg t₀) ≠ 0) :
    deriv qBg t₀ ≠ deriv qB2 t₀ ∧ qBg ≠ qB2 := by
  have hdg : deriv qBg t₀ = bohmianVelocity bihamGg Sg (qBg t₀) t₀ :=
    (isBohmianTrajectory_iff.mp hg t₀).deriv
  have hd2 : deriv qB2 t₀ = bohmianVelocity (bihamG2 ν Ω) Sg (qBg t₀) t₀ := by
    rw [(isBohmianTrajectory_iff.mp h2 t₀).deriv,
      bohmianVelocity_apply, bohmianVelocity_apply, ← hinit, hgrad_eq]
  have hderiv : deriv qBg t₀ ≠ deriv qB2 t₀ := by
    rw [hdg, hd2]
    exact bohmianVelocity_biham_ne_of_grad_ne_zero h Sg (qBg t₀) t₀ hgrad_ne
  exact ⟨hderiv, fun hq ↦ hderiv (congrArg (fun f ↦ deriv f t₀) hq)⟩

/-- Canonical-quantization scaled version of `bohmianTrajectory_biham_ne_of_same_init` for
$2 G_g$ versus $2 G_2$. -/
theorem bohmianTrajectory_biham_canonical_ne_of_same_init {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    {Sg S2 : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {qBg qB2 : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hg : IsBohmianTrajectory ((2 : ℝ) • bihamGg) Sg qBg)
    (h2 : IsBohmianTrajectory ((2 : ℝ) • bihamG2 ν Ω) S2 qB2)
    (hinit : qBg t₀ = qB2 t₀)
    (hgrad_eq : gradient (fun x ↦ Sg x t₀) (qBg t₀) = gradient (fun x ↦ S2 x t₀) (qBg t₀))
    (hgrad_ne : gradient (fun x ↦ Sg x t₀) (qBg t₀) ≠ 0) :
    deriv qBg t₀ ≠ deriv qB2 t₀ ∧ qBg ≠ qB2 := by
  have hdg : deriv qBg t₀ = bohmianVelocity ((2 : ℝ) • bihamGg) Sg (qBg t₀) t₀ :=
    (isBohmianTrajectory_iff.mp hg t₀).deriv
  have hd2 : deriv qB2 t₀ = bohmianVelocity ((2 : ℝ) • bihamG2 ν Ω) Sg (qBg t₀) t₀ := by
    rw [(isBohmianTrajectory_iff.mp h2 t₀).deriv,
      bohmianVelocity_apply, bohmianVelocity_apply, ← hinit, hgrad_eq]
  have hderiv : deriv qBg t₀ ≠ deriv qB2 t₀ := by
    rw [hdg, hd2]
    exact bohmianVelocity_biham_canonical_ne_of_grad_ne_zero h Sg (qBg t₀) t₀ hgrad_ne
  exact ⟨hderiv, fun hq ↦ hderiv (congrArg (fun f ↦ deriv f t₀) hq)⟩

/-- Quantum--classical separation $\Delta_\alpha(t) = q_{B,\alpha}(t) - q_{\mathrm{cl}}(t)$
(`\eqref{Delta-alpha}`). -/
def bihamSeparation (qB qcl : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  qB t - qcl t

theorem bihamSeparation_def (qB qcl : ℝ → EuclideanSpace ℝ (Fin 2)) :
    bihamSeparation qB qcl = fun t ↦ qB t - qcl t := by rfl

@[simp]
theorem bihamSeparation_apply (qB qcl : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bihamSeparation qB qcl t = qB t - qcl t := by rfl

/-- Starting from the same initial position and phase profile at $t_0$ with
$\nabla S(q_0, t_0) \ne 0$, the Bohmian separations $\Delta_g$ and $\Delta_2$ relative to a common
differentiable classical orbit $q_{\mathrm{cl}}$ have strictly different derivatives at $t_0$. -/
theorem deriv_bihamSeparation_ne_of_same_init {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    {S : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {qBg qB2 qcl : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hg : IsBohmianTrajectory bihamGg S qBg)
    (h2 : IsBohmianTrajectory (bihamG2 ν Ω) S qB2)
    (hcl : DifferentiableAt ℝ qcl t₀) (hinit : qBg t₀ = qB2 t₀)
    (hgrad : gradient (fun x ↦ S x t₀) (qBg t₀) ≠ 0) :
    deriv (bihamSeparation qBg qcl) t₀ ≠ deriv (bihamSeparation qB2 qcl) t₀ := by
  have hdg := ((isBohmianTrajectory_iff.mp hg) t₀).fun_sub hcl.hasDerivAt
  have hd2 := ((isBohmianTrajectory_iff.mp h2) t₀).fun_sub hcl.hasDerivAt
  simp_rw [bihamSeparation_def]
  rw [hdg.deriv, hd2.deriv, hinit]
  intro heq
  apply bohmianVelocity_biham_ne_of_grad_ne_zero h S (qBg t₀) t₀ hgrad
  rw [hinit]
  exact sub_left_inj.mp heq

/-- Literal Gaussian quantum potential expression `\eqref{Qalpha}` (`PUBohmian.tex:631-637`). -/
noncomputable def bihamQuantumPotential_literal (G A : Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (qc q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * G * A) (q - qc)⟫_ℝ +
    (hbar / 2) * (G * A).trace

theorem bihamQuantumPotential_literal_def (G A : Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (qc : EuclideanSpace ℝ (Fin 2)) :
    bihamQuantumPotential_literal G A hbar qc = fun q ↦
      -(1 / 2 : ℝ) * ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * G * A) (q - qc)⟫_ℝ +
        (hbar / 2) * (G * A).trace := by rfl

@[simp]
theorem bihamQuantumPotential_literal_apply (G A : Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (qc q : EuclideanSpace ℝ (Fin 2)) :
    bihamQuantumPotential_literal G A hbar qc q =
      -(1 / 2 : ℝ) * ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * G * A) (q - qc)⟫_ℝ +
        (hbar / 2) * (G * A).trace := by rfl

/-- Quantum potential evaluated along a Bohmian trajectory (`\eqref{QB-alpha}`). -/
noncomputable def bihamTrajQuantumPotential (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (qc qB : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  bihamQuantumPotential_literal G (A t) hbar (qc t) (qB t)

theorem bihamTrajQuantumPotential_def (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (qc qB : ℝ → EuclideanSpace ℝ (Fin 2)) :
    bihamTrajQuantumPotential G A hbar qc qB = fun t ↦
      bihamQuantumPotential_literal G (A t) hbar (qc t) (qB t) := by rfl

@[simp]
theorem bihamTrajQuantumPotential_apply (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ)
    (qc qB : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bihamTrajQuantumPotential G A hbar qc qB t =
      bihamQuantumPotential_literal G (A t) hbar (qc t) (qB t) := by rfl

private lemma inner_toEuclideanCLM_symm {A : Matrix (Fin 2) (Fin 2) ℝ} (hAsym : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, v⟫_ℝ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ := by
  have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hAsym.eq]
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

private lemma toEuclideanCLM_single (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single i (1 : ℝ)) j = M j i := by
  rw [Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> fin_cases j <;> simp [PiLp.single_apply]

private lemma exists_inner_toEuclideanCLM_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hMsym : M.IsSymm) (hMne : M ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫_ℝ ≠ 0 := by
  have hent : ∃ i j : Fin 2, M i j ≠ 0 := by
    by_contra h; push Not at h; apply hMne; ext i j; exact h i j
  rcases hent with ⟨i, j, hij⟩
  have hsingle : ∀ a b : Fin 2,
      ⟪EuclideanSpace.single a (1 : ℝ),
        Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single b (1 : ℝ))⟫_ℝ = M a b :=
    fun a b ↦ by
      rw [EuclideanSpace.inner_single_left, toEuclideanCLM_single, conj_trivial, one_mul]
  by_cases hii : M i i = 0
  · by_cases hjj : M j j = 0
    · refine ⟨EuclideanSpace.single i 1 + EuclideanSpace.single j 1, ?_⟩
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        hsingle i i, hsingle i j, hsingle j i, hsingle j j, hii, hjj, hMsym.apply i j]
      intro h0; apply hij; linarith
    · exact ⟨EuclideanSpace.single j 1, by rw [hsingle j j]; exact hjj⟩
  · exact ⟨EuclideanSpace.single i 1, by rw [hsingle i i]; exact hii⟩

/-- **Quantum potential inequivalence (`\eqref{Qalpha}`, `PUBohmian.tex:629-644`).**
For any invertible real symmetric Gaussian spread matrix `A`, `hbar : ℝ`, and centre `qc`, the
literal quantum potentials $Q_g$ and $Q_2$ differ at some configuration point `q`. -/
theorem bihamQuantumPotential_ne_somewhere {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hAsym : A.IsSymm) (hAdet : A.det ≠ 0)
    (hbar : ℝ) (qc : EuclideanSpace ℝ (Fin 2)) :
    ∃ q : EuclideanSpace ℝ (Fin 2),
      bihamQuantumPotential_literal bihamGg A hbar qc q ≠
        bihamQuantumPotential_literal (bihamG2 ν Ω) A hbar qc q := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := bihamGg - bihamG2 ν Ω
  let M : Matrix (Fin 2) (Fin 2) ℝ := A * D * A
  have hDsym : D.IsSymm := bihamGg_isSymm.sub (bihamG2_isSymm ν Ω)
  have hMsym : M.IsSymm := by
    change (A * D * A).transpose = A * D * A
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAsym.eq, hDsym.eq, Matrix.mul_assoc]
  have hMdet : M.det ≠ 0 := by
    change (A * D * A).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hAdet (biham_kinetic_diff_det_ne_zero h)) hAdet
  obtain ⟨v, hv⟩ := exists_inner_toEuclideanCLM_ne_zero hMsym
    (fun h0 ↦ hMdet (by rw [h0, Matrix.det_zero]))
  by_cases h0 :
      bihamQuantumPotential_literal bihamGg A hbar qc qc =
        bihamQuantumPotential_literal (bihamG2 ν Ω) A hbar qc qc
  · refine ⟨qc + v, fun hqv ↦ ?_⟩
    have hc0 : (hbar / 2) * (bihamGg * A).trace = (hbar / 2) * (bihamG2 ν Ω * A).trace := by
      simpa [bihamQuantumPotential_literal_apply] using h0
    have hM_eq : A * bihamGg * A - A * bihamG2 ν Ω * A = M := by
      simp only [M, D, Matrix.mul_sub, Matrix.sub_mul]
    have hsub :
        bihamQuantumPotential_literal bihamGg A hbar qc (qc + v) -
          bihamQuantumPotential_literal (bihamG2 ν Ω) A hbar qc (qc + v) =
        -(1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫_ℝ := by
      rw [bihamQuantumPotential_literal_apply, bihamQuantumPotential_literal_apply,
        add_sub_cancel_left, hc0]
      have hinner :
          ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * bihamGg * A) v⟫_ℝ -
            ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * bihamG2 ν Ω * A) v⟫_ℝ =
          ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫_ℝ := by
        rw [← inner_sub_right, ← sub_apply, ← map_sub, hM_eq]
      linarith
    rw [hqv, sub_self] at hsub
    apply hv; linarith
  · exact ⟨qc, h0⟩

theorem bihamQuantumPotential_literal_smul (c : ℝ) (G A : Matrix (Fin 2) (Fin 2) ℝ)
    (hbar : ℝ) (qc q : EuclideanSpace ℝ (Fin 2)) :
    bihamQuantumPotential_literal (c • G) A hbar qc q =
      c * bihamQuantumPotential_literal G A hbar qc q := by
  simp only [bihamQuantumPotential_literal_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul,
    smul_apply, inner_smul_right, Matrix.trace_smul, smul_eq_mul]
  ring

/-- **Trajectory quantum potential inequivalence (`\eqref{QB-alpha}`, `PUBohmian.tex:638-644`).**
For any invertible real symmetric initial Gaussian width matrix `A₀`, `hbar : ℝ`, and centre
`qc₀`, there is a common initial Bohmian position `q₀` such that any evolutions of
`(Ag, qcg, qBg)` and `(A2, qc2, qB2)` sharing `(A₀, qc₀, q₀)` at `t₀` yield strictly different
quantum potentials $Q_{B,g}(t_0) \ne Q_{B,2}(t_0)$. -/
theorem bihamTrajQuantumPotential_ne_of_same_init {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    {A₀ : Matrix (Fin 2) (Fin 2) ℝ} (hAsym : A₀.IsSymm) (hAdet : A₀.det ≠ 0)
    (hbar : ℝ) (qc₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ q₀ : EuclideanSpace ℝ (Fin 2),
      ∀ (Ag A2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (qcg qc2 qBg qB2 : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ),
        Ag t₀ = A₀ → A2 t₀ = A₀ → qcg t₀ = qc₀ → qc2 t₀ = qc₀ →
        qBg t₀ = q₀ → qB2 t₀ = q₀ →
        bihamTrajQuantumPotential bihamGg Ag hbar qcg qBg t₀ ≠
          bihamTrajQuantumPotential (bihamG2 ν Ω) A2 hbar qc2 qB2 t₀ := by
  obtain ⟨q₀, hq₀⟩ := bihamQuantumPotential_ne_somewhere h hAsym hAdet hbar qc₀
  refine ⟨q₀, fun Ag A2 qcg qc2 qBg qB2 t₀ hAg hA2 hqcg hqc2 hqBg hqB2 ↦ ?_⟩
  rw [bihamTrajQuantumPotential_apply, bihamTrajQuantumPotential_apply,
    hAg, hA2, hqcg, hqc2, hqBg, hqB2]
  exact hq₀

/-- Factor-2 repaired trajectory quantum potentials (`2 • G_α`) remain strictly distinct at `t₀`
when sharing initial Gaussian data `(A₀, qc₀, q₀)`. -/
theorem bihamTrajQuantumPotential_repaired_ne_of_same_init {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    {A₀ : Matrix (Fin 2) (Fin 2) ℝ} (hAsym : A₀.IsSymm) (hAdet : A₀.det ≠ 0)
    (hbar : ℝ) (qc₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ q₀ : EuclideanSpace ℝ (Fin 2),
      ∀ (Ag A2 : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (qcg qc2 qBg qB2 : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ : ℝ),
        Ag t₀ = A₀ → A2 t₀ = A₀ → qcg t₀ = qc₀ → qc2 t₀ = qc₀ →
        qBg t₀ = q₀ → qB2 t₀ = q₀ →
        bihamTrajQuantumPotential ((2 : ℝ) • bihamGg) Ag hbar qcg qBg t₀ ≠
          bihamTrajQuantumPotential ((2 : ℝ) • bihamG2 ν Ω) A2 hbar qc2 qB2 t₀ := by
  obtain ⟨q₀, hq₀⟩ := bihamTrajQuantumPotential_ne_of_same_init h hAsym hAdet hbar qc₀
  refine ⟨q₀, fun Ag A2 qcg qc2 qBg qB2 t₀ hAg hA2 hqcg hqc2 hqBg hqB2 heq ↦ ?_⟩
  apply hq₀ Ag A2 qcg qc2 qBg qB2 t₀ hAg hA2 hqcg hqc2 hqBg hqB2
  simp only [bihamTrajQuantumPotential_apply, bihamQuantumPotential_literal_smul] at heq ⊢
  exact mul_left_cancel₀ (by norm_num) heq

end KineticAndBohmianInequivalence

section SourceErrata

private lemma grad_p_bihamHg_euclid (ν Ω : ℝ) (q p : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) p =
      (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) bihamGg p := by
  have hfn : (fun p' : EuclideanSpace ℝ (Fin 2) ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) =
      fun p' ↦ p' 0 ^ 2 - p' 1 ^ 2 +
        (ν ^ 2 * q 0 ^ 2 + Ω * q 1 ^ 2 - (ν ^ 2 + Ω) * q 0 * q 1) := by
    ext p'; simp [bihamHg_apply]; ring
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have hsq0 : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p' 0 ^ 2)
      ((2 * p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) p := by
    rw [show (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p' 0 ^ 2) = fun p' ↦ p' 0 * p' 0 from
      funext fun p' ↦ sq (p' 0)]
    exact (hp0.fun_mul hp0).congr_fderiv (by ext v; simp; ring)
  have hsq1 : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p' 1 ^ 2)
      ((2 * p 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
    rw [show (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p' 1 ^ 2) = fun p' ↦ p' 1 * p' 1 from
      funext fun p' ↦ sq (p' 1)]
    exact (hp1.fun_mul hp1).congr_fderiv (by ext v; simp; ring)
  have hfd : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin 2) ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p')))
      ((2 * p 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
        (2 * p 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
    rw [hfn]
    exact ((hsq0.fun_sub hsq1).fun_add (hasFDerivAt_const _ p)).congr_fderiv (by ext v; simp)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv (by
    ext v
    simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial]
    ring))).gradient

/-- **Case-1 erratum (factor-of-2 mismatch between `\eqref{Hgbiham}` and `\eqref{guidance-biham}`,
`PUBohmian.tex:545-614`).**
Because $H_g$ omits the overall factor $1/2$, its classical coordinate velocity at momentum
$p = \nabla S(q, t)$ equals $2 G_g \nabla S(q, t)$ rather than the literal guidance velocity
$G_g \nabla S(q, t)$ written in `\eqref{guidance-biham}` whenever $\nabla S(q, t) \ne 0$. -/
theorem erratum_biham_factor_two_mismatch (ν Ω : ℝ)
    (S : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hgrad : gradient (fun x ↦ S x t) q ≠ 0) :
    let p := gradient (fun x ↦ S x t) q
    gradient (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) p =
      bohmianVelocity ((2 : ℝ) • bihamGg) S q t ∧
    gradient (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) p ≠
      bohmianVelocity bihamGg S q t := by
  intro p
  have hvel : gradient (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p'))) p =
      bohmianVelocity ((2 : ℝ) • bihamGg) S q t := by
    dsimp only [p]; rw [grad_p_bihamHg_euclid, bohmianVelocity_apply, map_smul, smul_apply]
  refine ⟨hvel, fun heq ↦ ?_⟩
  rw [hvel, bohmianVelocity_apply, bohmianVelocity_apply, map_smul, smul_apply] at heq
  have hGg_p : Matrix.toEuclideanCLM (𝕜 := ℝ) bihamGg (gradient (fun x ↦ S x t) q) = 0 := by
    have h2 : (2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) bihamGg (gradient (fun x ↦ S x t) q) =
        (1 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) bihamGg (gradient (fun x ↦ S x t) q) := by
      simpa [one_smul] using heq
    have hsub := sub_eq_zero.mpr h2
    rw [← sub_smul] at hsub; norm_num at hsub; exact hsub
  apply hgrad
  exact (bihamGg.toEuclideanCLE (by rw [bihamGg_det]; norm_num)).injective (by
    simpa [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply] using hGg_p)

/-- Concrete witness for `erratum_biham_factor_two_mismatch` with phase $S(q, t) = q_0$. -/
theorem exists_erratum_biham_factor_two_mismatch (ν Ω : ℝ) :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      gradient (fun x ↦ S x t) q ≠ 0 ∧
      gradient (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p')))
        (gradient (fun x ↦ S x t) q) = bohmianVelocity ((2 : ℝ) • bihamGg) S q t ∧
      gradient (fun p' ↦ bihamHg ν Ω (bihamPhaseEquiv (q, p')))
        (gradient (fun x ↦ S x t) q) ≠ bohmianVelocity bihamGg S q t := by
  let S : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ x 0
  have hg : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ S x 0)
      (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv (by
      ext v; simp [EuclideanSpace.inner_single_left])
  have hne : gradient (fun x ↦ S x 0) 0 ≠ 0 := by
    rw [hg.gradient]; intro h0
    have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp at h00
  exact ⟨S, 0, 0, hne, erratum_biham_factor_two_mismatch ν Ω S 0 0 hne⟩

/-- Gaussian amplitude $R(q) = R_0 \exp\!\bigl(-\frac{1}{2\hbar}(q - q_c)^\top A (q - q_c)\bigr)$
used to verify the factor-of-2 correction to `\eqref{Qalpha}`. -/
noncomputable def bihamGaussianAmp (A : Matrix (Fin 2) (Fin 2) ℝ) (hbar R₀ : ℝ)
    (qc q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  R₀ * Real.exp (-(1 / (2 * hbar)) *
    ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc)⟫_ℝ)

theorem bihamGaussianAmp_def (A : Matrix (Fin 2) (Fin 2) ℝ) (hbar R₀ : ℝ)
    (qc : EuclideanSpace ℝ (Fin 2)) :
    bihamGaussianAmp A hbar R₀ qc = fun q ↦ R₀ * Real.exp (-(1 / (2 * hbar)) *
      ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc)⟫_ℝ) := by rfl

@[simp]
theorem bihamGaussianAmp_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (hbar R₀ : ℝ)
    (qc q : EuclideanSpace ℝ (Fin 2)) :
    bihamGaussianAmp A hbar R₀ qc q = R₀ * Real.exp (-(1 / (2 * hbar)) *
      ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc)⟫_ℝ) := by rfl

private lemma fderiv_gaussQuad {A : Matrix (Fin 2) (Fin 2) ℝ} (hAsym : A.IsSymm)
    (qc q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪x - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - qc)⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc))) q := by
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - qc)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q := (hasFDerivAt_id q).sub_const qc
  have hA := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp q hsub
  refine (hsub.inner ℝ hA).congr_fderiv (by
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
    dsimp only [Function.comp_def]
    rw [real_inner_comm (Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc)) v,
      inner_toEuclideanCLM_symm hAsym (q - qc) v]
    ring)

private lemma spatialPartial_bihamGaussianAmp {A : Matrix (Fin 2) (Fin 2) ℝ} (hAsym : A.IsSymm)
    {hbar R₀ : ℝ} (hhbar : hbar ≠ 0) (qc q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    spatialPartial i (bihamGaussianAmp A hbar R₀ qc) q =
      -(1 / hbar) * (Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc) i) *
        bihamGaussianAmp A hbar R₀ qc q := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -(1 / (2 * hbar)) * ⟪x - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - qc)⟫_ℝ
  have hg : HasFDerivAt g
      ((-(1 / hbar)) • innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc))) q := by
    refine ((fderiv_gaussQuad hAsym qc q).const_mul (-(1 / (2 * hbar)))).congr_fderiv (by
      ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; field_simp [hhbar])
  have hexp : HasFDerivAt (fun x ↦ R₀ * Real.exp (g x))
      ((R₀ * Real.exp (g q)) •
        ((-(1 / hbar)) • innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc)))) q :=
    (((Real.hasDerivAt_exp (g q)).comp_hasFDerivAt q hg).const_mul R₀).congr_fderiv (by
      ext v; simp only [smul_apply, smul_eq_mul]; ring)
  rw [spatialPartial_apply, bihamGaussianAmp_def, hexp.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, g]
  ring

/-- Exact evaluation of `MadelungBohm.quantumPotential` on a Gaussian amplitude recovers
`bihamQuantumPotential_literal`. -/
theorem quantumPotential_bihamGaussianAmp {G A : Matrix (Fin 2) (Fin 2) ℝ}
    (hAsym : A.IsSymm) {hbar R₀ : ℝ} (hhbar : hbar ≠ 0) (hR₀ : R₀ ≠ 0)
    (qc q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    quantumPotential G hbar (fun x _ ↦ bihamGaussianAmp A hbar R₀ qc x) q t =
      bihamQuantumPotential_literal G A hbar qc q := by
  let R := bihamGaussianAmp A hbar R₀ qc
  have hR_pos : R q ≠ 0 := by
    dsimp [R]; rw [bihamGaussianAmp_apply]; exact mul_ne_zero hR₀ (Real.exp_ne_zero _)
  have hR_diff : DifferentiableAt ℝ R q := by
    dsimp [R]; rw [bihamGaussianAmp_def]
    have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - qc) q :=
      differentiableAt_id.sub (differentiableAt_const _)
    exact (((hsub.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).differentiableAt.comp q
      hsub)).const_mul _).exp).const_mul R₀
  have hlin_fd : ∀ j : Fin 2, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - qc) j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) q := fun j ↦ by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - qc)
        (ContinuousLinearMap.id ℝ _) q := (hasFDerivAt_id q).sub_const qc
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp q
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp q hsub)).congr_fderiv (by ext v; simp)
  have hkin : kineticDivGradR G R q =
      ((1 / hbar ^ 2) * ⟪q - qc, Matrix.toEuclideanCLM (𝕜 := ℝ) (A * G * A) (q - qc)⟫_ℝ -
        (1 / hbar) * (G * A).trace) * R q := by
    rw [kineticDivGradR_apply]
    have hterm : ∀ i : Fin 2,
        spatialPartial i (fun x ↦ ∑ j : Fin 2, G i j * spatialPartial j R x) q =
          (∑ j : Fin 2, G i j *
            (-(1 / hbar) * A j i * R q +
              (1 / hbar ^ 2) * (Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc) j) *
                (Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc) i) * R q)) := by
      intro i
      have hrewrite : (fun x ↦ ∑ j : Fin 2, G i j * spatialPartial j R x) =
          fun x ↦ ∑ j : Fin 2, (-(G i j / hbar)) *
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - qc) j * R x) := by
        ext x; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [spatialPartial_bihamGaussianAmp hAsym hhbar qc x j]; ring
      rw [hrewrite, spatialPartial_apply]
      have hfd_sum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        ((hlin_fd j).fun_mul hR_diff.hasFDerivAt).const_mul (-(G i j / hbar))
      rw [hfd_sum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply, toEuclideanCLM_single]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs2 : fderiv ℝ R q (EuclideanSpace.single i 1) =
          -(1 / hbar) * Matrix.toEuclideanCLM (𝕜 := ℝ) A (q - qc) i * R q := by
        rw [← spatialPartial_apply, spatialPartial_bihamGaussianAmp hAsym hhbar qc q i]
      rw [hs2]; field_simp [hhbar]; ring
    simp_rw [hterm]
    simp only [PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    rw [hAsym.apply 0 1]; ring
  rw [quantumPotential_apply, show (fun x ↦ R x) = R from rfl, hkin]
  simp only [bihamQuantumPotential_literal_apply]; field_simp [hhbar, hR_pos]; ring

/-- Sharp factor-2 repaired quantum potential for the kinetic tensor `2 • G`: replacing `G` by
`2 • G` doubles the literal `\eqref{Qalpha}` formula. -/
theorem bihamQuantumPotential_repaired_eq {G A : Matrix (Fin 2) (Fin 2) ℝ}
    (hAsym : A.IsSymm) {hbar R₀ : ℝ} (hhbar : hbar ≠ 0) (hR₀ : R₀ ≠ 0)
    (qc q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    quantumPotential ((2 : ℝ) • G) hbar (fun x _ ↦ bihamGaussianAmp A hbar R₀ qc x) q t =
      2 * bihamQuantumPotential_literal G A hbar qc q := by
  rw [quantumPotential_bihamGaussianAmp hAsym hhbar hR₀]
  simp only [bihamQuantumPotential_literal_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul,
    smul_apply, inner_smul_right, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Repaired quantum potentials (`2 • Q_α_literal`) remain strictly distinct for $G_g$ and $G_2$. -/
theorem bihamQuantumPotential_repaired_ne_somewhere {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hAsym : A.IsSymm) (hAdet : A.det ≠ 0)
    (hbar : ℝ) (qc : EuclideanSpace ℝ (Fin 2)) :
    ∃ q : EuclideanSpace ℝ (Fin 2),
      2 * bihamQuantumPotential_literal bihamGg A hbar qc q ≠
        2 * bihamQuantumPotential_literal (bihamG2 ν Ω) A hbar qc q := by
  obtain ⟨q, hq⟩ := bihamQuantumPotential_ne_somewhere h hAsym hAdet hbar qc
  exact ⟨q, fun heq ↦ hq (mul_left_cancel₀ (by norm_num) heq)⟩

/-- **Case-1 erratum (canonical quantization discrepancy $J_2 \ne J_g$ on $H_2$).**
Canonical quantization of $H_2$ with respect to the standard symplectic tensor $J_g$ (rather than
the partner Poisson tensor $J_2$) yields $(2 G_2)(2 C_2) = 4 G_2 C_2 = (\nu^2 - \Omega) I_2$,
differing from $4 G_g C_g$, which retains off-diagonal coupling $-2(\nu^2 + \Omega)$ whenever
$\nu^2 + \Omega \ne 0$. -/
theorem erratum_biham_canonical_quantization {ν Ω : ℝ} (h : ν ^ 2 - Ω ≠ 0) :
    (4 : ℝ) • (bihamG2 ν Ω * bihamC2 ν Ω) =
      (ν ^ 2 - Ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, bihamG2_apply, bihamC2_apply,
      Matrix.one_apply, smul_eq_mul] <;>
    simp <;> field_simp [h, hsq_ne] <;> ring_nf <;> rw [hsq] <;> ring

theorem erratum_biham_Gg_Cg_offdiag {ν Ω : ℝ} (hsum : ν ^ 2 + Ω ≠ 0) :
    ((4 : ℝ) • (bihamGg * bihamCg ν Ω)) 0 1 ≠ 0 := by
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, bihamGg_apply, bihamCg_apply,
    smul_eq_mul, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, and_true, ↓reduceIte]
  intro h0
  apply hsum
  linarith

end SourceErrata

end Papers.arxiv_2603_15395
