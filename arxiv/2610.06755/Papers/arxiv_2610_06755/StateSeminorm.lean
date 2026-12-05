module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# State-Dependent Seminorms and Purification Identities

This module formalizes Section 5.1 (state-dependent seminorms, purification identities,
contraction and isometry invariance, and uniform sphere averaging) together with the general
Hilbert-space operator state-dependent seminorm used in Section 6 of Kulpe, Malavolta, Schmidt,
and Walter, *The Grothendieck Game and Self-Testing Continuous Groups* (arXiv:2610.06755v1),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06755.IsDensityMatrix`: positive semidefinite complex matrices of trace `1`.
* `Papers.arxiv_2610_06755.IsComplexIsometry`: complex matrices `W` satisfying `Wᴴ * W = 1`.
* `Papers.arxiv_2610_06755.stateInner`, `Papers.arxiv_2610_06755.stateSeminormSq`,
  `Papers.arxiv_2610_06755.stateSeminorm`: the state-weighted inner product `Tr(Aᴴ B ρ)` and
  associated squared seminorm `Re Tr(Tᴴ T ρ)` and seminorm `√(Re Tr(Tᴴ T ρ))` for matrices.
* `Papers.arxiv_2610_06755.pureStateMatrix`, `Papers.arxiv_2610_06755.reducedStateA`,
  `Papers.arxiv_2610_06755.reducedStateB`: the pure state density matrix `|ψ⟩⟨ψ|` of a bipartite
  vector `ψ` and its partial traces `ρ_A = Tr_B |ψ⟩⟨ψ|` and `ρ_B = Tr_A |ψ⟩⟨ψ|`.
* `Papers.arxiv_2610_06755.stateSeminormSq_reducedStateA`,
  `Papers.arxiv_2610_06755.stateSeminorm_reducedStateA`,
  `Papers.arxiv_2610_06755.stateSeminormSq_reducedStateB`,
  `Papers.arxiv_2610_06755.stateSeminorm_reducedStateB`: the purification identities
  `‖X‖_{ρ_A} = ‖(X ⊗ I) ψ‖` and `‖Y‖_{ρ_B} = ‖(I ⊗ Y) ψ‖`.
* `Papers.arxiv_2610_06755.stateSeminormSq_sphere_average`: the uniform sphere averaging identity
  `𝔼_{x ∼ σ_n} ‖∑_i x_i T_i‖_ρ^2 = (1 / n) ∑_i ‖T_i‖_ρ^2`.
* `Papers.arxiv_2610_06755.opStateInner`, `Papers.arxiv_2610_06755.opStateSeminormSq`,
  `Papers.arxiv_2610_06755.opStateSeminorm`: the state-weighted inner product and seminorm
  `‖T‖_ρ^2 = Tr(T† T ρ)` for bounded operators `T : ℋ → K` into an arbitrary complex inner
  product space `K`, together with `opStateSeminormSq_toEuclideanLin`,
  `opStateSeminormSq_comp_isometry`, `opStateSeminormSq_comp_le_opNorm`, and
  `opStateSeminormSq_comp_contraction`.

## Source correspondence

* `self-testing.tex`:
  - Section 5.1, Equation (5.1) ↔ `stateInner`,
    `stateSeminormSq`, `stateSeminorm`, `opStateInner`, `opStateSeminormSq`, `opStateSeminorm`.
  - Section 5.1, Equation (5.2) ↔ `reducedStateA`,
    `reducedStateB`, `stateSeminormSq_reducedStateA`, `stateSeminorm_reducedStateA`,
    `stateSeminormSq_reducedStateB`, `stateSeminorm_reducedStateB`.
  - Section 5.1, contraction and isometry properties (lines 28–32) ↔
    `stateSeminormSq_isometry_mul`, `stateSeminorm_isometry_mul`,
    `stateSeminormSq_contraction_mul`, `stateSeminorm_contraction_mul`,
    `stateSeminormSq_mul_le_of_posSemidef`, `opStateSeminormSq_comp_isometry`,
    `opStateSeminormSq_comp_le_opNorm`, `opStateSeminormSq_comp_contraction`.
  - Section 5.1, Lemma 5.1 ↔ `stateSeminormSq_sphere_average`.
* `main.tex`:
  - Section 6, lines 584–585 ↔ `opStateInner`, `opStateSeminormSq`, `opStateSeminorm`,
    `opStateSeminormSq_comp_contraction`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2610_06755

/-! ### Density matrices and complex isometries -/

section BasicDefs

/-- A density matrix on a finite-dimensional complex Hilbert space indexed by `dH` is a positive
semidefinite matrix of trace `1`. -/
def IsDensityMatrix {dH : Type*} [Fintype dH] (ρ : Matrix dH dH ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

theorem isDensityMatrix_def {dH : Type*} [Fintype dH] (ρ : Matrix dH dH ℂ) :
    IsDensityMatrix ρ = (ρ.PosSemidef ∧ ρ.trace = 1) :=
  rfl

@[simp, grind =]
theorem isDensityMatrix_iff {dH : Type*} [Fintype dH] {ρ : Matrix dH dH ℂ} :
    IsDensityMatrix ρ ↔ ρ.PosSemidef ∧ ρ.trace = 1 :=
  Iff.rfl

/-- A complex matrix `W : Matrix dL dK ℂ` is an isometry if `Wᴴ * W = 1`. -/
def IsComplexIsometry {dK dL : Type*} [Fintype dL] [DecidableEq dK] (W : Matrix dL dK ℂ) : Prop :=
  Wᴴ * W = 1

theorem isComplexIsometry_def {dK dL : Type*} [Fintype dL] [DecidableEq dK]
    (W : Matrix dL dK ℂ) :
    IsComplexIsometry W = (Wᴴ * W = 1) :=
  rfl

@[simp, grind =]
theorem isComplexIsometry_iff {dK dL : Type*} [Fintype dL] [DecidableEq dK]
    {W : Matrix dL dK ℂ} :
    IsComplexIsometry W ↔ Wᴴ * W = 1 :=
  Iff.rfl

/-- The identity matrix is a complex isometry. -/
theorem isComplexIsometry_one {dK : Type*} [Fintype dK] [DecidableEq dK] :
    IsComplexIsometry (1 : Matrix dK dK ℂ) := by
  simp [IsComplexIsometry]

/-- Every unitary matrix is a complex isometry. -/
theorem isComplexIsometry_of_mem_unitaryGroup {dK : Type*} [Fintype dK] [DecidableEq dK]
    {U : Matrix dK dK ℂ} (hU : U ∈ Matrix.unitaryGroup dK ℂ) :
    IsComplexIsometry U :=
  Matrix.mem_unitaryGroup_iff'.mp hU

/-- The product of two complex isometries is a complex isometry. -/
theorem isComplexIsometry_mul {dK dL dM : Type*} [Fintype dL] [Fintype dM]
    [DecidableEq dK] [DecidableEq dL]
    {W₁ : Matrix dM dL ℂ} {W₂ : Matrix dL dK ℂ}
    (h₁ : IsComplexIsometry W₁) (h₂ : IsComplexIsometry W₂) :
    IsComplexIsometry (W₁ * W₂) := by
  rw [isComplexIsometry_iff, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc W₁ᴴ W₁ W₂, h₁, Matrix.one_mul, h₂]

private lemma conjTranspose_kronecker_eq {m n p q : Type*}
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

/-- The Kronecker product of two complex isometries is a complex isometry. -/
theorem isComplexIsometry_kronecker {dK₁ dL₁ dK₂ dL₂ : Type*}
    [Fintype dL₁] [Fintype dL₂] [DecidableEq dK₁] [DecidableEq dK₂]
    {W₁ : Matrix dL₁ dK₁ ℂ} {W₂ : Matrix dL₂ dK₂ ℂ}
    (h₁ : IsComplexIsometry W₁) (h₂ : IsComplexIsometry W₂) :
    IsComplexIsometry (W₁ ⊗ₖ W₂) := by
  rw [isComplexIsometry_iff, conjTranspose_kronecker_eq, ← Matrix.mul_kronecker_mul, h₁, h₂,
    Matrix.one_kronecker_one]

end BasicDefs

/-! ### Matrix state-dependent inner product and seminorm -/

section MatrixStateSeminorm

variable {dH dK : Type*} [Fintype dH] [Fintype dK]

/-- The state-weighted inner product `⟨A, B⟩_ρ = Tr(Aᴴ B ρ)` of two linear operators represented
as matrices `A, B : Matrix dK dH ℂ` with respect to a state matrix `ρ : Matrix dH dH ℂ`. -/
def stateInner (ρ : Matrix dH dH ℂ) (A B : Matrix dK dH ℂ) : ℂ :=
  (Aᴴ * B * ρ).trace

theorem stateInner_def (ρ : Matrix dH dH ℂ) (A B : Matrix dK dH ℂ) :
    stateInner ρ A B = (Aᴴ * B * ρ).trace :=
  rfl

/-- The squared state-dependent seminorm `‖T‖_ρ^2 = Re Tr(Tᴴ T ρ)` of an operator
`T : Matrix dK dH ℂ` with respect to a state matrix `ρ : Matrix dH dH ℂ`. -/
def stateSeminormSq (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ) : ℝ :=
  (Tᴴ * T * ρ).trace.re

theorem stateSeminormSq_def (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ) :
    stateSeminormSq ρ T = (Tᴴ * T * ρ).trace.re :=
  rfl

/-- The state-dependent seminorm `‖T‖_ρ = √(Re Tr(Tᴴ T ρ))` of an operator `T : Matrix dK dH ℂ`
with respect to a state matrix `ρ : Matrix dH dH ℂ`. -/
noncomputable def stateSeminorm (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ) : ℝ :=
  Real.sqrt (stateSeminormSq ρ T)

theorem stateSeminorm_def (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ) :
    stateSeminorm ρ T = Real.sqrt (stateSeminormSq ρ T) :=
  rfl

private lemma trace_conjTranspose_mul_mul_eq (ρ : Matrix dH dH ℂ) (A B : Matrix dK dH ℂ) :
    (Aᴴ * B * ρ).trace = (B * ρ * Aᴴ).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

private lemma trace_mul_re_nonneg_of_posSemidef {A ρ : Matrix dH dH ℂ}
    (hA : A.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (A * ρ).trace.re := by
  classical
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same S).trace_nonneg).1

/-- For a positive semidefinite matrix `ρ`, the squared state-dependent seminorm is nonnegative. -/
theorem stateSeminormSq_nonneg {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef) (T : Matrix dK dH ℂ) :
    0 ≤ stateSeminormSq ρ T := by
  rw [stateSeminormSq, trace_conjTranspose_mul_mul_eq]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same T).trace_nonneg).1

/-- The state-dependent seminorm is always nonnegative. -/
theorem stateSeminorm_nonneg (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ) :
    0 ≤ stateSeminorm ρ T :=
  Real.sqrt_nonneg _

/-- For a positive semidefinite matrix `ρ`, the square of `stateSeminorm ρ T` is
`stateSeminormSq ρ T`. -/
@[simp, grind =]
theorem stateSeminorm_sq {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef) (T : Matrix dK dH ℂ) :
    stateSeminorm ρ T ^ 2 = stateSeminormSq ρ T :=
  Real.sq_sqrt (stateSeminormSq_nonneg hρ T)

@[simp, grind =]
theorem stateSeminormSq_zero (ρ : Matrix dH dH ℂ) :
    stateSeminormSq ρ (0 : Matrix dK dH ℂ) = 0 := by
  simp [stateSeminormSq]

@[simp, grind =]
theorem stateSeminorm_zero (ρ : Matrix dH dH ℂ) :
    stateSeminorm ρ (0 : Matrix dK dH ℂ) = 0 := by
  simp [stateSeminorm]

@[simp, grind =]
theorem stateSeminormSq_neg (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ) :
    stateSeminormSq ρ (-T) = stateSeminormSq ρ T := by
  simp [stateSeminormSq]

@[simp, grind =]
theorem stateSeminorm_neg (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ) :
    stateSeminorm ρ (-T) = stateSeminorm ρ T := by
  simp [stateSeminorm]

/-- Scaling an operator multiplies its squared state-dependent seminorm by `‖c‖^2`. -/
theorem stateSeminormSq_smul (ρ : Matrix dH dH ℂ) (c : ℂ) (T : Matrix dK dH ℂ) :
    stateSeminormSq ρ (c • T) = ‖c‖ ^ 2 * stateSeminormSq ρ T := by
  simp only [stateSeminormSq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    trace_smul, smul_eq_mul]
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.real_smul,
    Complex.smul_re, smul_eq_mul]

/-- Scaling an operator multiplies its state-dependent seminorm by `‖c‖`. -/
theorem stateSeminorm_smul (ρ : Matrix dH dH ℂ) (c : ℂ) (T : Matrix dK dH ℂ) :
    stateSeminorm ρ (c • T) = ‖c‖ * stateSeminorm ρ T := by
  rw [stateSeminorm, stateSeminormSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c), ← stateSeminorm]

/-- Conjugate symmetry of `stateInner` for a positive semidefinite matrix `ρ`. -/
theorem stateInner_conj_symm {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B : Matrix dK dH ℂ) :
    star (stateInner ρ A B) = stateInner ρ B A := by
  simp only [stateInner, ← trace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, hρ.isHermitian.eq]
  rw [Matrix.trace_mul_comm]

private lemma stateSeminormSq_add_real_smul {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B : Matrix dK dH ℂ) (t : ℝ) :
    stateSeminormSq ρ (A + (t : ℂ) • B) =
      stateSeminormSq ρ A + 2 * t * (stateInner ρ A B).re + t ^ 2 * stateSeminormSq ρ B := by
  have hba : (stateInner ρ B A).re = (stateInner ρ A B).re := by
    rw [← stateInner_conj_symm hρ A B, Complex.star_def, Complex.conj_re]
  have hmat :
      (A + (t : ℂ) • B)ᴴ * (A + (t : ℂ) • B) * ρ =
        Aᴴ * A * ρ + (t : ℂ) • (Aᴴ * B * ρ) + (t : ℂ) • (Bᴴ * A * ρ) +
          ((t : ℂ) * (t : ℂ)) • (Bᴴ * B * ρ) := by
    simp only [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    abel
  have htr := congrArg (fun M : Matrix dH dH ℂ ↦ M.trace.re) hmat
  simp only [trace_add, trace_smul, Complex.add_re, smul_eq_mul] at htr
  have hre1 : ((t : ℂ) * (Aᴴ * B * ρ).trace).re = t * (stateInner ρ A B).re := by
    rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul, stateInner_def]
  have hre2 : ((t : ℂ) * (Bᴴ * A * ρ).trace).re = t * (stateInner ρ A B).re := by
    rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul, ← stateInner_def, hba]
  have hre3 : (((t : ℂ) * (t : ℂ)) * (Bᴴ * B * ρ).trace).re = t ^ 2 * stateSeminormSq ρ B := by
    rw [← Complex.ofReal_mul, ← Complex.real_smul, Complex.smul_re, smul_eq_mul, ← sq,
      stateSeminormSq_def]
  rw [stateSeminormSq_def, htr, hre1, hre2, hre3, stateSeminormSq_def, stateSeminormSq_def]
  ring

/-- Cauchy–Schwarz inequality for the state-weighted inner product and seminorm. -/
theorem stateInner_re_le_stateSeminorm_mul {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B : Matrix dK dH ℂ) :
    (stateInner ρ A B).re ≤ stateSeminorm ρ A * stateSeminorm ρ B := by
  have hnonneg : ∀ t : ℝ, 0 ≤ stateSeminormSq ρ A + 2 * t * (stateInner ρ A B).re +
      t ^ 2 * stateSeminormSq ρ B := fun t ↦ by
    rw [← stateSeminormSq_add_real_smul hρ A B t]
    exact stateSeminormSq_nonneg hρ _
  have hB : 0 ≤ stateSeminormSq ρ B := stateSeminormSq_nonneg hρ B
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hlin : ∀ t : ℝ, 0 ≤ stateSeminormSq ρ A + 2 * t * (stateInner ρ A B).re := fun t ↦ by
      simpa [← hB0] using hnonneg t
    have hre0 : (stateInner ρ A B).re = 0 := by
      by_contra hne
      let t := -(stateSeminormSq ρ A + 1) / (2 * (stateInner ρ A B).re)
      have ht := hlin t
      have hmul : 2 * t * (stateInner ρ A B).re = -(stateSeminormSq ρ A + 1) := by
        dsimp [t]
        field_simp [hne]
      linarith
    rw [hre0]
    exact mul_nonneg (stateSeminorm_nonneg ρ A) (stateSeminorm_nonneg ρ B)
  · have hquad := hnonneg (-(stateInner ρ A B).re / stateSeminormSq ρ B)
    have hsq : (stateInner ρ A B).re ^ 2 ≤ stateSeminormSq ρ A * stateSeminormSq ρ B := by
      have hmul := mul_nonneg hquad hBpos.le
      have hsim : (stateSeminormSq ρ A +
          2 * (-(stateInner ρ A B).re / stateSeminormSq ρ B) * (stateInner ρ A B).re +
          (-(stateInner ρ A B).re / stateSeminormSq ρ B) ^ 2 * stateSeminormSq ρ B) *
            stateSeminormSq ρ B =
          stateSeminormSq ρ A * stateSeminormSq ρ B - (stateInner ρ A B).re ^ 2 := by
        field_simp [hBpos.ne']
        ring
      linarith
    calc
      (stateInner ρ A B).re ≤ |(stateInner ρ A B).re| := le_abs_self _
      _ = Real.sqrt ((stateInner ρ A B).re ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (stateSeminormSq ρ A * stateSeminormSq ρ B) := Real.sqrt_le_sqrt hsq
      _ = stateSeminorm ρ A * stateSeminorm ρ B := by
        rw [Real.sqrt_mul (stateSeminormSq_nonneg hρ A), stateSeminorm, stateSeminorm]

/-- Triangle inequality for the state-dependent seminorm `stateSeminorm ρ`. -/
theorem stateSeminorm_add_le {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B : Matrix dK dH ℂ) :
    stateSeminorm ρ (A + B) ≤ stateSeminorm ρ A + stateSeminorm ρ B := by
  have hexp : stateSeminormSq ρ (A + B) =
      stateSeminormSq ρ A + 2 * (stateInner ρ A B).re + stateSeminormSq ρ B := by
    simpa using stateSeminormSq_add_real_smul hρ A B 1
  have hcs := stateInner_re_le_stateSeminorm_mul hρ A B
  have hsq : stateSeminormSq ρ (A + B) ≤ (stateSeminorm ρ A + stateSeminorm ρ B) ^ 2 := by
    calc
      stateSeminormSq ρ (A + B)
        = stateSeminormSq ρ A + 2 * (stateInner ρ A B).re + stateSeminormSq ρ B := hexp
      _ ≤ stateSeminormSq ρ A + 2 * (stateSeminorm ρ A * stateSeminorm ρ B) +
            stateSeminormSq ρ B := by linarith
      _ = (stateSeminorm ρ A + stateSeminorm ρ B) ^ 2 := by
        rw [← stateSeminorm_sq hρ A, ← stateSeminorm_sq hρ B]
        ring
  rw [stateSeminorm]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (stateSeminorm_nonneg ρ A) (stateSeminorm_nonneg ρ B),
    hsq⟩

/-- Triangle inequality for differences under `stateSeminorm ρ`. -/
theorem stateSeminorm_sub_le {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B : Matrix dK dH ℂ) :
    stateSeminorm ρ (A - B) ≤ stateSeminorm ρ A + stateSeminorm ρ B := by
  simpa [sub_eq_add_neg] using stateSeminorm_add_le hρ A (-B)

/-- Parallelogram identity for the squared state-dependent seminorm. -/
theorem stateSeminormSq_add_add_sub (ρ : Matrix dH dH ℂ) (A B : Matrix dK dH ℂ) :
    stateSeminormSq ρ (A + B) + stateSeminormSq ρ (A - B) =
      2 * stateSeminormSq ρ A + 2 * stateSeminormSq ρ B := by
  have hmat :
      (A + B)ᴴ * (A + B) * ρ + (A - B)ᴴ * (A - B) * ρ =
        (Aᴴ * A * ρ + Aᴴ * A * ρ) + (Bᴴ * B * ρ + Bᴴ * B * ρ) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub]
    abel
  have htr := congrArg (fun M : Matrix dH dH ℂ ↦ M.trace.re) hmat
  simp only [trace_add, Complex.add_re] at htr
  rw [stateSeminormSq_def, stateSeminormSq_def, stateSeminormSq_def, stateSeminormSq_def]
  linarith

/-- Squared triangle inequality for two operators under `stateSeminormSq ρ`. -/
theorem stateSeminormSq_add_le {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B : Matrix dK dH ℂ) :
    stateSeminormSq ρ (A + B) ≤ 2 * stateSeminormSq ρ A + 2 * stateSeminormSq ρ B := by
  have h1 := stateSeminormSq_add_add_sub ρ A B
  have h2 := stateSeminormSq_nonneg hρ (A - B)
  linarith

/-- Squared triangle inequality for the difference of two operators under `stateSeminormSq ρ`. -/
theorem stateSeminormSq_sub_le {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B : Matrix dK dH ℂ) :
    stateSeminormSq ρ (A - B) ≤ 2 * stateSeminormSq ρ A + 2 * stateSeminormSq ρ B := by
  simpa [sub_eq_add_neg] using stateSeminormSq_add_le hρ A (-B)

/-- Three-term squared triangle inequality under `stateSeminormSq ρ`. -/
theorem stateSeminormSq_add_three_le {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (A B C : Matrix dK dH ℂ) :
    stateSeminormSq ρ (A + B + C) ≤
      3 * stateSeminormSq ρ A + 3 * stateSeminormSq ρ B + 3 * stateSeminormSq ρ C := by
  have hmat :
      (A + B + C)ᴴ * (A + B + C) * ρ + (A - B)ᴴ * (A - B) * ρ +
          (A - C)ᴴ * (A - C) * ρ + (B - C)ᴴ * (B - C) * ρ =
        (Aᴴ * A * ρ + Aᴴ * A * ρ + Aᴴ * A * ρ) +
          (Bᴴ * B * ρ + Bᴴ * B * ρ + Bᴴ * B * ρ) +
          (Cᴴ * C * ρ + Cᴴ * C * ρ + Cᴴ * C * ρ) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub]
    abel
  have htr := congrArg (fun M : Matrix dH dH ℂ ↦ M.trace.re) hmat
  simp only [trace_add, Complex.add_re] at htr
  have hAB := stateSeminormSq_nonneg hρ (A - B)
  have hAC := stateSeminormSq_nonneg hρ (A - C)
  have hBC := stateSeminormSq_nonneg hρ (B - C)
  simp only [stateSeminormSq_def] at *
  linarith

end MatrixStateSeminorm

/-! ### Left multiplication by isometries and contractions -/

section MatrixComposition

variable {dH dK dL : Type*} [Fintype dH] [Fintype dK] [Fintype dL] [DecidableEq dK]

/-- Left multiplication by an isometry `W` preserves `stateSeminormSq`. -/
theorem stateSeminormSq_isometry_mul (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ)
    {W : Matrix dL dK ℂ} (hW : IsComplexIsometry W) :
    stateSeminormSq ρ (W * T) = stateSeminormSq ρ T := by
  have hWT : (W * T)ᴴ * (W * T) = Tᴴ * T := by
    calc
      (W * T)ᴴ * (W * T) = Tᴴ * (Wᴴ * W) * T := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = Tᴴ * T := by rw [hW, Matrix.mul_one]
  rw [stateSeminormSq, hWT, stateSeminormSq]

/-- Left multiplication by an isometry `W` preserves `stateSeminorm`. -/
theorem stateSeminorm_isometry_mul (ρ : Matrix dH dH ℂ) (T : Matrix dK dH ℂ)
    {W : Matrix dL dK ℂ} (hW : IsComplexIsometry W) :
    stateSeminorm ρ (W * T) = stateSeminorm ρ T := by
  simp [stateSeminorm, stateSeminormSq_isometry_mul ρ T hW]

/-- Operator-norm bound for the squared state-dependent seminorm: if `Wᴴ * W ≤ c^2 • 1` in the
positive semidefinite order and `ρ` is positive semidefinite, then
`‖W T‖_ρ^2 ≤ c^2 ‖T‖_ρ^2`. -/
theorem stateSeminormSq_mul_le_of_posSemidef {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (T : Matrix dK dH ℂ) {W : Matrix dL dK ℂ} {c : ℝ}
    (hW : ((c ^ 2 : ℝ) • (1 : Matrix dK dK ℂ) - Wᴴ * W).PosSemidef) :
    stateSeminormSq ρ (W * T) ≤ c ^ 2 * stateSeminormSq ρ T := by
  have hpos : 0 ≤ ((Tᴴ * ((c ^ 2 : ℝ) • (1 : Matrix dK dK ℂ) - Wᴴ * W) * T) * ρ).trace.re :=
    trace_mul_re_nonneg_of_posSemidef (hW.conjTranspose_mul_mul_same T) hρ
  have hexp :
      ((Tᴴ * ((c ^ 2 : ℝ) • (1 : Matrix dK dK ℂ) - Wᴴ * W) * T) * ρ).trace.re =
        c ^ 2 * stateSeminormSq ρ T - stateSeminormSq ρ (W * T) := by
    have hmat :
        (Tᴴ * ((c ^ 2 : ℝ) • (1 : Matrix dK dK ℂ) - Wᴴ * W) * T) * ρ =
          (c ^ 2 : ℝ) • (Tᴴ * T * ρ) - (W * T)ᴴ * (W * T) * ρ := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        conjTranspose_mul, Matrix.mul_assoc]
    rw [hmat, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
      stateSeminormSq_def, stateSeminormSq_def]
  linarith

/-- Operator-norm bound for the state-dependent seminorm: if `0 ≤ c`, `Wᴴ * W ≤ c^2 • 1`, and
`ρ` is positive semidefinite, then `‖W T‖_ρ ≤ c ‖T‖_ρ`. -/
theorem stateSeminorm_mul_le_of_posSemidef {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (T : Matrix dK dH ℂ) {W : Matrix dL dK ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hW : ((c ^ 2 : ℝ) • (1 : Matrix dK dK ℂ) - Wᴴ * W).PosSemidef) :
    stateSeminorm ρ (W * T) ≤ c * stateSeminorm ρ T := by
  rw [stateSeminorm, stateSeminorm, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt (stateSeminormSq_mul_le_of_posSemidef hρ T hW)

/-- Contraction bound for the squared state-dependent seminorm: if `Wᴴ * W ≤ 1` in the positive
semidefinite order and `ρ` is positive semidefinite, then `‖W T‖_ρ^2 ≤ ‖T‖_ρ^2`. -/
theorem stateSeminormSq_contraction_mul {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (T : Matrix dK dH ℂ) {W : Matrix dL dK ℂ}
    (hW : ((1 : Matrix dK dK ℂ) - Wᴴ * W).PosSemidef) :
    stateSeminormSq ρ (W * T) ≤ stateSeminormSq ρ T := by
  simpa using stateSeminormSq_mul_le_of_posSemidef hρ T (c := 1) (by simpa using hW)

/-- Contraction bound for the state-dependent seminorm: if `Wᴴ * W ≤ 1` in the positive
semidefinite order and `ρ` is positive semidefinite, then `‖W T‖_ρ ≤ ‖T‖_ρ`. -/
theorem stateSeminorm_contraction_mul {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (T : Matrix dK dH ℂ) {W : Matrix dL dK ℂ}
    (hW : ((1 : Matrix dK dK ℂ) - Wᴴ * W).PosSemidef) :
    stateSeminorm ρ (W * T) ≤ stateSeminorm ρ T := by
  simpa using stateSeminorm_mul_le_of_posSemidef hρ T (c := 1) zero_le_one (by simpa using hW)

end MatrixComposition

/-! ### Reduced states and the purification identity -/

section ReducedStates

/-- The pure state matrix `|ψ⟩⟨ψ|` associated with a bipartite state vector
`ψ : EuclideanSpace ℂ (dA × dB)`. -/
def pureStateMatrix {dA dB : Type*} (ψ : EuclideanSpace ℂ (dA × dB)) :
    Matrix (dA × dB) (dA × dB) ℂ :=
  Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)

theorem pureStateMatrix_def {dA dB : Type*} (ψ : EuclideanSpace ℂ (dA × dB)) :
    pureStateMatrix ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) :=
  rfl

@[simp, grind =]
theorem pureStateMatrix_apply {dA dB : Type*} (ψ : EuclideanSpace ℂ (dA × dB)) (p q : dA × dB) :
    pureStateMatrix ψ p q = ψ.ofLp p * star (ψ.ofLp q) :=
  rfl

/-- The reduced state `ρ_A = Tr_B |ψ⟩⟨ψ|` on the first subsystem `dA`. -/
def reducedStateA {dA dB : Type*} [Fintype dB] (ψ : EuclideanSpace ℂ (dA × dB)) :
    Matrix dA dA ℂ :=
  Matrix.partialTraceRight (pureStateMatrix ψ)

theorem reducedStateA_def {dA dB : Type*} [Fintype dB] (ψ : EuclideanSpace ℂ (dA × dB)) :
    reducedStateA ψ = Matrix.partialTraceRight (pureStateMatrix ψ) :=
  rfl

/-- The reduced state `ρ_B = Tr_A |ψ⟩⟨ψ|` on the second subsystem `dB`. -/
def reducedStateB {dA dB : Type*} [Fintype dA] (ψ : EuclideanSpace ℂ (dA × dB)) :
    Matrix dB dB ℂ :=
  Matrix.partialTraceLeft (pureStateMatrix ψ)

theorem reducedStateB_def {dA dB : Type*} [Fintype dA] (ψ : EuclideanSpace ℂ (dA × dB)) :
    reducedStateB ψ = Matrix.partialTraceLeft (pureStateMatrix ψ) :=
  rfl

/-- The pure state matrix `|ψ⟩⟨ψ|` is positive semidefinite. -/
theorem posSemidef_pureStateMatrix {dA dB : Type*} [Finite dA] [Finite dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) :
    (pureStateMatrix ψ).PosSemidef := by
  let _ := ‹Finite dA›
  let _ := ‹Finite dB›
  exact Matrix.posSemidef_vecMulVec_self_star ψ.ofLp

/-- The reduced state `reducedStateA ψ` is positive semidefinite. -/
theorem posSemidef_reducedStateA {dA dB : Type*} [Finite dA] [Fintype dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) :
    (reducedStateA ψ).PosSemidef :=
  (posSemidef_pureStateMatrix ψ).partialTraceRight

/-- The reduced state `reducedStateB ψ` is positive semidefinite. -/
theorem posSemidef_reducedStateB {dA dB : Type*} [Fintype dA] [Finite dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) :
    (reducedStateB ψ).PosSemidef :=
  (posSemidef_pureStateMatrix ψ).partialTraceLeft

/-- The trace of `|ψ⟩⟨ψ|` is `‖ψ‖^2`. -/
theorem trace_pureStateMatrix {dA dB : Type*} [Fintype dA] [Fintype dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) :
    (pureStateMatrix ψ).trace = (‖ψ‖ : ℂ) ^ 2 := by
  have h : ⟪ψ, ψ⟫_ℂ = (‖ψ‖ : ℂ) ^ 2 := by
    simp
  rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.trace, Matrix.diag_apply, pureStateMatrix_apply, dotProduct, Pi.star_apply]

/-- For a unit bipartite vector `ψ`, `reducedStateA ψ` is a density matrix. -/
theorem isDensityMatrix_reducedStateA {dA dB : Type*} [Fintype dA] [Fintype dB]
    {ψ : EuclideanSpace ℂ (dA × dB)} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (reducedStateA ψ) := by
  refine ⟨posSemidef_reducedStateA ψ, ?_⟩
  rw [reducedStateA, Matrix.trace_partialTraceRight, trace_pureStateMatrix, hψ]
  norm_num

/-- For a unit bipartite vector `ψ`, `reducedStateB ψ` is a density matrix. -/
theorem isDensityMatrix_reducedStateB {dA dB : Type*} [Fintype dA] [Fintype dB]
    {ψ : EuclideanSpace ℂ (dA × dB)} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (reducedStateB ψ) := by
  refine ⟨posSemidef_reducedStateB ψ, ?_⟩
  rw [reducedStateB, Matrix.trace_partialTraceLeft, trace_pureStateMatrix, hψ]
  norm_num

private lemma stateSeminormSq_vecMulVec {dH dK : Type*} [Fintype dH] [Fintype dK]
    [DecidableEq dH]
    (ψ : EuclideanSpace ℂ dH) (M : Matrix dK dH ℂ) :
    stateSeminormSq (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)) M =
      ‖Matrix.toEuclideanLin M ψ‖ ^ 2 := by
  have hnorm :
      ‖Matrix.toEuclideanLin M ψ‖ ^ 2 =
        (⟪Matrix.toEuclideanLin M ψ, Matrix.toEuclideanLin M ψ⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hnorm, stateSeminormSq]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
  calc
    ∑ i : dH, ∑ j : dH, (∑ k : dK, star (M k i) * M k j) * (ψ.ofLp j * star (ψ.ofLp i))
      = ∑ i : dH, ∑ k : dK, ∑ j : dH,
          star (M k i) * M k j * (ψ.ofLp j * star (ψ.ofLp i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      trans (∑ j : dH, ∑ k : dK, star (M k i) * M k j * (ψ.ofLp j * star (ψ.ofLp i)))
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
      · exact Finset.sum_comm
    _ = ∑ k : dK, ∑ j : dH, ∑ i : dH,
          M k j * ψ.ofLp j * (star (M k i) * star (ψ.ofLp i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k : dK, (∑ j : dH, M k j * ψ.ofLp j) * ∑ i : dH, star (M k i) * star (ψ.ofLp i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]

/-- Purification identity for the first subsystem:
`‖X‖_{ρ_A}^2 = ‖(X ⊗ I) ψ‖^2`. -/
theorem stateSeminormSq_reducedStateA {dA dB dK : Type*} [Fintype dA] [Fintype dB] [Fintype dK]
    [DecidableEq dA] [DecidableEq dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) (X : Matrix dK dA ℂ) :
    stateSeminormSq (reducedStateA ψ) X =
      ‖Matrix.toEuclideanLin (X ⊗ₖ (1 : Matrix dB dB ℂ)) ψ‖ ^ 2 := by
  rw [← stateSeminormSq_vecMulVec ψ (X ⊗ₖ (1 : Matrix dB dB ℂ)), stateSeminormSq,
    stateSeminormSq, reducedStateA, ← Matrix.partialTraceRight_kronecker_one_mul,
    Matrix.trace_partialTraceRight]
  have hkron :
      (X ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ * (X ⊗ₖ (1 : Matrix dB dB ℂ)) =
        (Xᴴ * X) ⊗ₖ (1 : Matrix dB dB ℂ) := by
    rw [conjTranspose_kronecker_eq, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
  rw [hkron, pureStateMatrix]

/-- Purification identity for the first subsystem:
`‖X‖_{ρ_A} = ‖(X ⊗ I) ψ‖`. -/
@[simp, grind =]
theorem stateSeminorm_reducedStateA {dA dB dK : Type*} [Fintype dA] [Fintype dB] [Fintype dK]
    [DecidableEq dA] [DecidableEq dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) (X : Matrix dK dA ℂ) :
    stateSeminorm (reducedStateA ψ) X =
      ‖Matrix.toEuclideanLin (X ⊗ₖ (1 : Matrix dB dB ℂ)) ψ‖ := by
  rw [stateSeminorm, stateSeminormSq_reducedStateA, Real.sqrt_sq (norm_nonneg _)]

/-- Purification identity for the second subsystem:
`‖Y‖_{ρ_B}^2 = ‖(I ⊗ Y) ψ‖^2`. -/
theorem stateSeminormSq_reducedStateB {dA dB dK : Type*} [Fintype dA] [Fintype dB] [Fintype dK]
    [DecidableEq dA] [DecidableEq dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) (Y : Matrix dK dB ℂ) :
    stateSeminormSq (reducedStateB ψ) Y =
      ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ Y) ψ‖ ^ 2 := by
  rw [← stateSeminormSq_vecMulVec ψ ((1 : Matrix dA dA ℂ) ⊗ₖ Y), stateSeminormSq,
    stateSeminormSq, reducedStateB, ← Matrix.partialTraceLeft_one_kronecker_mul,
    Matrix.trace_partialTraceLeft]
  have hkron :
      ((1 : Matrix dA dA ℂ) ⊗ₖ Y)ᴴ * ((1 : Matrix dA dA ℂ) ⊗ₖ Y) =
        (1 : Matrix dA dA ℂ) ⊗ₖ (Yᴴ * Y) := by
    rw [conjTranspose_kronecker_eq, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
  rw [hkron, pureStateMatrix]

/-- Purification identity for the second subsystem:
`‖Y‖_{ρ_B} = ‖(I ⊗ Y) ψ‖`. -/
@[simp, grind =]
theorem stateSeminorm_reducedStateB {dA dB dK : Type*} [Fintype dA] [Fintype dB] [Fintype dK]
    [DecidableEq dA] [DecidableEq dB]
    (ψ : EuclideanSpace ℂ (dA × dB)) (Y : Matrix dK dB ℂ) :
    stateSeminorm (reducedStateB ψ) Y =
      ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ Y) ψ‖ := by
  rw [stateSeminorm, stateSeminormSq_reducedStateB, Real.sqrt_sq (norm_nonneg _)]

end ReducedStates

/-! ### Uniform sphere average of state-dependent seminorms -/

section SphereAverage

variable {dH dK : Type*} [Fintype dH] [Fintype dK]

private lemma stateSeminormSq_real_linear_combination {n : ℕ} (ρ : Matrix dH dH ℂ)
    (T : Fin n → Matrix dK dH ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    stateSeminormSq ρ (∑ i : Fin n, (x i : ℂ) • T i) =
      ∑ i : Fin n, ∑ j : Fin n,
        (x i * x j) * ((T i)ᴴ * T j * ρ).trace.re := by
  have hmat :
      (∑ i : Fin n, (x i : ℂ) • T i)ᴴ * (∑ j : Fin n, (x j : ℂ) • T j) * ρ =
        ∑ i : Fin n, ∑ j : Fin n, ((x i * x j : ℝ) : ℂ) • ((T i)ᴴ * T j * ρ) := by
    simp only [conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum,
      smul_smul, Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (x j : ℂ) (x i : ℂ)]
  rw [stateSeminormSq_def, hmat]
  simp only [trace_sum, trace_smul, Complex.re_sum, ← Complex.real_smul, Complex.smul_re,
    smul_eq_mul]

/-- Uniform sphere averaging identity for state-dependent seminorms:
`𝔼_{x ∼ σ_n} ‖∑_{i=1}^n x_i T_i‖_ρ^2 = (1 / n) ∑_{i=1}^n ‖T_i‖_ρ^2`. -/
theorem stateSeminormSq_sphere_average {n : ℕ} (ρ : Matrix dH dH ℂ)
    (T : Fin n → Matrix dK dH ℂ) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        stateSeminormSq ρ (∑ i : Fin n, ((x : EuclideanSpace ℝ (Fin n)) i : ℂ) • T i)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      (1 / (n : ℝ)) * ∑ i : Fin n, stateSeminormSq ρ (T i) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ⟪e i, x⟫_ℝ = x i := by
    simp [e, EuclideanSpace.inner_single_left]
  have hint (i j : Fin n) :
      Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) *
          ((T i)ᴴ * T j * ρ).trace.re) μ := by
    have h1 := (TauCeti.Probability.memLp_coe_uniformSphereMeasure
      (E := EuclideanSpace ℝ (Fin n)) 2).const_inner (𝕜 := ℝ) (e i)
    have h2 := (TauCeti.Probability.memLp_coe_uniformSphereMeasure
      (E := EuclideanSpace ℝ (Fin n)) 2).const_inner (𝕜 := ℝ) (e j)
    have hprod : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) μ :=
      (h1.integrable_mul h2).congr (ae_of_all _ fun x ↦ by simp [he])
    exact hprod.mul_const (((T i)ᴴ * T j * ρ).trace.re)
  have hmom (i j : Fin n) :
      (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j ∂μ) =
        (if i = j then (1 : ℝ) else 0) / (n : ℝ) := by
    have h := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure (e i) (e j)
    simpa [μ, e, he, finrank_euclideanSpace_fin] using h
  calc
    (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        stateSeminormSq ρ (∑ i : Fin n, ((x : EuclideanSpace ℝ (Fin n)) i : ℂ) • T i) ∂μ)
      = ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∑ i : Fin n, ∑ j : Fin n,
            ((x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j) *
              ((T i)ᴴ * T j * ρ).trace.re ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact stateSeminormSq_real_linear_combination ρ T (x : EuclideanSpace ℝ (Fin n))
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (x : EuclideanSpace ℝ (Fin n)) i * (x : EuclideanSpace ℝ (Fin n)) j ∂μ) *
            ((T i)ᴴ * T j * ρ).trace.re := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, stateSeminormSq ρ (T i) := by
      simp_rw [hmom]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [stateSeminormSq, div_eq_inv_mul]
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim

end SphereAverage

/-! ### General Hilbert-space operator state-dependent seminorms -/

section OpStateSeminorm

variable {dH : Type*} [Fintype dH] [DecidableEq dH]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The state-weighted inner product `⟨S, T⟩_ρ = Tr(S† T ρ)` for bounded linear operators
`S, T : ℋ → K` from a finite-dimensional Hilbert space `ℋ = EuclideanSpace ℂ dH` into an
arbitrary complex inner product space `K`. -/
noncomputable def opStateInner (ρ : Matrix dH dH ℂ) (S T : EuclideanSpace ℂ dH →L[ℂ] K) : ℂ :=
  ∑ i : dH,
    ⟪S (EuclideanSpace.single i (1 : ℂ)),
      T (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ

theorem opStateInner_def (ρ : Matrix dH dH ℂ) (S T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateInner ρ S T =
      ∑ i : dH,
        ⟪S (EuclideanSpace.single i (1 : ℂ)),
          T (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ :=
  rfl

/-- The squared state-dependent seminorm `‖T‖_ρ^2 = Re Tr(T† T ρ)` for a bounded linear operator
`T : EuclideanSpace ℂ dH →L[ℂ] K` into an arbitrary complex inner product space `K`. -/
noncomputable def opStateSeminormSq (ρ : Matrix dH dH ℂ)
    (T : EuclideanSpace ℂ dH →L[ℂ] K) : ℝ :=
  (∑ i : dH,
    ⟪T (EuclideanSpace.single i (1 : ℂ)),
      T (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ).re

theorem opStateSeminormSq_def (ρ : Matrix dH dH ℂ) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ T =
      (∑ i : dH,
        ⟪T (EuclideanSpace.single i (1 : ℂ)),
          T (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ).re :=
  rfl

/-- The squared operator state-dependent seminorm is the real part of `opStateInner ρ T T`. -/
theorem opStateSeminormSq_eq_opStateInner_re (ρ : Matrix dH dH ℂ)
    (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ T = (opStateInner ρ T T).re :=
  rfl

/-- The state-dependent seminorm `‖T‖_ρ = √(‖T‖_ρ^2)` for a bounded linear operator
`T : EuclideanSpace ℂ dH →L[ℂ] K` into an arbitrary complex inner product space `K`. -/
noncomputable def opStateSeminorm (ρ : Matrix dH dH ℂ)
    (T : EuclideanSpace ℂ dH →L[ℂ] K) : ℝ :=
  Real.sqrt (opStateSeminormSq ρ T)

theorem opStateSeminorm_def (ρ : Matrix dH dH ℂ) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminorm ρ T = Real.sqrt (opStateSeminormSq ρ T) :=
  rfl

@[simp, grind =]
theorem opStateSeminormSq_zero (ρ : Matrix dH dH ℂ) :
    opStateSeminormSq ρ (0 : EuclideanSpace ℂ dH →L[ℂ] K) = 0 := by
  simp [opStateSeminormSq]

@[simp, grind =]
theorem opStateSeminorm_zero (ρ : Matrix dH dH ℂ) :
    opStateSeminorm ρ (0 : EuclideanSpace ℂ dH →L[ℂ] K) = 0 := by
  simp [opStateSeminorm]

@[simp, grind =]
theorem opStateSeminormSq_neg (ρ : Matrix dH dH ℂ) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ (-T) = opStateSeminormSq ρ T := by
  simp [opStateSeminormSq]

@[simp, grind =]
theorem opStateSeminorm_neg (ρ : Matrix dH dH ℂ) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminorm ρ (-T) = opStateSeminorm ρ T := by
  simp [opStateSeminorm]

/-- Scaling an operator multiplies `opStateSeminormSq` by `‖c‖^2`. -/
theorem opStateSeminormSq_smul (ρ : Matrix dH dH ℂ) (c : ℂ)
    (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ (c • T) = ‖c‖ ^ 2 * opStateSeminormSq ρ T := by
  simp only [opStateSeminormSq, FunLike.coe_smul, Pi.smul_apply, inner_smul_left,
    inner_smul_right, ← mul_assoc, ← Finset.mul_sum]
  rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]

/-- Scaling an operator multiplies `opStateSeminorm` by `‖c‖`. -/
theorem opStateSeminorm_smul (ρ : Matrix dH dH ℂ) (c : ℂ)
    (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminorm ρ (c • T) = ‖c‖ * opStateSeminorm ρ T := by
  rw [opStateSeminorm, opStateSeminormSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c), ← opStateSeminorm]

private lemma toEuclideanLin_single_ofLp {dK : Type*}
    (M : Matrix dK dH ℂ) (i : dH) (k : dK) :
    (Matrix.toEuclideanLin M (EuclideanSpace.single i (1 : ℂ))).ofLp k = M k i := by
  simp [Matrix.toLpLin_apply, PiLp.ofLp_single]

/-- On finite-dimensional operators represented by matrices, `opStateInner` agrees with
`stateInner`. -/
theorem opStateInner_toEuclideanLin {dK : Type*} [Fintype dK]
    (ρ : Matrix dH dH ℂ) (A B : Matrix dK dH ℂ) :
    opStateInner ρ (Matrix.toEuclideanLin A).toContinuousLinearMap
        (Matrix.toEuclideanLin B).toContinuousLinearMap =
      stateInner ρ A B := by
  have hB (i : dH) (k : dK) :
      (Matrix.toEuclideanLin B (Matrix.toEuclideanLin ρ
        (EuclideanSpace.single i (1 : ℂ)))).ofLp k =
        ∑ j : dH, B k j * ρ j i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.ofLp_single]
  simp only [opStateInner, stateInner, LinearMap.coe_toContinuousLinearMap',
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum :
      (∑ k : dK,
          (Matrix.toEuclideanLin B (Matrix.toEuclideanLin ρ
            (EuclideanSpace.single i (1 : ℂ)))).ofLp k *
            star ((Matrix.toEuclideanLin A (EuclideanSpace.single i (1 : ℂ))).ofLp k)) =
        ∑ k : dK, (∑ j : dH, B k j * ρ j i) * star (A k i) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hB i k, toEuclideanLin_single_ofLp A i k]
  rw [hsum]
  calc
    ∑ k : dK, (∑ j : dH, B k j * ρ j i) * star (A k i)
      = ∑ k : dK, ∑ j : dH, star (A k i) * B k j * ρ j i := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : dH, (∑ k : dK, star (A k i) * B k j) * ρ j i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]

/-- On finite-dimensional operators represented by matrices, `opStateSeminormSq` agrees with
`stateSeminormSq`. -/
@[simp, grind =]
theorem opStateSeminormSq_toEuclideanLin {dK : Type*} [Fintype dK]
    (ρ : Matrix dH dH ℂ) (M : Matrix dK dH ℂ) :
    opStateSeminormSq ρ (Matrix.toEuclideanLin M).toContinuousLinearMap = stateSeminormSq ρ M := by
  rw [opStateSeminormSq_eq_opStateInner_re, opStateInner_toEuclideanLin, stateInner_def,
    stateSeminormSq_def]

/-- On finite-dimensional operators represented by matrices, `opStateSeminorm` agrees with
`stateSeminorm`. -/
@[simp, grind =]
theorem opStateSeminorm_toEuclideanLin {dK : Type*} [Fintype dK]
    (ρ : Matrix dH dH ℂ) (M : Matrix dK dH ℂ) :
    opStateSeminorm ρ (Matrix.toEuclideanLin M).toContinuousLinearMap = stateSeminorm ρ M := by
  rw [opStateSeminorm, opStateSeminormSq_toEuclideanLin, stateSeminorm]

/-- When `ρ = Sᴴ * S`, `opStateSeminormSq ρ T` equals the squared Hilbert–Schmidt norm
`∑ k, ‖T (Sᴴ e_k)‖^2`. -/
theorem opStateSeminormSq_eq_sum_norm_sq_of_eq_conjTranspose_mul
    {ρ S : Matrix dH dH ℂ} (hρS : ρ = Sᴴ * S) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ T =
      ∑ k : dH, ‖T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ)))‖ ^ 2 := by
  have hcol : ∀ (M : Matrix dH dH ℂ) (j : dH),
      Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℂ)) =
        ∑ i : dH, M i j • EuclideanSpace.single i (1 : ℂ) := by
    intro M j
    ext r
    simp [toEuclideanLin_single_ofLp, PiLp.ofLp_single, Pi.single_apply]
  have hinner :
      (∑ k : dH,
          ⟪T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ))),
            T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ)))⟫_ℂ) =
        ∑ i : dH,
          ⟪T (EuclideanSpace.single i (1 : ℂ)),
            T (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ := by
    calc
      ∑ k : dH,
          ⟪T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ))),
            T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ)))⟫_ℂ
        = ∑ k : dH, ∑ i : dH, ∑ j : dH,
            star (Sᴴ i k) * Sᴴ j k *
              ⟪T (EuclideanSpace.single i (1 : ℂ)), T (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hcol Sᴴ k, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.star_def, mul_assoc]
      _ = ∑ i : dH, ∑ j : dH, (∑ k : dH, Sᴴ j k * S k i) *
            ⟪T (EuclideanSpace.single i (1 : ℂ)), T (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.conjTranspose_apply, star_star]
        ring
      _ = ∑ i : dH,
            ⟪T (EuclideanSpace.single i (1 : ℂ)),
              T (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcol ρ i, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, inner_smul_right, hρS, Matrix.mul_apply]
  rw [opStateSeminormSq_def, ← hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- For a positive semidefinite matrix `ρ`, `opStateSeminormSq ρ T` is nonnegative. -/
theorem opStateSeminormSq_nonneg {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    0 ≤ opStateSeminormSq ρ T := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [star_eq_conjTranspose] at hS
  rw [opStateSeminormSq_eq_sum_norm_sq_of_eq_conjTranspose_mul hS]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- The operator state-dependent seminorm is always nonnegative. -/
theorem opStateSeminorm_nonneg (ρ : Matrix dH dH ℂ) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    0 ≤ opStateSeminorm ρ T :=
  Real.sqrt_nonneg _

/-- For a positive semidefinite matrix `ρ`, the square of `opStateSeminorm ρ T` is
`opStateSeminormSq ρ T`. -/
@[simp, grind =]
theorem opStateSeminorm_sq {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminorm ρ T ^ 2 = opStateSeminormSq ρ T :=
  Real.sq_sqrt (opStateSeminormSq_nonneg hρ T)

/-- Post-composition with a linear isometry `W : K →ₗᵢ[ℂ] L` preserves `opStateSeminormSq`. -/
@[simp, grind =]
theorem opStateSeminormSq_comp_isometry {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (ρ : Matrix dH dH ℂ)
    (W : K →ₗᵢ[ℂ] L) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ (W.toContinuousLinearMap.comp T) = opStateSeminormSq ρ T := by
  simp only [opStateSeminormSq, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, W.inner_map_map]

/-- Post-composition with a linear isometry `W : K →ₗᵢ[ℂ] L` preserves `opStateSeminorm`. -/
@[simp, grind =]
theorem opStateSeminorm_comp_isometry {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (ρ : Matrix dH dH ℂ)
    (W : K →ₗᵢ[ℂ] L) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminorm ρ (W.toContinuousLinearMap.comp T) = opStateSeminorm ρ T := by
  simp [opStateSeminorm]

/-- Operator-norm bound for `opStateSeminormSq`: for a positive semidefinite matrix `ρ` and any
bounded linear operator `W : K →L[ℂ] L`, `‖W ∘ T‖_ρ^2 ≤ ‖W‖^2 ‖T‖_ρ^2`. -/
theorem opStateSeminormSq_comp_le_opNorm {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (W : K →L[ℂ] L) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ (W.comp T) ≤ ‖W‖ ^ 2 * opStateSeminormSq ρ T := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [star_eq_conjTranspose] at hS
  rw [opStateSeminormSq_eq_sum_norm_sq_of_eq_conjTranspose_mul hS (W.comp T),
    opStateSeminormSq_eq_sum_norm_sq_of_eq_conjTranspose_mul hS T, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc
    ‖W (T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ))))‖ ^ 2
      ≤ (‖W‖ * ‖T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ)))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm _) 2
    _ = ‖W‖ ^ 2 * ‖T (Matrix.toEuclideanLin Sᴴ (EuclideanSpace.single k (1 : ℂ)))‖ ^ 2 :=
      mul_pow _ _ _

/-- Operator-norm bound for `opStateSeminorm`: for a positive semidefinite matrix `ρ` and any
bounded linear operator `W : K →L[ℂ] L`, `‖W ∘ T‖_ρ ≤ ‖W‖ ‖T‖_ρ`. -/
theorem opStateSeminorm_comp_le_opNorm {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    (W : K →L[ℂ] L) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminorm ρ (W.comp T) ≤ ‖W‖ * opStateSeminorm ρ T := by
  rw [opStateSeminorm, opStateSeminorm, ← Real.sqrt_sq (norm_nonneg W),
    ← Real.sqrt_mul (sq_nonneg ‖W‖)]
  exact Real.sqrt_le_sqrt (opStateSeminormSq_comp_le_opNorm hρ W T)

/-- Contraction bound for `opStateSeminormSq`: for a positive semidefinite matrix `ρ` and any
contraction `W : K →L[ℂ] L` (`‖W‖ ≤ 1`), `‖W ∘ T‖_ρ^2 ≤ ‖T‖_ρ^2`. -/
theorem opStateSeminormSq_comp_contraction {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    {W : K →L[ℂ] L} (hW : ‖W‖ ≤ 1) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminormSq ρ (W.comp T) ≤ opStateSeminormSq ρ T := by
  calc
    opStateSeminormSq ρ (W.comp T) ≤ ‖W‖ ^ 2 * opStateSeminormSq ρ T :=
      opStateSeminormSq_comp_le_opNorm hρ W T
    _ ≤ 1 ^ 2 * opStateSeminormSq ρ T := by
      gcongr
      exact opStateSeminormSq_nonneg hρ T
    _ = opStateSeminormSq ρ T := by ring

/-- Contraction bound for `opStateSeminorm`: for a positive semidefinite matrix `ρ` and any
contraction `W : K →L[ℂ] L` (`‖W‖ ≤ 1`), `‖W ∘ T‖_ρ ≤ ‖T‖_ρ`. -/
theorem opStateSeminorm_comp_contraction {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] {ρ : Matrix dH dH ℂ} (hρ : ρ.PosSemidef)
    {W : K →L[ℂ] L} (hW : ‖W‖ ≤ 1) (T : EuclideanSpace ℂ dH →L[ℂ] K) :
    opStateSeminorm ρ (W.comp T) ≤ opStateSeminorm ρ T := by
  rw [opStateSeminorm, opStateSeminorm]
  exact Real.sqrt_le_sqrt (opStateSeminormSq_comp_contraction hρ hW T)

end OpStateSeminorm

end Papers.arxiv_2610_06755
