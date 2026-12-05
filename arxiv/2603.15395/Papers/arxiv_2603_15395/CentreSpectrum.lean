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

public import Papers.arxiv_2603_15395.GhostGaussian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear ODE Generator and Spectral Regimes of the Coupled Ghost Centre

Under standard Lean axioms, this module formalizes the linear phase-space ODE representation and
exact spectral regime classification of the Gaussian packet centre dynamics `\eqref{centreequ}` for
the 2D coupled ghost oscillator (`PUBohmian.tex:276-281, 369-471, 545-585`, Section 3.1.1--3.1.4
and Section 4 degenerate Pais--Uhlenbeck point, `arXiv:2603.15395v1`).

## Main declarations

* `Papers.arxiv_2603_15395.centreHamMatrix`, `centrePairToFin4`, `fin4ToCentrePair`,
  `isGaussianCentreSol_iff_fin4_ode`, `centreSol_eq_exp_mulVec`,
  `exp_centreHamMatrix_isGaussianCentreSol`, `centreSol_unique`: $4 \times 4$ linear generator,
  matrix exponential solution, and uniqueness from initial conditions.
* `Papers.arxiv_2603_15395.centreCharDiscriminant`, `ghostGC`,
  `oscillatory_centre_sol_bounded`: global boundedness of every centre trajectory in the purely
  oscillatory ghost-stable regime.
* `Papers.arxiv_2603_15395.unstableSpiralAlpha`, `unstableSpiralBeta`,
  `centreHamMatrix_unstable_complex_eigenvector`, `unstable_spiral_exists`: complex-conjugate
  eigenvalue pair $\alpha \pm i\beta$ with $\alpha, \beta > 0$ and exponential spiral runaway.
* `Papers.arxiv_2603_15395.curvatureMismatch_ne_zero_of_det_nonneg`,
  `critical_kernel_vector_exists`, `critical_linear_runaway_exists`: non-cancellation of curvature
  mismatch for $\det C \ge 0$ and linear secular runaway at $\det C = 0$.
* `Papers.arxiv_2603_15395.centreCharDiscriminant_degenerate`, `degenerate_jordan_nilpotent`,
  `degenerate_secular_runaway_exists`: nilpotent $2 \times 2$ Jordan block and resonant secular
  runaway at the degenerate Pais--Uhlenbeck point $g = -(\nu^2 + \Omega)$.

## Source correspondence

`PUBohmian.tex`, Section 3.1 (`\eqref{centreequ}`, lines 276--281,
369--471) and Section 4 (lines 545--585, 617).

## Formalization notes

None for the centre ODE classification in this module.
-/

public section

namespace Papers.arxiv_2603_15395

open Real Complex
open scoped InnerProductSpace Matrix

section LinearODEGenerator

/-- Block-matrix linear generator $\begin{pmatrix} 0 & G \\ -C & 0 \end{pmatrix}$ of the
Gaussian centre ODE system `\eqref{centreequ}` on `Fin 4 → ℝ`. -/
def centreHamMatrix (G C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => G 0 0 | 0, 3 => G 0 1
    | 1, 2 => G 1 0 | 1, 3 => G 1 1
    | 2, 0 => -C 0 0 | 2, 1 => -C 0 1
    | 3, 0 => -C 1 0 | 3, 1 => -C 1 1
    | _, _ => 0

theorem centreHamMatrix_def (G C : Matrix (Fin 2) (Fin 2) ℝ) :
    centreHamMatrix G C = Matrix.of fun i j : Fin 4 ↦ match i, j with
      | 0, 2 => G 0 0 | 0, 3 => G 0 1
      | 1, 2 => G 1 0 | 1, 3 => G 1 1
      | 2, 0 => -C 0 0 | 2, 1 => -C 0 1
      | 3, 0 => -C 1 0 | 3, 1 => -C 1 1
      | _, _ => 0 := by rfl

@[simp]
theorem centreHamMatrix_apply (G C : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 4) :
    centreHamMatrix G C i j = match i, j with
      | 0, 2 => G 0 0 | 0, 3 => G 0 1
      | 1, 2 => G 1 0 | 1, 3 => G 1 1
      | 2, 0 => -C 0 0 | 2, 1 => -C 0 1
      | 3, 0 => -C 1 0 | 3, 1 => -C 1 1
      | _, _ => 0 := by rfl

/-- Pack a phase-space pair `(q, p)` in `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` into
`Fin 4 → ℝ`. -/
def centrePairToFin4 (q p : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  fun i ↦ match i with | 0 => q 0 | 1 => q 1 | 2 => p 0 | 3 => p 1

theorem centrePairToFin4_def (q p : EuclideanSpace ℝ (Fin 2)) :
    centrePairToFin4 q p =
      fun i : Fin 4 ↦ match i with | 0 => q 0 | 1 => q 1 | 2 => p 0 | 3 => p 1 := by rfl

@[simp]
theorem centrePairToFin4_apply (q p : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    centrePairToFin4 q p i = match i with | 0 => q 0 | 1 => q 1 | 2 => p 0 | 3 => p 1 := by rfl

/-- Unpack a phase-space vector `z : Fin 4 → ℝ` into
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fin4ToCentrePair (z : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then z 0 else z 1),
   (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then z 2 else z 3))

theorem fin4ToCentrePair_def (z : Fin 4 → ℝ) :
    fin4ToCentrePair z =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then z 0 else z 1),
       (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then z 2 else z 3)) := by rfl

@[simp]
theorem fin4ToCentrePair_fst_apply (z : Fin 4 → ℝ) (i : Fin 2) :
    (fin4ToCentrePair z).1 i = if i = 0 then z 0 else z 1 := by
  rw [fin4ToCentrePair_def]; simp

@[simp]
theorem fin4ToCentrePair_snd_apply (z : Fin 4 → ℝ) (i : Fin 2) :
    (fin4ToCentrePair z).2 i = if i = 0 then z 2 else z 3 := by
  rw [fin4ToCentrePair_def]; simp

@[simp]
theorem fin4ToCentrePair_centrePairToFin4 (q p : EuclideanSpace ℝ (Fin 2)) :
    fin4ToCentrePair (centrePairToFin4 q p) = (q, p) := by
  ext i <;> fin_cases i <;> simp

@[simp]
theorem centrePairToFin4_fin4ToCentrePair (z : Fin 4 → ℝ) :
    centrePairToFin4 (fin4ToCentrePair z).1 (fin4ToCentrePair z).2 = z := by
  ext i; fin_cases i <;> simp

private noncomputable def centrePhaseCLE :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Fin 4 → ℝ) where
  toFun qp := centrePairToFin4 qp.1 qp.2
  invFun z := fin4ToCentrePair z
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv qp := fin4ToCentrePair_centrePairToFin4 qp.1 qp.2
  right_inv z := centrePairToFin4_fin4ToCentrePair z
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

private lemma centrePhaseCLE_apply (qp : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    centrePhaseCLE qp = centrePairToFin4 qp.1 qp.2 := rfl

private lemma centrePhaseCLE_symm_apply (z : Fin 4 → ℝ) :
    centrePhaseCLE.symm z = fin4ToCentrePair z := rfl

theorem centreHamMatrix_mulVec_centrePairToFin4 (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    centreHamMatrix G C *ᵥ centrePairToFin4 q p =
      centrePairToFin4 (Matrix.toEuclideanCLM (𝕜 := ℝ) G p)
        (-Matrix.toEuclideanCLM (𝕜 := ℝ) C q) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    ring

/-- Equivalence between `IsGaussianCentreSol` on `EuclideanSpace ℝ (Fin 2)` and the linear ODE
$\dot z = M_{\mathrm{centre}} z$ on `Fin 4 → ℝ`. -/
theorem isGaussianCentreSol_iff_fin4_ode {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsGaussianCentreSol G C qc pc ↔
      ∀ t, HasDerivAt (fun τ ↦ centrePairToFin4 (qc τ) (pc τ))
        (centreHamMatrix G C *ᵥ centrePairToFin4 (qc t) (pc t)) t := by
  rw [isGaussianCentreSol_iff]
  constructor
  · intro h t
    have hprod := (h t).1.prodMk (h t).2
    have hcomp := centrePhaseCLE.hasFDerivAt.comp_hasDerivAt t hprod
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, centrePhaseCLE_apply,
      centreHamMatrix_mulVec_centrePairToFin4] using hcomp
  · intro h t
    have hinv := centrePhaseCLE.symm.hasFDerivAt.comp_hasDerivAt t (h t)
    have hinv' : HasDerivAt (fun τ ↦ (qc τ, pc τ))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) G (pc t), -Matrix.toEuclideanCLM (𝕜 := ℝ) C (qc t)) t := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, centrePhaseCLE_symm_apply,
        fin4ToCentrePair_centrePairToFin4, centreHamMatrix_mulVec_centrePairToFin4] using hinv
    exact ⟨(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hinv',
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t hinv'⟩

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_matrix_mulVec {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {A' : Matrix (Fin 4) (Fin 4) ℝ} {z : ℝ → (Fin 4 → ℝ)} {z' : Fin 4 → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun τ ↦ A τ *ᵥ z τ) (A' *ᵥ z t + A t *ᵥ z') t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin 4, A τ i j * z τ j)
      (∑ j : Fin 4, (A' i j * z t j + A t i j * z' j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    let e : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun M ↦ by
          rw [one_mul]
          exact Matrix.norm_apply_le_linfty_opNorm M i j
    have hAij : HasDerivAt (fun τ ↦ A τ i j) (A' i j) t :=
      e.hasFDerivAt.comp_hasDerivAt t hA
    have hzj : HasDerivAt (fun τ ↦ z τ j) (z' j) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
        t hz
    exact hAij.mul hzj
  refine hsum.congr_deriv ?_
  rw [← Finset.sum_add_distrib]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_smul_mulVec (M : Matrix (Fin 4) (Fin 4) ℝ)
    (z₀ : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M) *ᵥ z₀)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ z₀)) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M)) (M * NormedSpace.exp (t • M)) t :=
    hasDerivAt_exp_smul_const' M t
  refine (hasDerivAt_matrix_mulVec hexp (hasDerivAt_const t z₀)).congr_deriv ?_
  simp [Matrix.mulVec_mulVec]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_neg_smul_mulVec (M : Matrix (Fin 4) (Fin 4) ℝ)
    {z : ℝ → (Fin 4 → ℝ)} {z' : Fin 4 → ℝ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (-τ • M) *ᵥ z τ)
      ((NormedSpace.exp (-t • M) * (-M)) *ᵥ z t + NormedSpace.exp (-t • M) *ᵥ z') t := by
  have hfn : (fun τ : ℝ ↦ NormedSpace.exp (-τ • M) *ᵥ z τ) =
      (fun τ : ℝ ↦ NormedSpace.exp (τ • (-M)) *ᵥ z τ) := by
    funext τ; rw [smul_neg, neg_smul]
  have hpt : -t • M = t • (-M) := by rw [smul_neg, neg_smul]
  rw [hfn, hpt]
  exact hasDerivAt_matrix_mulVec (hasDerivAt_exp_smul_const (-M) t) hz

/-- Closed-form matrix-exponential solution to the centre ODEs `\eqref{centreequ}` from any
initial data `(q₀, p₀)`. -/
theorem exp_centreHamMatrix_isGaussianCentreSol (G C : Matrix (Fin 2) (Fin 2) ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 2)) :
    let z : ℝ → (Fin 4 → ℝ) :=
      fun t ↦ NormedSpace.exp (t • centreHamMatrix G C) *ᵥ centrePairToFin4 q₀ p₀
    let qc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (fin4ToCentrePair (z t)).1
    let pc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (fin4ToCentrePair (z t)).2
    IsGaussianCentreSol G C qc pc ∧ qc 0 = q₀ ∧ pc 0 = p₀ := by
  intro z qc pc
  have hz_eq : ∀ τ, centrePairToFin4 (qc τ) (pc τ) = z τ :=
    fun τ ↦ centrePairToFin4_fin4ToCentrePair (z τ)
  have hode : ∀ t, HasDerivAt (fun τ ↦ centrePairToFin4 (qc τ) (pc τ))
      (centreHamMatrix G C *ᵥ centrePairToFin4 (qc t) (pc t)) t := by
    intro t
    simp only [hz_eq]
    exact hasDerivAt_exp_smul_mulVec (centreHamMatrix G C) (centrePairToFin4 q₀ p₀) t
  have hz0 : z 0 = centrePairToFin4 q₀ p₀ := by
    simp [z, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hpair0 : (qc 0, pc 0) = (q₀, p₀) := by
    change fin4ToCentrePair (z 0) = (q₀, p₀)
    rw [hz0, fin4ToCentrePair_centrePairToFin4]
  exact ⟨isGaussianCentreSol_iff_fin4_ode.mpr hode, congrArg Prod.fst hpair0,
    congrArg Prod.snd hpair0⟩

/-- Every solution of `IsGaussianCentreSol G C qc pc` equals the matrix exponential flow
$\exp(t M_{\mathrm{centre}}) z(0)$. -/
theorem centreSol_eq_exp_mulVec {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} (hsol : IsGaussianCentreSol G C qc pc) (t : ℝ) :
    centrePairToFin4 (qc t) (pc t) =
      NormedSpace.exp (t • centreHamMatrix G C) *ᵥ centrePairToFin4 (qc 0) (pc 0) := by
  let M := centreHamMatrix G C
  let z : ℝ → (Fin 4 → ℝ) := fun τ ↦ centrePairToFin4 (qc τ) (pc τ)
  let y : ℝ → (Fin 4 → ℝ) := fun τ ↦ NormedSpace.exp (-τ • M) *ᵥ z τ
  have hz : ∀ τ, HasDerivAt z (M *ᵥ z τ) τ := isGaussianCentreSol_iff_fin4_ode.mp hsol
  have hy_deriv : ∀ τ, HasDerivAt y 0 τ := fun τ ↦ by
    refine (hasDerivAt_exp_neg_smul_mulVec M (hz τ)).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, mul_neg, neg_add_cancel, Matrix.zero_mulVec]
  have hy_const : y t = y 0 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hy_deriv τ).differentiableAt)
      (fun τ ↦ (hy_deriv τ).deriv) t 0
  have hy0 : y 0 = z 0 := by simp [y, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hcomm : Commute (t • M) (-t • M) := ((Commute.refl M).smul_left t).smul_right (-t)
  have hexp_inv : NormedSpace.exp (t • M) * NormedSpace.exp (-t • M) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • M) (-t • M) hcomm]
    have hzero : t • M + (-t • M) = 0 := by rw [neg_smul, add_neg_cancel]
    rw [hzero, NormedSpace.exp_zero]
  calc z t = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ z t := (Matrix.one_mulVec (z t)).symm
    _ = (NormedSpace.exp (t • M) * NormedSpace.exp (-t • M)) *ᵥ z t := by rw [hexp_inv]
    _ = NormedSpace.exp (t • M) *ᵥ y t := by rw [Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (t • M) *ᵥ z 0 := by rw [hy_const, hy0]

/-- Uniqueness of solutions to the linear centre ODEs `\eqref{centreequ}`: two solutions agreeing
at `t = 0` are identically equal. -/
theorem centreSol_unique {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {qc₁ pc₁ qc₂ pc₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h1 : IsGaussianCentreSol G C qc₁ pc₁) (h2 : IsGaussianCentreSol G C qc₂ pc₂)
    (hq0 : qc₁ 0 = qc₂ 0) (hp0 : pc₁ 0 = pc₂ 0) :
    qc₁ = qc₂ ∧ pc₁ = pc₂ := by
  have hpair : ∀ t, (qc₁ t, pc₁ t) = (qc₂ t, pc₂ t) := fun t ↦ by
    have hz1 := centreSol_eq_exp_mulVec h1 t
    have hz2 := centreSol_eq_exp_mulVec h2 t
    rw [hq0, hp0, ← hz2] at hz1
    simpa only [fin4ToCentrePair_centrePairToFin4] using congrArg fin4ToCentrePair hz1
  exact ⟨funext fun t ↦ congrArg Prod.fst (hpair t),
    funext fun t ↦ congrArg Prod.snd (hpair t)⟩

end LinearODEGenerator

section CharacteristicDiscriminantAndOscillatory

/-- Characteristic discriminant $\Delta_{\mathrm{char}} = (\nu^2 + \Omega)^2 - g^2$ of the
coupled ghost centre matrix $G C$. -/
def centreCharDiscriminant (ν Ω g : ℝ) : ℝ := (ν ^ 2 + Ω) ^ 2 - g ^ 2

theorem centreCharDiscriminant_def (ν Ω g : ℝ) :
    centreCharDiscriminant ν Ω g = (ν ^ 2 + Ω) ^ 2 - g ^ 2 := by rfl

@[simp]
theorem centreCharDiscriminant_apply (ν Ω g : ℝ) :
    centreCharDiscriminant ν Ω g = (ν ^ 2 + Ω) ^ 2 - g ^ 2 := by rfl

/-- Product matrix $G C$ appearing in the second-order centre ODE $\ddot q_c = -G C q_c$. -/
def ghostGC (ν Ω g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ghostKineticMatrix * ghostCurvatureMatrix ν Ω g

theorem ghostGC_def (ν Ω g : ℝ) :
    ghostGC ν Ω g = ghostKineticMatrix * ghostCurvatureMatrix ν Ω g := by rfl

@[simp]
theorem ghostGC_apply (ν Ω g : ℝ) (i j : Fin 2) :
    ghostGC ν Ω g i j = (ghostKineticMatrix * ghostCurvatureMatrix ν Ω g) i j := by rfl

private lemma ghostKineticMatrix_sq : ghostKineticMatrix * ghostKineticMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma toEuclideanCLM_mul_apply (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B) v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) := by
  ext i
  simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma toEuclideanCLM_ghostKineticMatrix_involutive (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix v) = v := by
  rw [← toEuclideanCLM_mul_apply, ghostKineticMatrix_sq, map_one]; rfl

private lemma isGaussianCentreSol_add {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {q₁ p₁ q₂ p₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h1 : IsGaussianCentreSol G C q₁ p₁) (h2 : IsGaussianCentreSol G C q₂ p₂) :
    IsGaussianCentreSol G C (fun t ↦ q₁ t + q₂ t) (fun t ↦ p₁ t + p₂ t) := by
  rw [isGaussianCentreSol_iff] at h1 h2 ⊢
  intro t
  refine ⟨?_, ?_⟩
  · refine ((h1 t).1.fun_add (h2 t).1).congr_deriv ?_; simp [map_add]
  · refine ((h1 t).2.fun_add (h2 t).2).congr_deriv ?_; simp [map_add]; abel

private lemma isGaussianCentreSol_smul {G C : Matrix (Fin 2) (Fin 2) ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin 2)} (c : ℝ) (h : IsGaussianCentreSol G C q p) :
    IsGaussianCentreSol G C (fun t ↦ c • q t) (fun t ↦ c • p t) := by
  rw [isGaussianCentreSol_iff] at h ⊢
  intro t
  refine ⟨?_, ?_⟩
  · refine ((h t).1.const_smul c).congr_deriv ?_; simp [map_smul]
  · refine ((h t).2.const_smul c).congr_deriv ?_; simp [map_smul]

private lemma isGaussianCentreSol_cosine_mode {G C : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G * G = 1) {lam : ℝ} (hlam : 0 < lam) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v = lam • v) :
    let ω := √lam
    IsGaussianCentreSol G C
      (fun t ↦ Real.cos (ω * t) • v)
      (fun t ↦ (-(ω * Real.sin (ω * t))) • Matrix.toEuclideanCLM (𝕜 := ℝ) G v) := by
  intro ω
  have hωsq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  have hGGv : Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) G v) = v := by
    rw [← toEuclideanCLM_mul_apply, hG, map_one]; rfl
  have hCv : Matrix.toEuclideanCLM (𝕜 := ℝ) C v = lam • Matrix.toEuclideanCLM (𝕜 := ℝ) G v := by
    calc Matrix.toEuclideanCLM (𝕜 := ℝ) C v
        = Matrix.toEuclideanCLM (𝕜 := ℝ) ((G * G) * C) v := by rw [hG, Matrix.one_mul]
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v) := by
          rw [mul_assoc, toEuclideanCLM_mul_apply]
      _ = lam • Matrix.toEuclideanCLM (𝕜 := ℝ) G v := by rw [hv, map_smul]
  rw [isGaussianCentreSol_iff]
  intro t
  have hmul : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨?_, ?_⟩
  · have hcos := (Real.hasDerivAt_cos (ω * t)).comp t hmul
    refine (hcos.smul_const v).congr_deriv ?_
    simp only [map_smul, hGGv]
    congr 1; ring
  · have hsin := ((Real.hasDerivAt_sin (ω * t)).comp t hmul).const_mul ω |>.fun_neg
    refine (hsin.smul_const (Matrix.toEuclideanCLM (𝕜 := ℝ) G v)).congr_deriv ?_
    simp only [map_smul, hCv, smul_smul]
    rw [neg_smul]
    congr 1; rw [← hωsq]; ring

private lemma isGaussianCentreSol_sine_mode {G C : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G * G = 1) {lam : ℝ} (hlam : 0 < lam) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v = lam • v) :
    let ω := √lam
    IsGaussianCentreSol G C
      (fun t ↦ Real.sin (ω * t) • v)
      (fun t ↦ (ω * Real.cos (ω * t)) • Matrix.toEuclideanCLM (𝕜 := ℝ) G v) := by
  intro ω
  have hωsq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  have hGGv : Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) G v) = v := by
    rw [← toEuclideanCLM_mul_apply, hG, map_one]; rfl
  have hCv : Matrix.toEuclideanCLM (𝕜 := ℝ) C v = lam • Matrix.toEuclideanCLM (𝕜 := ℝ) G v := by
    calc Matrix.toEuclideanCLM (𝕜 := ℝ) C v
        = Matrix.toEuclideanCLM (𝕜 := ℝ) ((G * G) * C) v := by rw [hG, Matrix.one_mul]
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) G (Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v) := by
          rw [mul_assoc, toEuclideanCLM_mul_apply]
      _ = lam • Matrix.toEuclideanCLM (𝕜 := ℝ) G v := by rw [hv, map_smul]
  rw [isGaussianCentreSol_iff]
  intro t
  have hmul : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨?_, ?_⟩
  · have hsin := (Real.hasDerivAt_sin (ω * t)).comp t hmul
    refine (hsin.smul_const v).congr_deriv ?_
    simp only [map_smul, hGGv]
    congr 1; ring
  · have hcos := ((Real.hasDerivAt_cos (ω * t)).comp t hmul).const_mul ω
    refine (hcos.smul_const (Matrix.toEuclideanCLM (𝕜 := ℝ) G v)).congr_deriv ?_
    simp only [map_smul, hCv, smul_smul]
    rw [← neg_smul]
    congr 1; rw [← hωsq]; ring

private lemma norm_smul_trig_le (c s a : ℝ) (hs : |s| ≤ 1) (ha : 0 ≤ a)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖c • (a * s) • v‖ ≤ |c| * (a * ‖v‖) := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  gcongr
  exact mul_le_of_le_one_right ha hs

private lemma cramer_two_fst (a b c e q0 q1 : ℝ) (hd : a * e - b * c ≠ 0) :
    ((e * q0 - c * q1) / (a * e - b * c)) * a + ((-b * q0 + a * q1) / (a * e - b * c)) * c =
      q0 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
  ring

private lemma cramer_two_snd (a b c e q0 q1 : ℝ) (hd : a * e - b * c ≠ 0) :
    ((e * q0 - c * q1) / (a * e - b * c)) * b + ((-b * q0 + a * q1) / (a * e - b * c)) * e =
      q1 := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
  ring

private lemma oscillatory_bounded_of_eigenbasis {G C : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G * G = 1) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hv₁ : Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v₁ = lam₁ • v₁)
    (hv₂ : Matrix.toEuclideanCLM (𝕜 := ℝ) (G * C) v₂ = lam₂ • v₂)
    (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0)
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)} (hsol : IsGaussianCentreSol G C qc pc) :
    ∃ M : ℝ, ∀ t : ℝ, ‖qc t‖ ≤ M ∧ ‖pc t‖ ≤ M := by
  let ω₁ := √lam₁
  let ω₂ := √lam₂
  have hω₁ : 0 < ω₁ := Real.sqrt_pos.mpr hlam₁
  have hω₂ : 0 < ω₂ := Real.sqrt_pos.mpr hlam₂
  let d := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hd : d ≠ 0 := hdet
  let q₀ := qc 0
  let p₀ := pc 0
  let w₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) G p₀
  let c₁ := (v₂ 1 * q₀ 0 - v₂ 0 * q₀ 1) / d
  let c₂ := (-v₁ 1 * q₀ 0 + v₁ 0 * q₀ 1) / d
  let d₁ := (v₂ 1 * w₀ 0 - v₂ 0 * w₀ 1) / (ω₁ * d)
  let d₂ := (-v₁ 1 * w₀ 0 + v₁ 0 * w₀ 1) / (ω₂ * d)
  let g₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) G v₁
  let g₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) G v₂
  let q₁c := fun t ↦ Real.cos (ω₁ * t) • v₁
  let p₁c := fun t ↦ (-(ω₁ * Real.sin (ω₁ * t))) • g₁
  let q₁s := fun t ↦ Real.sin (ω₁ * t) • v₁
  let p₁s := fun t ↦ (ω₁ * Real.cos (ω₁ * t)) • g₁
  let q₂c := fun t ↦ Real.cos (ω₂ * t) • v₂
  let p₂c := fun t ↦ (-(ω₂ * Real.sin (ω₂ * t))) • g₂
  let q₂s := fun t ↦ Real.sin (ω₂ * t) • v₂
  let p₂s := fun t ↦ (ω₂ * Real.cos (ω₂ * t)) • g₂
  let qtilde := fun t ↦ c₁ • q₁c t + d₁ • q₁s t + (c₂ • q₂c t + d₂ • q₂s t)
  let ptilde := fun t ↦ c₁ • p₁c t + d₁ • p₁s t + (c₂ • p₂c t + d₂ • p₂s t)
  have htilde : IsGaussianCentreSol G C qtilde ptilde :=
    isGaussianCentreSol_add
      (isGaussianCentreSol_add
        (isGaussianCentreSol_smul c₁ (isGaussianCentreSol_cosine_mode hG hlam₁ hv₁))
        (isGaussianCentreSol_smul d₁ (isGaussianCentreSol_sine_mode hG hlam₁ hv₁)))
      (isGaussianCentreSol_add
        (isGaussianCentreSol_smul c₂ (isGaussianCentreSol_cosine_mode hG hlam₂ hv₂))
        (isGaussianCentreSol_smul d₂ (isGaussianCentreSol_sine_mode hG hlam₂ hv₂)))
  have hq0 : qtilde 0 = qc 0 := by
    ext i
    simp only [qtilde, q₁c, q₁s, q₂c, q₂s, mul_zero, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, smul_zero, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · exact cramer_two_fst (v₁ 0) (v₁ 1) (v₂ 0) (v₂ 1) (qc 0 0) (qc 0 1) hd
    · exact cramer_two_snd (v₁ 0) (v₁ 1) (v₂ 0) (v₂ 1) (qc 0 0) (qc 0 1) hd
  have hw0 : (d₁ * ω₁) • v₁ + (d₂ * ω₂) • v₂ = w₀ := by
    have hd1 : d₁ * ω₁ = (v₂ 1 * w₀ 0 - v₂ 0 * w₀ 1) / d := by
      dsimp [d₁]; field_simp [hω₁.ne', hd]
    have hd2 : d₂ * ω₂ = (-v₁ 1 * w₀ 0 + v₁ 0 * w₀ 1) / d := by
      dsimp [d₂]; field_simp [hω₂.ne', hd]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hd1, hd2]
    fin_cases i
    · exact cramer_two_fst (v₁ 0) (v₁ 1) (v₂ 0) (v₂ 1) (w₀ 0) (w₀ 1) hd
    · exact cramer_two_snd (v₁ 0) (v₁ 1) (v₂ 0) (v₂ 1) (w₀ 0) (w₀ 1) hd
  have hp0 : ptilde 0 = pc 0 := by
    have hGG : Matrix.toEuclideanCLM (𝕜 := ℝ) G w₀ = pc 0 := by
      dsimp [w₀, p₀]; rw [← toEuclideanCLM_mul_apply, hG, map_one]; rfl
    calc ptilde 0
        = d₁ • (ω₁ • g₁) + d₂ • (ω₂ • g₂) := by simp [ptilde, p₁c, p₁s, p₂c, p₂s]
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) G ((d₁ * ω₁) • v₁ + (d₂ * ω₂) • v₂) := by
          simp [g₁, g₂, map_add, map_smul, smul_smul]
      _ = pc 0 := by rw [hw0, hGG]
  obtain ⟨hq_eq, hp_eq⟩ := centreSol_unique htilde hsol hq0 hp0
  let bq := |c₁| * (1 * ‖v₁‖) + |d₁| * (1 * ‖v₁‖) + (|c₂| * (1 * ‖v₂‖) + |d₂| * (1 * ‖v₂‖))
  let bp := |c₁| * (ω₁ * ‖g₁‖) + |d₁| * (ω₁ * ‖g₁‖) + (|c₂| * (ω₂ * ‖g₂‖) + |d₂| * (ω₂ * ‖g₂‖))
  refine ⟨max bq bp, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [← hq_eq]
    have h1 : ‖c₁ • q₁c t‖ ≤ |c₁| * (1 * ‖v₁‖) := by
      simpa only [one_mul] using
        norm_smul_trig_le c₁ (Real.cos (ω₁ * t)) 1 (Real.abs_cos_le_one _) zero_le_one v₁
    have h2 : ‖d₁ • q₁s t‖ ≤ |d₁| * (1 * ‖v₁‖) := by
      simpa only [one_mul] using
        norm_smul_trig_le d₁ (Real.sin (ω₁ * t)) 1 (Real.abs_sin_le_one _) zero_le_one v₁
    have h3 : ‖c₂ • q₂c t‖ ≤ |c₂| * (1 * ‖v₂‖) := by
      simpa only [one_mul] using
        norm_smul_trig_le c₂ (Real.cos (ω₂ * t)) 1 (Real.abs_cos_le_one _) zero_le_one v₂
    have h4 : ‖d₂ • q₂s t‖ ≤ |d₂| * (1 * ‖v₂‖) := by
      simpa only [one_mul] using
        norm_smul_trig_le d₂ (Real.sin (ω₂ * t)) 1 (Real.abs_sin_le_one _) zero_le_one v₂
    calc ‖qtilde t‖
        ≤ ‖c₁ • q₁c t + d₁ • q₁s t‖ + ‖c₂ • q₂c t + d₂ • q₂s t‖ := norm_add_le _ _
      _ ≤ (‖c₁ • q₁c t‖ + ‖d₁ • q₁s t‖) + (‖c₂ • q₂c t‖ + ‖d₂ • q₂s t‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ bq := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
      _ ≤ max bq bp := le_max_left _ _
  · rw [← hp_eq]
    have h1 : ‖c₁ • p₁c t‖ ≤ |c₁| * (ω₁ * ‖g₁‖) := by
      simpa [p₁c, neg_smul, norm_neg] using
        norm_smul_trig_le c₁ (Real.sin (ω₁ * t)) ω₁ (Real.abs_sin_le_one _) hω₁.le g₁
    have h2 := norm_smul_trig_le d₁ (Real.cos (ω₁ * t)) ω₁ (Real.abs_cos_le_one _) hω₁.le g₁
    have h3 : ‖c₂ • p₂c t‖ ≤ |c₂| * (ω₂ * ‖g₂‖) := by
      simpa [p₂c, neg_smul, norm_neg] using
        norm_smul_trig_le c₂ (Real.sin (ω₂ * t)) ω₂ (Real.abs_sin_le_one _) hω₂.le g₂
    have h4 := norm_smul_trig_le d₂ (Real.cos (ω₂ * t)) ω₂ (Real.abs_cos_le_one _) hω₂.le g₂
    calc ‖ptilde t‖
        ≤ ‖c₁ • p₁c t + d₁ • p₁s t‖ + ‖c₂ • p₂c t + d₂ • p₂s t‖ := norm_add_le _ _
      _ ≤ (‖c₁ • p₁c t‖ + ‖d₁ • p₁s t‖) + (‖c₂ • p₂c t‖ + ‖d₂ • p₂s t‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ bp := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
      _ ≤ max bq bp := le_max_right _ _

/-- **Purely oscillatory regime (`PUBohmian.tex:383-423`):** when $\Delta_{\mathrm{char}} > 0$,
$\nu^2 - \Omega > 0$, and $g^2 - 4\nu^2\Omega > 0$, every solution `(qc, pc)` of the Gaussian
centre ODEs `\eqref{centreequ}` is globally bounded on `ℝ`. -/
theorem oscillatory_centre_sol_bounded {ν Ω g : ℝ}
    (hΔ : 0 < centreCharDiscriminant ν Ω g) (htr : 0 < ν ^ 2 - Ω)
    (hdet : 0 < g ^ 2 - 4 * ν ^ 2 * Ω)
    {qc pc : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc) :
    ∃ M : ℝ, ∀ t : ℝ, ‖qc t‖ ≤ M ∧ ‖pc t‖ ≤ M := by
  by_cases hg : g = 0
  · subst hg
    have hνΩ : ν ^ 2 * Ω < 0 := by linarith
    have hνpos : 0 < ν ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg ν) with h0 | hpos
      · rw [← h0, zero_mul] at hνΩ; linarith
      · exact hpos
    have hΩneg : Ω < 0 := by nlinarith
    let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let v₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have hv₁ : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostKineticMatrix * ghostCurvatureMatrix ν Ω 0) v₁ = (2 * ν ^ 2) • v₁ := by
      ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two,
        PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp [v₁]
    have hv₂ : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostKineticMatrix * ghostCurvatureMatrix ν Ω 0) v₂ = (-2 * Ω) • v₂ := by
      ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two,
        PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [v₂]
      · simp [v₂]
    have hdv : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by simp [v₁, v₂]
    exact oscillatory_bounded_of_eigenbasis ghostKineticMatrix_sq (by linarith) (by linarith)
      hv₁ hv₂ hdv hsol
  · let Δ := centreCharDiscriminant ν Ω g
    let s := √Δ
    have hs : 0 < s := Real.sqrt_pos.mpr hΔ
    have hssq : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
    let μ₁ := (ν ^ 2 - Ω) + s
    let μ₂ := (ν ^ 2 - Ω) - s
    have hμ₁ : 0 < μ₁ := by linarith
    have hprod : μ₁ * μ₂ = g ^ 2 - 4 * ν ^ 2 * Ω := by
      dsimp [μ₁, μ₂]; nlinarith [hssq, show Δ = (ν ^ 2 + Ω) ^ 2 - g ^ 2 from rfl]
    have hμ₂ : 0 < μ₂ := pos_of_mul_pos_right (by linarith) hμ₁.le
    have hpoly₁ : μ₁ ^ 2 - 2 * (ν ^ 2 - Ω) * μ₁ + (g ^ 2 - 4 * ν ^ 2 * Ω) = 0 := by
      dsimp [μ₁]; nlinarith [hssq, show Δ = (ν ^ 2 + Ω) ^ 2 - g ^ 2 from rfl]
    have hpoly₂ : μ₂ ^ 2 - 2 * (ν ^ 2 - Ω) * μ₂ + (g ^ 2 - 4 * ν ^ 2 * Ω) = 0 := by
      dsimp [μ₂]; nlinarith [hssq, show Δ = (ν ^ 2 + Ω) ^ 2 - g ^ 2 from rfl]
    let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g, μ₁ - 2 * ν ^ 2]
    let v₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g, μ₂ - 2 * ν ^ 2]
    have hv₁ : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostKineticMatrix * ghostCurvatureMatrix ν Ω g) v₁ = μ₁ • v₁ := by
      ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two,
        PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [v₁]; ring
      · simp [v₁]; linarith [hpoly₁]
    have hv₂ : Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ghostKineticMatrix * ghostCurvatureMatrix ν Ω g) v₂ = μ₂ • v₂ := by
      ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply, Fin.sum_univ_two,
        PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · simp [v₂]; ring
      · simp [v₂]; linarith [hpoly₂]
    have hdv : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
      have hcalc : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = -2 * g * s := by
        simp [v₁, v₂, μ₁, μ₂]; ring
      rw [hcalc]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hg) hs.ne'
    exact oscillatory_bounded_of_eigenbasis ghostKineticMatrix_sq hμ₁ hμ₂ hv₁ hv₂ hdv hsol

end CharacteristicDiscriminantAndOscillatory

section UnstableSpiralRegime

/-- Positive real growth rate $\alpha > 0$ of the unstable spiral eigenvalues $\alpha \pm i\beta$
when $\Delta_{\mathrm{char}} < 0$. -/
noncomputable def unstableSpiralAlpha (ν Ω g : ℝ) : ℝ :=
  √((√(g ^ 2 - 4 * ν ^ 2 * Ω) - (ν ^ 2 - Ω)) / 2)

theorem unstableSpiralAlpha_def (ν Ω g : ℝ) :
    unstableSpiralAlpha ν Ω g = √((√(g ^ 2 - 4 * ν ^ 2 * Ω) - (ν ^ 2 - Ω)) / 2) := by rfl

@[simp]
theorem unstableSpiralAlpha_apply (ν Ω g : ℝ) :
    unstableSpiralAlpha ν Ω g = √((√(g ^ 2 - 4 * ν ^ 2 * Ω) - (ν ^ 2 - Ω)) / 2) := by rfl

/-- Positive imaginary frequency $\beta > 0$ of the unstable spiral eigenvalues
$\alpha \pm i\beta$ when $\Delta_{\mathrm{char}} < 0$. -/
noncomputable def unstableSpiralBeta (ν Ω g : ℝ) : ℝ :=
  √((√(g ^ 2 - 4 * ν ^ 2 * Ω) + (ν ^ 2 - Ω)) / 2)

theorem unstableSpiralBeta_def (ν Ω g : ℝ) :
    unstableSpiralBeta ν Ω g = √((√(g ^ 2 - 4 * ν ^ 2 * Ω) + (ν ^ 2 - Ω)) / 2) := by rfl

@[simp]
theorem unstableSpiralBeta_apply (ν Ω g : ℝ) :
    unstableSpiralBeta ν Ω g = √((√(g ^ 2 - 4 * ν ^ 2 * Ω) + (ν ^ 2 - Ω)) / 2) := by rfl

private lemma unstableSpiral_params {ν Ω g : ℝ} (hΔ : centreCharDiscriminant ν Ω g < 0) :
    let α := unstableSpiralAlpha ν Ω g
    let β := unstableSpiralBeta ν Ω g
    let δ := √(-centreCharDiscriminant ν Ω g)
    g ≠ 0 ∧ 0 < g ^ 2 - 4 * ν ^ 2 * Ω ∧ 0 < α ∧ 0 < β ∧ 0 < δ ∧
      α ^ 2 - β ^ 2 = -(ν ^ 2 - Ω) ∧ 2 * α * β = δ := by
  intro α β δ
  have hΔneg : (ν ^ 2 + Ω) ^ 2 < g ^ 2 := by rw [centreCharDiscriminant_apply] at hΔ; linarith
  have hg : g ≠ 0 := by intro h0; subst h0; linarith [sq_nonneg (ν ^ 2 + Ω)]
  have hδpos : 0 < δ := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  have hδsq : δ ^ 2 = -centreCharDiscriminant ν Ω g := Real.sq_sqrt (neg_pos.mpr hΔ).le
  have hr_eq : g ^ 2 - 4 * ν ^ 2 * Ω = (ν ^ 2 - Ω) ^ 2 + (-centreCharDiscriminant ν Ω g) := by
    rw [centreCharDiscriminant_apply]; ring
  have hr_pos : 0 < g ^ 2 - 4 * ν ^ 2 * Ω := by
    rw [hr_eq]; linarith [sq_nonneg (ν ^ 2 - Ω), neg_pos.mpr hΔ]
  let r := √(g ^ 2 - 4 * ν ^ 2 * Ω)
  have hrsq : r ^ 2 = g ^ 2 - 4 * ν ^ 2 * Ω := Real.sq_sqrt hr_pos.le
  have h_abs : |ν ^ 2 - Ω| < r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hsub_pos : 0 < r - (ν ^ 2 - Ω) := sub_pos.mpr ((le_abs_self _).trans_lt h_abs)
  have hadd_pos : 0 < r + (ν ^ 2 - Ω) := by linarith [(neg_le_abs (ν ^ 2 - Ω)).trans_lt h_abs]
  have hαpos : 0 < α := Real.sqrt_pos.mpr (half_pos hsub_pos)
  have hβpos : 0 < β := Real.sqrt_pos.mpr (half_pos hadd_pos)
  have hαsq : α ^ 2 = (r - (ν ^ 2 - Ω)) / 2 := Real.sq_sqrt (half_pos hsub_pos).le
  have hβsq : β ^ 2 = (r + (ν ^ 2 - Ω)) / 2 := Real.sq_sqrt (half_pos hadd_pos).le
  have hdiff : α ^ 2 - β ^ 2 = -(ν ^ 2 - Ω) := by rw [hαsq, hβsq]; ring
  have hprod_sq : (2 * α * β) ^ 2 = δ ^ 2 := by
    calc (2 * α * β) ^ 2 = 4 * α ^ 2 * β ^ 2 := by ring
      _ = r ^ 2 - (ν ^ 2 - Ω) ^ 2 := by rw [hαsq, hβsq]; ring
      _ = δ ^ 2 := by rw [hrsq, hr_eq, ← hδsq]; ring
  have hprod : 2 * α * β = δ := by
    rcases mul_eq_zero.mp (show (2 * α * β - δ) * (2 * α * β + δ) = 0 by linarith) with h | h
    · exact sub_eq_zero.mp h
    · exfalso; nlinarith [mul_pos hαpos hβpos, hδpos]
  exact ⟨hg, hr_pos, hαpos, hβpos, hδpos, hdiff, hprod⟩

/-- When $\Delta_{\mathrm{char}} < 0$, the complexified generator `centreHamMatrix` possesses
complex-conjugate eigenvalues $\alpha + i\beta$ and $\alpha - i\beta$ with $\alpha, \beta > 0$
(`PUBohmian.tex:444`). -/
theorem centreHamMatrix_unstable_complex_eigenvector {ν Ω g : ℝ}
    (hΔ : centreCharDiscriminant ν Ω g < 0) :
    let α := unstableSpiralAlpha ν Ω g
    let β := unstableSpiralBeta ν Ω g
    let M := (centreHamMatrix ghostKineticMatrix (ghostCurvatureMatrix ν Ω g)).map Complex.ofReal
    0 < α ∧ 0 < β ∧
      (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ M *ᵥ v = ((α : ℂ) + (β : ℂ) * Complex.I) • v) ∧
      (∃ w : Fin 4 → ℂ, w ≠ 0 ∧ M *ᵥ w = ((α : ℂ) - (β : ℂ) * Complex.I) • w) := by
  intro α β M
  obtain ⟨hg, _, hα, hβ, _, hdiff, hprod⟩ := unstableSpiral_params hΔ
  let δ := √(-centreCharDiscriminant ν Ω g)
  have hδsq : δ ^ 2 = g ^ 2 - (ν ^ 2 + Ω) ^ 2 := by
    rw [Real.sq_sqrt (neg_pos.mpr hΔ).le, centreCharDiscriminant_apply]; ring
  let lam : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
  let q₀ : Fin 2 → ℂ := ![((g : ℝ) : ℂ), -(((ν ^ 2 + Ω : ℝ) : ℂ) + (δ : ℂ) * Complex.I)]
  let v : Fin 4 → ℂ := ![q₀ 0, q₀ 1, lam * q₀ 0, -(lam * q₀ 1)]
  let w : Fin 4 → ℂ := ![q₀ 0, star (q₀ 1), star lam * q₀ 0, -(star lam * star (q₀ 1))]
  have hv0 : v ≠ 0 := fun h ↦ hg (by simpa [v, q₀] using congrFun h 0)
  have hw0 : w ≠ 0 := fun h ↦ hg (by simpa [w, q₀] using congrFun h 0)
  have hv_eig : M *ᵥ v = lam • v := by
    change α ^ 2 - β ^ 2 = -(ν ^ 2 - Ω) at hdiff
    change 2 * α * β = δ at hprod
    ext i
    fin_cases i
    · simp [M, v, q₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [M, v, q₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · apply Complex.ext
      · simp [M, v, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination -g * hdiff
      · simp [M, v, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination -g * hprod
    · apply Complex.ext
      · simp [M, v, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination -(ν ^ 2 + Ω) * hdiff + δ * hprod + hδsq
      · simp [M, v, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination -δ * hdiff - (ν ^ 2 + Ω) * hprod
  have hw_eig : M *ᵥ w = ((α : ℂ) - (β : ℂ) * Complex.I) • w := by
    change α ^ 2 - β ^ 2 = -(ν ^ 2 - Ω) at hdiff
    change 2 * α * β = δ at hprod
    have hlam_bar : star lam = (α : ℂ) - (β : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [lam]
    rw [← hlam_bar]
    ext i
    fin_cases i
    · simp [M, w, q₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [M, w, q₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · apply Complex.ext
      · simp [M, w, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination -g * hdiff
      · simp [M, w, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination g * hprod
    · apply Complex.ext
      · simp [M, w, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination -(ν ^ 2 + Ω) * hdiff + δ * hprod + hδsq
      · simp [M, w, q₀, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sq]
        linear_combination δ * hdiff + (ν ^ 2 + Ω) * hprod
  exact ⟨hα, hβ, ⟨v, hv0, hv_eig⟩, ⟨w, hw0, hw_eig⟩⟩

/-- **Unstable spiral regime (`PUBohmian.tex:443-448`):** when $\Delta_{\mathrm{char}} < 0$,
there exists a centre trajectory `(qc, pc)` spiraling outward exponentially at rate
$\alpha = \mathrm{Re}(\lambda) > 0$, so `‖qc t‖ → ∞` as `t → ∞`. -/
theorem unstable_spiral_exists {ν Ω g : ℝ} (hΔ : centreCharDiscriminant ν Ω g < 0) :
    ∃ (α β : ℝ) (qc pc : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < α ∧ 0 < β ∧
      IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc ∧
      (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c * Real.exp (α * t) ≤ ‖qc t‖) ∧
      Filter.Tendsto (fun t ↦ ‖qc t‖) Filter.atTop Filter.atTop := by
  obtain ⟨hg, _, hα, hβ, hδ, hdiff, hprod⟩ := unstableSpiral_params hΔ
  let α := unstableSpiralAlpha ν Ω g
  let β := unstableSpiralBeta ν Ω g
  let δ := √(-centreCharDiscriminant ν Ω g)
  have hδsq : δ ^ 2 = g ^ 2 - (ν ^ 2 + Ω) ^ 2 := by
    rw [Real.sq_sqrt (neg_pos.mpr hΔ).le, centreCharDiscriminant_apply]; ring
  let a := ν ^ 2 + Ω
  let q₀ : ℝ → ℝ := fun t ↦ Real.exp (α * t) * (g * Real.cos (β * t))
  let q₁ : ℝ → ℝ := fun t ↦ Real.exp (α * t) * (-a * Real.cos (β * t) + δ * Real.sin (β * t))
  let p₀ : ℝ → ℝ := fun t ↦ Real.exp (α * t) * (α * g * Real.cos (β * t) - β * g * Real.sin (β * t))
  let p₁ : ℝ → ℝ := fun t ↦ -Real.exp (α * t) *
    ((β * δ - α * a) * Real.cos (β * t) + (β * a + α * δ) * Real.sin (β * t))
  let qc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q₀ t, q₁ t]
  let pc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p₀ t, p₁ t]
  have h_ode : IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc := by
    rw [isGaussianCentreSol_iff]
    intro t
    have hαt : HasDerivAt (fun τ ↦ Real.exp (α * τ)) (α * Real.exp (α * t)) t :=
      (((hasDerivAt_id t).const_mul α).exp).congr_deriv (by simp [mul_comm])
    have hcos : HasDerivAt (fun τ ↦ Real.cos (β * τ)) (-Real.sin (β * t) * β) t :=
      (Real.hasDerivAt_cos (β * t)).comp t (by simpa using (hasDerivAt_id t).const_mul β)
    have hsin : HasDerivAt (fun τ ↦ Real.sin (β * τ)) (Real.cos (β * t) * β) t :=
      (Real.hasDerivAt_sin (β * t)).comp t (by simpa using (hasDerivAt_id t).const_mul β)
    have hq₀' : HasDerivAt q₀ (p₀ t) t := by
      refine (hαt.mul (hcos.const_mul g)).congr_deriv ?_; dsimp [p₀]; ring
    have hq₁' : HasDerivAt q₁ (-p₁ t) t := by
      refine (hαt.mul ((hcos.const_mul (-a)).fun_add (hsin.const_mul δ))).congr_deriv ?_
      dsimp [p₁]; ring
    have hp₀' : HasDerivAt p₀ (-(2 * ν ^ 2 * q₀ t + g * q₁ t)) t := by
      refine (hαt.mul ((hcos.const_mul (α * g)).fun_sub (hsin.const_mul (β * g)))).congr_deriv ?_
      have hc : α ^ 2 * g - β ^ 2 * g = -(2 * ν ^ 2 * g - g * a) := by
        dsimp [a]; linear_combination g * hdiff
      have hs : -(2 * α * β * g) = -(g * δ) := by linear_combination -g * hprod
      dsimp [q₀, q₁]
      linear_combination Real.exp (α * t) * Real.cos (β * t) * hc +
        Real.exp (α * t) * Real.sin (β * t) * hs
    have hp₁' : HasDerivAt p₁ (-(g * q₀ t + 2 * Ω * q₁ t)) t := by
      have hneg := hαt.fun_neg.mul
        ((hcos.const_mul (β * δ - α * a)).fun_add (hsin.const_mul (β * a + α * δ)))
      refine hneg.congr_deriv ?_
      have hc : -((α ^ 2 - β ^ 2) * (-a) + 2 * α * β * δ) = -(g ^ 2 - 2 * Ω * a) := by
        dsimp [a]; linear_combination a * hdiff - δ * hprod - hδsq
      have hs : -((α ^ 2 - β ^ 2) * δ + 2 * α * β * a) = -(2 * Ω * δ) := by
        dsimp [a]; linear_combination -δ * hdiff - a * hprod
      dsimp [q₀, q₁]
      linear_combination Real.exp (α * t) * Real.cos (β * t) * hc +
        Real.exp (α * t) * Real.sin (β * t) * hs
    have hcle : ∀ {f₀ f₁ : ℝ → ℝ} {d₀ d₁ : ℝ},
        HasDerivAt f₀ d₀ t → HasDerivAt f₁ d₁ t →
        HasDerivAt (fun τ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![f₀ τ, f₁ τ])
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![d₀, d₁]) t := by
      intro f₀ f₁ d₀ d₁ hf₀ hf₁
      have hpi : HasDerivAt (fun τ i ↦ (![f₀ τ, f₁ τ] : Fin 2 → ℝ) i)
          (![d₀, d₁] : Fin 2 → ℝ) t :=
        hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        t hpi
    refine ⟨?_, ?_⟩
    · refine (hcle hq₀' hq₁').congr_deriv ?_
      ext i; simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
      fin_cases i <;> simp [pc]
    · refine (hcle hp₀' hp₁').congr_deriv ?_
      ext i; simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, PiLp.neg_apply]
      fin_cases i
      · simp [qc]
      · simp [qc]
  have hnorm_sq : ∀ t : ℝ, (δ ^ 2 / 2) * (Real.exp (α * t)) ^ 2 ≤ ‖qc t‖ ^ 2 := by
    intro t
    have hnorm : ‖qc t‖ ^ 2 = (q₀ t) ^ 2 + (q₁ t) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [qc]
    rw [hnorm]
    let X := Real.cos (β * t)
    let Y := Real.sin (β * t)
    have hXY : X ^ 2 + Y ^ 2 = 1 := Real.cos_sq_add_sin_sq (β * t)
    let u₀ := g * X
    let u₁ := -a * X + δ * Y
    have hbound : g ^ 2 * δ ^ 2 ≤ 2 * g ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by
      have hid : (δ * u₀) ^ 2 + (a * u₀ + g * u₁) ^ 2 = g ^ 2 * δ ^ 2 := by
        have hcomb : a * u₀ + g * u₁ = g * δ * Y := by dsimp [u₀, u₁]; ring
        have hmul : δ * u₀ = g * δ * X := by dsimp [u₀]; ring
        rw [hmul, hcomb]; nlinarith [hXY]
      have hineq : (a * u₀ + g * u₁) ^ 2 ≤ 2 * a ^ 2 * u₀ ^ 2 + 2 * g ^ 2 * u₁ ^ 2 := by
        nlinarith [sq_nonneg (a * u₀ - g * u₁)]
      nlinarith [sq_nonneg u₀, hδsq]
    have hdiv : δ ^ 2 / 2 ≤ u₀ ^ 2 + u₁ ^ 2 := by
      have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
      nlinarith
    have hq_sq : (q₀ t) ^ 2 + (q₁ t) ^ 2 = (Real.exp (α * t)) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by
      dsimp [q₀, q₁, u₀, u₁, X, Y]; ring
    rw [hq_sq]
    nlinarith [sq_nonneg (Real.exp (α * t))]
  have hlower : ∀ t : ℝ, (δ / √2) * Real.exp (α * t) ≤ ‖qc t‖ := by
    intro t
    have hpos_lhs : 0 ≤ (δ / √2) * Real.exp (α * t) :=
      mul_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg 2)) (Real.exp_pos _).le
    rw [← Real.sqrt_sq hpos_lhs, ← Real.sqrt_sq (norm_nonneg (qc t))]
    apply Real.sqrt_le_sqrt
    calc ((δ / √2) * Real.exp (α * t)) ^ 2 = (δ ^ 2 / (√2) ^ 2) * (Real.exp (α * t)) ^ 2 := by ring
      _ = (δ ^ 2 / 2) * (Real.exp (α * t)) ^ 2 := by norm_num
      _ ≤ ‖qc t‖ ^ 2 := hnorm_sq t
  have hcpos : 0 < δ / √2 := div_pos hδ (Real.sqrt_pos.mpr two_pos)
  have htend : Filter.Tendsto (fun t ↦ ‖qc t‖) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hlower (Filter.Tendsto.const_mul_atTop hcpos
      (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hα)))
  exact ⟨α, β, qc, pc, hα, hβ, h_ode, ⟨δ / √2, hcpos, hlower⟩, htend⟩

end UnstableSpiralRegime

section CriticalRegime

/-- **Critical-point curvature mismatch obstruction (`PUBohmian.tex:450-471`):** if
$\det C \ge 0$ (including the critical boundary $\det C = 0$), then no invertible matrix $A$ can
cancel the classical curvature via $C = A G A$. -/
theorem curvatureMismatch_ne_zero_of_det_nonneg {ν Ω g : ℝ}
    (hC : 0 ≤ (ghostCurvatureMatrix ν Ω g).det)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    ghostCurvatureMatrix ν Ω g - A * ghostKineticMatrix * A ≠ 0 := by
  intro hΛ
  have hC_eq : ghostCurvatureMatrix ν Ω g = A * ghostKineticMatrix * A := sub_eq_zero.mp hΛ
  have hdet : (ghostCurvatureMatrix ν Ω g).det = -(A.det) ^ 2 := by
    rw [hC_eq, Matrix.det_mul, Matrix.det_mul, ghostKineticMatrix_det]; ring
  have hneg : (ghostCurvatureMatrix ν Ω g).det < 0 := by
    rw [hdet]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hA)
  linarith

/-- In particular, for any normalizable Gaussian packet (`A.PosDef`) at $\det C \ge 0$, the
curvature mismatch matrix $\Lambda = C - A G A$ is nonzero. -/
theorem curvatureMismatch_ne_zero_of_det_nonneg_of_posDef {ν Ω g : ℝ}
    (hC : 0 ≤ (ghostCurvatureMatrix ν Ω g).det)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    ghostCurvatureMatrix ν Ω g - A * ghostKineticMatrix * A ≠ 0 :=
  curvatureMismatch_ne_zero_of_det_nonneg hC hA.det_pos.ne'

/-- When $\det C = 0$, the curvature matrix $C$ has a nontrivial kernel vector. -/
theorem critical_kernel_vector_exists {ν Ω g : ℝ}
    (hdet : (ghostCurvatureMatrix ν Ω g).det = 0) :
    ∃ v₀ : EuclideanSpace ℝ (Fin 2),
      v₀ ≠ 0 ∧ Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) v₀ = 0 := by
  rw [ghostCurvatureMatrix_det] at hdet
  by_cases hν : ν = 0
  · have hg : g = 0 := sq_eq_zero_iff.mp (by linarith [show 4 * ν ^ 2 * Ω = 0 by rw [hν]; ring])
    let v₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    refine ⟨v₀, ?_, ?_⟩
    · intro h0; have := congrFun (congrArg WithLp.ofLp h0) 0; simp [v₀] at this
    · ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, PiLp.zero_apply]
      fin_cases i <;> simp [v₀, hν, hg]
  · let v₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![g, -2 * ν ^ 2]
    refine ⟨v₀, ?_, ?_⟩
    · intro h0
      have h1 : v₀ 1 = 0 := by rw [h0]; rfl
      have h1' : -2 * ν ^ 2 = 0 := by simpa [v₀] using h1
      exact hν (sq_eq_zero_iff.mp (by linarith))
    · ext i
      simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, PiLp.zero_apply]
      fin_cases i <;> simp [v₀] <;> linarith

/-- Explicit linear secular runaway trajectory `qc t = q₀ + t • v₀`, `pc t = G v₀` generated by
any nonzero kernel direction `v₀ ∈ ker C` from an equilibrium `q₀ ∈ ker C`. -/
theorem critical_linear_runaway_of_mem_ker {ν Ω g : ℝ}
    {q₀ v₀ : EuclideanSpace ℝ (Fin 2)}
    (hq₀ : Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) q₀ = 0)
    (hv₀ : Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) v₀ = 0)
    (hne : v₀ ≠ 0) :
    let qc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ q₀ + t • v₀
    let pc : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix v₀
    IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc ∧
      Filter.Tendsto (fun t ↦ ‖qc t‖) Filter.atTop Filter.atTop := by
  intro qc pc
  have hsol : IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc := by
    rw [isGaussianCentreSol_iff]
    intro t
    refine ⟨?_, ?_⟩
    · have hder : HasDerivAt (fun τ : ℝ ↦ q₀ + τ • v₀) (0 + (1 : ℝ) • v₀) t :=
        (hasDerivAt_const t q₀).fun_add ((hasDerivAt_id t).smul_const v₀)
      have hder' : HasDerivAt qc v₀ t := by
        convert hder using 1
        simp only [zero_add, one_smul]
      simpa only [pc, toEuclideanCLM_ghostKineticMatrix_involutive] using hder'
    · have hCq : -Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω g) (qc t) = 0 := by
        simp [qc, map_add, map_smul, hq₀, hv₀]
      rw [hCq]
      exact hasDerivAt_const t _
  have hlower : ∀ t : ℝ, ‖v₀‖ * t - ‖q₀‖ ≤ ‖qc t‖ := by
    intro t
    have hnorm : ‖v₀‖ * t ≤ ‖t • v₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg v₀)
    have htri : ‖t • v₀‖ - ‖q₀‖ ≤ ‖q₀ + t • v₀‖ := by
      have hsub := norm_sub_le (q₀ + t • v₀) q₀
      rw [show (q₀ + t • v₀) - q₀ = t • v₀ by abel] at hsub
      linarith
    exact (sub_le_sub_right hnorm ‖q₀‖).trans htri
  have hvpos : 0 < ‖v₀‖ := norm_pos_iff.mpr hne
  have htend : Filter.Tendsto (fun t ↦ ‖qc t‖) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hlower
      ((Filter.tendsto_id.const_mul_atTop hvpos).atTop_add tendsto_const_nhds)
  exact ⟨hsol, htend⟩

/-- **Critical regime (`PUBohmian.tex:450-471`):** when $\det C = 0$, there exists an unbounded
centre trajectory growing linearly in time. -/
theorem critical_linear_runaway_exists {ν Ω g : ℝ}
    (hdet : (ghostCurvatureMatrix ν Ω g).det = 0) :
    ∃ qc pc : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc ∧
      Filter.Tendsto (fun t ↦ ‖qc t‖) Filter.atTop Filter.atTop := by
  obtain ⟨v₀, hne, hv₀⟩ := critical_kernel_vector_exists hdet
  exact ⟨_, _, critical_linear_runaway_of_mem_ker (map_zero _) hv₀ hne⟩

end CriticalRegime

section DegeneratePaisUhlenbeckRegime

/-- **Degenerate PU characteristic discriminant (`PUBohmian.tex:545-585, 617`):** at the
degenerate Pais--Uhlenbeck coupling $g = \pm(\nu^2 + \Omega)$, $\Delta_{\mathrm{char}} = 0$. -/
theorem centreCharDiscriminant_degenerate (ν Ω : ℝ) :
    centreCharDiscriminant ν Ω (-(ν ^ 2 + Ω)) = 0 ∧
      centreCharDiscriminant ν Ω (ν ^ 2 + Ω) = 0 := by
  constructor
  · simp [centreCharDiscriminant_apply]; ring
  · simp [centreCharDiscriminant_apply]

/-- **Nilpotent $2 \times 2$ Jordan block at the degenerate PU point:** for $g = -(\nu^2 + \Omega)$,
$N := G C - (\nu^2 - \Omega) I_2$ satisfies $N^2 = 0$, and $N \neq 0$ whenever
$\nu^2 + \Omega \neq 0$. -/
theorem degenerate_jordan_nilpotent (ν Ω : ℝ) :
    let N := ghostGC ν Ω (-(ν ^ 2 + Ω)) - (ν ^ 2 - Ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    N * N = 0 ∧ (ν ^ 2 + Ω ≠ 0 → N ≠ 0) := by
  intro N
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro hsum h0
    have h01 : N 0 1 = 0 := by rw [h0]; rfl
    have hval : N 0 1 = -(ν ^ 2 + Ω) := by
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval, neg_eq_zero] at h01
    exact hsum h01

/-- **Degenerate PU Jordan-block secular runaway (`PUBohmian.tex:73, 545-585, 617`):** at
$g = -(\nu^2 + \Omega)$ with $\nu^2 + \Omega \neq 0$ and $\nu^2 - \Omega > 0$, the Jordan block
in $G C$ generates an explicit resonant solution `(qc, pc)` containing $t\sin(\omega t)$ whose
norm is unbounded above (`¬ BddAbove (Set.range fun t ↦ ‖qc t‖)`). -/
theorem degenerate_secular_runaway_exists {ν Ω g : ℝ} (hg : g = -(ν ^ 2 + Ω))
    (hsum : ν ^ 2 + Ω ≠ 0) (hdiff : 0 < ν ^ 2 - Ω) :
    ∃ qc pc : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGaussianCentreSol ghostKineticMatrix (ghostCurvatureMatrix ν Ω g) qc pc ∧
      ¬ BddAbove (Set.range fun t ↦ ‖qc t‖) := by
  subst hg
  let ω := √(ν ^ 2 - Ω)
  have hω : 0 < ω := Real.sqrt_pos.mpr hdiff
  have hωsq : ω ^ 2 = ν ^ 2 - Ω := Real.sq_sqrt hdiff.le
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    ghostGC ν Ω (-(ν ^ 2 + Ω)) - (ν ^ 2 - Ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let v₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) N v₂
  have hGCv₂ : Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostGC ν Ω (-(ν ^ 2 + Ω))) v₂ =
      (ν ^ 2 - Ω) • v₂ + v₁ := by
    simp only [v₁, N, map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self]
    abel
  have hNv₁ : Matrix.toEuclideanCLM (𝕜 := ℝ) N v₁ = 0 := by
    have hN2 : N * N = 0 := (degenerate_jordan_nilpotent ν Ω).1
    dsimp [v₁]; rw [← toEuclideanCLM_mul_apply, hN2, map_zero]; rfl
  have hGCv₁ : Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostGC ν Ω (-(ν ^ 2 + Ω))) v₁ =
      (ν ^ 2 - Ω) • v₁ := by
    have hsplit : ghostGC ν Ω (-(ν ^ 2 + Ω)) =
        (ν ^ 2 - Ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by dsimp [N]; abel
    rw [hsplit, map_add, add_apply, map_smul, map_one, smul_apply, one_apply_eq_self, hNv₁,
      add_zero]
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have hcomp : v₁ 0 = 0 := by rw [h0]; rfl
    have hval : v₁ 0 = ν ^ 2 + Ω := by
      have hv₂0 : v₂ 0 = 1 := rfl
      have hv₂1 : v₂ 1 = 0 := rfl
      simp only [v₁, Matrix.toEuclideanCLM_apply_apply,
        Fin.sum_univ_two, hv₂0, hv₂1, N, Matrix.sub_apply, ghostGC_apply, Matrix.mul_apply,
        ghostKineticMatrix_apply, ghostCurvatureMatrix_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ite_true]
      ring
    rw [hval] at hcomp
    exact hsum hcomp
  let c₁ : ℝ → ℝ := fun t ↦ -(t / (2 * ω)) * Real.sin (ω * t)
  let c₁' : ℝ → ℝ := fun t ↦ -(1 / (2 * ω)) * Real.sin (ω * t) - (t / 2) * Real.cos (ω * t)
  let c₁'' : ℝ → ℝ := fun t ↦ -Real.cos (ω * t) + (t * ω / 2) * Real.sin (ω * t)
  let qc : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c₁ t • v₁ + Real.cos (ω * t) • v₂
  let qdot : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ c₁' t • v₁ + (-(ω * Real.sin (ω * t))) • v₂
  let pc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix (qdot t)
  have hsol : IsGaussianCentreSol ghostKineticMatrix
      (ghostCurvatureMatrix ν Ω (-(ν ^ 2 + Ω))) qc pc := by
    rw [isGaussianCentreSol_iff]
    intro t
    have hωt : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hsin : HasDerivAt (fun τ ↦ Real.sin (ω * τ)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hωt
    have hcos : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hωt
    have hc₁ : HasDerivAt c₁ (c₁' t) t := by
      have ht : HasDerivAt (fun τ ↦ -(τ / (2 * ω))) (-(1 / (2 * ω))) t := by
        simpa using ((hasDerivAt_id t).div_const (2 * ω)).fun_neg
      refine (ht.mul hsin).congr_deriv ?_
      dsimp [c₁']; field_simp [hω.ne']; ring
    have hc₁' : HasDerivAt c₁' (c₁'' t) t := by
      have h1 : HasDerivAt (fun τ ↦ -(1 / (2 * ω)) * Real.sin (ω * τ))
          (-(1 / (2 * ω)) * (Real.cos (ω * t) * ω)) t := hsin.const_mul _
      have ht2 : HasDerivAt (fun τ ↦ τ / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const 2
      have h2 : HasDerivAt (fun τ ↦ (τ / 2) * Real.cos (ω * τ))
          ((1 / 2 : ℝ) * Real.cos (ω * t) + (t / 2) * (-Real.sin (ω * t) * ω)) t :=
        ht2.mul hcos
      refine (h1.fun_sub h2).congr_deriv ?_
      dsimp [c₁'']; field_simp [hω.ne']; ring
    have hc₂ : HasDerivAt (fun τ ↦ Real.cos (ω * τ)) (-(ω * Real.sin (ω * t))) t :=
      hcos.congr_deriv (by ring)
    have hc₂' : HasDerivAt (fun τ ↦ -(ω * Real.sin (ω * τ))) (-(ω ^ 2 * Real.cos (ω * t))) t :=
      ((hsin.const_mul ω).fun_neg).congr_deriv (by ring)
    refine ⟨?_, ?_⟩
    · refine ((hc₁.smul_const v₁).fun_add (hc₂.smul_const v₂)).congr_deriv ?_
      simp only [pc, qdot, map_add, map_smul, toEuclideanCLM_ghostKineticMatrix_involutive]
    · have hqdot : HasDerivAt qdot
          (c₁'' t • v₁ + (-(ω ^ 2 * Real.cos (ω * t))) • v₂) t :=
        (hc₁'.smul_const v₁).fun_add (hc₂'.smul_const v₂)
      have hpdot := (Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix).hasFDerivAt.comp_hasDerivAt
        t hqdot
      refine hpdot.congr_deriv ?_
      have hC_qc : Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostCurvatureMatrix ν Ω (-(ν ^ 2 + Ω))) (qc t) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) ghostKineticMatrix
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostGC ν Ω (-(ν ^ 2 + Ω))) (qc t)) := by
        rw [ghostGC_def, ← toEuclideanCLM_mul_apply, ← mul_assoc, ghostKineticMatrix_sq,
          Matrix.one_mul]
      rw [hC_qc, ← map_neg]
      congr 1
      have hGC_qc : Matrix.toEuclideanCLM (𝕜 := ℝ) (ghostGC ν Ω (-(ν ^ 2 + Ω))) (qc t) =
          (c₁ t * (ν ^ 2 - Ω) + Real.cos (ω * t)) • v₁ +
            (Real.cos (ω * t) * (ν ^ 2 - Ω)) • v₂ := by
        simp only [qc, map_add, map_smul, hGCv₁, hGCv₂, smul_add, smul_smul]
        module
      rw [hGC_qc, neg_add, ← neg_smul, ← neg_smul]
      congr 1
      · congr 1; dsimp [c₁, c₁'']; rw [← hωsq]; field_simp [hω.ne']; ring
      · congr 1; rw [← hωsq]; ring
  refine ⟨qc, pc, hsol, ?_⟩
  intro hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hv₁pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
  have hconst : 0 < Real.pi / ω ^ 2 * ‖v₁‖ := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (Real.pi / ω ^ 2 * ‖v₁‖))
  let t : ℝ := ((2 * (k : ℝ) + 1 / 2) * Real.pi) / ω
  have hωt : ω * t = Real.pi / 2 + (k : ℕ) * (2 * Real.pi) := by
    dsimp [t]; field_simp [hω.ne']; ring
  have hsin : Real.sin (ω * t) = 1 := by
    rw [hωt, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (ω * t) = 0 := by
    rw [hωt, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hqt : qc t = (-(t / (2 * ω))) • v₁ := by simp [qc, c₁, hsin, hcos]
  have htpos : 0 < t := by dsimp [t]; positivity
  have hnorm : ‖qc t‖ = t / (2 * ω) * ‖v₁‖ := by
    rw [hqt, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have hle : M < ‖qc t‖ := by
    have hk_mul : M < (k : ℝ) * (Real.pi / ω ^ 2 * ‖v₁‖) := (div_lt_iff₀ hconst).mp hk
    have hcalc : t / (2 * ω) * ‖v₁‖ = (k : ℝ) * (Real.pi / ω ^ 2 * ‖v₁‖) +
        (Real.pi / (4 * ω ^ 2) * ‖v₁‖) := by
      dsimp [t]; field_simp [hω.ne']; ring
    rw [hnorm, hcalc]
    linarith [show 0 < Real.pi / (4 * ω ^ 2) * ‖v₁‖ by positivity]
  have hbound : ‖qc t‖ ≤ M := hM (Set.mem_range_self t)
  linarith

end DegeneratePaisUhlenbeckRegime

end Papers.arxiv_2603_15395
